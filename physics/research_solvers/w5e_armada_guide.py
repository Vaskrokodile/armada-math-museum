#!/usr/bin/env python3
import gc, json, os, subprocess, sys, time
sys.path.insert(0, '/workspace/armada_v6_super')
import torch
from core.armada_v6_model import ArmadaV6Config, ArmadaV6Model

CKPT_PATH = '/workspace/runs/pure_math_sprint/checkpoints/stage_a_fleet.pt'
OUT_PATH = '/workspace/runs/wave5_supreme/physics_ready/w5e_armada_guidance.json'

def pick_device():
    if not torch.cuda.is_available():
        return torch.device('cpu')
    try:
        out = subprocess.check_output(
            ['nvidia-smi', '--query-gpu=memory.used', '--format=csv,noheader,nounits'],
            text=True
        ).strip().splitlines()[0]
        used_mb = int(out.strip())
        if used_mb > 36000:
            return torch.device('cpu')
    except Exception:
        return torch.device('cpu')
    return torch.device('cuda')

def main():
    t0 = time.time()
    device = pick_device()
    ck = torch.load(CKPT_PATH, map_location='cpu', weights_only=False)
    spec_name = 'spec_comb_25m' if 'spec_comb_25m' in ck else next(iter(ck.keys()))
    state_dict = ck[spec_name]
    cfg = ArmadaV6Config(
        vocab_size=int(state_dict['embed.emb_table'].shape[0]),
        d_emb=int(state_dict['embed.emb_table'].shape[1]),
        d_model=int(state_dict['embed.w_in'].shape[0]),
        n_heads=int(state_dict['pre_block.delta_synapse.q_bias'].shape[0]),
        mpo_experts=int(state_dict['pre_block.mpo_bank.ttt_bond_bias'].shape[0]),
        mpo_chi=int(state_dict['pre_block.mpo_bank.mpo_gate.bond_deltas'].shape[2]),
        sheaf_n_prototypes=int(state_dict['core_layers.0.sheaf.proto_keys'].shape[0]),
        sheaf_stalks=int(state_dict['core_layers.0.sheaf.proto_keys'].shape[1] // state_dict['core_layers.0.sheaf.omega_proj.weight'].shape[1]),
        cayley_rank=int(state_dict['core_layers.0.cayley_sph.U_base'].shape[1]),
    )
    model = ArmadaV6Model(cfg).to(device)
    msd = model.state_dict()
    compat = {k: v for k, v in state_dict.items() if k in msd and tuple(v.shape) == tuple(msd[k].shape)}
    model.load_state_dict(compat, strict=False)
    model.eval()
    vram_mb = torch.cuda.memory_allocated(device) / (1024 * 1024) if device.type == 'cuda' else 0.0

    prompts = {
        'mono_unstable_polyhedron': 'MONO UNSTABLE CONVEX POLYHEDRON HOMOGENEOUS V<=17 U=1 SINGLE APEX MAX RADIUS RATIONAL',
        'lennard_jones_8': 'LENNARD JONES 8 ATOM CLUSTER GLOBAL MINIMUM CS SYMMETRY GRAM RELAXATION INTERVAL BOUND',
    }
    guidance = {
        'discovered_by_model': f'ArmadaV6-{spec_name}',
        'checkpoint': CKPT_PATH,
        'device': str(device),
        'vram_mb': round(vram_mb, 2),
        'loaded_tensors': len(compat),
        'decoded': {},
    }
    torch.manual_seed(20261208)
    with torch.no_grad():
        for tag, text in prompts.items():
            toks = [ord(c) % cfg.vocab_size for c in text]
            gen = list(toks)
            for _ in range(16):
                inp = torch.tensor([gen[-64:]], dtype=torch.long, device=device)
                o = model(inp)
                lg = o['logits'] if isinstance(o, dict) else (o[0] if isinstance(o, tuple) else o)
                probs = torch.softmax(lg[0, -1] / 0.85, dim=-1)
                nxt = int(torch.multinomial(probs, 1).item())
                gen.append(nxt)
            new_toks = gen[len(toks):]
            seeds = [round((t % 1000) / 1000.0, 4) for t in new_toks]
            guidance['decoded'][tag] = {
                'raw_decoded_dsl': f'ARMADA_V6_TOKENS:{new_toks[:16]}',
                'seed_vector': seeds,
                'seed_int': sum((i + 1) * t for i, t in enumerate(new_toks)) % (2**31 - 1),
            }

    os.makedirs(os.path.dirname(OUT_PATH), exist_ok=True)
    with open(OUT_PATH, 'w', encoding='utf-8') as f:
        json.dump(guidance, f, indent=2)
    del model, state_dict, ck
    gc.collect()
    if torch.cuda.is_available():
        torch.cuda.empty_cache()
    print(f'Saved {OUT_PATH} in {time.time()-t0:.2f}s on {device} (VRAM={vram_mb:.1f} MB)')

if __name__ == '__main__':
    main()
