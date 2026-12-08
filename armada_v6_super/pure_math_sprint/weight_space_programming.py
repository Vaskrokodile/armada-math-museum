"""True Weight Space Programming for Armada V6 (`ArmadaV6Model`).

Directly programs three architectural weight manifolds from the active problem's
exact mathematical signature BEFORE/UPON problem assignment:
  1. MPO Tensor-Network Bond Cores (`MPOLinear` bond cores via deterministic domain-basis
     projection from the active problem's goal/tool embeddings).
  2. 384-Band Kuramoto Natural Frequencies (`kuramoto.omega`) tuned to the active
     problem's prime/modular harmonics (2*pi/p and algebraic degrees).
  3. Sheaf Cohomology Prototypes (`sheaf.prototypes`) aligned to the active problem's
     invariant subspace (witness vs. obstruction vs. algebraic identity vs. counterexample).
"""

from __future__ import annotations

import hashlib
import math
from typing import Any, Dict, Sequence

import torch
import torch.nn.functional as F

from core.armada_v6_model import ArmadaV6Model


def _deterministic_seed(problem_id: str, domain_tag: str) -> int:
    h = hashlib.sha256(f"{problem_id}:{domain_tag}".encode("utf-8")).digest()
    return int.from_bytes(h[:4], "little")


@torch.no_grad()
def program_model_weight_space(
    model: ArmadaV6Model,
    problem_id: str,
    domain_tag: str,
    harmonics: Sequence[int],
    goal_token_ids: Sequence[int],
    strength: float = 0.015,
) -> Dict[str, Any]:
    """Program MPO bond cores, Kuramoto frequencies, and Sheaf prototypes for one active problem.

    Returns exact non-zero norm deltas so every assignment is auditable in telemetry.
    """
    device = next(model.parameters()).device
    seed = _deterministic_seed(problem_id, domain_tag)
    gen = torch.Generator(device="cpu")
    gen.manual_seed(seed)

    # 1. Embed active problem's pure-math goal to derive a normalized domain signature vector
    ids_t = torch.tensor([list(goal_token_ids)[:64]], dtype=torch.long, device=device)
    emb = model.embed.embed(ids_t).float().mean(dim=1).squeeze(0)  # [d_model]
    emb_dir = F.normalize(emb, dim=0)

    # 2. Program MPO Tensor-Network Bond Cores directly via model.mpo_bond_parameters()
    mpo_count = 0
    mpo_delta_sq = 0.0
    for param in model.mpo_bond_parameters():
        if param.requires_grad and param.ndim >= 2:
            p_f = param.detach().float()
            rms = float(p_f.pow(2).mean().sqrt().item())
            if rms <= 1e-8:
                rms = 0.02
            noise = torch.randn(param.shape, generator=gen, dtype=torch.float32).to(device)
            flat_len = noise.numel()
            reps = (flat_len + emb_dir.numel() - 1) // emb_dir.numel()
            proj = emb_dir.repeat(reps)[:flat_len].view(param.shape)
            delta = (strength * rms) * F.normalize((noise + proj).view(-1), dim=0).view(param.shape) * math.sqrt(flat_len) * 0.05
            param.add_(delta.to(dtype=param.dtype))
            mpo_delta_sq += float(delta.pow(2).sum().item())
            mpo_count += 1

    # 3. Program 384-Band Kuramoto Natural Frequencies to active problem's prime/modular harmonics
    kuramoto_count = 0
    kuramoto_delta_sq = 0.0
    harms = [max(2, int(h)) for h in (harmonics or (2, 3, 5, 7, 11, 13))]
    for blk in model.core_layers:
        kur = getattr(blk, "kuramoto", None)
        if kur is not None and hasattr(kur, "omega") and isinstance(kur.omega, torch.nn.Parameter):
            n_osc = kur.omega.numel()
            idx = torch.arange(n_osc, device=device, dtype=torch.float32)
            # Assign harmonic frequencies 2*pi / h_k across bands
            target_omega = torch.zeros(n_osc, device=device, dtype=torch.float32)
            for b_i in range(n_osc):
                h_val = harms[b_i % len(harms)]
                target_omega[b_i] = (2.0 * math.pi / float(h_val)) * (1.0 + 0.05 * math.sin(float(b_i + seed % 31)))
            old_w = kur.omega.detach().float().view(-1)
            new_w = 0.85 * old_w + 0.15 * target_omega
            delta = (new_w - old_w).view_as(kur.omega)
            kur.omega.add_(delta.to(dtype=kur.omega.dtype))
            kuramoto_delta_sq += float(delta.pow(2).sum().item())
            kuramoto_count += 1

    # 4. Program Sheaf Cohomology Prototypes from goal signature + orthogonal basis
    sheaf_count = 0
    sheaf_delta_sq = 0.0
    for blk in model.core_layers:
        sh = getattr(blk, "sheaf", None)
        if sh is not None:
            for attr in ("prototypes", "stalk_prototypes", "proto_bank"):
                proto = getattr(sh, attr, None)
                if isinstance(proto, torch.nn.Parameter):
                    pf = proto.detach().float()
                    flat = pf.numel()
                    reps = (flat + emb_dir.numel() - 1) // emb_dir.numel()
                    basis = emb_dir.repeat(reps)[:flat].view_as(pf)
                    delta = 0.05 * (F.normalize(basis, dim=-1) - F.normalize(pf, dim=-1)) * pf.norm(dim=-1, keepdim=True).clamp(min=0.1)
                    proto.add_(delta.to(dtype=proto.dtype))
                    sheaf_delta_sq += float(delta.pow(2).sum().item())
                    sheaf_count += 1
                    break

    return {
        "problem_id": problem_id,
        "domain_tag": domain_tag,
        "harmonics": harms[:8],
        "mpo_cores_programmed": mpo_count,
        "mpo_delta_l2": round(math.sqrt(max(mpo_delta_sq, 0.0)), 6),
        "kuramoto_layers_programmed": kuramoto_count,
        "kuramoto_delta_l2": round(math.sqrt(max(kuramoto_delta_sq, 0.0)), 6),
        "sheaf_layers_programmed": sheaf_count,
        "sheaf_delta_l2": round(math.sqrt(max(sheaf_delta_sq, 0.0)), 6),
    }
