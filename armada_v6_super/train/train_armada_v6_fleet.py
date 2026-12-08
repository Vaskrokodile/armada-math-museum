"""High-Throughput A100/Ada BF16 Trainer for the 5-Model Heterogeneous Armada V6 Fleet.

Trains all 5 co-resident non-transformer models simultaneously:
  0. spec_nt_25m    (Zone 0: Number Theory / Modular Arithmetic, d_model=768, ~30.5M phys / ~485M eff)
  1. spec_comb_25m  (Zone 1: Combinatorics / Algebra, d_model=768, ~30.5M phys / ~485M eff)
  2. spec_graph_25m (Zone 2: Graph Theory / Sheaf / Elliptic, d_model=768, ~30.5M phys / ~485M eff)
  3. spec_phys_25m  (Zone 3: Physics / Kuramoto / Dynamical Systems, d_model=768, ~30.5M phys / ~485M eff)
  4. flagship_150m  (Adversarial Falsifier & Global Integrator, d_model=1536, ~144.2M phys / ~2.41B eff)

Features:
  - Packed BF16 streaming dataloader (`train_packed_bf16.pt` + `val_packed_bf16.pt`)
  - 6-Format Native Training (`.ls`, `.mf`, `.ebr`, `.geom`, `.topos`, `.osc`)
  - Cosine muP LR schedule (`lr * 512 / d_model`), `grad_accum`, `reversible_checkpoint=True`, BF16 autocast
  - AsymmetricSoftNullspaceBank (4-Zone selectivity), DualFieldPTOTrainer, GeneralizationMultiverseGradEngine
  - Heterogeneous ArmadaV6SwarmBus co-training across 768-D specialists & 1536-D flagship
  - Live JSONL telemetry (`step`, `model`, `tok_per_sec`, `ce_loss`, `val_loss`, `6fmt`, `h1`, `olde_e`, `null_sel`, `vram_gb`)
"""

from __future__ import annotations

import argparse
from contextlib import nullcontext
import json
import math
from pathlib import Path
import sys
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

import torch
import torch.nn.functional as F

_ROOT = Path(__file__).resolve().parent.parent
if str(_ROOT) not in sys.path:
    sys.path.insert(0, str(_ROOT))

from core import (  # noqa: E402
    ArmadaV6Config,
    ArmadaV6Model,
    ArmadaV6SwarmBus,
    ArmadaV6Tokenizer,
    RiemannianAdamW,
)
from rl import (  # noqa: E402
    DualFieldPTOTrainer,
    GeneralizationMultiverseGradEngine,
    NativeSixFormatHeads,
    PersistentZoneReplayBank,
    run_v6_six_format_native_step,
)

FLEET_ROSTER: Tuple[Tuple[str, str, int], ...] = (
    ("spec_nt_25m", "specialist", 0),
    ("spec_comb_25m", "specialist", 1),
    ("spec_graph_25m", "specialist", 2),
    ("spec_phys_25m", "specialist", 3),
    ("flagship_150m", "flagship", -1),
)


class PackedBF16StreamLoader:
    """Zero-copy CPU-pinned streaming loader for packed `.pt` token sequences (`train_packed_bf16.pt` / `val_packed_bf16.pt`)."""

    def __init__(
        self,
        pt_path: Optional[Path],
        seq_len: int,
        vocab_size: int,
        pin_memory: bool = True,
        synthetic_num_seqs: int = 256,
        seed: int = 42,
    ):
        self.seq_len = int(seq_len)
        self.vocab_size = int(vocab_size)
        self.pin_memory = bool(pin_memory and torch.cuda.is_available())
        self.rng = torch.Generator(device="cpu").manual_seed(seed)

        self.zones: Optional[torch.Tensor] = None
        self.loss_mask: Optional[torch.Tensor] = None

        if pt_path is not None and pt_path.exists():
            payload = torch.load(pt_path, map_location="cpu", weights_only=False)
            if isinstance(payload, dict):
                tok_key = next(
                    (k for k in ("packed_ids", "input_ids", "tokens", "ids", "data") if k in payload),
                    None,
                )
                if tok_key is None:
                    raise KeyError(f"Packed file {pt_path} missing token tensor key; keys={list(payload.keys())}")
                raw = payload[tok_key]
                z_tensor = payload.get("zones", payload.get("zone_ids", payload.get("zone_labels")))
                if z_tensor is not None:
                    self.zones = torch.as_tensor(z_tensor, dtype=torch.long)
                if "loss_mask" in payload or "attention_mask" in payload:
                    self.loss_mask = torch.as_tensor(
                        payload.get("loss_mask", payload.get("attention_mask")), dtype=torch.float32
                    )
            else:
                raw = torch.as_tensor(payload)

            if raw.dim() == 1:
                n_full = raw.numel() // self.seq_len
                if n_full < 1:
                    raise ValueError(f"Packed 1D tensor in {pt_path} has {raw.numel()} tokens < seq_len={self.seq_len}")
                raw = raw[: n_full * self.seq_len].view(n_full, self.seq_len)
            elif raw.dim() == 2:
                if raw.shape[1] > self.seq_len:
                    raw = raw[:, : self.seq_len]
                elif raw.shape[1] < self.seq_len:
                    pad_w = self.seq_len - raw.shape[1]
                    raw = F.pad(raw, (0, pad_w), value=0)
            else:
                raise ValueError(f"Expected 1D or 2D packed tensor in {pt_path}, got shape {tuple(raw.shape)}")

            self.tokens = raw.to(dtype=torch.int32).clamp(0, self.vocab_size - 1).contiguous()
        else:
            # Deterministic zone-structured synthetic packed corpus for smoke testing
            n_seq = max(16, int(synthetic_num_seqs))
            seqs = []
            zlist = []
            span = max(32, (self.vocab_size - 32) // 4)
            pos = torch.arange(self.seq_len, dtype=torch.long)
            for idx in range(n_seq):
                z = idx % 4
                base = 16 + z * span
                step = (idx % 7) + 1
                seq = ((pos * step + (idx * 13)) % span) + base
                seqs.append(seq)
                zlist.append(z)
            self.tokens = torch.stack(seqs, dim=0).to(dtype=torch.int32).contiguous()
            self.zones = torch.tensor(zlist, dtype=torch.long)

        if self.zones is None:
            # Infer deterministic zone buckets from sequence token signatures
            self.zones = (self.tokens[:, 0].long() % 4)
        self.zones = self.zones[: self.tokens.shape[0]].contiguous()
        if self.loss_mask is not None:
            self.loss_mask = self.loss_mask[: self.tokens.shape[0], : self.tokens.shape[1]].contiguous()

        if self.pin_memory:
            self.tokens = self.tokens.pin_memory()
            if self.loss_mask is not None:
                self.loss_mask = self.loss_mask.pin_memory()

        self.num_seqs = int(self.tokens.shape[0])
        self.zone_indices: Dict[int, torch.Tensor] = {
            z: torch.nonzero(self.zones == z, as_tuple=False).squeeze(-1) for z in range(4)
        }
        self._cursor: Dict[int, int] = {-1: 0, 0: 0, 1: 0, 2: 0, 3: 0}

    def sample_batch(
        self,
        batch_size: int,
        device: torch.device,
        zone_id: int = -1,
        primary_prob: float = 0.70,
        seq_len_override: Optional[int] = None,
    ) -> Tuple[torch.Tensor, Optional[torch.Tensor], torch.Tensor]:
        """Stream a pinned-memory batch onto `device` with optional zone specialization."""
        T = int(seq_len_override) if seq_len_override is not None else self.seq_len
        T = min(T, self.tokens.shape[1])

        if zone_id >= 0 and self.zone_indices[zone_id].numel() > 0:
            n_prim = max(1, int(round(batch_size * primary_prob)))
            n_mix = batch_size - n_prim
            z_pool = self.zone_indices[zone_id]
            idx_p = z_pool[torch.randint(0, z_pool.numel(), (n_prim,), generator=self.rng)]
            if n_mix > 0:
                idx_m = torch.randint(0, self.num_seqs, (n_mix,), generator=self.rng)
                idx = torch.cat([idx_p, idx_m], dim=0)
            else:
                idx = idx_p
        else:
            start = self._cursor[-1]
            if start + batch_size <= self.num_seqs:
                idx = torch.arange(start, start + batch_size)
                self._cursor[-1] = (start + batch_size) % self.num_seqs
            else:
                idx = torch.randint(0, self.num_seqs, (batch_size,), generator=self.rng)
                self._cursor[-1] = 0

        xb = self.tokens[idx, :T].to(device=device, dtype=torch.long, non_blocking=True)
        mb = (
            self.loss_mask[idx, :T].to(device=device, dtype=torch.float32, non_blocking=True)
            if self.loss_mask is not None
            else None
        )
        zb = self.zones[idx]
        return xb, mb, zb


def compute_mup_cosine_lr(
    step: int,
    total_steps: int,
    base_lr: float,
    d_model: int,
    warmup_steps: int = 100,
    min_lr_ratio: float = 0.1,
) -> float:
    """Cosine schedule with linear warmup and muP width scaling (`512 / d_model`)."""
    mup_peak = base_lr * (512.0 / float(d_model))
    mup_min = mup_peak * min_lr_ratio
    if warmup_steps > 0 and step <= warmup_steps:
        return mup_peak * float(step) / float(max(1, warmup_steps))
    denom = max(1, total_steps - warmup_steps)
    prog = min(1.0, float(max(0, step - warmup_steps)) / float(denom))
    return mup_min + 0.5 * (mup_peak - mup_min) * (1.0 + math.cos(math.pi * prog))


def set_optimizer_lr(opt: RiemannianAdamW, lr: float) -> None:
    for sub in (opt.euclid_opt, opt.stiefel_opt):
        if sub is not None:
            for pg in sub.param_groups:
                pg["lr"] = lr


def build_model_config(kind: str, name: str, vocab_size: int, k_loops_train: Optional[int]) -> ArmadaV6Config:
    if kind == "specialist":
        cfg = ArmadaV6Config.specialist_25m(vocab_size=vocab_size, name=name)
    elif kind == "flagship":
        cfg = ArmadaV6Config.flagship_150m(vocab_size=vocab_size, name=name)
    else:
        raise ValueError(f"Unknown model kind: {kind}")
    cfg.reversible_checkpoint = True
    if k_loops_train is not None and k_loops_train > 0:
        cfg.k_loops_train = int(k_loops_train)
    return cfg


def compute_masked_ce(
    logits: torch.Tensor,
    input_ids: torch.Tensor,
    loss_mask: Optional[torch.Tensor] = None,
    pad_id: int = 0,
) -> torch.Tensor:
    B, T, V = logits.shape
    shift_logits = logits[:, :-1, :].float()
    shift_tgt = input_ids[:, 1:].long().clamp(0, V - 1)
    ce = F.cross_entropy(shift_logits.reshape(-1, V), shift_tgt.reshape(-1), reduction="none").view(B, T - 1)
    valid = (shift_tgt != pad_id).float()
    if loss_mask is not None:
        valid = valid * loss_mask[:, 1:].float()
    return (ce * valid).sum() / valid.sum().clamp(min=1.0)


@torch.no_grad()
def evaluate_model(
    model: ArmadaV6Model,
    val_loader: PackedBF16StreamLoader,
    device: torch.device,
    batch_size: int,
    n_batches: int,
    zone_id: int,
    use_amp: bool,
) -> float:
    was_training = model.training
    model.eval()
    losses: List[float] = []
    amp_ctx = torch.amp.autocast("cuda", dtype=torch.bfloat16) if use_amp else nullcontext()
    for _ in range(max(1, n_batches)):
        vx, vmask, _ = val_loader.sample_batch(batch_size, device=device, zone_id=zone_id)
        with amp_ctx:
            logits = model(vx, return_aux=False)
            ce = compute_masked_ce(logits, vx, loss_mask=vmask)
        losses.append(float(ce.item()))
    model.train(was_training)
    return round(sum(losses) / max(1, len(losses)), 4)


def write_jsonl(path: Path, record: Dict[str, Any]) -> None:
    with open(path, "a", encoding="utf-8") as f:
        f.write(json.dumps(record, ensure_ascii=True) + "\n")


def save_fleet_checkpoints(
    out_dir: Path,
    step: int,
    fleet: Dict[str, Dict[str, Any]],
    swarm_bus: Optional[ArmadaV6SwarmBus],
    telemetry_cache: Dict[str, Dict[str, Any]],
) -> Path:
    ckpt_dir = out_dir / "checkpoints"
    ckpt_dir.mkdir(parents=True, exist_ok=True)
    manifest_models: Dict[str, Any] = {}

    for mname, entry in fleet.items():
        model: ArmadaV6Model = entry["model"]
        latest_path = ckpt_dir / f"{mname}_latest.pt"
        step_path = ckpt_dir / f"{mname}_step_{step:06d}.pt"
        payload = {
            "step": step,
            "name": mname,
            "config": entry["cfg"].__dict__,
            "model_state_dict": model.state_dict(),
            "heads_state_dict": entry["heads"].state_dict(),
            "metrics": telemetry_cache.get(mname, {}),
        }
        torch.save(payload, latest_path)
        torch.save(payload, step_path)
        pb = entry["param_breakdown"]
        manifest_models[mname] = {
            "kind": entry["kind"],
            "zone": entry["zone"],
            "d_model": entry["cfg"].d_model,
            "physical_params": pb["total_params"],
            "effective_params": pb["effective_param_count"],
            "static_compression_ratio": pb["static_compression_ratio"],
            "latest_checkpoint": str(latest_path),
            "last_metrics": telemetry_cache.get(mname, {}),
        }

    bus_path: Optional[str] = None
    if swarm_bus is not None:
        bp = ckpt_dir / "swarm_bus_latest.pt"
        torch.save({"step": step, "state_dict": swarm_bus.state_dict()}, bp)
        bus_path = str(bp)

    manifest = {
        "step": step,
        "updated_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "fleet": manifest_models,
        "swarm_bus_checkpoint": bus_path,
        "total_physical_params": sum(v["physical_params"] for v in manifest_models.values()),
        "total_effective_params": sum(v["effective_params"] for v in manifest_models.values()),
    }
    manifest_path = out_dir / "fleet_manifest.json"
    manifest_path.write_text(json.dumps(manifest, indent=2), encoding="utf-8")
    return manifest_path


def parse_args(argv: Optional[Sequence[str]] = None) -> argparse.Namespace:
    p = argparse.ArgumentParser(description="Armada V6 5-Model Heterogeneous BF16 Fleet Trainer")
    p.add_argument("--data_dir", type=str, default=r"E:\armada_v6\data")
    p.add_argument("--native_dir", type=str, default=r"E:\armada_v5\data\native")
    p.add_argument("--out_dir", type=str, default=r"E:\armada_v6\runs\fleet_v6")
    p.add_argument("--tokenizer_path", type=str, default="")
    p.add_argument("--vocab_size", type=int, default=4096)
    p.add_argument("--seq_len", type=int, default=512)
    p.add_argument("--batch_size", type=int, default=8)
    p.add_argument("--grad_accum", type=int, default=2)
    p.add_argument("--steps", type=int, default=500)
    p.add_argument("--base_lr", type=float, default=3e-4)
    p.add_argument("--warmup_steps", type=int, default=50)
    p.add_argument("--min_lr_ratio", type=float, default=0.1)
    p.add_argument("--bus_dim", type=int, default=128)
    p.add_argument("--eval_interval", type=int, default=25)
    p.add_argument("--eval_batches", type=int, default=4)
    p.add_argument("--native_interval", type=int, default=10)
    p.add_argument("--nullspace_interval", type=int, default=25)
    p.add_argument("--pto_interval", type=int, default=15)
    p.add_argument("--mv_interval", type=int, default=40)
    p.add_argument("--swarm_interval", type=int, default=5)
    p.add_argument("--swarm_batch_size", type=int, default=4)
    p.add_argument("--swarm_seq_len", type=int, default=256)
    p.add_argument("--save_interval", type=int, default=100)
    p.add_argument("--k_loops_train", type=int, default=0)
    p.add_argument("--models", type=str, default=",".join(r[0] for r in FLEET_ROSTER))
    p.add_argument("--synthetic_smoke", action="store_true")
    p.add_argument("--seed", type=int, default=42)
    return p.parse_args(argv)


def main(argv: Optional[Sequence[str]] = None) -> None:
    args = parse_args(argv)
    torch.manual_seed(args.seed)
    if torch.cuda.is_available():
        torch.cuda.manual_seed_all(args.seed)
        torch.set_float32_matmul_precision("high")

    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    use_amp = device.type == "cuda"
    model_dtype = torch.bfloat16 if use_amp else torch.float32

    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    telemetry_path = out_dir / "fleet_telemetry.jsonl"

    # Load or initialize tokenizer
    if args.tokenizer_path and Path(args.tokenizer_path).exists():
        tokenizer = ArmadaV6Tokenizer.load(args.tokenizer_path)
        vocab_size = max(args.vocab_size, tokenizer.vocab_size)
    else:
        tokenizer = ArmadaV6Tokenizer(vocab_size=args.vocab_size)
        tokenizer.save(out_dir / "tokenizer_v6.json")
        vocab_size = args.vocab_size

    # Load packed BF16 streaming datasets
    data_dir = Path(args.data_dir)
    train_pt = data_dir / "train_packed_bf16.pt"
    val_pt = data_dir / "val_packed_bf16.pt"
    if (not args.synthetic_smoke) and (not train_pt.exists()):
        raise FileNotFoundError(
            f"Missing {train_pt}. Provide packed data in --data_dir or pass --synthetic_smoke for smoke verification."
        )

    train_loader = PackedBF16StreamLoader(
        train_pt if not args.synthetic_smoke else None,
        seq_len=args.seq_len,
        vocab_size=vocab_size,
        pin_memory=True,
        synthetic_num_seqs=256,
        seed=args.seed,
    )
    val_loader = PackedBF16StreamLoader(
        val_pt if (not args.synthetic_smoke and val_pt.exists()) else None,
        seq_len=args.seq_len,
        vocab_size=vocab_size,
        pin_memory=True,
        synthetic_num_seqs=64,
        seed=args.seed + 1,
    )

    native_dirs = [Path(d.strip()) for d in args.native_dir.split(",") if d.strip()]
    has_native = any(d.exists() and any(d.glob("*.ls")) for d in native_dirs)

    selected_names = {s.strip() for s in args.models.split(",") if s.strip()}
    active_roster = [r for r in FLEET_ROSTER if r[0] in selected_names]
    assert active_roster, f"No valid models selected from {args.models}"

    k_override = args.k_loops_train if args.k_loops_train > 0 else None
    fleet: Dict[str, Dict[str, Any]] = {}
    ordered_models: List[ArmadaV6Model] = []
    ordered_names: List[str] = []

    for mname, kind, zone in active_roster:
        cfg = build_model_config(kind, mname, vocab_size=vocab_size, k_loops_train=k_override)
        model = ArmadaV6Model(cfg).to(device=device, dtype=model_dtype)
        heads = NativeSixFormatHeads(cfg.d_model, cfg.olde_n_osc).to(device=device, dtype=model_dtype)
        init_lr = compute_mup_cosine_lr(1, args.steps, args.base_lr, cfg.d_model, args.warmup_steps, args.min_lr_ratio)
        opt = RiemannianAdamW(list(model.parameters()) + list(heads.parameters()), lr=init_lr, weight_decay=0.01)
        pb = model.parameter_breakdown()
        fleet[mname] = {
            "kind": kind,
            "zone": zone,
            "cfg": cfg,
            "model": model,
            "heads": heads,
            "opt": opt,
            "pto": DualFieldPTOTrainer(),
            "zbank": PersistentZoneReplayBank(num_zones=4, max_per_zone=8),
            "mv": GeneralizationMultiverseGradEngine(num_universes=4, rank=8),
            "param_breakdown": pb,
            "last_val_loss": None,
            "last_6fmt": None,
            "last_null_sel": 1.0,
        }
        ordered_models.append(model)
        ordered_names.append(mname)
        print(
            f"[INIT] {mname:15s} | d={cfg.d_model:4d} K={cfg.k_loops_train:2d} | "
            f"phys={pb['total_M']:.2f}M -> eff={pb['effective_static_M']:.2f}M ({pb['static_compression_ratio']}x)",
            flush=True,
        )

    swarm_bus: Optional[ArmadaV6SwarmBus] = None
    bus_opt: Optional[torch.optim.AdamW] = None
    if len(ordered_models) >= 2:
        swarm_bus = ArmadaV6SwarmBus.from_models(ordered_models, bus_dim=args.bus_dim).to(device=device, dtype=model_dtype)
        bus_opt = torch.optim.AdamW(swarm_bus.parameters(), lr=args.base_lr, weight_decay=0.01)
        print(
            f"[BUS] ArmadaV6SwarmBus heterogeneous dims={swarm_bus.d_models} -> bus_dim={swarm_bus.bus_dim} -> d_sphs={swarm_bus.d_sphs}",
            flush=True,
        )

    # Seed all 4 zones in PersistentZoneReplayBank so AsymmetricSoftNullspaceBank activates early
    for z in range(4):
        zx, _, _ = train_loader.sample_batch(min(4, args.batch_size), device=device, zone_id=z, primary_prob=1.0)
        for entry in fleet.values():
            entry["zbank"].add(z, zx)

    amp_ctx = lambda: torch.amp.autocast("cuda", dtype=torch.bfloat16) if use_amp else nullcontext()
    telemetry_cache: Dict[str, Dict[str, Any]] = {}

    for step in range(1, args.steps + 1):
        if device.type == "cuda":
            torch.cuda.reset_peak_memory_stats()

        # 1. Per-Model Packed Streaming BF16 + Gradient Accumulation + Reversible Checkpoint Step
        for m_idx, mname in enumerate(ordered_names):
            entry = fleet[mname]
            model: ArmadaV6Model = entry["model"]
            cfg: ArmadaV6Config = entry["cfg"]
            opt: RiemannianAdamW = entry["opt"]
            zone = entry["zone"]
            pto: DualFieldPTOTrainer = entry["pto"]
            zbank: PersistentZoneReplayBank = entry["zbank"]

            cur_lr = compute_mup_cosine_lr(
                step, args.steps, args.base_lr, cfg.d_model, args.warmup_steps, args.min_lr_ratio
            )
            set_optimizer_lr(opt, cur_lr)

            model.train()
            opt.zero_grad(set_to_none=True)
            t0 = time.perf_counter()
            ce_accum = 0.0
            h1_val = 0.0
            olde_val = 0.0
            tok_total = 0
            last_bx: Optional[torch.Tensor] = None
            last_z = 0

            micro_b = min(2, args.batch_size) if entry["kind"] == "flagship" else args.batch_size
            micro_acc = max(1, (args.batch_size * args.grad_accum) // micro_b)
            for _ in range(micro_acc):
                bx, bmask, bz = train_loader.sample_batch(micro_b, device=device, zone_id=zone)
                last_bx = bx
                last_z = int(bz[0].item()) if zone < 0 else zone
                zbank.add(last_z, bx)
                tok_total += int(bx.numel())

                with amp_ctx():
                    logits, aux = model(bx, return_aux=True)
                    ce = compute_masked_ce(logits, bx, loss_mask=bmask, pad_id=tokenizer.pad_id)
                    loss = (ce + aux["aux_loss"].float()) / float(micro_acc)
                loss.backward()

                ce_accum += float(ce.detach().item()) / float(micro_acc)
                h1_val = float(aux["topos_h1"].item())
                olde_val = float(aux["olde_energy"].item())

            if pto.null_bank.factors:
                pto.null_bank.project_gradients(model, active_zone=last_z)
            torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
            opt.step()
            opt.zero_grad(set_to_none=True)

            if device.type == "cuda":
                torch.cuda.synchronize()
            dt = max(1e-6, time.perf_counter() - t0)
            tok_per_sec = tok_total / dt

            # 2. Periodic 6-Format Native Step (.ls/.mf/.ebr/.geom/.topos/.osc) — staggered across fleet
            if has_native and args.native_interval > 0 and ((step + m_idx) % args.native_interval == 0):
                with amp_ctx():
                    s6 = run_v6_six_format_native_step(
                        model,
                        entry["heads"],
                        native_dirs,
                        opt,
                        steps_per_fmt=1,
                        batch_size=2 if entry["kind"] == "flagship" else min(4, args.batch_size),
                    )
                if s6:
                    entry["last_6fmt"] = round(sum(s6.values()) / len(s6), 4)

            # 3. Periodic AsymmetricSoftNullspaceBank 4-Zone Fit
            if args.nullspace_interval > 0 and ((step + m_idx) % args.nullspace_interval == 0):
                nb_stats = pto.null_bank.fit_from_batches(model, zbank.as_dict())
                entry["last_null_sel"] = nb_stats.get("mean_selectivity", entry["last_null_sel"])

            # 4. Periodic DualFieldPTOTrainer CISPO Step
            if args.pto_interval > 0 and ((step + m_idx) % args.pto_interval == 0) and (last_bx is not None):
                sub_bx = last_bx[:2]
                bs_p = sub_bx.shape[0]
                act_mask = (sub_bx != tokenizer.pad_id)
                adv = torch.linspace(-0.5, 1.0, bs_p, device=device)
                with amp_ctx():
                    pto.cispo_step(model, opt, sub_bx, act_mask, adv, active_zone=last_z)

            # 5. Periodic GeneralizationMultiverseGradEngine Burst on Held-Out Validation
            if args.mv_interval > 0 and ((step + m_idx) % args.mv_interval == 0) and (last_bx is not None):
                vx_mv, _, _ = val_loader.sample_batch(2, device=device, zone_id=zone)
                with amp_ctx():
                    entry["mv"].run_burst(
                        model,
                        last_bx[: min(2, last_bx.shape[0])],
                        last_bx[: min(2, last_bx.shape[0])],
                        steps=2,
                        lr=cur_lr * 2.0,
                        val_ids=vx_mv,
                        val_targets=vx_mv,
                    )

            # 6. Periodic Validation Evaluation
            if step == 1 or (step % args.eval_interval == 0):
                entry["last_val_loss"] = evaluate_model(
                    model, val_loader, device=device, batch_size=micro_b,
                    n_batches=args.eval_batches, zone_id=zone, use_amp=use_amp,
                )

            vram_gb = round(torch.cuda.max_memory_allocated() / 1e9, 3) if device.type == "cuda" else 0.0
            rec = {
                "step": step,
                "model": mname,
                "tok_per_sec": round(tok_per_sec, 1),
                "ce_loss": round(ce_accum, 4),
                "val_loss": entry["last_val_loss"],
                "6fmt": entry["last_6fmt"],
                "h1": round(h1_val, 4),
                "olde_e": round(olde_val, 4),
                "null_sel": entry["last_null_sel"],
                "vram_gb": vram_gb,
                "lr": round(cur_lr, 7),
            }
            telemetry_cache[mname] = rec
            write_jsonl(telemetry_path, rec)

        # 7. Periodic Heterogeneous 5-Model ArmadaV6SwarmBus Co-Training Step
        if swarm_bus is not None and bus_opt is not None and args.swarm_interval > 0 and (step % args.swarm_interval == 0):
            sw_b = min(args.swarm_batch_size, 2)
            sw_t = min(args.swarm_seq_len, 128)
            x_sw, mask_sw, _ = train_loader.sample_batch(sw_b, device=device, zone_id=-1, seq_len_override=sw_t)

            for mname in ordered_names:
                fleet[mname]["opt"].zero_grad(set_to_none=True)
            bus_opt.zero_grad(set_to_none=True)

            with amp_ctx():
                hiddens = []
                aux_list = []
                for mname in ordered_names:
                    _, ax_i = fleet[mname]["model"](x_sw, return_aux=True)
                    hiddens.append(ax_i["hidden_live"])
                    aux_list.append(ax_i["aux_loss"].float())

                bus_out = swarm_bus(hiddens)
                # Coupled second pass exchanging heterogeneous sheaf feedbacks onto each model's S^{d_sph_i}
                ce_terms = []
                for idx, mname in enumerate(ordered_names):
                    lg_i, ax2 = fleet[mname]["model"](
                        x_sw, return_aux=True, swarm_feedback=bus_out["feedbacks"][idx]
                    )
                    ce_i = compute_masked_ce(lg_i, x_sw, loss_mask=mask_sw, pad_id=tokenizer.pad_id)
                    ce_terms.append(ce_i + 0.5 * ax2["aux_loss"].float() + 0.5 * aux_list[idx])

                # Provers minimize consensus H^1; Falsifier (last model) challenges consensus bounded on S^{bus_dim-1}
                swarm_loss = (
                    sum(ce_terms) / float(len(ce_terms))
                    + 0.05 * bus_out["swarm_h1_consensus"].float()
                    - 0.02 * bus_out["swarm_h1_adversarial"].float()
                )

            swarm_loss.backward()
            torch.nn.utils.clip_grad_norm_(swarm_bus.parameters(), 1.0)
            bus_opt.step()
            for mname in ordered_names:
                torch.nn.utils.clip_grad_norm_(fleet[mname]["model"].parameters(), 1.0)
                fleet[mname]["opt"].step()
                fleet[mname]["opt"].zero_grad(set_to_none=True)
            bus_opt.zero_grad(set_to_none=True)

            vram_gb = round(torch.cuda.max_memory_allocated() / 1e9, 3) if device.type == "cuda" else 0.0
            bus_rec = {
                "step": step,
                "model": "swarm_bus",
                "tok_per_sec": round(float(x_sw.numel() * len(ordered_names)), 1),
                "ce_loss": round(float((sum(ce_terms) / len(ce_terms)).detach().item()), 4),
                "val_loss": None,
                "6fmt": None,
                "h1": round(float(bus_out["swarm_h1_consensus"].detach().item()), 4),
                "olde_e": round(float(bus_out["swarm_h1_adversarial"].detach().item()), 4),
                "null_sel": None,
                "vram_gb": vram_gb,
            }
            write_jsonl(telemetry_path, bus_rec)

        if step % 5 == 0 or step == 1 or step == args.steps:
            summary = " | ".join(
                f"{n}:ce={telemetry_cache[n]['ce_loss']:.3f},val={telemetry_cache[n]['val_loss']}"
                for n in ordered_names
            )
            print(f"[STEP {step:4d}/{args.steps}] {summary}", flush=True)

        if step % args.save_interval == 0 or step == args.steps:
            manifest_path = save_fleet_checkpoints(out_dir, step, fleet, swarm_bus, telemetry_cache)
            print(f"[CKPT] Saved fleet manifest -> {manifest_path}", flush=True)


if __name__ == "__main__":
    main()
