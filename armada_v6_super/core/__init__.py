"""Armada V6 Core Package — 100% Pure Non-Transformer Product-Manifold Architecture."""

from core.armada_v6_model import (
    ArmadaV6CUDAGraphDecoder,
    ArmadaV6Config,
    ArmadaV6Model,
    ArmadaV6SwarmBus,
)
from core.delta_synapse import HouseholderDeltaSynapse
from core.kuramoto_wave import CausalKuramotoWaveEngine
from core.manifolds import (
    LorentzHyperboloid,
    RMSNorm,
    RiemannianAdamW,
    StateConditionedWoodburyCayley,
    exact_rank2_cayley_apply,
    rms_norm,
    stiefel_project,
)
from core.sheaf_computer import DynamicSheafComputer
from core.symplectic_deq import MultiScaleDilatedNCA, SymplecticCoreBlock
from core.tensor_network import DynamicMPOLinear, MPOTensorWeightBank, factorize_4d
from core.tokenizer_v6 import SPECIAL_TOKENS, ArmadaV6Tokenizer

__all__ = [
    "ArmadaV6Config",
    "ArmadaV6Model",
    "ArmadaV6CUDAGraphDecoder",
    "ArmadaV6SwarmBus",
    "ArmadaV6Tokenizer",
    "SPECIAL_TOKENS",
    "HouseholderDeltaSynapse",
    "CausalKuramotoWaveEngine",
    "DynamicSheafComputer",
    "SymplecticCoreBlock",
    "MultiScaleDilatedNCA",
    "DynamicMPOLinear",
    "MPOTensorWeightBank",
    "factorize_4d",
    "LorentzHyperboloid",
    "StateConditionedWoodburyCayley",
    "RiemannianAdamW",
    "RMSNorm",
    "rms_norm",
    "stiefel_project",
    "exact_rank2_cayley_apply",
]
