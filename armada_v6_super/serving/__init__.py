"""Armada-vLLM High-Throughput Non-Transformer Serving Package.

Provides O(1)-state paged recurrent state pooling, bucketed CUDA-Graph execution,
continuous batch scheduling, 5-model swarm consensus decoding, online BondCore TTT +
CISPO + MultiverseGrad adaptation, OpenAI/vLLM-compatible FastAPI endpoints, and
a custom vLLM ModelRegistry plugin.
"""

from serving.armada_vllm import (
    ArmadaDSLCodec,
    ArmadaVLLMEngine,
    BucketedCUDAGraphRunner,
    ContinuousBatchScheduler,
    PagedRecurrentStatePool,
    create_app,
)
from serving.vllm_armada_plugin import (
    VLLM_AVAILABLE,
    ArmadaV6ForCausalLM,
    ArmadaV6StateCache,
    register_armada_vllm_model,
)

__all__ = [
    "ArmadaDSLCodec",
    "ArmadaVLLMEngine",
    "BucketedCUDAGraphRunner",
    "ContinuousBatchScheduler",
    "PagedRecurrentStatePool",
    "create_app",
    "ArmadaV6ForCausalLM",
    "ArmadaV6StateCache",
    "register_armada_vllm_model",
    "VLLM_AVAILABLE",
]
