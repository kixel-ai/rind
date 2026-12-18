"""Shared classification of unaudited Lean proof foundations.

Both `admin/lean_dependencies.py` (which enforces ✓ vs ? marks) and `admin/ledger`
(which validates and publishes the TCB & Axiom Ledger) import this module so
the list of unaudited proof trees and non-trivial LLM-written Rust hand-models
lives in one place.
"""

# Proof trees that do not count as audited foundations on their own:
# - verified-garbage: LLM-generated ISA models, specs, and proofs; only rests on
#   foundations once refined against an audited ISA (such as Arm ASL via Sail or
#   s2n-bignum's x86.ml) and proven equivalent to Rind/audited specs.
# - curve25519-dalek: Beneficial AI Foundation's Lean proofs, held at ? until
#   externally audited.
UNAUDITED_TREES = (
    ("proofs/verified-garbage/", "vendored verified-garbage code"),
    ("proofs/curve25519-dalek/", "Beneficial AI Foundation's unaudited curve25519-dalek proofs"),
)

# The leakage policy needs its own audit even when Kraken proves the step.
X86_OBSERVER = "proofs/Foundations/Isa/Observer.lean"

# Non-trivial LLM-written Rust hand-models and SIMD intrinsic models that force
# ? until thinned/eliminated or audited (trivial quote-checked Aeneas dispatch
# shims and vector-tested standard specs are documented on /foundations instead).
NON_TRIVIAL_HAND_MODELS = frozenset(
    {
        "proofs/Rind/Aarch64/SlhDsaGlue.lean",
        "proofs/Rind/X86_64/SlhDsaGlue.lean",
        "proofs/Rind/X86_64/SlhDsaShake.lean",
        "proofs/Rind/Aarch64/AesGcmModel.lean",
        "proofs/Rind/Aarch64/ChaCha20NeonModel.lean",
        "proofs/Rind/Aarch64/Neon.lean",
        "proofs/Rind/Aarch64/NeonModel.lean",
        "proofs/Rind/Aarch64/PointSelectModel.lean",
        "proofs/Rind/Aarch64/Sha256x4Model.lean",
        "proofs/Rind/Argon2/ScalarModel.lean",
        "proofs/Rind/Argon2Avx2/DriverModel.lean",
        "proofs/Rind/Argon2Avx512/DriverModel.lean",
        "proofs/Rind/Argon2Neon/DriverModel.lean",
        "proofs/Rind/Argon2Ssse3/DriverModel.lean",
        "proofs/Rind/ChaChaSealerModel.lean",
        "proofs/Rind/GcmStreamModel.lean",
        "proofs/Rind/Mcu/Poly1305Model.lean",
        "proofs/Rind/Mcu/Sha256IramModel.lean",
        "proofs/Rind/Poly1305Drivers.lean",
        "proofs/Rind/X86_64/AesGcmModel.lean",
        "proofs/Rind/X86_64/AesNohwCbcModel.lean",
        "proofs/Rind/X86_64/AesNohwModel.lean",
        "proofs/Rind/X86_64/Argon2Simd.lean",
        "proofs/Rind/X86_64/GatherModel.lean",
        "proofs/Rind/X86_64/KemModel.lean",
        "proofs/Rind/X86_64/PointSelectModel.lean",
        "proofs/Rind/X86_64/Sha256x8Model.lean",
        "proofs/Rind/X86_64/Simd.lean",
        "proofs/Rind/X86_64/VaesKeyModel.lean",
        "proofs/Rind/X86_64/VgAesGcmModel.lean",
        "proofs/Rind/X86_64/VpaesModel.lean",
        "proofs/Rind/X86_64/XWingModel.lean",
    }
)


def unaudited_reason(relpath: str) -> str | None:
    """Return why a repo-relative Lean path is an unaudited foundation, or None."""
    norm = relpath.replace("\\", "/")
    if norm == X86_OBSERVER:
        return f"unaudited x86_64 leakage observer ({norm})"
    for prefix, label in UNAUDITED_TREES:
        if norm.startswith(prefix):
            return f"{label} ({norm})"
    # admin/prove generates these target copies from the tracked models.
    if norm in {"proofs/Rind/Aarch64/SlhDsaShake.lean", "proofs/Rind/Portable/SlhDsaShake.lean"}:
        norm = "proofs/Rind/X86_64/SlhDsaShake.lean"
    elif norm == "proofs/Rind/Portable/SlhDsaGlue.lean":
        norm = "proofs/Rind/Aarch64/SlhDsaGlue.lean"
    if norm in NON_TRIVIAL_HAND_MODELS:
        return f"non-trivial LLM-written Rust or SIMD hand-model ({norm})"
    return None
