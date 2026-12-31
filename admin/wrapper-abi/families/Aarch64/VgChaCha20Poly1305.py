imports = [
    "Rind.Aarch64.Aapcs64Result",
    "Rind.Aarch64.Release.VgChaCha20",
    "Rind.ChaChaLeakage",
    "Rind.Aarch64.ChaCha20.FunsExternal",
    "VerifiedGarbage.Impl.ChaCha20Poly1305.AArch64.SealGather",
]
audit = "VgAeadAudit"


def build(v, rows, arch):
    return v.poly1305(rows, arch)
