imports = [
    "Rind.Aarch64.Aapcs64Result",
    "Rind.Aarch64.Release.VgChaCha20",
    "Rind.Aarch64.ChaCha20.FunsExternal",
    "VerifiedGarbage.Impl.ChaCha20.AArch64.Stream",
]
audit = "VgStreamAudit"


def build(v, rows, arch):
    return v.stream(rows, arch)
