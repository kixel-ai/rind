imports = [
    "Rind.X86_64.ChaCha20.FunsExternal",
    "VerifiedGarbage.Impl.ChaCha20Poly1305.X86_64.Fn",
]
audit = "VgAeadAudit"


def build(v, rows, arch):
    return v.poly1305(rows, arch)
