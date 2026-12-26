imports = [
    "Rind.X86_64.ChaCha20.FunsExternal",
    "VerifiedGarbage.Impl.Poly1305.X86_64.Callee",
    "VerifiedGarbage.Impl.Poly1305.X86_64.Fn",
    "Rind.CallDesc",
]
audit = "VgPoly1305Audit"


def build(v, rows, arch):
    return v.poly1305_update(rows)
