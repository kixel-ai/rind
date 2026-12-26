imports = [
    "Rind.Aarch64.Rsa.AssemblyExternal",
    "VerifiedGarbage.Impl.Rsa.AArch64.Fn",
]


def build(v, rows, arch):
    return v.rsa_aarch64(rows), None, *v.rsa_linkage()
