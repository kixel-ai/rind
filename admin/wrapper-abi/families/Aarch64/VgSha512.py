imports = [
    "Rind.Aarch64.Aapcs64Result",
    "Rind.Aarch64.Release.VgSha512",
    "Rind.Aarch64.Hash.FunsExternal",
    "VerifiedGarbage.Impl.Sha512.AArch64",
    "VerifiedGarbage.Impl.Sha512.AArch64.Sha3",
]
audit = "VgSha512Audit"


def build(v, rows, arch):
    return v.sha512(rows), v.sha512_audit(), v.sha512_linkage(rows), v.sha512_constructor()
