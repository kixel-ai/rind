imports = [
    "Rind.X86_64.AesOps.FunsExternal",
    "Rind.X86_64.Generated.AesKeyLayout",
    "VerifiedGarbage.Impl.AesCtr.X86_64.Fn",
]
audit = "VgAesCtrAudit"


def build(v, rows, arch):
    return v.aes_ctr(rows)
