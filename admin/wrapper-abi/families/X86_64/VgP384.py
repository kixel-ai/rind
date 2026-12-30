imports = [
    "Rind.X86_64.Nist.AssemblyExternal",
    "Rind.Program",
    "VerifiedGarbage.Impl.EcKey.P384.X86_64",
    "VerifiedGarbage.Impl.EcKey.P384.X86_64.Avx2",
    "VerifiedGarbage.Impl.Ecdsa.X86_64.VerifyHash",
    "VerifiedGarbage.Impl.Ecdsa.Verify.P384.X86_64.Ifma",
]
audit = "VgP384Audit"


def build(v, rows, arch):
    return v.x86_curve_family(rows, 384)
