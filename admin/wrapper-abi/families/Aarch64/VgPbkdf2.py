imports = [
    "Rind.Aarch64.Kdf.AssemblyExternal",
    "Rind.Program",
    "VerifiedGarbage.TCB.Registration",
    "Cosim.ProgsAArch64",
]
audit = "VgPbkdf2Audit"


def build(v, rows, arch):
    return v.pbkdf2(), v.pbkdf2_audit(), *v.pbkdf2_linkage(rows)
