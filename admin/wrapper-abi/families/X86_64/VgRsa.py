imports = [
    "Rind.X86_64.Rsa.AssemblyExternal",
    "Rind.Program",
    "Mathlib.Data.Nat.Digits.Defs",
    "Cosim.ProgsX86_64Roots",
]
audit = "VgRsaAudit"


def build(v, rows, arch):
    return v.x86_rsa_family(rows)
