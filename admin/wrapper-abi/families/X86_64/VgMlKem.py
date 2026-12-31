imports = [
    "Rind.X86_64.MlKem.AssemblyExternal",
    "Rind.Program",
    "Cosim.ProgsX86_64Roots",
]
audit = "VgMlKemAudit"


def build(v, rows, arch):
    return v.x86_mlkem_family(rows)
