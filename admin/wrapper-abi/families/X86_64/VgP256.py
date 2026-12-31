imports = [
    "Rind.X86_64.Nist.AssemblyExternal",
    "Rind.Program",
    "Cosim.ProgsX86_64Roots",
]
audit = "VgP256Audit"


def build(v, rows, arch):
    return v.x86_curve_family(rows, 256)
