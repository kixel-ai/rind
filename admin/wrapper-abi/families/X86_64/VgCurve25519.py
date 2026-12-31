imports = [
    "Rind.X86_64.Curve25519.AssemblyExternal",
    "Rind.Program",
    "Cosim.ProgsX86_64Roots",
    "AvxIfma.Progs",
]
audit = "VgCurve25519Audit"


def build(v, rows, arch):
    return v.x86_curve25519_family(rows)
