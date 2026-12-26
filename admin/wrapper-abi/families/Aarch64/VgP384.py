imports = [
    "Rind.Aarch64.FunsExternal",
    "Rind.Aarch64.Generated.VgCurvePrograms",
]


def build(v, rows, arch):
    return v.curves(rows, arch, 384), None, v.curve_linkage(rows, 384), v.curve_constructors(384)
