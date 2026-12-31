imports = [
    "Rind.Aarch64.Aapcs64Result",
    "Rind.Aarch64.Release.VgCurves",
    "Rind.Aarch64.VgTable",
    "Rind.Aarch64.Nist.AssemblyExternal",
    "Rind.Aarch64.Generated.VgCurvePrograms",
]


def build(v, rows, arch):
    return v.curves(rows, arch, 384), None, v.curve_linkage(rows, 384), v.curve_constructors(384)
