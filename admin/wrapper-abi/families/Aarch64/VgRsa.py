imports = [
    "Rind.Aarch64.Rsa.AssemblyExternal",
    "Rind.Aarch64.Aapcs64Result",
    "Rind.Aarch64.Release.VgRsa",
]


def build(v, rows, arch):
    return v.rsa_aarch64(rows), None, *v.rsa_linkage()
