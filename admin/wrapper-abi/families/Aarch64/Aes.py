def bind(b, table):
    for name, call in b.aes().items():
        table.describe(name, "Rind.Aarch64.Aes.AssemblyExternal", call)
