def bind(b, table, folder, drivers):
    for name, call in b.aes().items():
        table.describe(name, "Rind.Aarch64.Aes.AssemblyExternal", call)
