def bind(b, table):
    for rows, call in b.pointwise(b.hol, "aarch64").items():
        table.describe(f"l{rows}", "Rind.Aarch64.MlDsa.AssemblyExternal", call)
