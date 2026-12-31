def bind(b, table):
    for rows, call in b.pointwise(b.hol, "x86_64").items():
        table.describe(f"l{rows}", "Rind.X86_64.MlDsa.AssemblyExternal", call)
