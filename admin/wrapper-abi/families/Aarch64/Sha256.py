def bind(b, table, folder, drivers):
    calls, premises = b.sha256()
    for name, call in calls.items():
        table.describe(name, "Rind.Aarch64.FunsExternal", call, premises.get(name, ()))
