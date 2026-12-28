def bind(b, table, folder, drivers):
    calls, premises = b.sha1_arm()
    for name, call in calls.items():
        table.describe(name, "Rind.Aarch64.Hash.FunsExternal", call, premises.get(name, ()))
