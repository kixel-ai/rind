def bind(b, table, folder, drivers):
    table.modules.add("Rind.Aarch64.Sha1Layout")
    calls, premises = b.sha1_arm()
    for name, call in calls.items():
        table.describe(name, "Rind.Aarch64.FunsExternal", call, premises.get(name, ()))
