def bind(b, table, folder, drivers):
    calls, premises = b.argon2_arm()
    for name, call in calls.items():
        table.describe(name, "Rind.Aarch64.FunsExternal", call, premises.get(name, ()))
