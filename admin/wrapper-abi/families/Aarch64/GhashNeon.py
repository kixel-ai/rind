def bind(b, table, folder, drivers):
    calls, premises = b.ghash_arm()["GhashNeon"]
    for name, call in calls.items():
        table.describe(name, "Rind.Aarch64.Aes.AssemblyExternal", call, premises.get(name, ()))
