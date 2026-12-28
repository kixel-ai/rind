def bind(b, table):
    calls, premises = b.aes_gcm_short()["AesGcmShort"]
    for name, call in calls.items():
        table.describe(name, "Rind.Aarch64.Aes.AssemblyExternal", call, premises.get(name, ()))
