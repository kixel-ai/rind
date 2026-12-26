def bind(b, table, folder, drivers):
    table.modules.add("Rind.Aarch64.BnMontSailLayout")
    calls, premises = b.rsa_arm()
    for name, call in calls.items():
        table.describe(name, "Rind.Aarch64.FunsExternal", call, premises.get(name, ()))
