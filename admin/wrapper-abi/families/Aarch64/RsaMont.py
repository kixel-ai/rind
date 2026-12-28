def bind(b, table, folder, drivers):
    calls, premises = b.rsa_arm()
    for name, call in calls.items():
        table.describe(name, "Rind.Aarch64.Bignum.FunsExternal", call, premises.get(name, ()))
