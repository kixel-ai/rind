def bind(b, table):
    for name, call in b.chacha_arm().items():
        table.describe(name, "Rind.Aarch64.ChaCha20.FunsExternal", call)
