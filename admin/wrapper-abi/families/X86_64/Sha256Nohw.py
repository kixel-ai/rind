def bind(b, table):
    table.describe("sha256Nohw", "Rind.X86_64.FunsExternal",
                   *b.sha256_x86("nohw", kraken=("Sha256Nohw", {"K256": 64})))
