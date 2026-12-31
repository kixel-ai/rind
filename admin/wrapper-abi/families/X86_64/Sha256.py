def bind(b, table):
    table.modules.add("RindIsa.Proven.X86_64.Sha2")
    for suffix in ("avx", "ssse3"):
        table.describe("sha256" + suffix.capitalize(), "Rind.X86_64.FunsExternal",
                       *b.sha256_x86(suffix, ret="true", limit="some (2 ^ 64)"))
