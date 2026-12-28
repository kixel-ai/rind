def bind(b, table, folder, drivers):
    source = (b.ROOT / "rind/src/low/x86_64/sha512.rs").read_text()
    table.describe("sha512Nohw", "Rind.X86_64.FunsExternal", *b.sha512(source))
