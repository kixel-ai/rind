def bind(b, table):
    source = (b.ROOT / "rind/src/low/x86_64/sha1.rs").read_text()
    table.describe("sha1Nohw", "Rind.X86_64.Hash.FunsExternal", *b.sha1(source))
