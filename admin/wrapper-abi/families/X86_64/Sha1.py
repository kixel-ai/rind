def bind(b, table, folder, drivers):
    sha1_call = b.sha1((b.ROOT / "rind/src/low/x86_64/sha1.rs").read_text())
    table.describe("sha1Nohw", "Rind.X86_64.Hash.FunsExternal", sha1_call, ["(hsome : 64 ≤ blocks.length)"])
