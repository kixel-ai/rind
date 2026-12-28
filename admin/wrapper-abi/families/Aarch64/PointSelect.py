def bind(b, table, folder, drivers):
    table.describe("pointSelect", "Rind.Aarch64.Nist.AssemblyExternal", b.point_select((b.ROOT / "rind/src/low/aarch64/bignum_point_select.rs").read_text()), ["(size : table.length = 288)"])
