def bind(b, table, folder, drivers):
    copy_row_call = b.copy_row((b.ROOT / "rind/src/low/x86_64/bignum_copy_row_from_table_avx2.rs").read_text())
    table.describe("copyRow", "Rind.X86_64.FunsExternal", copy_row_call, [
        "(avx : low.x86_64.cpu.HaveAvx2.check = .ok (some token))", "(size : table.length = height.val * z.length)"])
