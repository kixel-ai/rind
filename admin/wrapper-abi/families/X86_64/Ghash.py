def bind(b, table, folder, drivers):
    module = b.rust.parse((b.ROOT / "rind/src/low/x86_64/ghash_ssse3_x86_64.rs").read_text(), "x86_64")
    checks, call = b.function_call(module, "rind::low::x86_64::ghash_ssse3_x86_64", "ghash_call",
                                   "gcm_ghash_ssse3", unsafe=True,
                                   lengths={"input": "16 * input.length < 2 ^ 63"})
    b.expect("ghash_call", checks, [])
    table.describe("ghash", "Rind.X86_64.AesOps.AssemblyExternal", call, ["(hne : 0 < input.length)"])
