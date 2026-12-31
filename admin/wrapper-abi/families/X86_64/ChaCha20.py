def bind(b, table):
    source = (b.ROOT / "rind/src/low/x86_64/chacha20.rs").read_text()
    name = "cipher_ssse3_4x"
    checks, call = b.function_call(b.rust.parse(source, "x86_64"), "rind::low::x86_64::chacha20", name,
                                   "chacha20_ctr32_ssse3_4x", stack=328, unsafe=True, family="chacha20.", run="graph",
                                   ret="true", sp16="true")
    b.expect(name, checks, [])
    table.describe("ssse3", "Rind.X86_64.ChaCha20.FunsExternal", call, b.allowed(
        source, name, "`buffer` must not be empty: given no bytes, the routine's byte loop\n"
        "/// counts its length down past zero, out of the buffer.", ["(hsome : 0 < buffer.length)"]))
