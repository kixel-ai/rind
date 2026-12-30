def bind(b, table):
    module = b.rust.parse((b.ROOT / "rind/src/low/x86_64/aes_cbc.rs").read_text(), "x86_64")
    for bits in (128, 192, 256):
        checks, call = b.function_call(
            module, "rind::low::x86_64::aes_cbc", f"vaes_decrypt_{bits}",
            "aes_cbc_decrypt_vaes", family="aes.", record_family="", limit="some (2 ^ 64)")
        b.expect(f"vaes_decrypt_{bits}", checks, [])
        table.describe(f"vaesDecrypt{bits}", "Rind.X86_64.Aes.AssemblyExternal", call)
