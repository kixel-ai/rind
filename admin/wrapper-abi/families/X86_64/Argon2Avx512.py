def bind(b, table, folder, drivers):
    table.modules.add("RindIsa.Proven.X86_64.Argon2")
    module = b.rust.parse((b.ROOT / "rind/src/low/x86_64/argon2_avx512.rs").read_text(), "x86_64")
    b.expect("Argon2Block", b.rust.imports(module, "super::super::generic::argon2", "Argon2Block"), True)
    types = {"Argon2Block": b.rust.parse((b.ROOT / "rind/src/low/generic/argon2.rs").read_text(), "x86_64")}
    for name in ("set", "xor"):
        # A saved register, then 2048 bytes aligned down to 64.
        checks, call = b.function_call(module, "rind::low::x86_64::argon2_avx512", name, "compress_avx512_asm",
                                       unsafe=True, types=types, stack=8 + 63 + 2048, ret="true")
        b.expect(name, checks, [])
        table.describe(f"argon2{name.capitalize()}", "Rind.X86_64.Argon2.AssemblyExternal", call)
