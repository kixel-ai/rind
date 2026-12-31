def bind(b, table):
    table.modules.add("RindIsa.Proven.X86_64.AesGcm")
    module = b.rust.parse((b.ROOT / "rind/src/low/x86_64/aes_gcm_vaes.rs").read_text(), "x86_64")
    for width in ("avx2", "avx512"):
        for direction in ("enc", "dec"):
            name = f"update_{direction}_{width}"
            # The kernels push r12.
            checks, call = b.function_call(
                module, "rind::low::x86_64::aes_gcm_vaes", name, f"aes_gcm_{direction}_update_vaes_{width}",
                stack=8, unsafe=True, plain=("State",), family="aes.", ret="true", limit="some (2 ^ 64)")
            b.expect(name, checks, [])
            table.describe(f"vaesUpdate{direction.capitalize()}{width.capitalize()}",
                           "Rind.X86_64.Aes.AssemblyExternal", call)
