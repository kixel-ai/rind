def bind(b, table):
    table.modules.add("RindIsa.Proven.X86_64.AesGcm")
    module = b.rust.parse((b.ROOT / "rind/src/low/x86_64/aes_gcm_vaes.rs").read_text(), "x86_64")
    for width in ("avx2", "avx512"):
        checks, call = b.function_call(
            module, "rind::low::x86_64::aes_gcm_vaes", f"init_{width}",
            f"gcm_init_vpclmulqdq_{width}", unsafe=True, family="aes.", ret="true")
        b.expect(f"init_{width}", checks, [])
        table.describe("vaesInit" + width.capitalize(), "Rind.X86_64.Aes.AssemblyExternal", call)
