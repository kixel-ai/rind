def bind(b, table):
    module = b.rust.parse((b.ROOT / "rind/src/low/x86_64/ecp_nistz256.rs").read_text(), "x86_64")
    for name in ("affine", "affinex"):
        # Its frame's `movdqa` counts on the stack's alignment.
        checks, call = b.function_call(module, "rind::low::x86_64::ecp_nistz256", f"{name}_call",
                                       f"ecp_nistz256_point_add_{name}", stack=544, ret="true", sp16="true",
                                       limit="some (2 ^ 64)")
        b.expect(name, checks, [])
        table.describe(name, "Rind.X86_64.Nist.AssemblyExternal", call)
