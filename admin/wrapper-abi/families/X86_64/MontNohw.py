def bind(b, table):
    module = b.rust.parse((b.ROOT / "rind/src/low/x86_64/mont.rs").read_text(), "x86_64")
    # Every buffer is as long as the modulus, and no key's modulus is longer than this.
    lengths = {name: f"{name}.length = m.length" for name in ("z", "x", "y")}
    lengths["m"] = "2 ≤ m.length ∧ m.length < 2 ^ 29"
    checks, desc = b.function_call(module, "rind::low::x86_64::mont", "nohw_call", "bn_mul_mont_nohw", unsafe=True,
                                   lengths=lengths, stack="8 * m.length + 1088", kraken=("MontNohw", {}))
    b.expect("nohw_call", checks, [])
    table.describe("montNohw", "Rind.X86_64.Rsa.AssemblyExternal", desc)
