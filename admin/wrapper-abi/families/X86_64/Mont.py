def bind(b, table, folder, drivers):
    table.modules.update(["RindIsa.Proven.X86_64.RsaMont", "Rind.X86_64.LinuxBuild"])
    modules = {name: b.rust.parse((b.ROOT / f"rind/src/low/x86_64/{name}.rs").read_text(), "x86_64")
               for name in ("mont", "mont_exp")}
    # End pointers must not wrap, and adox needs addresses that compare as signed.
    for name, stack, limit in (("nohw", "8 * m.length + 1088", 64), ("mul4x", "8 * m.length + 1104", 64),
                               ("mulx4x", "8 * m.length + 248", 64), ("sqr8x", "48 * m.length + 184", 63),
                               ("sqrx8x", "48 * m.length + 184", 63), ("power5", "40 * m.length + 760", 63),
                               ("powerx5", "40 * m.length + 760", 63)):
        module, symbol = ("mont_exp", f"bn_{name}") if "power" in name else ("mont", f"bn_{name}_mont")
        call = b.rust.function(modules[module], f"{name}_call")
        slices = [p["name"] for p in call["params"] if p["ty"].startswith("&")]
        # Every buffer is as long as the modulus, and no key's modulus is longer than this.
        lengths = {name: f"{name}.length = m.length" for name in slices}
        lengths["m"] = {
            "nohw": "2 ≤ m.length ∧ m.length < 2 ^ 29",
            "mul4x": "8 ≤ m.length ∧ m.length % 4 = 0 ∧ m.length < 2 ^ 29",
            "mulx4x": "8 ≤ m.length ∧ m.length % 4 = 0 ∧ m.length < 2 ^ 29",
            "sqr8x": "8 ≤ m.length ∧ m.length % 8 = 0 ∧ m.length < 2 ^ 29",
            "sqrx8x": "8 ≤ m.length ∧ m.length % 8 = 0 ∧ m.length < 2 ^ 29",
            "power5": "8 ≤ m.length ∧ m.length % 8 = 0 ∧ m.length < 2 ^ 27",
            "powerx5": "8 ≤ m.length ∧ m.length % 8 = 0 ∧ m.length < 2 ^ 27",
        }[name]
        checks, desc = b.function_call(modules[module], f"rind::low::x86_64::{module}", f"{name}_call",
                                       "bn_mul_mont_nohw" if name == "nohw" else symbol, unsafe=True,
                                       lengths=lengths, stack=stack, ret="true", limit=f"some (2 ^ {limit})")
        b.expect(name, checks, [])
        # Only the BMI2/ADX multiplier has a different Mach-O object.
        table.describe(name, "Rind.X86_64.Rsa.AssemblyExternal", desc, ["(_ : LinuxBuild)"] if name == "mulx4x" else [])
