def bind(b, table, folder, drivers):
    table.modules.update(["Rind.X86_64.RsaMontBinding", "Rind.X86_64.RsazBinding", "Rind.X86_64.Power5Binding"])
    module = "Rind.X86_64.AssemblyProof.RsaMont"
    powers = b.power_calls((b.ROOT / "rind/src/low/x86_64/mont_exp.rs").read_text())
    rsa_ns = "rind.x86_64.montBinding"
    for symbol, args, parameters in b.rsa():
        name = "nohw" if symbol == "bn_mul_mont_nohw" else symbol.removeprefix("bn_").removesuffix("_mont")
        origins = {arg: reg for reg, arg in zip(b.SYSV64, args, strict=True)}
        shared = [(reg, arg.removesuffix(".as_ptr()")) for arg, reg in origins.items() if arg.endswith(".as_ptr()")]
        params = " ".join(parameters)
        slices = ", ".join(f"(.{reg}, {var})" for reg, var in shared)
        [output] = [arg for arg in args if arg.endswith(".as_mut_ptr()")]
        roles = ", ".join("." + origins[arg] for arg in (output, "m.as_ptr()", "&n0", "m.len()"))
        operand_map = f"fun {params} => ⟨{roles}, [{slices}]⟩"
        source_ns = name + "mont" if name.startswith("sqr") else name
        if name == "nohw":
            source_ns = "montNohw"
        operands = "z x m n0" if name.startswith("sqr") else "z x y m n0"
        if name in ("mulx4x", "sqrx8x"):
            operands += " t"
        linux = "linux " if name == "mulx4x" else ""
        bits = 32 if name in ("mul4x", "nohw") else 29
        bounds = " (_ : LinuxBuild)" if linux else ""
        bounds += "\n      (hz : z.length = m.length) (hx : x.length = m.length)"
        if not name.startswith("sqr"):
            bounds += " (hy : y.length = m.length)"
        bounds += f"\n      (hk : {2 if name == 'nohw' else 8} ≤ m.length) (hw : m.length < 2 ^ {bits})"
        lengths = "hz hx" if name.startswith("sqr") else "hz hx hy"
        width = "hk hw" if name == "nohw" else "hk hd hw"
        drivers.append(b.declaration(
            folder, "X86_64", name[0].upper() + name[1:], module,
            f"rind.x86_64.{name}_spec_generated", f"rind::low::x86_64::mont::{symbol}",
            f"rind.x86_64.{source_ns}.{symbol}_correct",
            f"{rsa_ns}.{name}Call", output.removesuffix(".as_mut_ptr()"), f"{rsa_ns}.{name}Binding ({operand_map})",
            link=(table, name, operands, f"{linux}{lengths} {width} hn lt", f"{linux}{lengths} hk hw", b.mont_proof(name)),
            bounds=bounds,
        ))
    for name, symbol, roles in powers:
        ns = "rind.x86_64.powerBinding"
        baseline = name == "power5"
        args = "z table m n0 i" if baseline else "z table m n0 i token"
        bits = 27 if baseline else 29
        bounds = ("\n      (hz : z.length = m.length) (ht : table.length = m.length)"
                  f"\n      (hk : 8 ≤ m.length) (hd : m.length % 8 = 0) (hw : m.length < 2 ^ {bits})")
        drivers.append(b.declaration(
            folder, "X86_64", name.capitalize(), module, f"rind.x86_64.{name}_spec_generated",
            f"rind::low::x86_64::mont_exp::{symbol}", f"rind.x86_64.{name}.{symbol}_correct",
            f"{ns}.{name}Call", "z", f"{ns}.{name}Binding {roles}",
            link=(table, name, args, "hz ht hk hd hw hn hp", "hz ht hk hd hw", b.power_proof(baseline)),
            bounds=bounds,
        ))
    b.rsaz_calls(table)
