def bind(b, table, folder, drivers):
    table.modules.add("Rind.X86_64.AffineBinding")
    module = "Rind.X86_64.AssemblyProof.Affine"
    affine_calls = b.affine((b.ROOT / "rind/src/low/x86_64/ecp_nistz256.rs").read_text())
    ns = "rind.x86_64.affine"
    for variant, symbol, regs in affine_calls:
        binding = "bindingX" if variant == "affinex" else "binding"
        args = "a b t" if variant == "affinex" else "a b"
        drivers.append(b.declaration(
            folder, "X86_64", variant.capitalize(), module,
            f"rind.x86_64.{variant}_spec_generated", f"rind::low::x86_64::ecp_nistz256::{symbol}",
            f"{ns}.{variant}_correct", f"{ns}.{variant}Call", "p1", f"{ns}.{binding} {regs}",
            link=(table, variant, args, "", "", b.AFFINE_PROOF),
        ))
