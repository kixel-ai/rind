def bind(b, table, folder, drivers):
    table.modules.add("Rind.X86_64.ChaCha20Ssse3Binding")
    module = "Rind.X86_64.AssemblyProof.ChaCha20"
    symbol, path, roles = b.chacha(b.hol)
    ns = "rind.x86_64.chacha20ssse3"
    cipher = b.declaration(
        folder, "X86_64", "ChaCha20Ssse3", module, f"rind.x86_64.{symbol}_generated",
        path, f"{ns}.{symbol}_correct", f"{ns}.wrapperCall", "buffer", f"{ns}.binding {roles}",
        link=(table, "ssse3", "t k c b", "obj pos bound", "obj pos", b.SSSE3_PROOF),
        bounds=" (obj : b.length < 2 ^ 63) (pos : 0 < b.length)",
    )
    drivers.append(cipher)
