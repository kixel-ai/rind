def bind(b, table, folder, drivers):
    table.modules.add("Rind.X86_64.OnePassBinding")
    variants = b.one_pass((b.ROOT / "rind/src/low/x86_64/chacha20poly1305.rs").read_text())
    b.emit_one_pass(folder, table, variants)
