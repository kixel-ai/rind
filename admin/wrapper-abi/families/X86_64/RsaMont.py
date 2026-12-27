def bind(b, table, folder, drivers):
    table.modules.add("Rind.X86_64.RsazBinding")
    b.rsaz_calls(table)
