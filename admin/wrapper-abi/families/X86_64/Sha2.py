def bind(b, table, folder, drivers):
    sha2_module = "Rind.X86_64.Sha2Binding"
    sha2_ns = "rind.x86_64.sha2Binding"
    for bits, path, (_, symbol, args) in b.sha2():
        origins = dict(zip(args, b.SYSV64))
        block_count = next(arg for arg in args if arg.startswith("blocks.len()/"))
        roles = " ".join("." + origins[arg] for arg in ("state", "blocks.as_ptr()", block_count))
        stride = int(block_count.split("/")[1])
        stem = f"Sha{bits}" + symbol.rsplit("_", 1)[1].capitalize()
        drivers.append(b.declaration(
            folder, "X86_64", stem, sha2_module, f"rind.x86_64.{symbol}_spec_generated",
            f"rind::low::x86_64::sha{bits}::{symbol}", f"rind.x86_64.sha2asm.{symbol}_correct",
            f"{sha2_ns}.{path}Call", "state", f"{sha2_ns}.{path}Binding {roles} {stride}",
        ))
