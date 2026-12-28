def bind(b, table):
    path = "rind::low::x86_64::rsaz"
    source = (b.ROOT / "rind/src/low/x86_64/rsaz.rs").read_text()
    module = b.rust.parse(source, "x86_64")
    b.expect("Red", "type Red=[u64;40];" in module["items"], True)
    # The scatter keeps to its table, and the gather finds an entry, only below 32.
    entry = ["(hi : i.val < 32)"]
    for name, stack, check, premises in [
        ("norm2red", 0, [], []), ("red2norm", 0, [], []),
        ("scatter", 0, ["assert!(i<32);"], entry), ("gather", 288, [], entry),
        ("mul", 1024, [], []), ("mul_by", 1024, [], []), ("mul_self", 1024, [], []),
        ("sqr", 3248, [], ["(hc : 0 < count.val)"]), ("sqr_by", 3248, [], ["(hc : 0 < count.val)"]),
    ]:
        product = stack > 288
        leaf = f"{name}_call" if product else name
        symbol = f"rsaz_1024_{name.split('_')[0]}{'5' if premises == entry else ''}_avx2"
        checks, call = b.function_call(module, path, leaf, symbol, stack=stack, unsafe=name.startswith("sqr"),
                                       family="rsa.", aliases={"Red": "[u64;40]"}, limit="some (2 ^ 64)")
        b.expect(leaf, checks, check)
        if name.startswith("sqr"):
            b.allowed(source, leaf, "`count` must be positive.", premises)
        head, *words = name.split("_")
        table.describe("rsaz" + head.capitalize() + "".join(word.capitalize() for word in words),
                       "Rind.X86_64.Rsa.AssemblyExternal", call, premises)
