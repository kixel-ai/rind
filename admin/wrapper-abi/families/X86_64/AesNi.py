inline = [("AesOps.AssemblyExternal", f"aes{bits}{name.capitalize()}", f"aes::aes{bits}_{name}", 0)
          for bits in (128, 192, 256) for name in ("expand", "decrypt", "invert")]
inline += [("AesOps.AssemblyExternal", f"xorCtr{n}", f"aes_ctr::xor_ctr{n}", 0) for n in (3, 5)]


def bind(b, table):
    calls = [("aes", f"aes{bits}_encrypt{rust}", f"aes{bits}Encrypt{entry}")
             for rust, entry in (("", ""), ("_words", "Words")) for bits in (128, 192, 256)]
    calls += [("aes", f"aes{bits}_encrypt_low", f"aes{bits}EncryptLow") for bits in (128, 256)]
    for file, name, entry in [*calls, ("aes_ctr", "xor_ctr8", "xorCtr8")]:
        module = b.rust.parse((b.ROOT / f"rind/src/low/x86_64/{file}.rs").read_text(), "x86_64")
        checks, call = b.function_call(module, f"rind::low::x86_64::{file}", name, f"{name}_asm", unsafe=True)
        b.expect(name, checks, [])
        table.describe(entry, "Rind.X86_64.AesOps.AssemblyExternal", call)
