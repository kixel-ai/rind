def bind(b, table):
    source = (b.ROOT / "rind/src/low/x86_64/vpaes_x86_64.rs").read_text()
    module = b.rust.parse(source, "x86_64")
    key = ("`key` must hold 16, 24 or 32 bytes, and `bits` be 8 times as many.\n#[inline(always)]",
           ["(hsize : key.length ∈ [16, 24, 32])", "(hbits : bits.val = 8 * key.length)"])
    rounds = "`key.rounds` must be 9, 11 or 13.\n#[inline(always)]", ["(hrounds : key.rounds.val ∈ [9, 11, 13])"]
    for name, symbol, stack, extra, contract in [
        ("set_encrypt_key", "set_encrypt_key", 16, {}, key),
        ("set_decrypt_key", "set_decrypt_key", 16, {}, key),
        ("encrypt", "encrypt", 8, {"limit": "some (2 ^ 64)"}, rounds),
        ("decrypt", "decrypt", 8, {"limit": "some (2 ^ 64)"}, rounds),
        ("ctr32", "ctr32_encrypt_blocks", 8, {"limit": "some (2 ^ 64)"}, rounds),
        ("cbc_encrypt", "cbc_encrypt", 8, {"limit": "some (2 ^ 64)"}, rounds),
        ("cbc_decrypt", "cbc_encrypt", 8, {"limit": "some (2 ^ 64)"}, rounds),
    ]:
        checks, call = b.function_call(
            module, "rind::low::x86_64::vpaes_x86_64", f"{name}_asm", f"vpaes_{symbol}",
            stack=stack, unsafe=True, **extra)
        b.expect(name, checks, [])
        leaf = "vpaes" + "".join(word.capitalize() for word in name.split("_"))
        table.describe(leaf, "Rind.X86_64.VpaesModel", call, b.allowed(source, f"{name}_asm", *contract))
