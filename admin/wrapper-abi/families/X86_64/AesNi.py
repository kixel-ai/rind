inline = [("AesOps.AssemblyExternal", f"aes{bits}{name.capitalize()}", f"aes::aes{bits}_{name}", 0)
          for bits in (128, 192, 256) for name in ("expand", "encrypt", "decrypt", "invert")]
inline += [("AesOps.AssemblyExternal", f"xorCtr{n}", f"aes_ctr::xor_ctr{n}", 0) for n in (3, 5, 8)]
