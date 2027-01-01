inline = [("AesOps.AssemblyExternal", "hashBlocks", "ghash::hash_blocks", 0),
          ("AesOps.AssemblyExternal", "keyPowers", "ghash::key_powers", 0)]
premises = {"hashBlocks": ["(pos : 0 < blocks.length)"]}


def bind(b, table):
    table.modules.add("RindIsa.Proven.X86_64.AesGcm")
    for file, name, program, entry in (("aes_gcm_vaes", "hash_update_avx512", "gcm_hash_update_avx512", "hashUpdateAvx512"),
                                       ("ghash", "store_block", "store_block_asm", "storeBlock")):
        module = b.rust.parse((b.ROOT / f"rind/src/low/x86_64/{file}.rs").read_text(), "x86_64")
        checks, call = b.function_call(module, f"rind::low::x86_64::{file}", name, program, unsafe=name != "store_block",
                                       ret="true")
        b.expect(name, checks, [])
        table.describe(entry, "Rind.X86_64.AesOps.AssemblyExternal", call)
