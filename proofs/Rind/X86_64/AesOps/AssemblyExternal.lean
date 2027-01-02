module
public import Rind.X86_64.AesOps.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The GHASH assembly, which `HashBlocksBridge` and `GhashSsse3Ffi` specify,
and AES-NI's, which `AesNiBridge` and `AesCtrBridge` do. -/

namespace rind.x86_64

/-- The PCLMULQDQ block on one or more blocks. -/
opaque low.x86_64.ghash.hash_blocks :
  Std.Array U8 16#usize → Std.Array (Std.Array U8 16#usize) 8#usize → Slice (Std.Array U8 16#usize) →
    Result (Std.Array U8 16#usize)

/-- The powers H^8 down to H of the key H in the table's last row. -/
opaque low.x86_64.ghash.key_powers :
  Std.Array (Std.Array U8 16#usize) 8#usize → Result (Std.Array (Std.Array U8 16#usize) 8#usize)

/-- The 512-bit GHASH on a nonzero multiple of sixteen blocks. -/
opaque low.x86_64.aes_gcm_vaes.hash_update_avx512 :
  Std.Array U8 16#usize → low.x86_64.aes_gcm_vaes.Htable → Slice (Std.Array U8 16#usize) →
    Result (Std.Array U8 16#usize)

/-- The block of two words, little-endian, over whatever the first argument holds. -/
opaque low.x86_64.ghash.store_block :
  Std.Array U8 16#usize → Std.U64 → Std.U64 → Result (Std.Array U8 16#usize)

/-- aws-lc's SSSE3 GHASH, which folds at least one whole block into the state. -/
opaque low.x86_64.ghash_ssse3_x86_64.ghash_call :
  Std.Array U8 16#usize → low.x86_64.ghash_ssse3_x86_64.Ssse3Table →
    Slice (Std.Array U8 16#usize) → Result (Std.Array U8 16#usize)

/-- The key's round keys, over whatever the first argument holds. -/
opaque low.x86_64.aes.aes128_expand : Std.Array (Std.Array U8 16#usize) 11#usize → Std.Array U8 16#usize →
  Result (Std.Array (Std.Array U8 16#usize) 11#usize)

/-- The key's round keys, over whatever the first argument holds. -/
opaque low.x86_64.aes.aes192_expand : Std.Array (Std.Array U8 16#usize) 13#usize → Std.Array U8 24#usize →
  Result (Std.Array (Std.Array U8 16#usize) 13#usize)

/-- The key's round keys, over whatever the first argument holds. -/
opaque low.x86_64.aes.aes256_expand : Std.Array (Std.Array U8 16#usize) 15#usize → Std.Array U8 32#usize →
  Result (Std.Array (Std.Array U8 16#usize) 15#usize)

/-- The inverse cipher's round keys, over whatever the first argument holds. -/
opaque low.x86_64.aes.aes128_invert : Std.Array (Std.Array U8 16#usize) 11#usize → Std.Array (Std.Array U8 16#usize) 11#usize →
  Result (Std.Array (Std.Array U8 16#usize) 11#usize)

/-- The cipher of the second argument, over whatever the first holds. -/
opaque low.x86_64.aes.aes128_encrypt : Std.Array U8 16#usize → Std.Array U8 16#usize →
  Std.Array (Std.Array U8 16#usize) 11#usize → Result (Std.Array U8 16#usize)

/-- The cipher of the second argument, over whatever the first holds, passed in registers. -/
opaque low.x86_64.aes.aes128_encrypt_words : Std.Array U8 16#usize → Std.Array U8 16#usize →
  Std.Array (Std.Array U8 16#usize) 11#usize → Result (Std.Array U8 16#usize)

/-- The inverse cipher of the second argument, over whatever the first holds. -/
opaque low.x86_64.aes.aes128_decrypt : Std.Array U8 16#usize → Std.Array U8 16#usize →
  Std.Array (Std.Array U8 16#usize) 11#usize → Result (Std.Array U8 16#usize)

/-- The inverse cipher's round keys, over whatever the first argument holds. -/
opaque low.x86_64.aes.aes192_invert : Std.Array (Std.Array U8 16#usize) 13#usize → Std.Array (Std.Array U8 16#usize) 13#usize →
  Result (Std.Array (Std.Array U8 16#usize) 13#usize)

/-- The cipher of the second argument, over whatever the first holds. -/
opaque low.x86_64.aes.aes192_encrypt : Std.Array U8 16#usize → Std.Array U8 16#usize →
  Std.Array (Std.Array U8 16#usize) 13#usize → Result (Std.Array U8 16#usize)

/-- The cipher of the second argument, over whatever the first holds, passed in registers. -/
opaque low.x86_64.aes.aes192_encrypt_words : Std.Array U8 16#usize → Std.Array U8 16#usize →
  Std.Array (Std.Array U8 16#usize) 13#usize → Result (Std.Array U8 16#usize)

/-- The inverse cipher of the second argument, over whatever the first holds. -/
opaque low.x86_64.aes.aes192_decrypt : Std.Array U8 16#usize → Std.Array U8 16#usize →
  Std.Array (Std.Array U8 16#usize) 13#usize → Result (Std.Array U8 16#usize)

/-- The inverse cipher's round keys, over whatever the first argument holds. -/
opaque low.x86_64.aes.aes256_invert : Std.Array (Std.Array U8 16#usize) 15#usize → Std.Array (Std.Array U8 16#usize) 15#usize →
  Result (Std.Array (Std.Array U8 16#usize) 15#usize)

/-- The cipher of the second argument, over whatever the first holds. -/
opaque low.x86_64.aes.aes256_encrypt : Std.Array U8 16#usize → Std.Array U8 16#usize →
  Std.Array (Std.Array U8 16#usize) 15#usize → Result (Std.Array U8 16#usize)

/-- The cipher of the second argument, over whatever the first holds, passed in registers. -/
opaque low.x86_64.aes.aes256_encrypt_words : Std.Array U8 16#usize → Std.Array U8 16#usize →
  Std.Array (Std.Array U8 16#usize) 15#usize → Result (Std.Array U8 16#usize)

/-- The inverse cipher of the second argument, over whatever the first holds. -/
opaque low.x86_64.aes.aes256_decrypt : Std.Array U8 16#usize → Std.Array U8 16#usize →
  Std.Array (Std.Array U8 16#usize) 15#usize → Result (Std.Array U8 16#usize)

/-- The first argument's blocks, each XORed with the cipher of a counter block:
the second argument, then that with its last four bytes counted up. -/
opaque low.x86_64.aes_ctr.xor_ctr3 : Std.Array (Std.Array U8 16#usize) 3#usize → Std.Array U8 16#usize →
  Slice (Std.Array U8 16#usize) → Result (Std.Array (Std.Array U8 16#usize) 3#usize)

/-- `xor_ctr3` over five blocks. -/
opaque low.x86_64.aes_ctr.xor_ctr5 : Std.Array (Std.Array U8 16#usize) 5#usize → Std.Array U8 16#usize →
  Slice (Std.Array U8 16#usize) → Result (Std.Array (Std.Array U8 16#usize) 5#usize)

/-- `xor_ctr3` over eight blocks. -/
opaque low.x86_64.aes_ctr.xor_ctr8 : Std.Array U8 128#usize → Std.Array U8 16#usize →
  Slice (Std.Array U8 16#usize) → Result (Std.Array U8 128#usize)

end rind.x86_64
