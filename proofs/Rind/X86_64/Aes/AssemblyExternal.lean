module
public import Rind.X86_64.Aes.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/- The shared System V ABI names these calls. Keep their signatures below
the translated functions so changes to AES loops leave unrelated callers cached. -/

namespace rind.x86_64.aes

/-- Calls to rind's VAES CBC decryption program on whole blocks. -/
opaque low.x86_64.aes_cbc.vaes_decrypt_128
  : low.x86_64.aes.AesKey128 → low.x86_64.cpu.HaveVaesForAesCbc → Std.Array Std.U8 16#usize →
    Slice (Std.Array Std.U8 16#usize) →
    Result (Std.Array Std.U8 16#usize × Slice (Std.Array Std.U8 16#usize))

opaque low.x86_64.aes_cbc.vaes_decrypt_192
  : low.x86_64.aes.AesKey192 → low.x86_64.cpu.HaveVaesForAesCbc → Std.Array Std.U8 16#usize →
    Slice (Std.Array Std.U8 16#usize) →
    Result (Std.Array Std.U8 16#usize × Slice (Std.Array Std.U8 16#usize))

opaque low.x86_64.aes_cbc.vaes_decrypt_256
  : low.x86_64.aes.AesKey256 → low.x86_64.cpu.HaveVaesForAesCbc → Std.Array Std.U8 16#usize →
    Slice (Std.Array Std.U8 16#usize) →
    Result (Std.Array Std.U8 16#usize × Slice (Std.Array Std.U8 16#usize))

/-- BoringSSL's AVX2 VPCLMULQDQ GHASH key initializer. -/
opaque low.x86_64.aes_gcm_vaes.init_avx2
  : low.x86_64.aes_gcm_vaes.Htable → Std.Array Std.U64 2#usize →
    Result low.x86_64.aes_gcm_vaes.Htable

/-- BoringSSL's AVX-512 VPCLMULQDQ GHASH key initializer. -/
opaque low.x86_64.aes_gcm_vaes.init_avx512
  : low.x86_64.aes_gcm_vaes.Htable → Std.Array Std.U64 2#usize →
    Result low.x86_64.aes_gcm_vaes.Htable

end rind.x86_64.aes
