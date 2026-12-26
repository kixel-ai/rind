module
public import Rind.X86_64.ChaCha20.Funs
public import Rind.X86_64.ChaChaApi.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-!
AES's functions, which the x86_64 AEAD and header-protection translation
`Rind.X86_64.ChaChaApi.Funs` leaves opaque at the types Aeneas gives them:
ChaCha20's theorems say nothing of them. `admin/prove` writes the aarch64 copy.
-/

namespace rind.x86_64.chachaapi
open rind.x86_64.chacha20

opaque mid.aes.Aes.header_protection_mask
  : mid.aes.Aes → Array Std.U8 16#usize → Result (Array Std.U8 5#usize)

opaque mid.aes_gcm.AesGcm.Insts.CoreCloneClone.clone
  : mid.aes_gcm.AesGcm → Result mid.aes_gcm.AesGcm

opaque mid.aes_gcm.AesGcm.release
  : mid.aes_gcm.AesGcm → Result mid.aes_gcm.AesGcm

opaque mid.aes_gcm.AesGcm.new
  : Slice Std.U8 → Result mid.aes_gcm.AesGcm

opaque mid.aes_gcm.AesGcm.encrypt
  : mid.aes_gcm.AesGcm → Array Std.U8 12#usize → Slice Std.U8 → Slice Std.U8 →
    Array Std.U8 16#usize →
    Result ((core.result.Result Unit error.Error) × (Slice Std.U8) × (Array Std.U8 16#usize))

opaque mid.aes_gcm.AesGcm.decrypt
  : mid.aes_gcm.AesGcm → Array Std.U8 12#usize → Slice Std.U8 → Slice Std.U8 →
    Array Std.U8 16#usize →
    Result ((core.result.Result Unit error.Error) × (Slice Std.U8))

opaque mid.gcm_sealer.State.new
  : mid.aes_gcm.AesGcm → Array Std.U8 12#usize → Slice Std.U8 →
    Result (core.result.Result mid.gcm_sealer.State error.Error)

opaque mid.gcm_sealer.State.update
  : mid.gcm_sealer.State → mid.aes_gcm.AesGcm → Slice Std.U8 →
    Result ((core.result.Result Unit error.Error) × mid.gcm_sealer.State × (Slice Std.U8))

opaque mid.gcm_sealer.State.finish
  : mid.gcm_sealer.State → mid.aes_gcm.AesGcm →
    Result ((Array Std.U8 16#usize) × mid.gcm_sealer.State)

end rind.x86_64.chachaapi
