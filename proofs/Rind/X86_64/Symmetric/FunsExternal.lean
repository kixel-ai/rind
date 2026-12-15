module
public import Rind.X86_64.Funs
public import Rind.X86_64.Symmetric.Types
public import Rind.X86_64.AesGcmModel
public import Rind.X86_64.AesNohwCbcModel
public import Rind.X86_64.VpaesModel
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The rind functions the x86_64 symmetric cipher and AEAD translation
(`Rind.X86_64.Symmetric.Funs`) leaves opaque, beside those
`Rind.X86_64.AesNohwCbcModel`, `Rind.X86_64.AesGcmModel`, and `Rind.X86_64.Funs`
define. -/

namespace rind.x86_64.symmetric

/-! Vale's AES-GCM routines, behind their Rust wrappers. -/

opaque low.x86_64.aes_gcm_avx.counter_block
  :
  Std.Array Std.U8 12#usize → Std.Array Std.U8 16#usize →
    Std.Array core.core_arch.x86.__m128i 8#usize → low.x86_64.cpu.HaveAvxMovbeForAesGcm →
    Result (Std.Array Std.U8 16#usize)

opaque low.x86_64.aes_gcm_avx.aead
  (ENC : Bool) :
  low.x86_64.aes.HwKey → Std.Array core.core_arch.x86.__m128i 8#usize →
    low.x86_64.aes_gcm_avx.Buffers → low.x86_64.cpu.HaveAvxMovbeForAesGcm →
    Result (Std.U64 × low.x86_64.aes_gcm_avx.Buffers)

/-- One call to rind's VAES CBC decryption program on whole blocks. -/
opaque low.x86_64.aes_cbc.vaes_decrypt
  : low.x86_64.aes.HwDecKey → low.x86_64.cpu.HaveVaesForAesCbc → Std.Array Std.U8 16#usize →
    Slice (Std.Array Std.U8 16#usize) → Result (Slice (Std.Array Std.U8 16#usize))

/-- aws-lc's AES-NI CBC routine, encrypting; `Rind.X86_64.AesModesLow` restates
its HOL Light theorem. -/
opaque low.x86_64.aes_cbc.hw_encrypt
  : low.x86_64.aes.HwKey → Std.Array Std.U8 16#usize → Slice (Std.Array Std.U8 16#usize) →
    Result (Slice (Std.Array Std.U8 16#usize))

/-- aws-lc's AES-NI CBC routine, decrypting; `Rind.X86_64.AesModesLow` restates
its HOL Light theorem. -/
opaque low.x86_64.aes_cbc.hw_decrypt
  : low.x86_64.aes.HwDecKey → Std.Array Std.U8 16#usize → Slice (Std.Array Std.U8 16#usize) →
    Result (Slice (Std.Array Std.U8 16#usize))

/-- The empty cell for VG's AES-GCM context. -/
opaque low.x86_64.aes_gcm_vg.LazyVgKey.with
  : low.x86_64.cpu.HaveAvx512ForVgAesGcm → Result low.x86_64.aes_gcm_vg.LazyVgKey

/-- A copy of the cell, holding its own copy of VG's context if one was made. -/
opaque low.x86_64.aes_gcm_vg.LazyVgKey.Insts.CoreCloneClone.clone
  : low.x86_64.aes_gcm_vg.LazyVgKey → Result low.x86_64.aes_gcm_vg.LazyVgKey

/-- Wiping and freeing VG's AES-GCM context, which no proof observes. -/
opaque low.x86_64.aes_gcm_vg.LazyVgKey.wipe
  : low.x86_64.aes_gcm_vg.LazyVgKey → Result low.x86_64.aes_gcm_vg.LazyVgKey

opaque low.x86_64.aes_gcm_vg.LazyVgKey.cached : low.x86_64.aes_gcm_vg.LazyVgKey → Option low.x86_64.aes_gcm_vg.VgKey

opaque low.x86_64.aes_gcm_vg.prepare : (BitVec 64 → BitVec 8) → Result (BitVec 64 → BitVec 8)

/-- The round keys and the encryption of zero in the quoted VgKey::new. -/
def low.x86_64.aes_gcm_vg.VgKey.make (key : low.x86_64.aes.HwKey) : Result low.x86_64.aes_gcm_vg.VgKey := do
  let keys := key.round_keys
  let h ← low.x86_64.aes_gcm.encrypt 0 keys.1 keys.2.1 keys.2.2
  let bytes := rind.vale.leSeqQuad32ToBytes (keys.1 :: keys.2.1 ++ [keys.2.2])
  let ctx ← low.x86_64.aes_gcm_vg.prepare fun a =>
    if 240 ≤ a.toNat ∧ a.toNat < 256 then rind.vale.byte h (a.toNat - 240)
    else bytes[a.toNat]!
  ok ⟨ctx, keys.2.1.length + 1⟩

/-- A miss makes a context. A racing initializer uses the same key. -/
def low.x86_64.aes_gcm_vg.LazyVgKey.get (c : low.x86_64.aes_gcm_vg.LazyVgKey) (k : low.x86_64.aes.HwKey) :
    Result low.x86_64.aes_gcm_vg.VgKey :=
  match low.x86_64.aes_gcm_vg.LazyVgKey.cached c with
  | none => low.x86_64.aes_gcm_vg.VgKey.make k
  | some vk => ok vk

opaque low.x86_64.aes_gcm_vg.VgKey.seal
  : low.x86_64.aes_gcm_vg.VgKey → Std.Array U8 12#usize → Slice U8 → Slice U8 →
    Result ((Std.Array U8 16#usize) × (Slice U8))

opaque low.x86_64.aes_gcm_vg.VgKey.open
  : low.x86_64.aes_gcm_vg.VgKey → Std.Array U8 12#usize → Slice U8 → Slice U8 →
    Std.Array U8 16#usize → Result (Bool × (Slice U8))

/-! `Rind.X86_64.VgChaCha20Poly1305` restates the contracts of
pyca/verified-garbage's AVX-512 IFMA seal and open wrappers.
`Rind.X86_64.ChaCha20Poly1305` proves `OnePass` from the four SSE4.1 and
AVX2 theorems in `Rind.X86_64.ChaCha20Poly1305Correct` and the trusted
SysV wrapper binding `one_pass_abi`.
When dispatch selects neither IFMA nor SSE4.1, the separate passes use the
translated glue and Graviola's scalar Poly1305.
`Rind.X86_64.ChaCha20Poly1305Separate` proves the glue from
`cipher_all_spec`, `cipher_short_spec`, and `Rind.X86_64.Poly1305Scalar`. -/

opaque low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal
  : Std.Usize → Result (Option low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305)

opaque low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open
  : Std.Usize → Result (Option low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305)

opaque low.x86_64.chacha20poly1305.seal_ifma
  : low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305 → Std.Array Std.U8 32#usize →
    Std.Array Std.U8 12#usize → Slice Std.U8 → Slice Std.U8 →
    Result ((Std.Array Std.U8 16#usize) × (Slice Std.U8))

opaque low.x86_64.chacha20poly1305.open_ifma
  : low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305 → Std.Array Std.U8 32#usize →
    Std.Array Std.U8 12#usize → Slice Std.U8 → Slice Std.U8 → Std.Array Std.U8 16#usize →
    Result (Bool × (Slice Std.U8))

opaque low.x86_64.chacha20poly1305.one_pass
  : low.x86_64.cpu.HaveSse41 → Option low.x86_64.cpu.HaveAvx2 → Std.Array Std.U8 32#usize →
    Std.Array Std.U8 12#usize → Slice Std.U8 → Slice Std.U8 → Bool →
    Result ((Std.Array Std.U8 16#usize) × (Slice Std.U8))

/-! `cipher::ChaCha20`'s routines: pyca/verified-garbage's, behind one
wrapper each, whose contracts `Rind.X86_64.VgChaCha20` restates, and aws-lc's
SSSE3 routine, whose generated Lean binding `Rind.X86_64.ChaCha20Cipher`
uses. -/

opaque low.x86_64.chacha20.VgState.uninit : Result low.x86_64.chacha20.VgState

opaque low.x86_64.chacha20.VgState.init
  : low.x86_64.chacha20.VgState → Std.Array Std.U32 8#usize → Std.Array Std.U32 4#usize →
    Result low.x86_64.chacha20.VgState

opaque low.x86_64.chacha20.VgState.apply_avx2
  : low.x86_64.chacha20.VgState → low.x86_64.cpu.HaveAvx2 → Slice Std.U8 →
    Result (Std.U32 × low.x86_64.chacha20.VgState × (Slice Std.U8))

opaque low.x86_64.chacha20.VgState.apply_avx512vl
  : low.x86_64.chacha20.VgState → low.x86_64.cpu.HaveAvx512Vl → Slice Std.U8 →
    Result (Std.U32 × low.x86_64.chacha20.VgState × (Slice Std.U8))

opaque low.x86_64.chacha20.cipher_ssse3_4x
  : low.x86_64.cpu.HaveSsse3 → Std.Array Std.U32 8#usize → Std.Array Std.U32 4#usize →
    Slice Std.U8 → Result (Slice Std.U8)

opaque low.x86_64.cpu.HaveAesHardware.check : Result (Option low.x86_64.cpu.HaveAesHardware)

opaque low.x86_64.cpu.HaveAvxMovbeForAesGcm.check
  : Result (Option low.x86_64.cpu.HaveAvxMovbeForAesGcm)

opaque low.x86_64.cpu.HaveAvxMovbeForAesGcm.Insts.CoreCloneClone.clone
  : low.x86_64.cpu.HaveAvxMovbeForAesGcm → Result low.x86_64.cpu.HaveAvxMovbeForAesGcm

opaque low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check
  : Result (Option low.x86_64.cpu.HaveVaesAvx2ForAesGcm)

opaque low.x86_64.cpu.HaveAvx512ForAesGcm.check
  : Result (Option low.x86_64.cpu.HaveAvx512ForAesGcm)

opaque low.x86_64.cpu.HaveAvx512ForAesGcm.is_zen5
  : low.x86_64.cpu.HaveAvx512ForAesGcm → Result Bool

opaque low.x86_64.cpu.HaveAvx512ForAesGcm.vg_anywhere
  : low.x86_64.cpu.HaveAvx512ForAesGcm → Result low.x86_64.cpu.HaveAvx512ForVgAesGcm

opaque low.x86_64.cpu.HaveAvx512ForAesGcm.Insts.CoreCloneClone.clone
  : low.x86_64.cpu.HaveAvx512ForAesGcm → Result low.x86_64.cpu.HaveAvx512ForAesGcm

opaque low.x86_64.cpu.HaveVaesAvx2ForAesGcm.avx_movbe
  : low.x86_64.cpu.HaveVaesAvx2ForAesGcm → Result low.x86_64.cpu.HaveAvxMovbeForAesGcm

opaque low.x86_64.cpu.HaveSse41.check : Result (Option low.x86_64.cpu.HaveSse41)

end rind.x86_64.symmetric
