module
public import Rind.X86_64.Funs
public import Rind.X86_64.Symmetric.Types
public import Rind.X86_64.AesModesCpu
public import Rind.X86_64.AesGcmModel
public import Rind.X86_64.AesNohwModel
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The rind functions the x86_64 symmetric cipher and AEAD translation
(`Rind.X86_64.Symmetric.Funs`) leaves opaque, beside those
`Rind.X86_64.AesModesCpu`, `Rind.X86_64.AesGcmModel`, and `Rind.X86_64.Funs`
define. -/

namespace rind.x86_64.symmetric

namespace core.ops.range.RangeToInclusiveUsize.Insts.CoreSliceIndexSliceIndexSliceSlice

/-- `&keys[..=rounds]` in `Schedule::decrypt_batch` includes the last round
key. Overflowing the exclusive end or indexing past the array fails.
See `UPSTREAM.md`, “Aeneas cannot translate several kinds of Rust”. -/
def index {T : Type _} (r : core.ops.range.RangeToInclusive Usize) (s : Slice T) :
    Result (Slice T) := do
  let n ← r.end + 1#usize
  core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨n⟩ s

/- The generated trait instance also names these unused methods. -/
opaque index_mut {T : Type _} : core.ops.range.RangeToInclusive Usize → Slice T →
  Result (Slice T × (Slice T → Slice T))
opaque get {T : Type _} : core.ops.range.RangeToInclusive Usize → Slice T → Result (Option (Slice T))
opaque get_mut {T : Type _} : core.ops.range.RangeToInclusive Usize → Slice T →
  Result (Option (Slice T) × (Option (Slice T) → Slice T))
opaque get_unchecked {T : Type _} : core.ops.range.RangeToInclusive Usize → ConstRawPtr (Slice T) →
  Result (ConstRawPtr (Slice T))
opaque get_unchecked_mut {T : Type _} : core.ops.range.RangeToInclusive Usize → MutRawPtr (Slice T) →
  Result (MutRawPtr (Slice T))

end core.ops.range.RangeToInclusiveUsize.Insts.CoreSliceIndexSliceIndexSliceSlice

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

opaque low.x86_64.vpaes_x86_64.VpaesKey.new
  : Slice Std.U8 → low.x86_64.cpu.HaveSsse3 → Result low.x86_64.vpaes_x86_64.VpaesKey

opaque low.x86_64.vpaes_x86_64.VpaesKey.Insts.CoreCloneClone.clone
  : low.x86_64.vpaes_x86_64.VpaesKey → Result low.x86_64.vpaes_x86_64.VpaesKey

opaque low.x86_64.vpaes_x86_64.VpaesKey.encrypt_block
  : low.x86_64.vpaes_x86_64.VpaesKey → Std.Array Std.U8 16#usize → Result (Std.Array Std.U8 16#usize)

opaque low.x86_64.vpaes_x86_64.VpaesDecKey.new
  : Slice Std.U8 → low.x86_64.cpu.HaveSsse3 → Result low.x86_64.vpaes_x86_64.VpaesDecKey

opaque low.x86_64.vpaes_x86_64.VpaesDecKey.decrypt_block
  : low.x86_64.vpaes_x86_64.VpaesDecKey → Std.Array Std.U8 16#usize → Result (Std.Array Std.U8 16#usize)

opaque low.x86_64.aes_nohw.NohwKey.cbc_encrypt
  : low.x86_64.aes_nohw.NohwKey → Std.Array Std.U8 16#usize → Slice (Std.Array Std.U8 16#usize) →
    Result (Slice (Std.Array Std.U8 16#usize))

opaque low.x86_64.aes_nohw.NohwKey.cbc_decrypt
  : low.x86_64.aes_nohw.NohwKey → Std.Array Std.U8 16#usize → Slice (Std.Array Std.U8 16#usize) →
    Result (Slice (Std.Array Std.U8 16#usize))

opaque low.x86_64.vpaes_x86_64.VpaesKey.ctr32
  : low.x86_64.vpaes_x86_64.VpaesKey → Std.Array Std.U8 16#usize → Slice (Std.Array Std.U8 16#usize) →
    Result (Slice (Std.Array Std.U8 16#usize))

opaque low.x86_64.vpaes_x86_64.VpaesKey.cbc_encrypt
  : low.x86_64.vpaes_x86_64.VpaesKey → Std.Array Std.U8 16#usize → Slice (Std.Array Std.U8 16#usize) →
    Result (Slice (Std.Array Std.U8 16#usize))

opaque low.x86_64.vpaes_x86_64.VpaesDecKey.cbc_decrypt
  : low.x86_64.vpaes_x86_64.VpaesDecKey → Std.Array Std.U8 16#usize → Slice (Std.Array Std.U8 16#usize) →
    Result (Slice (Std.Array Std.U8 16#usize))

/-- aws-lc's AES-NI CTR32 routine on whole blocks; `Rind.X86_64.AesModesLow`
restates its HOL Light theorem. -/
opaque low.x86_64.aes_ctr.hw_ctr32
  : low.x86_64.aes.HwKey → Std.Array Std.U8 16#usize → Slice (Std.Array Std.U8 16#usize) →
    Result (Slice (Std.Array Std.U8 16#usize))

/-- One call to pyca/verified-garbage's VAES CTR routine on whole blocks. -/
opaque low.x86_64.aes_ctr.vg_ctr128
  : low.x86_64.aes.HwKey → low.x86_64.cpu.HaveVaesForVgAesCtr → Std.Array Std.U8 16#usize →
    Slice (Std.Array Std.U8 16#usize) → Result (Slice (Std.Array Std.U8 16#usize))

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

opaque low.x86_64.ghash_ssse3_x86_64.Ssse3Table.new
  : Std.Array Std.U8 16#usize → low.x86_64.cpu.HaveSsse3 → Result low.x86_64.ghash_ssse3_x86_64.Ssse3Table

opaque low.x86_64.ghash_ssse3_x86_64.Ssse3Table.Insts.CoreCloneClone.clone
  : low.x86_64.ghash_ssse3_x86_64.Ssse3Table → Result low.x86_64.ghash_ssse3_x86_64.Ssse3Table

/-- The empty cell for VG's AES-GCM context. -/
opaque low.x86_64.aes_gcm_vg.LazyVgKey.with
  : low.x86_64.cpu.HaveAvx512ForVgAesGcm → Result low.x86_64.aes_gcm_vg.LazyVgKey

/-- A copy of the cell, holding its own copy of VG's context if one was made. -/
opaque low.x86_64.aes_gcm_vg.LazyVgKey.Insts.CoreCloneClone.clone
  : low.x86_64.aes_gcm_vg.LazyVgKey → Result low.x86_64.aes_gcm_vg.LazyVgKey

/-- Wiping and freeing VG's AES-GCM context, which no proof observes. -/
opaque low.x86_64.aes_gcm_vg.LazyVgKey.wipe
  : low.x86_64.aes_gcm_vg.LazyVgKey → Result low.x86_64.aes_gcm_vg.LazyVgKey

/-- The context the cell holds, or the one it makes and stores for the key:
`Rind.X86_64.VgAesGcm`'s prepare axiom states which, for a cell
`VgCellFor` the key. -/
opaque low.x86_64.aes_gcm_vg.LazyVgKey.get
  : low.x86_64.aes_gcm_vg.LazyVgKey → low.x86_64.aes.HwKey → Result low.x86_64.aes_gcm_vg.VgKey

opaque low.x86_64.aes_gcm_vg.VgKey.seal
  : low.x86_64.aes_gcm_vg.VgKey → Std.Array U8 12#usize → Slice U8 → Slice U8 →
    Result ((Std.Array U8 16#usize) × (Slice U8))

opaque low.x86_64.aes_gcm_vg.VgKey.open
  : low.x86_64.aes_gcm_vg.VgKey → Std.Array U8 12#usize → Slice U8 → Slice U8 →
    Std.Array U8 16#usize → Result (Bool × (Slice U8))

/-! `Rind.X86_64.VgChaCha20Poly1305` restates the contracts of
pyca/verified-garbage's AVX-512 IFMA seal and open wrappers.
`Rind.X86_64.ChaCha20Poly1305` assumes `OnePass` for the wrapper around
rind's copies of aws-lc's SSE4.1 and AVX2 routines.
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
SSSE3 routine, whose HOL Light theorem `Rind.X86_64.ChaCha20Cipher`
restates. -/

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
