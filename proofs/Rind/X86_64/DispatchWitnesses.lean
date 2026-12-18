module
public import Rind.X86_64.HashWitnesses
public import Rind.X86_64.HkdfAead
public import Rind.X86_64.HkdfAes
public import Rind.X86_64.PointSelect
public import Rind.X86_64.P256Base
public import Rind.X86_64.P256Table
public import Rind.X86_64.Sha256x8
@[expose] public section

open Aeneas Aeneas.Std Result rind.vale rind.spec

namespace rind.x86_64.witness
open rind.x86_64.aes rind.x86_64.chacha20 rind.x86_64.symmetric

private abbrev emptyInfo := (Array.repeat 0#usize emptyBytes).to_slice

private theorem inputBound : 193 ≤ maxInput := by unfold maxInput; scalar_tac

theorem hkdfAesGcm (h : RunsSha512) (hg : RunsClmulAesGcm) :
    hypotheses_of% kdf.expand_aes_gcm_spec := by
  obtain ⟨k, hk⟩ := key h
  exact ⟨.HMAC_SHA512, ⟨h.1, h⟩, [], k, hk, emptyInfo, inputBound, .AES_128,
    Or.inr (Or.inl hg), aead.AES_128_GCM, Or.inl ⟨rfl, rfl⟩, trivial⟩

theorem hkdfAesHeader (h : RunsSha512) (ha : RunsAes) :
    hypotheses_of% kdf.expand_aes_header_spec := by
  obtain ⟨k, hk⟩ := key h
  exact ⟨ha, .HMAC_SHA512, ⟨h.1, h⟩, [], k, hk, emptyInfo, inputBound, .AES_128,
    aead.quic.AES_128, Or.inl ⟨rfl, rfl⟩, trivial⟩

theorem hkdfChaCha (h : RunsSha512) : hypotheses_of% kdf.expand_chacha20_poly1305_spec := by
  obtain ⟨k, hk⟩ := key h
  exact ⟨.HMAC_SHA512, ⟨h.1, h⟩, [], k, hk, emptyInfo, inputBound, trivial⟩

theorem sha256Compress : hypotheses_of% sha256x8.compress_spec :=
  ⟨Array.repeat 8#usize (Array.repeat 8#usize 0#u32),
    Array.repeat 8#usize (Array.repeat 64#usize 0#u8), trivial⟩

theorem p256Select (h : RunsSelect) : hypotheses_of% bignum_aff_point_select_p256_spec :=
  ⟨h, Array.repeat 8#usize 0#u64, (Array.repeat 8#usize 0#u64).to_slice,
    1#u8, by decide, trivial⟩

theorem p384Select (h : RunsSelect) : hypotheses_of% bignum_aff_point_select_p384_spec :=
  ⟨h, Array.repeat 12#usize 0#u64, (Array.repeat 12#usize 0#u64).to_slice,
    1#u8, by decide, trivial⟩

theorem p521Select (h : RunsSelect) : hypotheses_of% bignum_aff_point_select_p521_spec :=
  ⟨h, Array.repeat 18#usize 0#u64, (Array.repeat 18#usize 0#u64).to_slice,
    1#u8, by decide, trivial⟩

theorem p384Select16 (h : RunsSelect) : hypotheses_of% bignum_aff_point_select_p384_rows16 :=
  ⟨h, Array.repeat 12#usize 0#u64, (Array.repeat 192#usize 0#u64).to_slice,
    1#u8, by decide, trivial⟩

theorem p256FirstRow : hypotheses_of% P256Base.first_row :=
  ⟨1, by decide, by decide, trivial⟩

private abbrev zeroScalar := Array.repeat 4#usize 0#u64

private theorem scalarBound : wordsNat zeroScalar.val < n256 := by decide

theorem p256JacBase (h : Runs) : hypotheses_of% P256Base.jac_base_multiply_spec :=
  ⟨h, zeroScalar, scalarBound, trivial⟩

theorem p256Base (h : Runs) : hypotheses_of% P256Base.base_multiply_spec :=
  ⟨h, zeroScalar, scalarBound, trivial⟩

end rind.x86_64.witness
