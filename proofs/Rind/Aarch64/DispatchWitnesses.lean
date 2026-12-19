module
public import Rind.Aarch64.HashWitnesses
public import Rind.Aarch64.GcmWitnesses
public import Rind.Aarch64.HkdfAead
public import Rind.Aarch64.PointSelect
public import Rind.Aarch64.Sha256x4
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec

namespace rind.aarch64.witness
open rind.aarch64.aes rind.aarch64.chacha20 rind.aarch64.symmetric

private abbrev emptyInfo := (Array.repeat 0#usize emptyBytes).to_slice

private theorem inputBound : 193 ≤ maxInput := by unfold maxInput; scalar_tac

theorem hkdfAesGcm (h : RunsSha512) (sha512_hw : RunsSha512Hw) (hg : GcmChecks) :
    hypotheses_of% kdf.expand_aes_gcm_spec := by
  obtain ⟨k, hk⟩ := key h sha512_hw
  exact ⟨.HMAC_SHA512, ⟨h.1, h⟩, sha512_hw, sha512_hw, [], k, hk, emptyInfo, inputBound, .AES_128,
    hg.runs, aead.AES_128_GCM, Or.inl ⟨rfl, rfl⟩, trivial⟩

theorem hkdfChaCha (h : RunsSha512) (sha512_hw : RunsSha512Hw) : hypotheses_of% kdf.expand_chacha20_poly1305_spec := by
  obtain ⟨k, hk⟩ := key h sha512_hw
  exact ⟨.HMAC_SHA512, ⟨h.1, h⟩, sha512_hw, sha512_hw, [], k, hk, emptyInfo, inputBound, trivial⟩

theorem sha256Compress : hypotheses_of% sha256x4.block_spec := by
  let s := Array.repeat 4#usize (0 : BitVec 128)
  refine ⟨s, s, Array.repeat 4#usize (Array.repeat 64#usize 0#u8).to_slice, fun j => ?_, trivial⟩
  fin_cases j <;> decide

theorem p384Select : hypotheses_of% bignum_aff_point_select_p384_spec :=
  ⟨Array.repeat 12#usize 0#u64, (Array.repeat 12#usize 0#u64).to_slice,
    1#u8, by decide, trivial⟩

end rind.aarch64.witness
