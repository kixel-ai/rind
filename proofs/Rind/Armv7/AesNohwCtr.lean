module
public import Rind.Armv7.AesNohwCtrLoop
@[expose] public section
open rind.armv7.aes
open Aeneas Aeneas.Std Result rind.vale rind.simd

namespace rind.armv7
open low.portable.aes_nohw

/-! ## Appending -/

theorem getElem!_append_lt {α : Type _} [Inhabited α] (a b : List α) {j : Nat} (h : j < a.length) :
    (a ++ b)[j]! = a[j]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h]

theorem getElem!_append_ge {α : Type _} [Inhabited α] (a b : List α) {j : Nat} (h : a.length ≤ j) :
    (a ++ b)[j]! = b[j - a.length]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_right h]

theorem blockQ_load (a : Std.Array U8 16#usize) : blockQ a = loadBytes a.val := blockQ_eq a

/-! ## `AesKey` -/

/-- `AesKey::new` holds the round keys of a key of a length AES takes. -/
theorem aes_key_new_spec (alg : Algorithm) (key : Slice U8) (h : KeyLen alg key.length) :
    low.portable.aes.AesKey.new key ⦃ k => Keyed alg (seqNat8ToSeqNat32LE (key.val.map (·.bv))) k ⦄ := by
  unfold low.portable.aes.AesKey.new
  have hn : nr alg ≤ 14 := by cases alg <;> decide
  step with new_spec alg key h as ⟨k, hk, hkq⟩
  step with schedule_spec k (by omega) as ⟨s, hs, hsq⟩
  refine ⟨by rw [hs, hk], fun q hq i hi => ?_⟩
  rw [hsq q (by omega) i hi, hkq q hq]

/-- `AesKey::encrypt_block` is FIPS 197's cipher. -/
theorem aes_key_encrypt_block_spec (alg : Algorithm) (kw : List (BitVec 32)) (k : low.portable.aes.AesKey)
    (hk : Keyed alg kw k) (block : Std.Array U8 16#usize) :
    low.portable.aes.AesKey.encrypt_block k block ⦃ r => blockQ r = aesEncrypt alg kw (blockQ block) ⦄ :=
  schedule_encrypt_block alg kw k hk.1 (fun q hq => hk.2 q hq 0 (by omega)) block

/-- `AesKey::ctr32` is GCTR from the counter block `ivec` holds. -/
theorem aes_key_ctr32_spec (alg : Algorithm) (kw : List (BitVec 32)) (k : low.portable.aes.AesKey)
    (hk : Keyed alg kw k) (J : Quad32) (ivec : Std.Array U8 16#usize) (hiv : blockQ ivec = reverseBytesQuad32 J)
    (inout : Slice U8) :
    low.portable.aes.AesKey.ctr32 k ivec inout ⦃ r =>
      r.length = inout.length ∧ r.val.map (·.bv) = gctrEncrypt J (inout.val.map (·.bv)) alg kw ⦄ := by
  unfold low.portable.aes.AesKey.ctr32
  apply WP.spec_mono (ctr32_spec alg kw k hk J ivec hiv inout)
  rintro r ⟨hl, hr⟩
  refine ⟨hl, eq_gctr _ _ _ _ _ (by simpa [Slice.length] using hl) fun j hj => ?_⟩
  have e0 : r.length = r.val.length := rfl
  have e1 : inout.length = inout.val.length := rfl
  simp only [List.length_map] at hj
  have hj' : j < inout.length := by omega
  have hjr : j < r.val.length := by omega
  rw [getElem!_pos _ j (by simpa using hjr), getElem!_pos _ j (by simpa using hj), List.getElem_map, List.getElem_map,
    ← getElem!_pos r.val j hjr, ← getElem!_pos inout.val j hj, hr j hj']

end rind.armv7
