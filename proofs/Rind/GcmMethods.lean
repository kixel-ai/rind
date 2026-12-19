module
public import Rind.GcmStreamProof
public import Rind.GcmCounter
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd rind.modes

namespace rind.gcm

/-- The translated CTR call starts at the requested block of Vale's GCTR. -/
private theorem ctr_output (d : Spec) (m : Nat) (input out : Bytes) (c : U32)
    (hc : c.val = (1 + m) % 2^32)
    (ho : out.map (·.bv) = aesCtr d.alg d.key 32 (d.nonce.val.map (·.bv) ++ be32 c.val)
      (input.map (·.bv))) : Output d (16 * m) input out := by
  have hl : out.length = input.length := by simpa [aesCtr] using congrArg List.length ho
  have hn : (d.nonce.val.map (·.bv)).length = 12 := by simp
  refine ⟨hl, fun i hi => ?_⟩
  rw [← getElem!_bvs _ (by omega : i < out.length), ho, aesCtr,
    getElem!_range_map _ (by simpa using hi : i < (input.map (·.bv)).length), getElem!_bvs _ hi,
    be128_ctrBlock _ hn, hc, Nat.mod_add_mod, aesBlock,
    leQuad32ToBytes_getElem! _ (by omega), ksByte, Spec.j, initial_nonce_counter _ _ hn,
    show (16 * m + i) / 16 = m + i / 16 by omega, show (16 * m + i) % 16 = i % 16 by omega,
    inc32_nonce_counter _ hn, Nat.add_assoc]

private theorem as_blocks (s : Slice U8) (hl : s.val.length % 16 = 0) :
    core.slice.Slice.as_chunks 16#usize s ⦃ p =>
      p.1.val.flatMap (·.val) = s.val ∧ p.2.val = [] ⦄ := by
  simp only [core.slice.Slice.as_chunks, show (16#usize).val = 16 from rfl,
    show ¬ (16 = 0) by decide, ite_false, WP.spec_ok]
  have he : s.val.length / 16 * 16 = s.val.length := by omega
  refine ⟨?_, by simp [Slice.from_val, Slice.length, he]⟩
  rw [flatMap_chunks s.val _ (by simp [Slice.from_val, Slice.length]) (by
    intro i hi; simp [Slice.from_val, Std.Array.from_val]), he, List.take_length]

/-- Contract required of the two translated methods, for every initial accumulator. -/
theorem methods_correct (d : Spec) (ctr : U32 → Slice U8 → Result (Slice U8))
    (ghash : Block → Slice Block → Result Block)
    (hc : ∀ c (input : Slice U8), input.length < 2^63 → ctr c input ⦃ out =>
      out.val.map (·.bv) = aesCtr d.alg d.key 32 (d.nonce.val.map (·.bv) ++ be32 c.val) (input.val.map (·.bv)) ⦄)
    (hg : ∀ xi (blocks : Slice Block), (blocks.val.flatMap (·.val)).length ≤ Usize.max →
      (blocks.val.flatMap (·.val)).length < 2^63 → ghash xi blocks ⦃ out =>
        poly out = hash d (poly xi) (blocks.val.flatMap (·.val)) ⦄) :
    Correct d (methods ctr ghash) := by
  constructor
  · intro m input hi
    have hl := hi.trans (show 192 * 16 ≤ Usize.max by scalar_tac)
    simp only [methods, dite_eq_left hl]
    apply WP.spec_bind (hc _ (Slice.from input hl) (by rw [Slice.length, Slice.from_val]; omega))
    intro out ho
    rw [Slice.from_val] at ho
    exact (WP.spec_ok _).2 (ctr_output d m _ _ _ (by
      change (BitVec.ofNat 32 _).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_mod]) ho)
  · intro xi input ha hu hl
    simp only [methods, dite_eq_left hu]
    apply WP.spec_bind (as_blocks (Slice.from input hu) (by rwa [Slice.from_val]))
    rintro ⟨blocks, tail⟩ ⟨hb, ht⟩
    simp only [Slice.from_val] at hb ht
    simp only [uncurry_apply_pair, ht, ite_true]
    simpa only [hb] using hg xi blocks (by rwa [hb]) (by rwa [hb])

end rind.gcm
