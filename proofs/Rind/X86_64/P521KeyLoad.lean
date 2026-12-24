module
public import Rind.X86_64.Nist.Funs
public import Rind.X86_64.KeyLoad
public import Rind.X86_64.P521Keygen
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.nist

/-! SEC 1 point checks and DER identifiers for P-521 private-key loading. -/

namespace rind.x86_64

theorem p521_oid_spec :
    high.curve.P521.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.oid ⦃ o =>
      oidToDer o = rind.der.secp521r1Oid ⦄ := by
  unfold high.curve.P521.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.oid
  step with rind.der.secp521r1_spec as ⟨o, ho⟩
  simp [oidToDer_oidOfDer, ho]

/-- X9.62's compressed encoding of the P-521 point whose uncompressed
encoding is `b`: 2 or 3 by the parity of y's last byte, then x. -/
def x962Compress521 (b : List U8) : List U8 :=
  (2#u8 ||| (b.getLastD 0#u8 &&& 1#u8)) :: b.slice 1 67

namespace P521

/-- `sec1::is_public_key` against an uncompressed P-521 point `s`. -/
theorem sec1_is_public_key_spec (s enc : Slice U8) (xy : List U8) (hs : s.val = 4#u8 :: xy)
    (hxyl : xy.length = 132) :
    high.sec1.is_public_key s enc ⦃ b =>
      b ↔ enc.val = 4#u8 :: xy ∨ enc.val = x962Compress521 (4#u8 :: xy) ∨
        enc.val = x962Hybrid (4#u8 :: xy) ⦄ := by
  unfold high.sec1.is_public_key
  step with P256.split_first_spec s as ⟨o, ho⟩
  rw [hs] at ho
  obtain ⟨t, rfl, ht⟩ := ho
  simp only
  step*
  have hi1 : i1.val = 66 := by
    rw [i1_post]; simp only [Slice.len_val]; rw [Slice.length, ht, hxyl]
  rw [hi1, ht] at x_post2 x_post3
  have hyne : (xy.drop 66) ≠ [] := by simp [hxyl]
  have hlast : (4#u8 :: xy).getLastD 0#u8 = (xy.drop 66).getLast hyne := by
    have hxne : xy ≠ [] := by intro h; simp [h] at hxyl
    rw [List.getLastD_eq_getLast?, List.getLast?_cons, List.getLast_drop, List.getLast?_eq_some_getLast hxne]
    rfl
  have hcomp : x962Compress521 (4#u8 :: xy) = (2#u8 ||| ((xy.drop 66).getLast hyne &&& 1#u8)) :: x.val := by
    rw [x962Compress521, hlast, x_post2]; simp [List.slice]
  have hhyb : x962Hybrid (4#u8 :: xy) = (6#u8 ||| ((xy.drop 66).getLast hyne &&& 1#u8)) :: xy := by
    rw [x962Hybrid, hlast]; simp
  rw [hcomp, hhyb]
  step with P256.split_first_spec enc as ⟨o1, ho1⟩
  rcases he : enc.val with _ | ⟨tag, rest⟩
  · rw [he] at ho1
    subst ho1
    simp only
    step with slice_eq_spec enc s as ⟨b, hb⟩
    rw [hb, he, hs]; simp
  · rw [he] at ho1
    obtain ⟨cs, rfl, hcs⟩ := ho1
    simp only
    have hy : y.val.getLast? = some ((xy.drop 66).getLast hyne) := by
      rw [x_post3, List.getLast?_eq_some_getLast hyne]
    have h4ne2 : (4#u8 : U8) ≠ 2#u8 := by decide
    have h4ne3 : (4#u8 : U8) ≠ 3#u8 := by decide
    have h4ne6 : (4#u8 : U8) ≠ 6#u8 := by decide
    have h4ne7 : (4#u8 : U8) ≠ 7#u8 := by decide
    generalize (4#u8 : U8) = four at hs h4ne2 h4ne3 h4ne6 h4ne7 ⊢
    have hc23 := compress_tag ((List.drop 66 xy).getLast hyne)
    have hh67 := hybrid_tag ((List.drop 66 xy).getLast hyne)
    generalize hc : (2#u8 ||| (List.drop 66 xy).getLast hyne &&& 1#u8) = c at hc23
    generalize hh : (6#u8 ||| (List.drop 66 xy).getLast hyne &&& 1#u8) = h6 at hh67
    have hch : c ≠ h6 := by
      rcases hc23 with h | h <;> rcases hh67 with h' | h' <;> rw [h, h'] <;> decide
    have hcase : ∀ u : U8, u ≠ four → u ≠ h6 →
        (do
          let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 cs x
          if b = true then do
              let o2 ← core.slice.Slice.last y
              core.option.Option.is_some_and
                high.sec1.is_public_key.closure.Insts.CoreOpsFunctionFnOnceTupleShared2U8Bool
                o2 u
            else ok false) ⦃ b => b = true ↔
              u :: rest = four :: xy ∨ u :: rest = c :: x.val ∨ u :: rest = h6 :: xy ⦄ := by
      intro u hu hu6
      step with slice_eq_spec cs x as ⟨b, hb⟩
      rw [hcs] at hb
      split
      · have hr : rest = x.val := hb.mp ‹_›
        simp only [core.slice.Slice.last, bind_ok, hy, core.option.Option.is_some_and,
          high.sec1.is_public_key.closure.Insts.CoreOpsFunctionFnOnceTupleShared2U8Bool.call_once,
          Shared0U8.Insts.CoreOpsBitBitAndU8U8.bitand, lift, WP.spec_ok, hc]
        simp [hr, hu, hu6]
      · have hr : rest ≠ x.val := fun h => ‹¬b = true› (hb.mpr h)
        simp [hr, hu, hu6]
    have hcaseH : ∀ u : U8, u ≠ four → u ≠ c →
        (do
          let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 cs t
          if b = true then do
              let o2 ← core.slice.Slice.last y
              core.option.Option.is_some_and
                high.sec1.is_public_key.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2U8Bool
                o2 u
            else ok false) ⦃ b => b = true ↔
              u :: rest = four :: xy ∨ u :: rest = c :: x.val ∨ u :: rest = h6 :: xy ⦄ := by
      intro u hu huc
      step with slice_eq_spec cs t as ⟨b, hb⟩
      rw [hcs, ht] at hb
      split
      · have hr : rest = xy := hb.mp ‹_›
        simp only [core.slice.Slice.last, bind_ok, hy, core.option.Option.is_some_and,
          high.sec1.is_public_key.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2U8Bool.call_once,
          Shared0U8.Insts.CoreOpsBitBitAndU8U8.bitand, lift, WP.spec_ok, hh]
        simp [hr, hu, huc]
      · have hr : rest ≠ xy := fun h => ‹¬b = true› (hb.mpr h)
        simp [hr, hu, huc]
    conv => lhs; whnf
    split
    · exact hcase _ (fun h => h4ne2 (h ▸ UScalar.eq_of_val_eq rfl))
        (by rcases hh67 with h | h <;> rw [h] <;> decide)
    · exact hcase _ (fun h => h4ne3 (h ▸ UScalar.eq_of_val_eq rfl))
        (by rcases hh67 with h | h <;> rw [h] <;> decide)
    · exact hcaseH _ (fun h => h4ne6 (h ▸ UScalar.eq_of_val_eq rfl))
        (by rcases hc23 with h | h <;> rw [h] <;> decide)
    · exact hcaseH _ (fun h => h4ne7 (h ▸ UScalar.eq_of_val_eq rfl))
        (by rcases hc23 with h | h <;> rw [h] <;> decide)
    · rename_i hn2 hn3 hn6 hn7
      step with slice_eq_spec enc s as ⟨b, hb⟩
      rw [hb, he, hs]
      have hnc : tag ≠ c := by
        rintro rfl
        rcases hc23 with h | h
        · exact hn2 (h.trans (UScalar.eq_of_val_eq rfl))
        · exact hn3 (h.trans (UScalar.eq_of_val_eq rfl))
      have hnh : tag ≠ h6 := by
        rintro rfl
        rcases hh67 with h | h
        · exact hn6 (h.trans (UScalar.eq_of_val_eq rfl))
        · exact hn7 (h.trans (UScalar.eq_of_val_eq rfl))
      simp [hnc, hnh]

/-- `sec1::is_public_key` of a key's own uncompressed public key. -/
theorem is_own_public_key_spec (s enc : Slice U8) (d : Nat) (hs : p521PublicKey d s.val) :
    high.sec1.is_public_key s enc ⦃ b => b ↔ enc.val = s.val ∨ enc.val = x962Compress521 s.val ∨
      enc.val = x962Hybrid s.val ⦄ := by
  obtain ⟨hl, h4, -⟩ := hs
  obtain ⟨xy, hxy⟩ : ∃ xy, s.val = 4#u8 :: xy := by
    revert h4; cases s.val with
    | nil => simp
    | cons a t => intro h4; simp at h4; exact ⟨t, by rw [h4]⟩
  have hxyl : xy.length = 132 := by
    have := congrArg List.length hxy; rw [hl] at this; simp at this; omega
  rw [hxy]
  exact sec1_is_public_key_spec s enc xy hxy hxyl

end P521

end rind.x86_64
