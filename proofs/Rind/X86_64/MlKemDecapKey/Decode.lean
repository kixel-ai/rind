module
public import Rind.X86_64.MlKemKem
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec Spec Spec.MLKEM rind.spec.mlkem rind.x86_64.mlkem

/-! # ML-KEM decapsulation key reduction and decoding on x86_64 -/

namespace rind.x86_64

namespace MlKemDecapKey

open MlKemCoding MlKemLayout MlKemPoly MlKemPke MlKemEncrypt MlKemSample MlKemKeygen MlKemKem
open MlKemCbd (toVec_toList)
open scoped Spec.Notations

theorem dk_length (ps : ParameterSet) (dk : DkBytes ps) : dk.val.length = 768 * k ps + 96 := by
  rw [dk.property, dkU_val]

/-! ## `DecapKey::reduced` -/

/-- `[u8; N] == [u8; N]`. -/
theorem array_eq_spec {N : Usize} (a b : Std.Array U8 N) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b ⦃ r => r ↔ a.val = b.val ⦄ := by
  have he : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b =
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a.to_slice b.to_slice := by
    unfold core.array.equality.PartialEqArray.eq core.slice.cmp.PartialEqSlice.eq
    simp [Slice.length, Array.length]
  rw [he]
  apply WP.spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec _ a.to_slice b.to_slice
    (fun x y => by simp [liftFun2]))
  intro r hr
  rw [hr, Slice.eq_iff]
  simp

/-- Polynomial `j` of the vector that `384 k` bytes `B` encode is the 12-bit
decoding of their 384 from `384 j`. -/
theorem decode_vec (ps : ParameterSet) (B : List U8) (hB : B.length = 384 * k ps) (b : Std.Array U8 384#usize)
    (j : ℕ) (hj : j < k ps) (hb : b.val = sub B (384 * j) 384) :
    decode12 b = (PolyVector.ByteDecode (k := k ps) 12 (toVec _ B hB))[j]! := by
  have hjl := mul_succ_le 384 j (k ps) hj
  unfold decode12 PolyVector.ByteDecode
  rw [vget! _ _ hj, Vector.getElem_ofFn]
  simp (disch := omega) only [slice_toVec]
  congr 1
  apply toVec_congr
  rw [hb]

/-- `DecapKey::reduced` of `384 k` bytes is FIPS 203's modulus check of any
encapsulation key `E` that starts with them, as a word, 1 or 0. -/
theorem reduced_spec (hv : Simd) (ps : ParameterSet) {X : Type} (P : Params ps X) (hP : IsSet ps P)
    (h : low.entry.Entry.assert_held = ok ()) (bytes : Slice U8) (hl : bytes.length = 384 * k ps)
    (E : 𝔹 (384 * k ps + 32)) (hE : toVec _ bytes.val hl = slice E 0 (384 * k ps)) :
    mid.mlkem.DecapKey.reduced P bytes ⦃ b =>
      b.val ≤ 1 ∧ (b.val = 1 ↔ Encaps.KeyCheck ps E = true) ⦄ := by
  have hkU := kU_val ps
  have hk := k_bounds ps
  unfold mid.mlkem.DecapKey.reduced
  simp only [hP.enc.filled, hP.enc.as_mut, hP.enc.as_ref, bind_ok]
  step as ⟨s1, back, hs1v, hs1l, hback⟩
  have hfl : (s1.val.flatMap (·.val)).length = 384 * k ps := by
    rw [flat_length]
    show s1.length * 384 = _
    rw [hs1l, hkU, Nat.mul_comm]
  step with as_flattened_mut_back_spec s1 (by rw [hfl]; scalar_tac) as ⟨s2, fback, hs2v, hfback⟩
  have hs2l : s2.length = 384 * k ps := by show s2.val.length = _; rw [hs2v, hfl]
  step as ⟨s3, hs3⟩
  obtain ⟨hl4, hc4⟩ := hfback s3 (by rw [hs3, hl, hs1l, hkU]; exact Nat.mul_comm _ _)
  step with from_bytes_spec hv P.VectorInst hP.vec hP.enc (back (fback s3)) as ⟨c, hc⟩
  obtain ⟨cv, ⟨⟩⟩ := c
  refine WP.spec_bind (to_bytes_spec hv P.VectorInst hP.vec hP.enc cv _ hc) ?_
  intro enc henc
  step as ⟨s4, hs4⟩
  step with as_flattened_spec s4 (by rw [array_length s4 enc hs4, hkU]; scalar_tac) as ⟨s5, hs5⟩
  -- armv7: have hs5l : s5.length < 2 ^ 32 := by
  -- armv7:   show s5.val.length < _
  -- armv7:   rw [hs5, flat_length]
  -- armv7:   show s4.length * 384 < _
  -- armv7:   rw [array_length s4 enc hs4, hkU]
  -- armv7:   omega
  apply WP.spec_mono (ct_equal_word_spec h s5 bytes /- armv7: hs5l -/)
  intro b hb
  have hdec : ∀ j < (k ps : ℕ), decode12 ((back (fback s3)).val[j]!) =
      (PolyVector.ByteDecode (k := k ps) 12 (toVec _ bytes.val hl))[j]! := by
    intro j hj
    exact decode_vec ps _ hl _ j hj (by rw [hback _ (by rw [hl4, hs1l]), hc4 j (by rw [hs1l, hkU]; exact hj), hs3])
  have hencb : bv s5.val = enc12 (k ps) (fun j =>
      (PolyVector.ByteDecode (k := k ps) 12 (toVec _ bytes.val hl))[j]!) := by
    rw [hs5, hs4]
    exact bv_flat (k ps) enc.val (by rw [enc.property, hkU]) _
      (fun j hj => by rw [henc j (by rw [hkU]; exact hj), hdec j hj])
  have hiff : s5.val = bytes.val ↔ Encaps.KeyCheck ps E = true := by
    rw [keycheck_iff, ← hE, toVec_toList, ← hencb, bv_inj]
  rw [hb, ← hiff]
  by_cases hc : s5.val = bytes.val <;> simp [hc]

/-! ## `DecapKey::decode` -/

theorem sub_sub (l : List U8) (a b c d : ℕ) (h : c + d ≤ b) : sub (sub l a b) c d = sub l (a + c) d := by
  simp only [sub, List.drop_take, List.drop_drop, List.take_take]
  rw [Nat.min_eq_left (by omega)]

theorem sub_append (l : List U8) (a b c d e : ℕ) (hd : d = a + b) (he : e = b + c) :
    sub l a b ++ sub l d c = sub l a e := by
  subst hd he
  simp only [sub, List.take_add, List.drop_drop]

theorem sub_all (l : List U8) (n : ℕ) (h : l.length = n) : sub l 0 n = l := by
  simp [sub, List.take_of_length_le, h]

theorem flatMap_sub (t : List U8) (n : ℕ) :
    (List.range n).flatMap (fun j => sub t (384 * j) 384) = sub t 0 (384 * n) := by
  induction n with
  | zero => simp [sub]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact sub_append t 0 (384 * n) 384 _ _ (by omega) (by omega)

/-- `n` arrays of 384 bytes, each the next 384 of `t`, flatten to `t`. -/
theorem flat_sub (n : ℕ) (l : List (Std.Array U8 384#usize)) (hl : l.length = n) (t : List U8)
    (ht : t.length = 384 * n) (h : ∀ j < n, (l[j]!).val = sub t (384 * j) 384) : l.flatMap (·.val) = t := by
  rw [flatMap_eq_range, hl, flatMap_range_congr n _ _ h, flatMap_sub, sub_all t _ ht]

/-- `DecapKey::decode` splits `dk` into its fields, trusting the hash it
holds, and, if `decode`, decodes its encapsulation key when `SampleNTT`
finishes on each of the matrix's inputs, diverging without failing or panicking
otherwise; if `¬ decode`, the key holds no decoded form and returns
unconditionally. -/
theorem decode_any_spec (hv : Simd) (h : RunsSha3) (ps : ParameterSet) {X : Type}
    (P : Params ps X) (hP : IsSet ps P) (dk : DkBytes ps) (decode : Bool) :
    ((decode = true → ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice (slice (toVec _ dk.val (dk_length ps dk)) (384 * k ps) (384 * k ps + 32)) (384 * k ps) 32 ‖
          #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      mid.mlkem.DecapKey.decode P dk decode ⦃ r =>
        dkBytes ps r.1.dk_pke r.2.bytes r.2.h_ek r.1.z = toVec _ dk.val (dk_length ps dk) ∧
          toVec _ r.2.bytes.val (ek_length ps r.2.bytes) =
            slice (toVec _ dk.val (dk_length ps dk)) (384 * k ps) (384 * k ps + 32) ∧
          toVec 32 r.2.h_ek.val r.2.h_ek.property =
            slice (toVec _ dk.val (dk_length ps dk)) (768 * k ps + 32) 32 ∧
          r.2.hashed = true ∧
          if decode then ∃ D, r.2.decoded = some D ∧
            EkDecoded ps D (slice (toVec _ dk.val (dk_length ps dk)) (384 * k ps) (384 * k ps + 32))
          else r.2.decoded = none ⦄) ∧
    (decode = true →
      ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice (slice (toVec _ dk.val (dk_length ps dk)) (384 * k ps) (384 * k ps + 32)) (384 * k ps) 32 ‖
          #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      mid.mlkem.DecapKey.decode P dk decode ⦃ _ => False ⦄div) := by
  have hdl := dk_length ps dk
  have hkU := kU_val ps
  have hk := k_bounds ps
  have hk4 := kU_le ps
  constructor
  · intro hH
    unfold mid.mlkem.DecapKey.decode
    simp only [hP.dk.as_ref, hP.K, hP.enc.filled, hP.enc.as_mut, bind_ok]
    step as ⟨s, hs⟩
    have hsl : s.val.length = 768 * k ps + 96 := by rw [hs, hdl]
    have hsl' : s.length = 768 * k ps + 96 := hsl
    step as ⟨i1, hi1⟩
    have hi1v : i1.val = 384 * k ps := by rw [hi1, hkU, Nat.mul_comm]
    step as ⟨dk_pke, rest, h1l, h2l, h1v, h2v⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have hi3v : i3.val = 384 * k ps + 32 := by rw [hi3, hi2, hkU, Nat.mul_comm]
    step as ⟨ek, rest1, h3l, h4l, h3v, h4v⟩
    step as ⟨h_ek, z, h5l, h6l, h5v, h6v⟩
    step as ⟨s1, back, hs1v, hs1l, hback⟩
    have hfl : (s1.val.flatMap (·.val)).length = 384 * k ps := by
      rw [flat_length]
      show s1.length * 384 = _
      rw [hs1l, hkU, Nat.mul_comm]
    step with as_flattened_mut_back_spec s1 (by rw [hfl]; scalar_tac) as ⟨s2, fback, hs2v, hfback⟩
    have hs2l : s2.length = 384 * k ps := by show s2.val.length = _; rw [hs2v, hfl]
    have hpl : dk_pke.length = 384 * k ps := by rw [h1l, hi1v]
    step as ⟨s3, hs3⟩
    have hekl : ek.length = 384 * k ps + 32 := by rw [h3l, hi3v]
    have hekl' : ek.length = (ekU ps).val := by rw [hekl, ekU_val]
    have hzl : z.length = 32 := by rw [h6l, h4l, h2l, hi3v, hi1v, hsl']; omega
    obtain ⟨hl4, hc4⟩ := hfback s3 (by rw [hs3, hpl, hs1l, hkU]; exact Nat.mul_comm _ _)
    rw [hP.ek.from_slice ek hekl']
    simp only [core.option.Option.unwrap, ofOption, bind_ok]
    have hekv : ek.val = sub dk.val (384 * k ps) (384 * k ps + 32) := by
      rw [h3v, h2v, hs, hi3v, hi1v]
    have hE : toVec _ (Std.Array.from (n := ekU ps) ek.val hekl').val (ek_length ps _) =
        slice (toVec _ dk.val hdl) (384 * k ps) (384 * k ps + 32) := by
      rw [slice_toVec]
      exact toVec_congr _ _ _ _ _ (by rw [Std.Array.from_val, hekv])
    rw [try_copy_eq 32#usize _ h_ek h5l, try_copy_eq 32#usize _ z hzl]
    simp only [core.result.Result.unwrap, bind_ok]
    have hhv : h_ek.val = sub dk.val (768 * k ps + 32) 32 := by
      rw [h5v, h4v, h2v, hs, hi3v, hi1v]
      simp only [sub, List.drop_drop]
      congr 2
      omega
    have hzv : z.val = sub dk.val (768 * k ps + 64) 32 := by
      rw [h6v, h4v, h2v, hs, hi3v, hi1v]
      simp only [sub, List.drop_drop]
      rw [List.take_of_length_le (by simp)]
      congr 1
      omega
    have hpv : ((back (fback s3)).val.flatMap (·.val)) = sub dk.val 0 (384 * k ps) := by
      apply flat_sub (k ps) _ (by rw [(back (fback s3)).property, hkU]) _ (sub_length _ _ _ (by omega))
      intro j hj
      rw [hback _ (by rw [hl4, hs1l]), hc4 j (by rw [hs1l, hkU]; exact hj), hs3, h1v, hi1v, hs]
      simp [sub, List.drop_take, List.take_take]
    have hB : dkBytes ps (back (fback s3)) (Std.Array.from (n := ekU ps) ek.val hekl')
        (Std.Array.from (n := 32#usize) h_ek.val h5l) (Std.Array.from (n := 32#usize) z.val hzl) =
        toVec _ dk.val hdl := by
      unfold dkBytes
      apply toVec_congr
      simp only [Std.Array.from_val]
      rw [hpv, hekv, hhv, hzv, sub_append _ 0 (384 * k ps) (384 * k ps + 32) (384 * k ps) (768 * k ps + 32)
        (by omega) (by omega), sub_append _ 0 (768 * k ps + 32) 32 (768 * k ps + 32) (768 * k ps + 64)
        (by omega) (by omega), sub_append _ 0 (768 * k ps + 64) 32 (768 * k ps + 64) (768 * k ps + 96)
        (by omega) (by omega), sub_all _ _ hdl]
    have hh : toVec 32 (Std.Array.from (n := 32#usize) h_ek.val h5l).val (Std.Array.property _) =
        slice (toVec _ dk.val hdl) (768 * k ps + 32) 32 := by
      rw [slice_toVec]
      exact toVec_congr _ _ _ _ _ (by rw [Std.Array.from_val, hhv])
    cases decode
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
      exact (WP.spec_ok _).2 ⟨hB, hE, hh, rfl, rfl⟩
    · simp only [↓reduceIte]
      step with (decoded_new_spec hv h ps P hP (Std.Array.from (n := ekU ps) ek.val hekl')).1
        (by rw [hE]; exact hH rfl) as ⟨D, hD⟩
      exact ⟨hB, hE, hh, D, rfl, hE ▸ hD⟩
  · intro hdec hn
    subst hdec
    unfold mid.mlkem.DecapKey.decode
    simp only [hP.dk.as_ref, hP.K, hP.enc.filled, hP.enc.as_mut, bind_ok]
    step as ⟨s, hs⟩
    have hsl : s.val.length = 768 * k ps + 96 := by rw [hs, hdl]
    have hsl' : s.length = 768 * k ps + 96 := hsl
    step as ⟨i1, hi1⟩
    have hi1v : i1.val = 384 * k ps := by rw [hi1, hkU, Nat.mul_comm]
    step as ⟨dk_pke, rest, h1l, h2l, h1v, h2v⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have hi3v : i3.val = 384 * k ps + 32 := by rw [hi3, hi2, hkU, Nat.mul_comm]
    step as ⟨ek, rest1, h3l, h4l, h3v, h4v⟩
    step as ⟨h_ek, z, h5l, h6l, _, _⟩
    step as ⟨s1, back, hs1v, hs1l, _⟩
    have hs1l' : s1.length = k ps := by rw [Slice.length, hs1v]; simp [hkU]
    have hfl : (s1.val.flatMap (·.val)).length = 384 * k ps := by
      rw [flat_length]; show s1.length * 384 = _; rw [hs1l']; exact Nat.mul_comm _ _
    step with as_flattened_mut_back_spec s1 (by rw [hfl]; scalar_tac) as ⟨s2, fback, hs2v, _⟩
    have hs2l : s2.length = 384 * k ps := by show s2.val.length = _; rw [hs2v, hfl]
    have hpl : dk_pke.length = 384 * k ps := by rw [h1l, hi1v]
    step as ⟨s3, _⟩
    have hekl : ek.length = 384 * k ps + 32 := by rw [h3l, hi3v]
    have hekl' : ek.length = (ekU ps).val := by rw [hekl, ekU_val]
    have hzl : z.length = 32 := by rw [h6l, h4l, h2l, hi3v, hi1v, hsl']; omega
    rw [hP.ek.from_slice ek hekl']
    simp only [core.option.Option.unwrap, ofOption, bind_ok]
    rw [try_copy_eq 32#usize _ h_ek h5l, try_copy_eq 32#usize _ z hzl]
    simp only [core.result.Result.unwrap, ↓reduceIte, bind_ok]
    have hekv : ek.val = sub dk.val (384 * k ps) (384 * k ps + 32) := by
      rw [h3v, h2v, hs, hi3v, hi1v]
    have hE : toVec _ (Std.Array.from (n := ekU ps) ek.val hekl').val (ek_length ps _) =
        slice (toVec _ dk.val hdl) (384 * k ps) (384 * k ps + 32) := by
      rw [slice_toVec]
      exact toVec_congr _ _ _ _ _ (by rw [Std.Array.from_val, hekv])
    step with (decoded_new_spec hv h ps P hP (Std.Array.from (n := ekU ps) ek.val hekl')).2
      (by rw [hE]; exact hn)

/-- `DecapKey::decode` with its decoded form splits `dk` into its fields,
and decodes its encapsulation key when `SampleNTT` finishes on each of
the matrix's inputs, diverging without failing or panicking otherwise. -/
theorem decode_spec (hv : Simd) (h : RunsSha3) (ps : ParameterSet) {X : Type}
    (P : Params ps X) (hP : IsSet ps P) (dk : DkBytes ps) :
    ((∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice (slice (toVec _ dk.val (dk_length ps dk)) (384 * k ps) (384 * k ps + 32)) (384 * k ps) 32 ‖
          #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      mid.mlkem.DecapKey.decode P dk true ⦃ r =>
        dkBytes ps r.1.dk_pke r.2.bytes r.2.h_ek r.1.z = toVec _ dk.val (dk_length ps dk) ∧
          toVec _ r.2.bytes.val (ek_length ps r.2.bytes) =
            slice (toVec _ dk.val (dk_length ps dk)) (384 * k ps) (384 * k ps + 32) ∧
          toVec 32 r.2.h_ek.val r.2.h_ek.property =
            slice (toVec _ dk.val (dk_length ps dk)) (768 * k ps + 32) 32 ∧
          r.2.hashed = true ∧
          ∃ D, r.2.decoded = some D ∧
            EkDecoded ps D (slice (toVec _ dk.val (dk_length ps dk)) (384 * k ps) (384 * k ps + 32)) ⦄) ∧
    (¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice (slice (toVec _ dk.val (dk_length ps dk)) (384 * k ps) (384 * k ps + 32)) (384 * k ps) 32 ‖
          #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      mid.mlkem.DecapKey.decode P dk true ⦃ _ => False ⦄div) :=
  ⟨fun hH => WP.spec_mono ((decode_any_spec hv h ps P hP dk true).1 (fun _ => hH)) fun _ hk => hk,
   (decode_any_spec hv h ps P hP dk true).2 rfl⟩

end MlKemDecapKey

end rind.x86_64
