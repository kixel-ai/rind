import Rind.X86_64.XWingModel
import Rind.X86_64.X25519
import Rind.X86_64.Ed25519
import Rind.X86_64.MlKemCbd
import Rind.XWing
open Aeneas Aeneas.Std Result rind.spec Spec Spec.MLKEM rind.spec.xwing
open scoped Spec.Notations

/-!
# X-Wing's composition

draft-connolly-cfrg-xwing-kem's key generation, encapsulation, and
decapsulation (`Rind.XWing`) of `mid::xwing` and `high::kem`'s `impl
Algorithm for XWing`, as `Rind.X86_64.XWingModel` models them, over the
translated X25519, SHA-3, and random-source calls and ML-KEM-768's
operations, `M`.

ML-KEM-768 enters as contracts in FIPS 203's terms, theorem parameters
rather than axioms, that each target's ML-KEM proofs discharge: `DkHolds dk
ek D`, that its key holds the key pair `(ek, D)`; `EkHolds ek E`, that its
encapsulation key holds `E`; `CtHolds c C`, that its ciphertext holds `C`; and
the `*Holds` definitions below, what each operation returns. The contracts
that depend on their input, key generation's, parsing's, and encapsulation's,
are taken only at the inputs X-Wing passes, so a caller can carry ML-KEM's
own hypotheses for those inputs, such as its sampling's `Halts`.

X25519 is `cpuX25519 o`, the X25519 the CPU runs where `CurveIfma o`, and the
peer-share ladder needs `CurveIfmaLadder o`; SHA-3's sponge needs
`RunsSha3`; and the entry guards and the random source need `Runs`.
`admin/prove` writes the aarch64 proof from this file by renaming the target.
-/

namespace rind.x86_64

namespace XWing

open MlKemCoding (toVec)
open MlKemCbd (shake256_congr toVec_toList)

variable {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma} (M : mid.xwing.MlKem768)

/-! ## Bytes -/

/-- An array's bytes as SymCrypt's byte string. -/
abbrev arr {n : Usize} (a : Std.Array U8 n) : 𝔹 n.val := toVec n.val a.val a.length_eq

theorem arr_toList {n : Usize} (a : Std.Array U8 n) : (arr a).toList = bv a.val :=
  toVec_toList _ _ _

theorem vec_eq {n : ℕ} (a b : 𝔹 n) (h : a.toList = b.toList) : a = b := Vector.toList_inj.mp h

theorem slice_toList {n : ℕ} (v : 𝔹 n) (off len : ℕ) (h : off + len ≤ n) :
    (slice v off len h).toList = (v.toList.drop off).take len := by
  apply List.ext_getElem
  · simp only [Vector.length_toList, List.length_take, List.length_drop]; omega
  · intro i h1 h2
    simp [slice, Vector.getElem_toList]

theorem append_toList {m n : ℕ} (a : 𝔹 m) (b : 𝔹 n) : (a ‖ b).toList = a.toList ++ b.toList :=
  Vector.toList_append

theorem bv_length (l : List U8) : (bv l).length = l.length := by simp [bv]

theorem bv_append (a b : List U8) : bv (a ++ b) = bv a ++ bv b := by simp [bv]

theorem bv_take (l : List U8) (n : ℕ) : bv (l.take n) = (bv l).take n := by simp [bv, List.map_take]

theorem bv_drop (l : List U8) (n : ℕ) : bv (l.drop n) = (bv l).drop n := by simp [bv, List.map_drop]

theorem numLE_toVec (n : ℕ) (l : List U8) (h : l.length = n) : numLE (toVec n l h) = leNat l := by
  simp only [numLE, toVec_toList, bv, leNat, List.map_map]
  rfl

theorem numLE_arr {n : Usize} (a : Std.Array U8 n) : numLE (arr a) = leNat a.val := numLE_toVec _ _ _

theorem bytesLE_toList (n x : ℕ) : (bytesLE n x).toList = bv (leBytesOf n x) := by
  simp only [bytesLE, Vector.toList_ofFn, leBytesOf, bv, List.map_map]
  rw [List.ofFn_eq_map, ← map_val_finRange, List.map_map]
  rfl

/-- 32 bytes are the little-endian bytes of the number they encode. -/
theorem bytesLE_leNat (l : List U8) (h : l.length = 32) : bytesLE 32 (leNat l) = toVec 32 l h := by
  apply vec_eq
  rw [bytesLE_toList, toVec_toList, ← h, leBytesOf_leNat]

theorem numLE_base : numLE base = 9 := by decide

/-- X25519's output, as RFC 7748's 32 bytes. -/
theorem x25519_bytes (X : ℕ → ℕ → ℕ) (s : Std.Array U8 32#usize) (k u : 𝔹 32)
    (hs : leNat s.val = X (numLE k) (numLE u)) : arr s = x25519 X k u := by
  rw [x25519, ← hs, bytesLE_leNat _ (by simp)]; rfl

/-! ## The combiner -/

theorem sha3_256_congr {n n' : ℕ} (B : 𝔹 n) (C : 𝔹 n') (h : B.toList = C.toList) :
    Spec.SHA3.sha3_256 B = Spec.SHA3.sha3_256 C := by
  have hn : n = n' := by rw [← B.length_toList, ← C.length_toList, h]
  subst hn
  rw [Vector.toList_inj.mp h]

theorem label_eq : bv mid.xwing.LABEL.val = label.toList := by
  simp [mid.xwing.LABEL, label, bv, Std.Array.make]

/-- `combiner` hashes exactly `ss_M ‖ ss_X ‖ ct_X ‖ pk_X ‖ XWingLabel` with
SHA3-256: the draft's `Combiner`. -/
@[step]
theorem combiner_spec (h : RunsSha3) (ss_m ss_x ct_x pk_x : Std.Array U8 32#usize) :
    mid.xwing.combiner ss_m ss_x ct_x pk_x ⦃ s =>
      arr (n := 32#usize) s = combiner (arr ss_m) (arr ss_x) (arr ct_x) (arr pk_x) ⦄ := by
  unfold mid.xwing.combiner
  have hR : 0 < (136#usize).val ∧ (136#usize).val ≤ 200 := by decide
  step with sha3ctx_new_spec 136#usize 32#usize (by decide) (by decide) as ⟨c0, h0⟩
  simp only [lift, bind_ok]
  step with sha3ctx_update_spec h hR c0 _ h0 as ⟨c1, h1⟩
  step with sha3ctx_update_spec h hR c1 _ h1 as ⟨c2, h2⟩
  step with sha3ctx_update_spec h hR c2 _ h2 as ⟨c3, h3⟩
  step with sha3ctx_update_spec h hR c3 _ h3 as ⟨c4, h4⟩
  step with sha3ctx_update_spec h hR c4 _ h4 as ⟨c5, h5⟩
  have hR' : 8 ≤ (136#usize).val ∧ (136#usize).val < 200 ∧ (136#usize).val % 8 = 0 := by decide
  step with sha3ctx_finish_spec h hR' c5 _ h5 as ⟨d, hd⟩
  apply vec_eq
  rw [arr_toList, hd, combiner,
    sha3_256_congr _ (toB (bv (ss_m.val ++ ss_x.val ++ ct_x.val ++ pk_x.val) ++ label.toList))
      (by simp only [append_toList, arr_toList, toB, bv_append, List.append_assoc,
        Vector.toList_mk, List.toList_toArray])]
  erw [← sha3_256_eq]
  simp only [rind.spec.sha3_256, Std.Array.val_to_slice, List.nil_append, bv_append, label_eq,
    List.append_assoc]

/-! ## SHAKE256's expansion of the seed -/

/-- The sponge `from_seed` runs draws `expanded(sk)`, SHAKE256's 96 bytes. -/
theorem expand_spec (h : RunsSha3) (seed : Std.Array U8 32#usize) :
    (do
      let shake ← mid.sha3.Sponge.new 136#usize 31#u8
      let shake ← mid.sha3.Sponge.absorb shake (Std.Array.to_slice seed)
      let squeezing ← mid.sha3.Sponge.finish shake
      let (out, back) ← lift (Std.Array.to_slice_mut (Std.Array.repeat 96#usize 0#u8))
      let (_, out) ← mid.sha3.SqueezingSponge.squeeze squeezing out
      ok (back out)) ⦃ e => arr e = expanded (arr seed) ⦄ := by
  have hR : 0 < (136#usize).val ∧ (136#usize).val ≤ 200 := by decide
  step with sponge_new_spec 136#usize (by decide) 31#u8 as ⟨sp, hsp⟩
  step with sponge_absorb_spec h hR sp [] hsp _ as ⟨sp1, hsp1⟩
  unfold mid.sha3.Sponge.finish
  step with padded_state_spec (by decide) sp1 _ hsp1 as ⟨a, ha⟩
  simp only [mid.sha3.SqueezingSponge.new, bind_ok]
  step with Std.Array.to_slice_mut_spec (Std.Array.repeat 96#usize 0#u8) as ⟨sl, back, hsl, hback⟩
  step with squeeze_spec h hR { s := a } sl as ⟨ss, out, hol, hout, _⟩
  have hsll : sl.length = 96 := by simp [Slice.length, hsl]
  have hl : out.val.length = (96#usize).val := by
    simp only [Slice.length] at hol hsll; rw [hol, hsll]; rfl
  apply vec_eq
  have hs := shake256_eq (bv seed.val) 96
  rw [arr_toList, hback, Std.Array.from_slice_val _ _ hl, hout, hsll, ha, expanded,
    shake256_congr (arr seed) (toB (bv seed.val)) (by simp [arr_toList, toB])]
  erw [← hs]
  simp only [Std.Array.val_to_slice, List.nil_append, shake256, sponge]
  rfl
