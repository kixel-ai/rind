module

public import VerifiedGarbage.Proof.Fe58.AArch64.Steps
public import VerifiedGarbage.Proof.Weierstrass.OddWin
import VerifiedGarbage.Proof.Weierstrass.WinJacMath
import VerifiedGarbage.Proof.Framework.AArch64.LaneRestore
import VerifiedGarbage.Proof.Framework.AArch64.Simd64
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit

/-!
# P-521's scalar multiplication in nine limbs of 58 bits (AArch64)

`Impl/Fe58/AArch64/P521.lean`: the conversions, the table of odd multiples, and the loop.
-/

-- separate module: the loop's proofs, which a change to the function's literal or its checks does not rebuild
@[expose] public section

namespace VG.Proof.Fe58.AArch64

open VG VG.AArch64 VG.Impl.Fe58.AArch64

variable {b : Area}

/-- What code leaves as it was: all but the registers `rs` and `vs` and the words `W`. -/
structure Kv (rs : List Reg) (vs : List VReg) (W : Nat → Prop) (m m' : M) : Prop where
  g : ∀ r, r ∉ rs → m'.g r = m.g r
  v : ∀ r, r ∉ vs → m'.v r = m.v r
  w : ∀ i, ¬ W i → m'.w i = m.w i

theorem Kp.kv {rs : List Reg} {W : Nat → Prop} {m m' : M} (h : Kp rs W m m') (vs : List VReg) : Kv rs vs W m m' := ⟨h.g, fun r _ => by rw [h.v], h.w⟩
theorem Kv.refl (rs : List Reg) (vs : List VReg) (W : Nat → Prop) (m : M) : Kv rs vs W m m := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
theorem Kv.trans {rs rs' : List Reg} {vs vs' : List VReg} {W W' : Nat → Prop} {m m' m'' : M} (h : Kv rs vs W m m') (k : Kv rs' vs' W' m' m'')
    (hr : ∀ r ∈ rs', r ∈ rs) (hv : ∀ r ∈ vs', r ∈ vs) (hW : ∀ i, W' i → W i) : Kv rs vs W m m'' :=
  ⟨fun r h' => (k.g r fun c => h' (hr r c)).trans (h.g r h'), fun r h' => (k.v r fun c => h' (hv r c)).trans (h.v r h'),
    fun i hi => (k.w i fun c => hi (hW i c)).trans (h.w i hi)⟩

theorem Kp.tr {rs rs' : List Reg} {W : Nat → Prop} {m m' m'' : M} (h : Kp rs nW m m') (k : Kp rs' W m' m'') (hr : ∀ r ∈ rs', r ∈ rs) : Kp rs W m m'' :=
  (h.mono (W' := W) (fun _ h => h) fun _ h => absurd h id).trans k hr fun _ h => h

/-- Pieces of code, one for each index. -/
theorem T.each {code : Nat → List Instr} (I : Nat → M → Prop) {n : Nat} (h : ∀ i < n, ∀ m, I i m → T b (.block (code i)) m (I (i + 1))) {m : M} (h0 : I 0 m) :
    T b (.block ((List.range n).flatMap code)) m (I n) := by
  induction n with
  | zero => exact T.nil h0
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    refine T.app (T.mono (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) fun m' h' => ?_)
    rw [List.flatMap_singleton]
    exact h n (Nat.lt_succ_self n) m' h'

/-! ## Between words and limbs -/

/-- The number in nine words. -/
def wnum (f : Nat → Nat) : Nat := sumN (fun i => f i * (2 ^ 64) ^ i) 9

theorem wnum_congr {f g : Nat → Nat} (h : ∀ i < 9, f i = g i) : wnum f = wnum g := by
  simp only [wnum, sumN, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide), h 8 (by decide)]

/-- The place in a word where limb `i` starts. -/
def shf (i : Nat) : Nat := if i = 8 then 7 else 55 - 6 * i

/-- The limbs of a number in Montgomery's form. -/
def limW (w : Nat → Nat) (i : Nat) : Nat :=
  w i / 2 ^ shf i + if i = 8 then 4 * (w 0 % 2 ^ 55) else 2 ^ (64 - shf i) * (w (i + 1) % 2 ^ (shf i - 6))

theorem limW_num (w : Nat → Nat) : num (limW w) * 2 ^ 55 + w 0 % 2 ^ 55 = wnum w + w 0 % 2 ^ 55 * ((2 ^ 64) ^ 8 * 2 ^ 9) := by
  simp only [num, wnum, sumN, limW, shf, Nat.reduceEqDiff, ite_true, ite_false, Nat.reduceMul, Nat.reduceSub, Nat.reducePow, Nat.reduceAdd]
  omega

theorem limW_lt {w : Nat → Nat} (h : ∀ i < 9, w i < 2 ^ 64) : ∀ i < 9, limW w i < 2 ^ 59 := by
  intro i hi
  have h1 := h i hi
  unfold limW shf
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceEqDiff, ite_true, ite_false, Nat.reduceMul, Nat.reduceSub, Nat.reducePow] at h1 ⊢ <;> omega

theorem extr_msk {x y k : BitVec 64} (hk : k.toNat = 2 ^ 58 - 1) {s : Nat} (hs : 6 ≤ s ∧ s < 64) :
    ((x ++ y).extractLsb' s 64 &&& k).toNat = y.toNat / 2 ^ s + 2 ^ (64 - s) * (x.toNat % 2 ^ (s - 6)) := by
  rw [and_msk hk, BitVec.extractLsb'_toNat, BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt y.isLt, Nat.shiftRight_eq_div_pow,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 58 ≤ 64)), show 2 ^ 64 * x.toNat = 2 ^ s * (2 ^ (64 - s) * x.toNat) by
      rw [← Nat.mul_assoc, ← Nat.pow_add, show s + (64 - s) = 64 by omega], Nat.mul_add_div (Nat.two_pow_pos s), show 58 = 64 - s + (s - 6) by omega, Nat.pow_add, Nat.mod_mul]
  have hl : y.toNat / 2 ^ s < 2 ^ (64 - s) := Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add, show s + (64 - s) = 64 by omega]; exact y.isLt)
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hl, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hl, Nat.add_zero]

theorem A_ne {i j : Nat} (hi : i < 9) (hj : j < 9) (h : i ≠ j) : A i ≠ A j := xA.inj i hi j hj h

theorem limbsA_ok {m : M} {w : Nat → Nat} (hw : ∀ i < 9, (m.g (A i)).toNat = w i) (hM : (m.g MK).toNat = 2 ^ 58 - 1) :
    T b (.block limbsA) m fun m' => (∀ i < 9, (m'.g (A i)).toNat = limW w i) ∧ Kp (frmR A) nW m m' := by
  unfold limbsA
  rw [List.append_assoc]
  refine T.app (T.run rfl ?_)
  have e0 : 4 * (w 0 % 2 ^ 55) = (m.g (A 0) <<< 9 >>> 7).toNat := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, hw 0 (by decide)]
    omega
  refine T.app (T.mono (T.each (fun i m' => (∀ j < 9, (m'.g (A j)).toNat = if j < i then limW w j else w j) ∧ (m'.g T0).toNat = 4 * (w 0 % 2 ^ 55) ∧ Kp (frmR A) nW m m')
    (fun i hi m2 ⟨a2, t2, k2⟩ => ?_) ⟨fun j hj => ?_, e0.symm, (kp_set2 ..).mono (by decide) fun _ h => h⟩) fun m2 ⟨a2, t2, k2⟩ => ?_)
  · have e1 := a2 i (by omega)
    have e2 := a2 (i + 1) (by omega)
    rw [ite_eq_right (by omega)] at e1 e2
    have hMK : MK ≠ A i := fun e => xA.ne i (by omega) (by rw [← e]; simp)
    refine T.run (m' := (m2.set (A i) ((m2.g (A (i + 1)) ++ m2.g (A i)).extractLsb' (55 - 6 * i) 64)).set (A i) ((m2.g (A (i + 1)) ++ m2.g (A i)).extractLsb' (55 - 6 * i) 64 &&& m2.g MK)) ?_
      ⟨fun j hj => ?_, ?_, ?_⟩
    · simp only [run, ex, show 55 - 6 * i < 64 by omega, ite_true, Option.bind_some, M.set, hMK, ite_false]
    · simp only [M.set]
      by_cases hji : j = i
      · subst hji
        rw [ite_eq_left rfl, ite_eq_left (Nat.lt_succ_self j), extr_msk (by rw [k2.g _ (by decide), hM]) (by omega), e1, e2, limW, shf, ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_right (A_ne hj (by omega) hji), ite_eq_right (A_ne hj (by omega) hji), a2 j hj]
        exact ite_congr (propext ⟨fun h => by omega, fun h => by omega⟩) (fun _ => rfl) fun _ => rfl
    · have : T0 ≠ A i := fun e => xA.ne i (by omega) (by rw [← e]; simp)
      simp only [M.set, this, ite_false, t2]
    · have hm := mem_frmR (X := A) (i := i) (by omega)
      exact k2.trans (kp_set2 ..) (fun r hr => List.mem_singleton.mp hr ▸ hm) fun _ h => h
  · show ((if A j = T0 then _ else if A j = T0 then _ else m.g (A j)) : BitVec 64).toNat = _
    have : A j ≠ T0 := fun e => xA.ne j hj (by rw [e]; simp)
    rw [ite_eq_right this, ite_eq_right this, hw j hj, ite_eq_right (Nat.not_lt_zero j)]
  · have e1 := a2 8 (by decide)
    refine T.run rfl ⟨fun i hi => ?_, k2.trans (kp_set2 ..) (by decide) fun _ h => h⟩
    by_cases hi8 : i = 8
    · subst hi8
      show (m2.g (A 8) >>> 7 + m2.g T0).toNat = _
      have : w 8 < 2 ^ 64 := hw 8 (by decide) ▸ (m.g (A 8)).isLt
      rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, e1, t2]
      simp only [limW, shf, ite_true, Nat.lt_irrefl, ite_false]
      omega
    · have : A i ≠ A 8 := A_ne hi (by decide) hi8
      simp only [M.set, this, ite_false, a2 i hi]
      exact ite_eq_left (by omega)

theorem limbs_ok {m : M} (h0 : m.g .x0 = b.base) (hM : (m.g MK).toNat = 2 ^ 58 - 1) {n o : Nat} (hn : n < 56) (ho : o < 56) :
    T b (.block (limbs n o)) m fun m' => (∀ i < 9, m'.sl o i = limW (m.sl n) i) ∧ Kp (frmR A) (fun j => 9 * o ≤ j ∧ j < 9 * o + 9) m m' := by
  unfold limbs
  rw [List.append_assoc]
  refine T.app (T.mono (lod_ok xA h0 hn) fun m1 ⟨a1, k1⟩ => T.app (T.mono (limbsA_ok (fun i hi => congrArg BitVec.toNat (a1 i hi)) ((congrArg BitVec.toNat (k1.g _ (by decide))).trans hM)) fun m2 ⟨a2, k2⟩ => ?_))
  have k := k1.trans k2 (fun _ h => h) fun _ h => h
  exact T.mono (sto_ok ((k.g _ (by decide)).trans h0) ho) fun m3 ⟨a3, k3⟩ => ⟨fun i hi => (congrArg BitVec.toNat (a3 i hi)).trans (a2 i hi), k.tr k3 (by decide)⟩

/-! ## Two numbers below the prime -/

/-- The value of a piece of a word. -/
def Sh.val (l : Nat → Nat) : Sh → Nat
  | .l i k => 2 ^ k * (l i % 2 ^ (64 - k))
  | .r i k => l i / 2 ^ k
  | .low => l 8 % 4 * 2 ^ 7

def okSh : Sh → Bool
  | .l i k | .r i k => i < 9 && k < 64
  | .low => true

theorem sh_ok {m : M} {s : Sh} (hs : okSh s = true) :
    T b (.block s.op) m fun m' => (m'.g T0).toNat = VG.Proof.Fe58.AArch64.Sh.val (fun i => (m.g (A i)).toNat) s ∧ Kp [T0] nW m m' := by
  cases s with
  | l i k =>
    simp only [okSh, Bool.and_eq_true, decide_eq_true_eq] at hs
    refine T.run (m' := m.set T0 (m.g (A i) <<< k)) (by simp only [Sh.op, run, ex, hs.2, ite_true, Option.bind_some]) ⟨?_, kp_set _ _ _⟩
    simp only [M.set, ite_true, Sh.val]
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm, show 2 ^ 64 = 2 ^ k * 2 ^ (64 - k) by rw [← Nat.pow_add]; congr 1; omega, Nat.mul_mod_mul_left]
  | r i k =>
    simp only [okSh, Bool.and_eq_true, decide_eq_true_eq] at hs
    refine T.run (m' := m.set T0 (m.g (A i) >>> k)) (by simp only [Sh.op, run, ex, hs.2, ite_true, Option.bind_some]) ⟨?_, kp_set _ _ _⟩
    simp only [M.set, ite_true, Sh.val]
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  | low =>
    refine T.run rfl ⟨?_, kp_set2 ..⟩
    show (m.g (A 8) <<< 62 >>> 55).toNat = (m.g (A 8)).toNat % 4 * 2 ^ 7
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    omega

/-- Word `i` of the two numbers for the limbs `l`. -/
def wdV (l : Nat → Nat) (i : Nat) : Nat := VG.Proof.Fe58.AArch64.Sh.val l (packs.getD i .low)

theorem sh_congr {l l' : Nat → Nat} (h : ∀ i < 9, l i = l' i) {s : Sh} (hs : okSh s = true) :
    VG.Proof.Fe58.AArch64.Sh.val l s = VG.Proof.Fe58.AArch64.Sh.val l' s := by
  cases s <;> simp only [okSh, Bool.and_eq_true, decide_eq_true_eq] at hs <;> simp only [Sh.val]
  · rw [h _ hs.1]
  · rw [h _ hs.1]
  · rw [h 8 (by decide)]

theorem words_ok {m : M} (h0 : m.g .x0 = b.base) {n o : Nat} (hn : n < 56) (ho : o + 1 < 56) :
    T b (.block (words n o)) m fun m' => (∀ i < 18, m'.l (9 * o) i = wdV (m.sl n) i) ∧ Kp (frmR A) (fun j => 9 * o ≤ j ∧ j < 9 * o + 18) m m' := by
  unfold words
  rw [List.append_assoc]
  refine T.app (T.mono (lod_ok xA h0 hn) fun m1 ⟨a1, k1⟩ => T.cons (slp_ok ((k1.g _ (by decide)).trans h0) (by omega)) ?_)
  refine T.mono (T.each (fun i m' => (∀ j < i, m'.l (9 * o) j = wdV (m.sl n) j) ∧ m'.g OP = b.base + BitVec.ofNat 64 (8 * (9 * o)) ∧ (∀ j < 9, (m'.g (A j)).toNat = m.sl n j) ∧
    Kp (frmR A) (fun j => 9 * o ≤ j ∧ j < 9 * o + 18) m m') (fun i hi m2 ⟨w2, o2, a2, k2⟩ => ?_) ⟨fun _ h => absurd h (Nat.not_lt_zero _), ?_, fun j hj => ?_, ?_⟩) fun m2 ⟨w2, _, _, k2⟩ => ⟨w2, k2⟩
  · refine T.app (T.mono (sh_ok ((by decide : ∀ i < 18, okSh (packs.getD i .low) = true) i hi)) fun m3 ⟨t3, k3⟩ => ?_)
    refine T.run (m' := m3.put (9 * o + i) (m3.g T0)) ?_ ⟨fun j hj => ?_, (k3.g _ (by decide)).trans o2, fun j hj => ?_, ?_⟩
    · simp only [run, ex, ix_atA ((k3.g _ (by decide)).trans o2) i rfl (by omega), Option.map_some, Option.bind_some]
    · by_cases hji : j = i
      · subst hji
        show (if 9 * o + j = 9 * o + j then m3.g T0 else _ : BitVec 64).toNat = _
        rw [ite_eq_left rfl, t3, show (fun i => (m2.g (A i)).toNat) = _ from rfl]
        exact sh_congr (fun i hi => a2 i hi) ((by decide : ∀ i < 18, okSh (packs.getD i .low) = true) j hi)
      · show (if 9 * o + j = 9 * o + i then m3.g T0 else m3.w (9 * o + j) : BitVec 64).toNat = _
        rw [ite_eq_right (by omega), k3.w _ id]
        exact w2 j (by omega)
    · exact (congrArg BitVec.toNat (k3.g _ fun h => xA.ne j hj (by rw [List.mem_singleton.mp h]; simp))).trans (a2 j hj)
    · refine k2.trans (k3.tr (W := fun j => j = 9 * o + i) ⟨fun _ _ => rfl, rfl, fun j hj => ite_eq_right hj⟩ (rs' := []) (by simp)) (by decide) fun j hj => by omega
  · simp only [M.set, ite_true]
  · exact (congrArg BitVec.toNat (((kp_set _ _ _).g _ fun h => xA.ne j hj (by rw [List.mem_singleton.mp h]; simp)).trans (a1 j hj)))
  · exact k1.tr ((kp_set _ _ _).mono (fun _ h => h) fun _ h => absurd h id) (by decide)

/-- The two numbers: below the prime, and their sum is the element in Montgomery's form. -/
theorem wdV_num {l : Nat → Nat} (h : ∀ i < 9, l i < 2 ^ 59) :
    wnum (wdV l) + 1 < (2 ^ 64) ^ 8 * 2 ^ 9 ∧ wnum (fun i => wdV l (9 + i)) + 1 < (2 ^ 64) ^ 8 * 2 ^ 9 ∧
      wnum (wdV l) + wnum (fun i => wdV l (9 + i)) + l 8 / 4 * ((2 ^ 64) ^ 8 * 2 ^ 9) = num l * 2 ^ 55 + l 8 / 4 := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide); have h4 := h 4 (by decide)
  have h5 := h 5 (by decide); have h6 := h 6 (by decide); have h7 := h 7 (by decide); have h8 := h 8 (by decide)
  simp only [num, wnum, sumN, wdV, packs, Sh.val, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceMul, Nat.reduceSub, Nat.reducePow, Nat.reduceAdd]
  refine ⟨?_, ?_, ?_⟩
  · omega
  · omega
  · omega

/-! ## The curve's field -/

open Spec.Weierstrass VG.Proof.Weierstrass

/-- What the proofs need of P-521. -/
structure Crv (C : Curve) : Prop where
  law : Law C
  ord : PrimeOrder C
  am3 : AM3 C
  z : 2 * C.p + 2 = (2 ^ 58) ^ 9
  p : C.p + 1 = (2 ^ 64) ^ 8 * 2 ^ 9
  n : 34 ≤ C.n
  n1 : 128 ≤ C.n
  n2 : C.n % 2 = 1
  n3 : C.n % 32 < 17
  n5 : C.n % 64 < 33
  n4 : C.n < (2 ^ 64) ^ 8 * 2 ^ 9
  n9 : 256 ≤ C.n

variable {C : Curve}

/-- The code's fixed registers. -/
structure Cx (b : Area) (m : M) : Prop where
  x0 : m.g .x0 = b.base
  msk : (m.g MK).toNat = 2 ^ 58 - 1

theorem Cx.kv {m m' : M} (h : Cx b m) {rs : List Reg} {vs : List VReg} {W : Nat → Prop} (k : Kv rs vs W m m') (h0 : Reg.x0 ∉ rs) (h1 : MK ∉ rs) : Cx b m' :=
  ⟨(k.g _ h0).trans h.x0, (congrArg _ (k.g _ h1)).trans h.msk⟩
theorem Cx.kp {m m' : M} (h : Cx b m) {rs : List Reg} {W : Nat → Prop} (k : Kp rs W m m') (h0 : Reg.x0 ∉ rs) (h1 : MK ∉ rs) : Cx b m' := h.kv (k.kv []) h0 h1

/-- Slot `n` of `m'` is slot `o` of `m`. -/
def Sm (m' : M) (n : Nat) (m : M) (o : Nat) : Prop := ∀ i < 9, m'.w (9 * n + i) = m.w (9 * o + i)

theorem Sm.ev {m m' : M} {n o : Nat} (h : Sm m' n m o) : ev C.p m' n = ev C.p m o := congrArg (Fin.ofNat C.p) (num_congr fun i hi => congrArg BitVec.toNat (h i hi))
theorem Sm.wv {m m' : M} {n o : Nat} (h : Sm m' n m o) : Fin.ofNat C.p (wnum (m'.sl n)) = Fin.ofNat C.p (wnum (m.sl o)) :=
  congrArg (Fin.ofNat C.p) (wnum_congr fun i hi => congrArg BitVec.toNat (h i hi))
theorem Sm.lt {m m' : M} {n o B : Nat} (h : Sm m' n m o) (k : ∀ i < 9, m.sl o i < B) : ∀ i < 9, m'.sl n i < B := fun i hi => by
  rw [show m'.sl n i = m.sl o i from congrArg BitVec.toNat (h i hi)]; exact k i hi
theorem Sm.trans {m m' m'' : M} {n o q : Nat} (k : Sm m'' q m' n) (h : Sm m' n m o) : Sm m'' q m o := fun i hi => (k i hi).trans (h i hi)
theorem Kv.sm {m m' : M} {rs : List Reg} {vs : List VReg} {W : Nat → Prop} (k : Kv rs vs W m m') {n : Nat} (h : ∀ i < 9, ¬ W (9 * n + i)) : Sm m' n m n := fun i hi => k.w _ (h i hi)
theorem Kp.sm {m m' : M} {rs : List Reg} {W : Nat → Prop} (k : Kp rs W m m') {n : Nat} (h : ∀ i < 9, ¬ W (9 * n + i)) : Sm m' n m n := fun i hi => k.w _ (h i hi)

abbrev slW (o : Nat) : Nat → Prop := fun j => 9 * o ≤ j ∧ j < 9 * o + 9

theorem cp_ok {m : M} (h0 : m.g .x0 = b.base) {n o : Nat} (hn : n < 56) (ho : o < 56) :
    T b (.block (cp n o)) m fun m' => Sm m' o m n ∧ Kp (frmR A) (slW o) m m' :=
  T.app (T.mono (lod_ok xA h0 hn) fun _ ⟨a1, k1⟩ => T.mono (sto_ok ((k1.g _ (by decide)).trans h0) ho) fun _ ⟨a2, k2⟩ =>
    ⟨fun i hi => (a2 i hi).trans (a1 i hi), k1.tr k2 (by decide)⟩)

theorem cpT_ok {m : M} (h0 : m.g .x0 = b.base) {n u c : Nat} (hT : m.g T1 = b.base + BitVec.ofNat 64 (8 * (9 * u))) (hn : n < 56) (hu : 9 * (u + c) + 9 ≤ b.n ∧ c < 3) :
    T b (.block (toT n c)) m fun m' => Sm m' (u + c) m n ∧ Kp (frmR A) (slW (u + c)) m m' :=
  T.app (T.mono (lod_ok xA h0 hn) fun _ ⟨a1, k1⟩ => T.mono (st9_ok (u := 9 * u) (k := 9 * c) ((k1.g _ (by decide)).trans hT) (by omega) (by omega)) fun _ ⟨a2, k2⟩ =>
    ⟨fun i hi => by rw [show 9 * (u + c) + i = 9 * u + 9 * c + i by omega]; exact (a2 i hi).trans (a1 i hi),
      k1.tr (k2.mono (W' := slW (u + c)) (fun _ h => h) fun j hj => by omega) (by simp)⟩)

/-- A slot from where `T1` is. -/
theorem ldT_ok {m : M} (h0 : m.g .x0 = b.base) {n u c : Nat} (hT : m.g T1 = b.base + BitVec.ofNat 64 (8 * (9 * u))) (hn : n < 56) (hu : 9 * (u + c) + 9 ≤ b.n ∧ c < 3) :
    T b (.block (ofT c n)) m fun m' => Sm m' n m (u + c) ∧ Kp (frmR A) (slW n) m m' :=
  T.app (T.mono (ld9_ok (u := 9 * u) (k := 9 * c) xA.inj (by decide) hT (by omega) (by omega)) fun _ ⟨a1, k1⟩ => T.mono (sto_ok ((k1.g _ (by decide)).trans h0) hn) fun _ ⟨a2, k2⟩ =>
    ⟨fun i hi => by rw [a2 i hi, a1 i hi]; congr 1; omega, (k1.mono (rs' := frmR A) (by decide) fun _ h => h).tr k2 (by decide)⟩)

/-! ## The count -/

/-- Lane `i` of `v30`. -/
def M.ln (m : M) (i : Nat) : BitVec 64 := (m.v .v30).extractLsb' (64 * i) 64

/-- Lane 0 of `v26`: the count of a table's sums. -/
def M.lw (m : M) : BitVec 64 := (m.v .v26).extractLsb' (64 * 0) 64

theorem ins_ex {m : M} {d : VReg} {i : Nat} {r : Reg} (hi : i < 2) : ex b (.vop (.ins .d2 d i r)) m = some (m.setV d (setLane (m.v d) 64 i (m.g r))) := by
  simp only [ex, VOp.eval, hi, ite_true, Option.map_some, M.st]

theorem kv_setV (m : M) (d : VReg) (x : BitVec 128) : Kv [] [d] nW m (m.setV d x) :=
  ⟨fun _ _ => rfl, fun _ hr => ite_eq_right fun e => hr (List.mem_singleton.mpr e), fun _ _ => rfl⟩

theorem ln_set (m : M) {i j : Nat} (hi : i < 2) (hj : j < 2) (x : BitVec 64) : (m.setV .v30 (setLane (m.v .v30) 64 i x)).ln j = if i = j then x else m.ln j := by
  simp only [M.ln, M.setV, ite_true, extract_setLane64 _ _ hi hj]

theorem cnt_ok (m : M) {n : Nat} (hn : n < 2 ^ 16) :
    T b (.block (cnt n)) m fun m' => m'.ln 0 = BitVec.ofNat 64 n ∧ m'.ln 1 = m.ln 1 ∧ Kv [T0] [.v30] nW m m' := by
  refine T.cons rfl (T.cons (ins_ex (by decide)) (T.nil ⟨?_, ?_, ?_⟩))
  · rw [ln_set _ (by decide) (by decide), ite_eq_left rfl]
    simp only [M.set, ite_true]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  · exact ln_set _ (by decide) (by decide) _
  · exact ((kp_set _ _ _).kv [.v30]).trans (kv_setV _ _ _) (by simp) (fun _ h => h) fun _ h => h

theorem next_ok (m : M) {k : Nat} (h : m.ln 0 = BitVec.ofNat 64 (k + 1)) (hk : k < 2 ^ 16) :
    T b (.block next) m fun m' => m'.ln 0 = BitVec.ofNat 64 k ∧ m'.ln 1 = m.ln 1 ∧ (m'.g T0 = 0 ↔ k = 0) ∧ Kv [T0] [.v30] nW m m' := by
  have e : m.ln 0 - 1#64 = BitVec.ofNat 64 k := by
    rw [h]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  refine T.cons (m' := m.set T0 (m.ln 0)) rfl (T.cons (m' := m.set T0 (BitVec.ofNat 64 k)) ?_ (T.cons (ins_ex (by decide)) (T.nil ⟨?_, ?_, ?_, ?_⟩)))
  · simp only [ex, show 1 < 4096 by decide, ite_true, M.set, e, Option.some.injEq, M.mk.injEq, and_true]
    funext _
    split <;> rfl
  · rw [ln_set _ (by decide) (by decide), ite_eq_left rfl]
    simp only [M.set, ite_true]
  · exact ln_set _ (by decide) (by decide) _
  · simp only [M.setV, M.set, ite_true]
    refine ⟨fun h => ?_, fun h => by rw [h]; rfl⟩
    have : k % 2 ^ 64 = 0 := by simpa using congrArg BitVec.toNat h
    omega
  · exact ((kp_set _ _ _).kv [.v30]).trans (kv_setV _ _ _) (by simp) (fun _ h => h) fun _ h => h

theorem lw_set (m : M) (x : BitVec 64) : (m.setV .v26 (setLane (m.v .v26) 64 0 x)).lw = x := by
  simp only [M.lw, M.setV, ite_true]
  exact (extract_setLane64 _ _ (i := 0) (j := 0) (by decide) (by decide)).trans (ite_eq_left rfl)

theorem setL_ok (m : M) {L : Nat} (hL : L < 2 ^ 16) :
    T b (.block (setL L)) m fun m' => m'.lw = BitVec.ofNat 64 L ∧ m'.ln 1 = m.ln 1 ∧ m'.w = m.w ∧ Kv [T0] [.v26] nW m m' := by
  refine T.cons rfl (T.cons (ins_ex (by decide)) (T.nil ⟨?_, ?_, rfl, ?_⟩))
  · rw [lw_set]
    simp only [M.set, ite_true]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  · simp only [M.ln, M.setV, show (VReg.v30 = .v26) = False by decide, ite_false]
    rfl
  · exact ((kp_set _ _ _).kv [.v26]).trans (kv_setV _ _ _) (by simp) (fun _ h => h) fun _ h => h

theorem cntL_ok (m : M) {L : Nat} (hv : m.lw = BitVec.ofNat 64 L) (h1 : 1 ≤ L) (hL : L < 2 ^ 16) :
    T b (.block cntL) m fun m' => m'.ln 0 = BitVec.ofNat 64 (L - 1) ∧ m'.ln 1 = m.ln 1 ∧ Kv [T0] [.v30] nW m m' := by
  have e : m.lw - 1#64 = BitVec.ofNat 64 (L - 1) := by
    rw [hv]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  refine T.cons (m' := m.set T0 m.lw) rfl (T.cons (m' := m.set T0 (BitVec.ofNat 64 (L - 1))) ?_ (T.cons (ins_ex (by decide)) (T.nil ⟨?_, ?_, ?_⟩)))
  · simp only [ex, show 1 < 4096 by decide, ite_true, M.set, e, Option.some.injEq, M.mk.injEq, and_true]
    funext _
    split <;> rfl
  · rw [ln_set _ (by decide) (by decide), ite_eq_left rfl]
    simp only [M.set, ite_true]
  · exact ln_set _ (by decide) (by decide) _
  · exact ((kp_set _ _ _).kv [.v30]).trans (kv_setV _ _ _) (by simp) (fun _ h => h) fun _ h => h

theorem tptr_arith {L k : Nat} (up : Bool) (hL : L ≤ 16) (hk : k ≤ L) :
    1872#64 + (if up then BitVec.ofNat 64 L - BitVec.ofNat 64 k else BitVec.ofNat 64 k) * 216#64 = BitVec.ofNat 64 (8 * (9 * (26 + 3 * (if up then L - k else k)))) := by
  apply BitVec.eq_of_toNat_eq
  cases up <;> simp only [Bool.false_eq_true, ite_true, ite_false, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_sub, BitVec.toNat_ofNat] <;> omega

theorem tptr_ok {m : M} (h0 : m.g .x0 = b.base) (up : Bool) {L k : Nat} (hv : up = true → m.lw = BitVec.ofNat 64 L) (h : m.ln 0 = BitVec.ofNat 64 k)
    (hL : L ≤ 16) (hk : k ≤ L) :
    T b (.block (tptr up)) m fun m' => m'.g T1 = b.base + BitVec.ofNat 64 (8 * (9 * (26 + 3 * (if up then L - k else k)))) ∧ Kp [T0, T1] nW m m' := by
  have kp {m₁ m₂ : M} (k : Kp [T0] nW m₁ m₂) : Kp [T0, T1] nW m₁ m₂ := k.mono (by decide) fun _ h => h
  have kq {m₁ m₂ : M} (k : Kp [T1] nW m₁ m₂) : Kp [T0, T1] nW m₁ m₂ := k.mono (by decide) fun _ h => h
  have tr {m₁ m₂ m₃ : M} (a : Kp [T0, T1] nW m₁ m₂) (c : Kp [T0, T1] nW m₂ m₃) : Kp [T0, T1] nW m₁ m₃ := a.trans c (fun _ h => h) fun _ h => h
  let m₁ := if up then ((m.set T0 (m.ln 0)).set T1 m.lw).set T0 (m.lw - m.ln 0) else m.set T0 (m.ln 0)
  have e1 : m₁.g T0 = if up then BitVec.ofNat 64 L - BitVec.ofNat 64 k else BitVec.ofNat 64 k := by
    cases up
    · simp only [m₁, M.set, ite_true, ite_false, Bool.false_eq_true, h]
    · simp only [m₁, M.set, ite_true, h, hv rfl]
  have k1 : Kp [T0, T1] nW m m₁ := by
    cases up
    · exact kp (kp_set _ _ _)
    · exact tr (tr (kp (kp_set _ _ _)) (kq (kp_set _ _ _))) (kp (kp_set _ _ _))
  have r1 : T b (.block ([.umov .x T0 .v30 0] ++ (if up then [.umov .x T1 .v26 0, .sub .x T0 T1 T0] else []))) m fun m' => m' = m₁ := by
    cases up
    · exact T.run rfl rfl
    · exact T.run (m' := ((m.set T0 (m.ln 0)).set T1 m.lw).set T0 (m.lw - m.ln 0)) rfl rfl
  have r2 : T b (.block [.movz .x T1 216 0, .mul .x T0 T0 T1, .addImm .x T1 .x0 1872, .add .x T1 T1 T0]) m₁ fun m' =>
      m'.g T1 = b.base + BitVec.ofNat 64 (8 * (9 * (26 + 3 * (if up then L - k else k)))) ∧ Kp [T0, T1] nW m m' := by
    refine T.run (m' := (((m₁.set T1 216#64).set T0 (m₁.g T0 * 216#64)).set T1 (m.g .x0 + 1872#64)).set T1 (m.g .x0 + 1872#64 + m₁.g T0 * 216#64)) ?_ ⟨?_, ?_⟩
    · have : m₁.g .x0 = m.g .x0 := k1.g _ (by decide)
      simp only [run, ex, show 1872 < 4096 by decide, ite_true, Option.bind_some, M.set, this]
      rfl
    · show m.g .x0 + 1872#64 + m₁.g T0 * 216#64 = _
      rw [h0, e1, BitVec.add_assoc, tptr_arith up hL hk]
    · exact tr k1 (tr (tr (tr (kq (kp_set _ _ _)) (kp (kp_set _ _ _))) (kq (kp_set _ _ _))) (kq (kp_set _ _ _)))
  exact T.app (T.mono r1 fun _ e => e ▸ r2)

/-! ## Doubling -/

/-- The accumulator's slots. -/
abbrev accV : List Nat := [4, 5, 6]

theorem stepsFn_ok (H : Crv C) {name : String} (ss : List Step) {V : List Nat} {m : M} (c : Cx b m) (hB : Bd V m) (hs : (V.all okN && okSs V ss) = true) :
    T b (stepsFn name ss) m fun m' => Bd (outV V ss) m' ∧ (∀ n ∈ outV V ss, ev C.p m' n = evs (ev C.p m) ss n) ∧ Kv stepR [.v31] stW m m' := by
  refine T.call fun n gn vn wn => ?_
  have cn : Cx b n := ⟨(gn _ (by decide) (by decide) (by decide)).trans c.x0, (congrArg _ (gn _ (by decide) (by decide) (by decide))).trans c.msk⟩
  have en (i : Nat) : Sm n i m i := fun j _ => by rw [wn]
  refine T.seq (T.cons (ins_ex (by decide)) (T.nil ?_))
  have k1 := kv_setV n .v31 (setLane (n.v .v31) 64 0 (n.g .x30))
  generalize hm1 : n.setV .v31 (setLane (n.v .v31) 64 0 (n.g .x30)) = m1 at k1
  have s1 (i : Nat) : Sm m1 i m i := (k1.sm fun _ _ => id).trans (en i)
  refine T.seq (T.mono (steps_ev H.z rfl ss (V := V) (cn.kv k1 (by simp) (by simp)).x0 (cn.kv k1 (by simp) (by simp)).msk (fun i hi => (s1 i).lt (hB i hi)) hs) fun m2 ⟨b2, e2, k2⟩ => ?_)
  refine T.run (m' := m2.set .x30 ((m2.v .v31).extractLsb' 0 64)) rfl ⟨?_, b2, fun i hi => ?_, ?_⟩
  · show (m2.v .v31).extractLsb' (64 * 0) 64 = n.g .x30
    rw [k2.v, ← hm1]
    simp only [M.setV, ite_true]
    exact extract_setLane64 _ _ (by decide) (by decide)
  · rw [← show ev C.p m1 = ev C.p m from funext fun i => (s1 i).ev]
    exact e2 i hi
  · have k0 : Kv stepR [.v31] stW m m1 := ⟨fun r hr => (k1.g r (by simp)).trans (gn r (fun e => hr (by rw [e]; decide)) (fun e => hr (by rw [e]; decide)) fun e => hr (by rw [e]; decide)),
      fun r hr => (k1.v r hr).trans (by rw [vn]), fun i _ => (k1.w i id).trans (by rw [wn])⟩
    exact (k0.trans (k2.kv []) (fun _ h => h) (by simp) fun _ h => h).trans ((kp_set _ _ _).kv []) (by decide) (by simp) fun _ h => absurd h id

theorem dbl1_ok (H : Crv C) {m : M} (c : Cx b m) (hB : Bd accV m) :
    T b dbl1 m fun m' => Bd [4, 5, 6, 8, 10] m' ∧ ((ev C.p m' 4, ev C.p m' 5, ev C.p m' 6) = dblJF (ev C.p m 4) (ev C.p m 5) (ev C.p m 6) ∧ ev C.p m' 8 = ev C.p m 5 * ev C.p m 5 ∧
      ev C.p m' 10 = ev C.p m 4 * ev C.p m 5 * ev C.p m 5 * 4) ∧ Kv stepR [.v31] stW m m' := by
  refine T.mono (stepsFn_ok H dblS c hB (by decide)) fun m2 ⟨b2, e2, k2⟩ => ⟨fun i hi => b2 i ((by decide : ∀ i ∈ [4, 5, 6, 8, 10], i ∈ outV accV dblS) i hi), ⟨?_, ?_, ?_⟩, k2⟩
  all_goals obtain ⟨d1, d2, d3, _⟩ := dblS_ev (ev C.p m)
  · rw [← d1]
    exact congr (congrArg Prod.mk (e2 4 (by decide))) (congr (congrArg Prod.mk (e2 5 (by decide))) (e2 6 (by decide)))
  · exact (e2 8 (by decide)).trans d2
  · exact (e2 10 (by decide)).trans d3

/-! ## The table -/

/-- The sums `(2 j + 1) P` for `j` from 1 to `i`, whose last one's `Z (U - X)` is `f`. -/
def Chain (P : Point C) (E : Nat → Fe C) : Nat → Fe C → Prop
  | 0, _ => True
  | i + 1, f => ∃ z, InvJ C (E (29 + 3 * i)) (E (30 + 3 * i)) z (mul (2 * (i + 1) + 1) P) ∧ f = z * (E (31 + 3 * i) - E (29 + 3 * i)) ∧ Chain P E i z

theorem Chain.congr {P : Point C} {E E' : Nat → Fe C} : ∀ {i : Nat} {f : Fe C}, (∀ n, 29 ≤ n → n < 29 + 3 * i → E' n = E n) → Chain P E i f → Chain P E' i f
  | 0, _, _, _ => trivial
  | i + 1, f, h, ⟨z, h1, h2, h3⟩ => ⟨z, by rw [h _ (by omega) (by omega), h _ (by omega) (by omega)]; exact h1, by rw [h _ (by omega) (by omega), h _ (by omega) (by omega)]; exact h2,
      Chain.congr (fun n h1 h2 => h n h1 (by omega)) h3⟩

/-- Before the sum of `2 P` and `(2 k + 1) P`. -/
structure CoZ (P : Point C) (E : Nat → Fe C) (k : Nat) (z : Fe C) : Prop where
  two : InvJ C (E 4) (E 5) z (mul 2 P)
  odd : InvJ C (E 10) (E 11) z (mul (2 * k + 1) P)
  nz : z ≠ 0
  six : E 6 = z * (E 4 - E 10)

theorem dblu_11 (E : Nat → Fe C) : evs E dblu 11 = 8 * (E 8 * E 8) := by
  have o2 : Fin.ofNat C.p 2 = 2 := rfl
  have o4 : Fin.ofNat C.p 4 = 4 := rfl
  simp only [evs, dblu, upd, Step.ev, Fo.ev, Ad.ev, Nat.reduceEqDiff, ite_true, ite_false, o2, o4]
  grind

theorem dblu_6 (E : Nat → Fe C) : evs E dblu 6 = E 6 * (evs E dblu 4 - evs E dblu 10) := by
  have o1 : Fin.ofNat C.p 1 = 1 := rfl
  simp only [evs, dblu, upd, Step.ev, Fo.ev, Ad.ev, Nat.reduceEqDiff, ite_true, ite_false, o1]
  grind

section
variable (H : Crv C) {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity)
include H hP hP0

theorem CoZ.ne {E : Nat → Fe C} {k : Nat} {z : Fe C} (h : CoZ P E k z) (hk : k < 16) : E 4 - E 10 ≠ 0 ∧ E 6 ≠ 0 := by
  have hx := zadduO_x H.law H.ord hP hP0 H.n (m := k + 1) (by omega) (by omega) h.two (by rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]; exact h.odd) h.nz
  exact ⟨hx, by rw [h.six]; exact H.law.mul_ne_zero h.nz hx⟩

theorem CoZ.next {E E' : Nat → Fe C} {k : Nat} {z : Fe C} (h : CoZ P E k z) (hk : k < 15) (h4 : E' 4 = evs E zadduS 4) (h5 : E' 5 = evs E zadduS 8)
    (h6 : E' 6 = evs E zadduS 6) (h10 : E' 10 = evs E zadduS 10) (h11 : E' 11 = evs E zadduS 11) : CoZ P E' (k + 1) (E 6) := by
  obtain ⟨hx, h0⟩ := h.ne H hP hP0 (by omega)
  obtain ⟨e1, e2⟩ := zadduS_ev E h.six
  obtain ⟨js, jd⟩ := InvJ.zaddu H.law H.am3 (H.law.onCurve_mul hP 2) (H.law.onCurve_mul hP _) h.two h.odd h.nz hx
  rw [H.law.add_mul_mul hP, ← e1] at js
  rw [← e1] at jd
  refine ⟨by rw [h4, h5]; exact jd, ?_, h0, by rw [h6, h4, h10]; exact e2⟩
  rw [h10, h11, show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega]
  exact js

/-- The doubling of an affine point. -/
theorem CoZ.first {E E' : Nat → Fe C} (h : InvJ C (E 4) (E 5) 1 P) (h1 : E 6 = 1) {z : Fe C} (hd : (E' 4, E' 5, z) = dblJF (E 4) (E 5) (E 6))
    (h10 : E' 10 = E 4 * E 5 * E 5 * 4) (h11 : E' 11 = 8 * (E 5 * E 5 * (E 5 * E 5))) (h6 : E' 6 = z * (E' 4 - E' 10)) : CoZ P E' 0 z := by
  have jd : InvJ C (E' 4) (E' 5) z (Spec.Weierstrass.add P P) := InvJ.dbl' H.law H.am3 hP h (by rw [hd, h1])
  rw [show Spec.Weierstrass.add P P = mul 2 P by
    rw [show Spec.Weierstrass.add P P = Spec.Weierstrass.add (mul 1 P) (mul 1 P) by rw [mul_one_pt], H.law.add_mul_mul hP]] at jd
  have hz : z ≠ 0 := fun hh => Window5.mul_ne_infinity H.ord hP hP0 (m := 2) (by decide) (Nat.lt_of_lt_of_le (by decide) H.n) ((jd.z_zero_iff H.law).mp hh)
  refine ⟨jd, ?_, hz, h6⟩
  rw [show 2 * 0 + 1 = 1 from rfl, mul_one_pt]
  have ez : z = 2 * E 5 := by
    have := congrArg (fun x => x.2.2) hd
    simp only [dblJF, h1] at this
    rw [this]; grind
  refine h.rescale H.law hz H.law.one_ne_zero ?_ ?_ ?_
  · rw [h10, ez]; grind
  · rw [h11, ez]; grind
  · grind

end

/-! ## The code before and after the loops -/

theorem x0s_ok {m : M} (h0 : m.g .x0 = b.base) {t : Reg} {n i : Nat} (hn : n < 56) (hi : i < 9) : ex b (.str .x t .x0 (72 * n + 8 * i)) m = some (m.put (9 * n + i) (m.g t)) := by
  have h1 : m.g .x0 = b.base + BitVec.ofNat 64 (8 * 0) := by rw [h0]; exact (BitVec.add_zero b.base).symm
  simp only [ex, ix_atA (o := 72 * n + 8 * i) h1 (9 * n + i) (by omega) (by omega), Option.map_some, Nat.zero_add]

theorem one_ok {m : M} (h0 : m.g .x0 = b.base) {n : Nat} (hn : n < 56) :
    T b (.block (one n)) m fun m' => (∀ i < 9, m'.sl n i = if i = 0 then 1 else 0) ∧ Kp [T0, T1] (slW n) m m' := by
  unfold one
  rw [List.map_eq_flatMap]
  refine T.app (T.cons rfl (T.cons rfl (T.cons (x0s_ok (i := 0) (by exact h0) hn (by decide)) (T.nil ?_))))
  refine T.mono (T.each (fun k m' => (∀ i < k + 1, m'.sl n i = if i = 0 then 1 else 0) ∧ m'.g T0 = 0 ∧ m'.g .x0 = b.base ∧ Kp [T0, T1] (slW n) m m') (fun i hi m1 ⟨a1, t1, z1, k1⟩ => ?_)
    ⟨fun i hi => ?_, rfl, h0, ?_⟩) fun m1 ⟨a1, _, _, k1⟩ => ⟨a1, k1⟩
  · refine T.cons (x0s_ok (i := i + 1) z1 hn (by omega)) (T.nil ⟨fun j hj => ?_, t1, z1, k1.trans (rs' := []) (W' := slW n) ⟨fun _ _ => rfl, rfl, fun j hj => ite_eq_right fun h => hj ⟨by omega, by omega⟩⟩ (by simp) fun _ h => h⟩)
    show (if 9 * n + j = 9 * n + (i + 1) then m1.g T0 else m1.w (9 * n + j) : BitVec 64).toNat = _
    by_cases h : j = i + 1
    · rw [ite_eq_left (by omega), t1, ite_eq_right (by omega)]; rfl
    · rw [ite_eq_right (by omega)]; exact a1 j (by omega)
  · obtain rfl : i = 0 := by omega
    show (if 9 * n + 0 = 9 * n + 0 then _ else _ : BitVec 64).toNat = _
    rw [ite_eq_left rfl]; rfl
  · refine ((kp_set _ _ _).mono (rs' := [T0, T1]) (by decide) (fun _ h => h) |>.trans ((kp_set _ _ _).mono (rs' := [T0, T1]) (by decide) (fun _ h => h)) (fun _ h => h) fun _ h => h).tr (rs' := [])
      ⟨fun _ _ => rfl, rfl, fun j hj => ite_eq_right fun h => hj ⟨by omega, by omega⟩⟩ (by simp)

theorem mask_ok (m : M) : T b (.block mask) m fun m' => (m'.g MK).toNat = 2 ^ 58 - 1 ∧ Kp [MK] nW m m' :=
  T.run rfl ⟨by show ((~~~(BitVec.setWidth 64 0#16)) >>> 6).toNat = _; decide, kp_set2 ..⟩

/-- Montgomery's factor. -/
abbrev R55 (C : Curve) : Fe C := Fin.ofNat C.p (2 ^ 55)

/-- The number in a slot's words, in the field. -/
abbrev wv (C : Curve) (m : M) (n : Nat) : Fe C := Fin.ofNat C.p (wnum (m.sl n))

theorem fp {p : Nat} [NeZero p] (x : Nat) : Fin.ofNat p (x * p) = 0 := Fin.ext (by
  show x * p % p = 0 % p
  rw [Nat.mul_mod_left, Nat.zero_mod])

theorem add_0 {p : Nat} [NeZero p] (x : Fin p) : x + 0 = x := by grind

theorem limbs_ev (H : Crv C) {m m' : M} {n o : Nat} (h : ∀ i < 9, m'.sl o i = limW (m.sl n) i) : ev C.p m' o * R55 C = wv C m n ∧ ∀ i < 9, m'.sl o i < 2 ^ 59 := by
  refine ⟨?_, fun i hi => by rw [h i hi]; exact limW_lt (fun i _ => (m.w (9 * n + i)).isLt) i hi⟩
  have e0 : ev C.p m' o = Fin.ofNat C.p (num (limW (m.sl n))) := congrArg (Fin.ofNat C.p) (num_congr h)
  rw [e0, ← fm]
  have e := limW_num (m.sl n)
  rw [← H.p, Nat.mul_add, Nat.mul_one, ← Nat.add_assoc] at e
  rw [Nat.add_right_cancel e, fa, fp, add_0]

theorem r55 (H : Crv C) {a x : Fe C} (h : a * R55 C = x * R55 C) : a = x := by
  have h0 : R55 C ≠ 0 := fun h => by
    have := congrArg Fin.val h
    rw [show (R55 C).val = 2 ^ 55 % C.p from rfl, Nat.mod_eq_of_lt (by have := H.p; omega)] at this
    exact absurd this (by rw [show (0 : Fe C).val = 0 % C.p from rfl, Nat.zero_mod]; decide)
  have h1 : (a - x) * R55 C = 0 := by grind
  by_cases h2 : a - x = 0
  · grind
  · exact absurd h1 (H.law.mul_ne_zero h2 h0)

/-- Two slots hold numbers below the prime whose sum is an element in Montgomery's form. -/
structure Two (C : Curve) (m : M) (o : Nat) (x : Fe C) : Prop where
  l : wnum (m.sl o) < C.p
  r : wnum (m.sl (o + 1)) < C.p
  e : wv C m o + wv C m (o + 1) = x * R55 C

theorem Two.sm {m m' : M} {o : Nat} {x : Fe C} (h : Two C m o x) (h1 : Sm m' o m o) (h2 : Sm m' (o + 1) m (o + 1)) : Two C m' o x :=
  ⟨Nat.lt_of_le_of_lt (Nat.le_of_eq (wnum_congr fun i hi => congrArg BitVec.toNat (h1 i hi))) h.l, Nat.lt_of_le_of_lt (Nat.le_of_eq (wnum_congr fun i hi => congrArg BitVec.toNat (h2 i hi))) h.r,
    (congr (congrArg HAdd.hAdd h1.wv) h2.wv).trans h.e⟩

theorem words_ev (H : Crv C) {m m' : M} {n o : Nat} (hB : ∀ i < 9, m.sl n i < 2 ^ 59) (h : ∀ i < 18, m'.l (9 * o) i = wdV (m.sl n) i) : Two C m' o (ev C.p m n) := by
  obtain ⟨h1, h2, h3⟩ := wdV_num hB
  have e1 : wnum (m'.sl o) = wnum (wdV (m.sl n)) := wnum_congr fun i hi => h i (by omega)
  have e2 : wnum (m'.sl (o + 1)) = wnum (fun i => wdV (m.sl n) (9 + i)) := wnum_congr fun i hi => by
    rw [← h (9 + i) (by omega)]
    show (m'.w (9 * (o + 1) + i)).toNat = (m'.w (9 * o + (9 + i))).toNat
    congr 2; omega
  rw [← H.p] at h1 h2 h3
  refine ⟨e1 ▸ Nat.lt_of_add_lt_add_right h1, e2 ▸ Nat.lt_of_add_lt_add_right h2, ?_⟩
  rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc] at h3
  have e3 : ev C.p m n * R55 C = Fin.ofNat C.p (num (m.sl n) * 2 ^ 55) := (fm _ _).symm
  rw [wv, wv, e1, e2, ← fa, e3, ← Nat.add_right_cancel h3, fa _ (_ * C.p), fp, add_0]

/-! ## The first loop -/

/-- The words that the table's code changes. -/
abbrev tW (L : Nat) : Nat → Prop := fun j => j < 117 ∨ 144 ≤ j ∧ j < 162 ∨ 234 ≤ j ∧ j < 234 + 27 * L
abbrev tR : List Reg := MK :: stepR
abbrev tV : List VReg := [.v30, .v31]

/-- The table's limbs. -/
def Tb (m : M) (i : Nat) : Prop := ∀ n, 26 ≤ n → n < 29 + 3 * i → n ≠ 28 → ∀ t < 9, m.sl n t < 2 ^ 59

/-- With `k` sums to make. -/
structure FInv (b : Area) (L : Nat) (P : Point C) (m₀ : M) (k : Nat) (m : M) : Prop where
  cx : Cx b m
  ln0 : m.ln 0 = BitVec.ofNat 64 k
  ln1 : m.ln 1 = m₀.ln 1
  lw : m.lw = BitVec.ofNat 64 L
  bd : Bd [4, 5, 6, 10, 11] m
  z : ∃ i z, i + k + 1 = L ∧ CoZ P (ev C.p m) i z ∧ Chain P (ev C.p m) i (ev C.p m 6) ∧ Tb m i
  e0 : InvJ C (ev C.p m 26) (ev C.p m 27) 1 P
  fr : Kv tR tV (tW L) m₀ m

section
variable (H : Crv C) {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity) {L : Nat} (hL : 2 ≤ L ∧ L ≤ 16) (hLn : 9 * (26 + 3 * L) ≤ b.n)
include H hP hP0 hL hLn

theorem fstep_ok {m₀ m : M} {k : Nat} (I : FInv b L P m₀ (k + 1) m) :
    T b (.seq (steps zadduS) (.block (tptr true ++ cp 8 5 ++ toT 10 0 ++ toT 11 1 ++ toT 4 2 ++ next))) m fun m' => FInv b L P m₀ k m' ∧ (m'.g T0 = 0 ↔ k = 0) := by
  obtain ⟨i, z, hik, hz, hc, ht⟩ := I.z
  refine T.seq (T.mono (steps_ev H.z rfl zadduS I.cx.x0 I.cx.msk I.bd (by decide)) fun m1 ⟨b1, e1, k1⟩ => ?_)
  have c1 := I.cx.kp k1 (by decide) (by decide)
  have l1 (j : Nat) : m1.ln j = m.ln j := by rw [M.ln, k1.v]; rfl
  simp only [List.append_assoc]
  have v1 : m1.lw = BitVec.ofNat 64 L := by rw [M.lw, k1.v]; exact I.lw
  refine T.app (T.mono (tptr_ok c1.x0 true (fun _ => v1) ((l1 0).trans I.ln0) hL.2 (by omega)) fun m2 ⟨t2, k2⟩ => ?_)
  have c2 := c1.kp k2 (by decide) (by decide)
  rw [ite_eq_left rfl, show 26 + 3 * (L - (k + 1)) = 29 + 3 * i by omega] at t2
  refine T.app (T.mono (cp_ok c2.x0 (n := 8) (o := 5) (by decide) (by decide)) fun m3 ⟨s3, k3⟩ => ?_)
  have c3 := c2.kp k3 (by decide) (by decide)
  have t3 := (k3.g T1 (by decide)).trans t2
  refine T.app (T.mono (cpT_ok c3.x0 t3 (n := 10) (c := 0) (by decide) (by omega)) fun m4 ⟨s4, k4⟩ => ?_)
  have c4 := c3.kp k4 (by decide) (by decide)
  have t4 := (k4.g T1 (by decide)).trans t3
  refine T.app (T.mono (cpT_ok c4.x0 t4 (n := 11) (c := 1) (by decide) (by omega)) fun m5 ⟨s5, k5⟩ => ?_)
  have c5 := c4.kp k5 (by decide) (by decide)
  have t5 := (k5.g T1 (by decide)).trans t4
  refine T.app (T.mono (cpT_ok c5.x0 t5 (n := 4) (c := 2) (by decide) (by omega)) fun m6 ⟨s6, k6⟩ => ?_)
  have c6 := c5.kp k6 (by decide) (by decide)
  have l6 (j : Nat) : m6.ln j = m.ln j := by
    have : m6.v = m1.v := k6.v.trans (k5.v.trans (k4.v.trans (k3.v.trans k2.v)))
    rw [M.ln, this]; exact l1 j
  refine T.mono (next_ok m6 ((l6 0).trans I.ln0) (by omega)) fun m7 ⟨n0, n1, nz, k7⟩ => ⟨?_, nz⟩
  -- what each slot is
  have a {n : Nat} (hn : n < 29 + 3 * i) (h5 : n ≠ 5) : Sm m7 n m1 n := by
    refine (k7.sm fun _ _ => id).trans ((k6.sm fun j hj => ?_).trans ((k5.sm fun j hj => ?_).trans ((k4.sm fun j hj => ?_).trans ((k3.sm fun j hj => ?_).trans (k2.sm fun _ _ => id))))) <;>
      · simp only [slW]; omega
  have a5 : Sm m7 5 m1 8 := by
    refine (k7.sm fun _ _ => id).trans ((k6.sm fun j hj => ?_).trans ((k5.sm fun j hj => ?_).trans ((k4.sm fun j hj => ?_).trans (s3.trans (k2.sm fun _ _ => id))))) <;>
      · simp only [slW]; omega
  have ax : Sm m7 (29 + 3 * i) m1 10 := by
    refine (k7.sm fun _ _ => id).trans ((k6.sm fun j hj => ?_).trans ((k5.sm fun j hj => ?_).trans (s4.trans ((k3.sm fun j hj => ?_).trans (k2.sm fun _ _ => id))))) <;>
      · simp only [slW]; omega
  have ay : Sm m7 (30 + 3 * i) m1 11 := by
    rw [show 30 + 3 * i = 29 + 3 * i + 1 by omega]
    refine (k7.sm fun _ _ => id).trans ((k6.sm fun j hj => ?_).trans (s5.trans ((k4.sm fun j hj => ?_).trans ((k3.sm fun j hj => ?_).trans (k2.sm fun _ _ => id))))) <;>
      · simp only [slW]; omega
  have au : Sm m7 (31 + 3 * i) m1 4 := by
    rw [show 31 + 3 * i = 29 + 3 * i + 2 by omega]
    refine (k7.sm fun _ _ => id).trans (s6.trans ((k5.sm fun j hj => ?_).trans ((k4.sm fun j hj => ?_).trans ((k3.sm fun j hj => ?_).trans (k2.sm fun _ _ => id))))) <;>
      · simp only [slW]; omega
  have hm (n : Nat) (hn : 13 ≤ n) : Sm m1 n m n := k1.sm fun j hj => by simp only [stW]; omega
  have hz' : CoZ P (ev C.p m7) (i + 1) (ev C.p m 6) := hz.next H hP hP0 (by omega) ((a (by omega) (by decide)).ev.trans (e1 4 (by decide))) (a5.ev.trans (e1 8 (by decide)))
    ((a (by omega) (by decide)).ev.trans (e1 6 (by decide))) ((a (by omega) (by decide)).ev.trans (e1 10 (by decide))) ((a (by omega) (by decide)).ev.trans (e1 11 (by decide)))
  have v7 : m7.lw = BitVec.ofNat 64 L := by
    rw [M.lw, k7.v _ (by decide), k6.v, k5.v, k4.v, k3.v, k2.v]; exact v1
  refine ⟨c6.kv k7 (by decide) (by decide), n0, n1.trans ((l6 1).trans I.ln1), v7, fun n hn => ?_, ⟨i + 1, _, by omega, hz', ⟨ev C.p m 6, ?_, ?_, ?_⟩, fun n h1 h2 h3 => ?_⟩, ?_, ?_⟩
  · have hl : lm n = 2 ^ 59 := lm_ne ((by decide : ∀ n ∈ [4, 5, 6, 10, 11], (n != 14) = true) n hn)
    rw [hl]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl
    · exact (a (by omega) (by decide)).lt (b1 4 (by decide))
    · exact a5.lt (b1 8 (by decide))
    · exact (a (by omega) (by decide)).lt (b1 6 (by decide))
    · exact (a (by omega) (by decide)).lt (b1 10 (by decide))
    · exact (a (by omega) (by decide)).lt (b1 11 (by decide))
  · rw [ax.ev, ay.ev, ← (a (n := 10) (by omega) (by decide)).ev, ← (a (n := 11) (by omega) (by decide)).ev]
    exact hz'.odd
  · rw [ax.ev, au.ev, ← (a (n := 10) (by omega) (by decide)).ev, ← (a (n := 4) (by omega) (by decide)).ev]
    exact hz'.six
  · exact hc.congr fun n h1 h2 => (a h2 (by omega)).ev.trans (hm n (by omega)).ev
  · rcases (by omega : n < 29 + 3 * i ∨ n = 29 + 3 * i ∨ n = 30 + 3 * i ∨ n = 31 + 3 * i) with h | rfl | rfl | rfl
    · exact ((a h (by omega)).trans (hm n (by omega))).lt (ht n h1 h h3)
    · exact ax.lt (b1 10 (by decide))
    · exact ay.lt (b1 11 (by decide))
    · exact au.lt (b1 4 (by decide))
  · rw [((a (n := 26) (by omega) (by decide)).trans (hm 26 (by decide))).ev, ((a (n := 27) (by omega) (by decide)).trans (hm 27 (by decide))).ev]
    exact I.e0
  · have fA : ∀ r ∈ frmR A, r ∈ tR := by decide
    have f1 := I.fr.trans (k1.kv []) (fun r h => List.mem_cons_of_mem _ h) (by simp) fun j hj => .inl hj
    have f2 := f1.trans (k2.kv []) (by decide) (by simp) fun _ h => absurd h id
    have f3 := f2.trans (k3.kv []) fA (by simp) fun j hj => .inl (by have := hj.2; omega)
    have f4 := f3.trans (k4.kv []) fA (by simp) fun j hj => .inr (.inr (by have := hj.1; have := hj.2; omega))
    have f5 := f4.trans (k5.kv []) fA (by simp) fun j hj => .inr (.inr (by have := hj.1; have := hj.2; omega))
    have f6 := f5.trans (k6.kv []) fA (by simp) fun j hj => .inr (.inr (by have := hj.1; have := hj.2; omega))
    exact f6.trans k7 (by decide) (by simp) fun _ h => absurd h id

/-- The table, with all but its first entry not affine. -/
structure Fwd (vs : List VReg) (b : Area) (L : Nat) (P : Point C) (m m' : M) : Prop where
  ln1 : m'.ln 1 = m.ln 1
  f : ∃ f, f ≠ 0 ∧ Two C m' 16 f ∧ Chain P (ev C.p m') (L - 1) f
  tb : Tb m' (L - 1)
  e0 : InvJ C (ev C.p m' 26) (ev C.p m' 27) 1 P
  fr : Kv tR vs (tW L) m m'

theorem tfwd_ok {m : M} (h0 : m.g .x0 = b.base) (hv : m.lw = BitVec.ofNat 64 L) {x y : Fe C} (hx : wv C m 16 = x * R55 C) (hy : wv C m 17 = y * R55 C) (hj : InvJ C x y 1 P) :
    T b tfwd m (Fwd tV b L P m) := by
  refine T.seq ?_
  simp only [List.append_assoc]
  refine T.app (T.mono (mask_ok m) fun m1 ⟨q1, k1⟩ => ?_)
  have c1 : Cx b m1 := ⟨(k1.g _ (by decide)).trans h0, q1⟩
  refine T.app (T.mono (limbs_ok c1.x0 c1.msk (n := 16) (o := 4) (by decide) (by decide)) fun m2 ⟨s2, k2⟩ => ?_)
  have c2 := c1.kp k2 (by decide) (by decide)
  refine T.app (T.mono (limbs_ok c2.x0 c2.msk (n := 17) (o := 5) (by decide) (by decide)) fun m3 ⟨s3, k3⟩ => ?_)
  have c3 := c2.kp k3 (by decide) (by decide)
  refine T.app (T.mono (cp_ok c3.x0 (n := 4) (o := 26) (by decide) (by decide)) fun m4 ⟨s4, k4⟩ => ?_)
  have c4 := c3.kp k4 (by decide) (by decide)
  refine T.app (T.mono (cp_ok c4.x0 (n := 5) (o := 27) (by decide) (by decide)) fun m5 ⟨s5, k5⟩ => ?_)
  have c5 := c4.kp k5 (by decide) (by decide)
  refine T.mono (one_ok c5.x0 (n := 6) (by decide)) fun m6 ⟨s6, k6⟩ => ?_
  have c6 := c5.kp k6 (by decide) (by decide)
  -- the point
  have w1 (n : Nat) : Sm m1 n m n := k1.sm fun _ _ => id
  obtain ⟨x4, l4⟩ := limbs_ev H s2
  obtain ⟨y5, l5⟩ := limbs_ev H s3
  have a4 : Sm m6 4 m2 4 := (k6.sm (by intro i hi; simp only [slW]; omega)).trans ((k5.sm (by intro i hi; simp only [slW]; omega)).trans ((k4.sm (by intro i hi; simp only [slW]; omega)).trans (k3.sm (by intro i hi; omega))))
  have a5 : Sm m6 5 m3 5 := (k6.sm (by intro i hi; simp only [slW]; omega)).trans ((k5.sm (by intro i hi; simp only [slW]; omega)).trans (k4.sm (by intro i hi; simp only [slW]; omega)))
  have a26 : Sm m6 26 m2 4 := (k6.sm (by intro i hi; simp only [slW]; omega)).trans ((k5.sm (by intro i hi; simp only [slW]; omega)).trans (s4.trans (k3.sm (by intro i hi; omega))))
  have a27 : Sm m6 27 m3 5 := (k6.sm (by intro i hi; simp only [slW]; omega)).trans (s5.trans (k4.sm (by intro i hi; simp only [slW]; omega)))
  have ex : ev C.p m2 4 = x := r55 H (x4.trans ((w1 16).wv.trans hx))
  have ey : ev C.p m3 5 = y := r55 H (y5.trans ((k2.sm (n := 17) (by intro i hi; omega)).wv.trans ((w1 17).wv.trans hy)))
  have e6 : ev C.p m6 6 = 1 := (congrArg (Fin.ofNat C.p) (num_congr s6)).trans (by rw [show num (fun i => if i = 0 then 1 else 0) = 1 by decide]; rfl)
  refine T.seq (T.mono (dbl1_ok H c6 ?_) fun m7 ⟨b7, ⟨d7, g7, x7⟩, k7⟩ => ?_)
  · intro n hn i hi
    rw [lm_ne ((by decide : ∀ n ∈ accV, (n != 14) = true) n hn)]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl
    · exact a4.lt l4 i hi
    · exact a5.lt l5 i hi
    · rw [s6 i hi]; split <;> decide
  have c7 := c6.kv k7 (by decide) (by decide)
  refine T.seq (T.mono (steps_ev H.z rfl dblu c7.x0 c7.msk b7 (by decide)) fun m8 ⟨b8, e8, k8⟩ => ?_)
  have c8 := c7.kp k8 (by decide) (by decide)
  have v8 : m8.lw = BitVec.ofNat 64 L := by
    rw [M.lw, k8.v, k7.v _ (by decide), k6.v, k5.v, k4.v, k3.v, k2.v, k1.v]; exact hv
  refine T.seq (T.mono (cntL_ok m8 v8 (by omega) (by omega)) fun m9 ⟨n0, n1, k9⟩ => ?_)
  rw [show L - 1 = L - 2 + 1 by omega] at n0
  have v9 : m9.lw = BitVec.ofNat 64 L := by rw [M.lw, k9.v _ (by decide)]; exact v8
  refine T.seq (T.mono (T.loop (FInv b L P m) (fun i m I => fstep_ok H hP hP0 hL hLn I) (fun _ h => h) (n := L - 2) ?_) fun m10 I => ?_)
  · have a9 (n : Nat) : Sm m9 n m8 n := k9.sm fun _ _ => id
    have a8 {n : Nat} (h : 13 ≤ n) : Sm m8 n m7 n := k8.sm (by intro i hi; simp only [stW]; omega)
    have a7 {n : Nat} (h : 13 ≤ n) : Sm m7 n m6 n := k7.sm (by intro i hi; simp only [stW]; omega)
    have j0 : InvJ C (ev C.p m6 4) (ev C.p m6 5) 1 P := by rw [a4.ev, a5.ev, ex, ey]; exact hj
    have hz : CoZ P (ev C.p m9) 0 (ev C.p m7 6) := CoZ.first H hP hP0 j0 e6 (by rw [(a9 4).ev, (a9 5).ev, e8 4 (by decide), e8 5 (by decide)]; exact d7) (by rw [(a9 10).ev, e8 10 (by decide)]; exact x7)
      (by rw [(a9 11).ev, e8 11 (by decide), ← g7]; exact dblu_11 _) (by rw [(a9 6).ev, (a9 4).ev, (a9 10).ev, e8 6 (by decide), e8 4 (by decide), e8 10 (by decide)]; exact dblu_6 _)
    refine ⟨c8.kv k9 (by decide) (by decide), n0, ?_, v9, fun n hn => ?_, ⟨0, _, by omega, hz, trivial, fun n h1 h2 h3 => ?_⟩, ?_, ?_⟩
    · have v6 : m6.v = m.v := k6.v.trans (k5.v.trans (k4.v.trans (k3.v.trans (k2.v.trans k1.v))))
      rw [n1, M.ln, k8.v, k7.v _ (by decide), v6]; rfl
    · exact (a9 n).lt (b8 n ((by decide : ∀ n ∈ [4, 5, 6, 10, 11], n ∈ outV [4, 5, 6, 8, 10] dblu) n hn))
    · rcases (by omega : n = 26 ∨ n = 27) with rfl | rfl
      · exact ((a9 26).trans ((a8 (by decide)).trans ((a7 (by decide)).trans a26))).lt l4
      · exact ((a9 27).trans ((a8 (by decide)).trans ((a7 (by decide)).trans a27))).lt l5
    · rw [((a9 26).trans ((a8 (by decide)).trans ((a7 (by decide)).trans a26))).ev, ((a9 27).trans ((a8 (by decide)).trans ((a7 (by decide)).trans a27))).ev, ex, ey]; exact hj
    · have fA : ∀ r ∈ frmR A, r ∈ tR := by decide
      have f1 : Kv tR tV (tW L) m m1 := ⟨fun r h => k1.g r fun c => h (by rw [List.mem_singleton.mp c]; decide), fun r _ => by rw [k1.v], fun i _ => k1.w i id⟩
      have f2 := f1.trans (k2.kv []) fA (by simp) fun j hj => .inl (by omega)
      have f3 := f2.trans (k3.kv []) fA (by simp) fun j hj => .inl (by omega)
      have f4 := f3.trans (k4.kv []) fA (by simp) fun j hj => .inr (.inr (by have := hj.1; have := hj.2; omega))
      have f5 := f4.trans (k5.kv []) fA (by simp) fun j hj => .inr (.inr (by have := hj.1; have := hj.2; omega))
      have f6 := f5.trans (k6.kv []) (by decide) (by simp) fun j hj => .inl (by have := hj.2; omega)
      have f7 := f6.trans k7 (fun r h => List.mem_cons_of_mem _ h) (by simp) fun j hj => .inl hj
      have f8 := f7.trans (k8.kv []) (fun r h => List.mem_cons_of_mem _ h) (by simp) fun j hj => .inl hj
      exact f8.trans k9 (by decide) (by simp) fun _ h => absurd h id
  · obtain ⟨i, z, hi, hz, hc, ht⟩ := I.z
    obtain rfl : i = L - 1 := by omega
    refine T.mono (words_ok I.cx.x0 (n := 6) (o := 16) (by decide) (by decide)) fun m11 ⟨s11, k11⟩ => ?_
    have a (n : Nat) (hn : 26 ≤ n) : Sm m11 n m10 n := k11.sm fun j hj => by omega
    refine ⟨by rw [M.ln, k11.v]; exact I.ln1, ⟨_, (hz.ne H hP hP0 (by omega)).2, words_ev H (I.bd 6 (by decide)) s11, hc.congr fun n h1 _ => (a n (by omega)).ev⟩,
      fun n h1 h2 h3 => (a n h1).lt (ht n h1 h2 h3), by rw [(a 26 (by decide)).ev, (a 27 (by decide)).ev]; exact I.e0, I.fr.trans (k11.kv []) (by decide) (by simp) fun j hj => .inr (.inl (by omega))⟩

/-! ## The second loop -/

/-- Entry `i` is `(2 i + 1) P`. -/
def Ent (P : Point C) (m : M) (i : Nat) : Prop := InvJ C (ev C.p m (26 + 3 * i)) (ev C.p m (27 + 3 * i)) 1 (mul (2 * i + 1) P)

/-- With `k` sums to make affine. -/
structure BInv (b : Area) (L : Nat) (P : Point C) (m₀ : M) (k : Nat) (m : M) : Prop where
  cx : Cx b m
  ln0 : m.ln 0 = BitVec.ofNat 64 k
  ln1 : m.ln 1 = m₀.ln 1
  bd : ∀ i < 9, m.sl 6 i < 2 ^ 59
  f : ∃ f, ev C.p m 6 * f = 1 ∧ Chain P (ev C.p m) k f
  tb : Tb m (L - 1)
  e : ∀ i, k < i → i < L → Ent P m i
  e0 : Ent P m 0
  fr : Kv tR tV (tW L) m₀ m

omit hP hP0 in
theorem bstep_ok {m₀ m : M} {k : Nat} (hk : k + 1 < L) (I : BInv b L P m₀ (k + 1) m) :
    T b (.seq (.block (tptr false ++ ofT 0 10 ++ ofT 1 11 ++ ofT 2 4)) <| .seq (steps affS) (.block (tptr false ++ toT 10 0 ++ toT 11 1 ++ next))) m
      fun m' => BInv b L P m₀ k m' ∧ (m'.g T0 = 0 ↔ k = 0) := by
  obtain ⟨f, hf, z, hz, ef, hc⟩ := I.f
  refine T.seq ?_
  simp only [List.append_assoc]
  refine T.app (T.mono (tptr_ok I.cx.x0 false (fun h => absurd h Bool.false_ne_true) I.ln0 hL.2 (by omega)) fun m1 ⟨t1, k1⟩ => ?_)
  have c1 := I.cx.kp k1 (by decide) (by decide)
  rw [ite_eq_right Bool.false_ne_true, show 26 + 3 * (k + 1) = 29 + 3 * k by omega] at t1
  refine T.app (T.mono (ldT_ok c1.x0 t1 (n := 10) (c := 0) (by decide) (by omega)) fun m2 ⟨s2, k2⟩ => ?_)
  have c2 := c1.kp k2 (by decide) (by decide)
  have t2 := (k2.g T1 (by decide)).trans t1
  refine T.app (T.mono (ldT_ok c2.x0 t2 (n := 11) (c := 1) (by decide) (by omega)) fun m3 ⟨s3, k3⟩ => ?_)
  have c3 := c2.kp k3 (by decide) (by decide)
  have t3 := (k3.g T1 (by decide)).trans t2
  refine T.mono (ldT_ok c3.x0 t3 (n := 4) (c := 2) (by decide) (by omega)) fun m4 ⟨s4, k4⟩ => ?_
  have c4 := c3.kp k4 (by decide) (by decide)
  -- what is loaded
  have a6 : Sm m4 6 m 6 := (k4.sm (by intro i hi; simp only [slW]; omega)).trans ((k3.sm (by intro i hi; simp only [slW]; omega)).trans ((k2.sm (by intro i hi; simp only [slW]; omega)).trans (k1.sm fun _ _ => id)))
  have a10 : Sm m4 10 m (29 + 3 * k) := (k4.sm (by intro i hi; simp only [slW]; omega)).trans ((k3.sm (by intro i hi; simp only [slW]; omega)).trans (s2.trans (k1.sm fun _ _ => id)))
  have a11 : Sm m4 11 m (30 + 3 * k) := by
    rw [show 30 + 3 * k = 29 + 3 * k + 1 by omega]
    exact (k4.sm (by intro i hi; simp only [slW]; omega)).trans (s3.trans ((k2.sm (by intro i hi; simp only [slW]; omega)).trans (k1.sm fun _ _ => id)))
  have a4 : Sm m4 4 m (31 + 3 * k) := by
    rw [show 31 + 3 * k = 29 + 3 * k + 2 by omega]
    exact s4.trans ((k3.sm (by intro i hi; simp only [slW]; omega)).trans ((k2.sm (by intro i hi; simp only [slW]; omega)).trans (k1.sm fun _ _ => id)))
  have ah {n : Nat} (h : 13 ≤ n) : Sm m4 n m n := (k4.sm (by intro i hi; simp only [slW]; omega)).trans ((k3.sm (by intro i hi; simp only [slW]; omega)).trans ((k2.sm (by intro i hi; simp only [slW]; omega)).trans (k1.sm fun _ _ => id)))
  have b4 : Bd [4, 6, 10, 11] m4 := fun n hn i hi => by
    rw [lm_ne ((by decide : ∀ n ∈ [4, 6, 10, 11], (n != 14) = true) n hn)]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact a4.lt (I.tb _ (by omega) (by omega) (by omega)) i hi
    · exact a6.lt I.bd i hi
    · exact a10.lt (I.tb _ (by omega) (by omega) (by omega)) i hi
    · exact a11.lt (I.tb _ (by omega) (by omega) (by omega)) i hi
  refine T.seq (T.mono (steps_ev H.z rfl affS c4.x0 c4.msk b4 (by decide)) fun m5 ⟨b5, e5, k5⟩ => ?_)
  have c5 := c4.kp k5 (by decide) (by decide)
  have v5 : m5.v = m.v := k5.v.trans (k4.v.trans (k3.v.trans (k2.v.trans k1.v)))
  have l5 (j : Nat) : m5.ln j = m.ln j := by rw [M.ln, v5]; rfl
  refine T.app (T.mono (tptr_ok c5.x0 false (fun h => absurd h Bool.false_ne_true) ((l5 0).trans I.ln0) hL.2 (by omega)) fun m6 ⟨t6, k6⟩ => ?_)
  have c6 := c5.kp k6 (by decide) (by decide)
  rw [ite_eq_right Bool.false_ne_true, show 26 + 3 * (k + 1) = 29 + 3 * k by omega] at t6
  refine T.app (T.mono (cpT_ok c6.x0 t6 (n := 10) (c := 0) (by decide) (by omega)) fun m7 ⟨s7, k7⟩ => ?_)
  have c7 := c6.kp k7 (by decide) (by decide)
  have t7 := (k7.g T1 (by decide)).trans t6
  refine T.app (T.mono (cpT_ok c7.x0 t7 (n := 11) (c := 1) (by decide) (by omega)) fun m8 ⟨s8, k8⟩ => ?_)
  have c8 := c7.kp k8 (by decide) (by decide)
  have v8 : m8.v = m.v := k8.v.trans (k7.v.trans (k6.v.trans v5))
  have l8 (j : Nat) : m8.ln j = m.ln j := by rw [M.ln, v8]; rfl
  refine T.mono (next_ok m8 ((l8 0).trans I.ln0) (by omega)) fun m9 ⟨n0, n1, nz, k9⟩ => ⟨?_, nz⟩
  have q {n : Nat} (h : n < 29 + 3 * k ∨ 31 + 3 * k ≤ n) : Sm m9 n m5 n :=
    (k9.sm fun _ _ => id).trans ((k8.sm (by intro i hi; simp only [slW]; omega)).trans ((k7.sm (by intro i hi; simp only [slW]; omega)).trans (k6.sm fun _ _ => id)))
  have qx : Sm m9 (29 + 3 * k) m5 10 := (k9.sm fun _ _ => id).trans ((k8.sm (by intro i hi; simp only [slW]; omega)).trans (s7.trans (k6.sm fun _ _ => id)))
  have qy : Sm m9 (30 + 3 * k) m5 11 := by
    rw [show 30 + 3 * k = 29 + 3 * k + 1 by omega]
    exact (k9.sm fun _ _ => id).trans (s8.trans ((k7.sm (by intro i hi; simp only [slW]; omega)).trans (k6.sm fun _ _ => id)))
  have qh {n : Nat} (h : 13 ≤ n) (h' : n < 29 + 3 * k ∨ 31 + 3 * k ≤ n) : Sm m9 n m n := (q h').trans ((k5.sm (by intro i hi; simp only [stW]; omega)).trans (ah h))
  obtain ⟨g6, g10, g11⟩ := affS_ev (ev C.p m4)
  rw [a6.ev, a4.ev, a10.ev] at g6
  rw [a10.ev] at g10
  rw [a11.ev] at g11
  have hw : evs (ev C.p m4) affS 6 * z = 1 := by rw [g6, ← hf, ef]; grind
  refine ⟨c8.kv k9 (by decide) (by decide), n0, n1.trans ((l8 1).trans I.ln1), (q (by omega)).lt (b5 6 (by decide)), ⟨z, ?_, ?_⟩, fun n h1 h2 h3 => ?_, fun i h1 h2 => ?_, ?_, ?_⟩
  · rw [(q (by omega)).ev, e5 6 (by decide)]; exact hw
  · exact hc.congr fun n h1 h2 => (qh (by omega) (by omega)).ev
  · rcases (by omega : (n < 29 + 3 * k ∨ 31 + 3 * k ≤ n) ∨ n = 29 + 3 * k ∨ n = 30 + 3 * k) with h | rfl | rfl
    · exact (qh (by omega) h).lt (I.tb n h1 h2 h3)
    · exact qx.lt (b5 10 (by decide))
    · exact qy.lt (b5 11 (by decide))
  · by_cases hi : i = k + 1
    · subst hi
      unfold Ent
      rw [show 26 + 3 * (k + 1) = 29 + 3 * k by omega, show 27 + 3 * (k + 1) = 30 + 3 * k by omega, qx.ev, qy.ev, e5 10 (by decide), e5 11 (by decide), g10, g11]
      have := aff_pt H.law hz hw
      rwa [show evs (ev C.p m4) affS 6 * ev C.p m (30 + 3 * k) * (evs (ev C.p m4) affS 6 * evs (ev C.p m4) affS 6) =
        ev C.p m (30 + 3 * k) * (evs (ev C.p m4) affS 6 * evs (ev C.p m4) affS 6 * evs (ev C.p m4) affS 6) by grind] at this
    · have := I.e i (by omega) h2
      unfold Ent at this ⊢
      rw [(qh (n := 26 + 3 * i) (by omega) (by omega)).ev, (qh (n := 27 + 3 * i) (by omega) (by omega)).ev]
      exact this
  · have := I.e0
    unfold Ent at this ⊢
    rw [(qh (n := 26 + 3 * 0) (by omega) (by omega)).ev, (qh (n := 27 + 3 * 0) (by omega) (by omega)).ev]
    exact this
  · have fA : ∀ r ∈ frmR A, r ∈ tR := by decide
    have f1 := I.fr.trans (k1.kv []) (by decide) (by simp) fun _ h => absurd h id
    have f2 := f1.trans (k2.kv []) fA (by simp) fun j hj => .inl (by have := hj.2; omega)
    have f3 := f2.trans (k3.kv []) fA (by simp) fun j hj => .inl (by have := hj.2; omega)
    have f4 := f3.trans (k4.kv []) fA (by simp) fun j hj => .inl (by have := hj.2; omega)
    have f5 := f4.trans (k5.kv []) (fun r h => List.mem_cons_of_mem _ h) (by simp) fun j hj => .inl hj
    have f6 := f5.trans (k6.kv []) (by decide) (by simp) fun _ h => absurd h id
    have f7 := f6.trans (k7.kv []) fA (by simp) fun j hj => .inr (.inr (by have := hj.1; have := hj.2; omega))
    have f8 := f7.trans (k8.kv []) fA (by simp) fun j hj => .inr (.inr (by have := hj.1; have := hj.2; omega))
    exact f8.trans k9 (by decide) (by simp) fun _ h => absurd h id

/-- The table. -/
structure Tbl (b : Area) (L : Nat) (P : Point C) (m : M) : Prop where
  cx : Cx b m
  tb : Tb m (L - 1)
  e : ∀ i < L, Ent P m i

omit hP hP0 in
theorem tback_ok {m : M} (h0 : m.g .x0 = b.base) (hv : m.lw = BitVec.ofNat 64 L) {w f : Fe C} (hw : wv C m 16 = w * R55 C) (hf : w * f = 1) (hc : Chain P (ev C.p m) (L - 1) f) (ht : Tb m (L - 1))
    (he : InvJ C (ev C.p m 26) (ev C.p m 27) 1 P) : T b tback m fun m' => Tbl b L P m' ∧ m'.ln 1 = m.ln 1 ∧ Kv tR tV (tW L) m m' := by
  refine T.seq ?_
  simp only [List.append_assoc]
  refine T.app (T.mono (mask_ok m) fun m1 ⟨q1, k1⟩ => ?_)
  have c1 : Cx b m1 := ⟨(k1.g _ (by decide)).trans h0, q1⟩
  refine T.app (T.mono (limbs_ok c1.x0 c1.msk (n := 16) (o := 6) (by decide) (by decide)) fun m2 ⟨s2, k2⟩ => ?_)
  have c2 := c1.kp k2 (by decide) (by decide)
  have v2 : m2.lw = BitVec.ofNat 64 L := by rw [M.lw, k2.v, k1.v]; exact hv
  refine T.mono (cntL_ok m2 v2 (by omega) (by omega)) fun m3 ⟨n0, n1, k3⟩ => ?_
  rw [show L - 1 = L - 2 + 1 by omega] at n0 hc
  have a {n : Nat} (h : 13 ≤ n) : Sm m3 n m n := (k3.sm fun _ _ => id).trans ((k2.sm (by intro i hi; omega)).trans (k1.sm fun _ _ => id))
  have a6 : Sm m3 6 m2 6 := k3.sm fun _ _ => id
  obtain ⟨x6, l6⟩ := limbs_ev H s2
  have e6 : ev C.p m2 6 = w := r55 H (x6.trans ((k1.sm (n := 16) fun _ _ => id).wv.trans hw))
  refine T.loop (fun k m' => k < L ∧ BInv b L P m k m') (fun k m' ⟨hk, I⟩ => T.mono (bstep_ok H hL hLn (by omega) I) fun m'' ⟨I', z⟩ => ⟨⟨by omega, I'⟩, z⟩)
    (fun m' ⟨_, I⟩ => ⟨⟨I.cx, I.tb, fun i hi => ?_⟩, I.ln1, I.fr⟩) (n := L - 2)
    ⟨by omega, c2.kv k3 (by decide) (by decide), n0, ?_, a6.lt l6, ⟨f, by rw [a6.ev, e6]; exact hf, hc.congr fun n h1 _ => (a (by omega)).ev⟩, fun n h1 h2 h3 => (a (by omega)).lt (ht n h1 h2 h3),
      fun i h1 h2 => absurd h1 (by omega), ?_, ?_⟩
  · rw [n1, M.ln, k2.v, k1.v]; rfl
  · unfold Ent
    rw [(a (n := 26 + 3 * 0) (by omega)).ev, (a (n := 27 + 3 * 0) (by omega)).ev, show 2 * 0 + 1 = 1 from rfl, mul_one_pt]
    exact he
  · have f1 : Kv tR tV (tW L) m m1 := ⟨fun r h => k1.g r fun c => h (by rw [List.mem_singleton.mp c]; decide), fun r _ => by rw [k1.v], fun i _ => k1.w i id⟩
    have f2 := f1.trans (k2.kv []) (by decide) (by simp) fun j hj => .inl (by omega)
    exact f2.trans k3 (by decide) (by simp) fun _ h => absurd h id
  · by_cases h : i = 0
    · exact h ▸ I.e0
    · exact I.e i (by omega) hi


/-- `tfwd` as a function. -/
theorem tfwdF_ok {m : M} (h0 : m.g .x0 = b.base) (hv : m.lw = BitVec.ofNat 64 L) {x y : Fe C} (hx : wv C m 16 = x * R55 C) (hy : wv C m 17 = y * R55 C) (hj : InvJ C x y 1 P) :
    T b tfwdF m (Fwd (.v24 :: tV) b L P m) := by
  refine T.call fun n gn vn wn => ?_
  refine T.seq (T.cons (ins_ex (by decide)) (T.nil ?_))
  have k1 := kv_setV n .v24 (setLane (n.v .v24) 64 0 (n.g .x30))
  generalize hm1 : n.setV .v24 (setLane (n.v .v24) 64 0 (n.g .x30)) = m1 at k1
  have w1 : m1.w = m.w := by rw [← hm1, ← wn]; rfl
  have sl : m1.sl = m.sl := funext fun j => funext fun i => by unfold M.sl M.l; rw [w1]
  have x0 : m1.g .x0 = b.base := (k1.g _ (by simp)).trans ((gn _ (by decide) (by decide) (by decide)).trans h0)
  have v1 : m1.lw = BitVec.ofNat 64 L := by
    rw [← hm1]; simp only [M.lw, M.setV, show (VReg.v26 = .v24) = False by decide, ite_false]; rw [vn]; exact hv
  refine T.seq (T.mono (tfwd_ok H hP hP0 hL hLn x0 v1 (by unfold wv; rw [sl]; exact hx) (by unfold wv; rw [sl]; exact hy) hj) fun m2 f2 => ?_)
  have v24 : (m2.v .v24).extractLsb' 0 64 = n.g .x30 := by
    show (m2.v .v24).extractLsb' (64 * 0) 64 = n.g .x30
    rw [f2.fr.v _ (by decide), ← hm1]
    simp only [M.setV, ite_true]
    exact (extract_setLane64 _ _ (i := 0) (j := 0) (by decide) (by decide)).trans (ite_eq_left rfl)
  refine T.run (m' := m2.set .x30 ((m2.v .v24).extractLsb' 0 64)) rfl ⟨by simp only [M.set, ite_true]; exact v24, ?_, f2.f.imp fun _ ⟨a, t, c⟩ => ⟨a, ⟨t.l, t.r, t.e⟩, c⟩, f2.tb, f2.e0, ?_⟩
  · show m2.ln 1 = m.ln 1
    rw [f2.ln1, ← hm1]; unfold M.ln; simp only [M.setV, show (VReg.v30 = .v24) = False by decide, ite_false]; rw [vn]
  · have k0 : Kv tR (.v24 :: tV) (tW L) m m1 := ⟨fun r hr => (k1.g r (by simp)).trans (gn r (fun e => hr (by rw [e]; decide)) (fun e => hr (by rw [e]; decide)) fun e => hr (by rw [e]; decide)),
      fun r hr => (k1.v r fun e => hr (by rw [List.mem_singleton.mp e]; exact List.mem_cons_self ..)).trans (by rw [vn]), fun i _ => by rw [w1]⟩
    exact (k0.trans f2.fr (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h) fun _ h => h).trans ((kp_set _ _ _).kv []) (by decide) (by simp) fun _ h => absurd h id

omit hP hP0 in
/-- `tback` as a function. -/
theorem tbackF_ok {m : M} (h0 : m.g .x0 = b.base) (hv : m.lw = BitVec.ofNat 64 L) {w f : Fe C} (hw : wv C m 16 = w * R55 C) (hf : w * f = 1) (hc : Chain P (ev C.p m) (L - 1) f) (ht : Tb m (L - 1))
    (he : InvJ C (ev C.p m 26) (ev C.p m 27) 1 P) : T b tbackF m fun m' => Tbl b L P m' ∧ m'.ln 1 = m.ln 1 ∧ Kv tR (.v24 :: tV) (tW L) m m' := by
  refine T.call fun n gn vn wn => ?_
  refine T.seq (T.cons (ins_ex (by decide)) (T.nil ?_))
  have k1 := kv_setV n .v24 (setLane (n.v .v24) 64 0 (n.g .x30))
  generalize hm1 : n.setV .v24 (setLane (n.v .v24) 64 0 (n.g .x30)) = m1 at k1
  have w1 : m1.w = m.w := by rw [← hm1, ← wn]; rfl
  have sl : m1.sl = m.sl := funext fun j => funext fun i => by unfold M.sl M.l; rw [w1]
  have e1 : ev C.p m1 = ev C.p m := funext fun j => by unfold ev; rw [sl]
  have x0 : m1.g .x0 = b.base := (k1.g _ (by simp)).trans ((gn _ (by decide) (by decide) (by decide)).trans h0)
  have v1 : m1.lw = BitVec.ofNat 64 L := by
    rw [← hm1]; simp only [M.lw, M.setV, show (VReg.v26 = .v24) = False by decide, ite_false]; rw [vn]; exact hv
  refine T.seq (T.mono (tback_ok H hL hLn (P := P) x0 v1 (by unfold wv; rw [sl]; exact hw) hf (by rw [e1]; exact hc) (by unfold Tb; rw [sl]; exact ht) (by rw [e1]; exact he))
    fun m2 ⟨t2, l2, k2⟩ => ?_)
  have v24 : (m2.v .v24).extractLsb' 0 64 = n.g .x30 := by
    show (m2.v .v24).extractLsb' (64 * 0) 64 = n.g .x30
    rw [k2.v _ (by decide), ← hm1]
    simp only [M.setV, ite_true]
    exact (extract_setLane64 _ _ (i := 0) (j := 0) (by decide) (by decide)).trans (ite_eq_left rfl)
  refine T.run (m' := m2.set .x30 ((m2.v .v24).extractLsb' 0 64)) rfl ⟨by simp only [M.set, ite_true]; exact v24, ⟨t2.cx.kv ((kp_set _ _ _).kv []) (by decide) (by decide), t2.tb, t2.e⟩, ?_, ?_⟩
  · show m2.ln 1 = m.ln 1
    rw [l2, ← hm1]; unfold M.ln; simp only [M.setV, show (VReg.v30 = .v24) = False by decide, ite_false]; rw [vn]
  · have k0 : Kv tR (.v24 :: tV) (tW L) m m1 := ⟨fun r hr => (k1.g r (by simp)).trans (gn r (fun e => hr (by rw [e]; decide)) (fun e => hr (by rw [e]; decide)) fun e => hr (by rw [e]; decide)),
      fun r hr => (k1.v r fun e => hr (by rw [List.mem_singleton.mp e]; exact List.mem_cons_self ..)).trans (by rw [vn]), fun i _ => by rw [w1]⟩
    exact (k0.trans k2 (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h) fun _ h => h).trans ((kp_set _ _ _).kv []) (by decide) (by simp) fun _ h => absurd h id


/-- `tfwdF` for `L` sums. -/
theorem tfwdL_ok {m : M} (h0 : m.g .x0 = b.base) {x y : Fe C} (hx : wv C m 16 = x * R55 C) (hy : wv C m 17 = y * R55 C) (hj : InvJ C x y 1 P) :
    T b (tfwdL L) m (Fwd (.v26 :: .v24 :: tV) b L P m) := by
  refine T.seq (T.mono (setL_ok m (by omega)) fun m1 ⟨v1, l1, w1, k1⟩ => ?_)
  have sl : m1.sl = m.sl := funext fun j => funext fun i => by unfold M.sl M.l; rw [w1]
  refine T.mono (tfwdF_ok H hP hP0 hL hLn ((k1.g _ (by decide)).trans h0) v1 (by unfold wv; rw [sl]; exact hx) (by unfold wv; rw [sl]; exact hy) hj) fun m2 h => ?_
  exact ⟨h.ln1.trans l1, h.f, h.tb, h.e0, ((Kv.refl tR (.v26 :: .v24 :: tV) (tW L) m).trans k1 (by decide) (by decide) fun _ h => absurd h id).trans h.fr
    (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h) fun _ h => h⟩

omit hP hP0 in
/-- `tbackF` for `L` sums. -/
theorem tbackL_ok {m : M} (h0 : m.g .x0 = b.base) {w f : Fe C} (hw : wv C m 16 = w * R55 C) (hf : w * f = 1) (hc : Chain P (ev C.p m) (L - 1) f) (ht : Tb m (L - 1))
    (he : InvJ C (ev C.p m 26) (ev C.p m 27) 1 P) : T b (tbackL L) m fun m' => Tbl b L P m' ∧ m'.ln 1 = m.ln 1 ∧ Kv tR (.v26 :: .v24 :: tV) (tW L) m m' := by
  refine T.seq (T.mono (setL_ok m (by omega)) fun m1 ⟨v1, l1, w1, k1⟩ => ?_)
  have sl : m1.sl = m.sl := funext fun j => funext fun i => by unfold M.sl M.l; rw [w1]
  have e1 : ev C.p m1 = ev C.p m := funext fun j => by unfold ev; rw [sl]
  refine T.mono (tbackF_ok H hL hLn (P := P) ((k1.g _ (by decide)).trans h0) v1 (by unfold wv; rw [sl]; exact hw) hf (by rw [e1]; exact hc) (by unfold Tb; rw [sl]; exact ht)
    (by rw [e1]; exact he)) fun m2 ⟨t2, l2, k2⟩ => ?_
  exact ⟨t2, l2.trans l1, ((Kv.refl tR (.v26 :: .v24 :: tV) (tW L) m).trans k1 (by decide) (by decide) fun _ h => absurd h id).trans k2
    (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h) fun _ h => h⟩

end

/-! ## The digits -/

/-- The words of a number times `2^t`. -/
def shlW (t : Nat) (w : Nat → Nat) (i : Nat) : Nat := w i % 2 ^ (64 - t) * 2 ^ t + if i = 0 then 0 else w (i - 1) / 2 ^ (64 - t)

theorem shlW_4 (w : Nat → Nat) : wnum (shlW 4 w) + w 8 / 2 ^ 60 * (2 ^ 64) ^ 9 = wnum w * 16 := by
  simp only [wnum, sumN, shlW, Nat.reduceEqDiff, ite_true, ite_false, Nat.reduceSub, Nat.reducePow]
  omega

theorem shlW_5 (w : Nat → Nat) : wnum (shlW 5 w) + w 8 / 2 ^ 59 * (2 ^ 64) ^ 9 = wnum w * 32 := by
  simp only [wnum, sumN, shlW, Nat.reduceEqDiff, ite_true, ite_false, Nat.reduceSub, Nat.reducePow]
  omega

theorem shlW_55 (w : Nat → Nat) : wnum (shlW 55 w) + w 8 / 2 ^ 9 * (2 ^ 64) ^ 9 = wnum w * 2 ^ 55 := by
  simp only [wnum, sumN, shlW, Nat.reduceEqDiff, ite_true, ite_false, Nat.reduceSub, Nat.reducePow]
  omega

theorem extr_val {x y : BitVec 64} {s : Nat} (hs : s < 64) : ((x ++ y).extractLsb' s 64).toNat = x.toNat % 2 ^ s * 2 ^ (64 - s) + y.toNat / 2 ^ s := by
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt y.isLt, Nat.shiftRight_eq_div_pow,
    show 2 ^ 64 * x.toNat = 2 ^ s * (2 ^ (64 - s) * x.toNat) by rw [← Nat.mul_assoc, ← Nat.pow_add, show s + (64 - s) = 64 by omega], Nat.mul_add_div (Nat.two_pow_pos s)]
  have hl : y.toNat / 2 ^ s < 2 ^ (64 - s) := Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add, show s + (64 - s) = 64 by omega]; exact y.isLt)
  have e : 2 ^ 64 = 2 ^ (64 - s) * 2 ^ s := by rw [← Nat.pow_add, show 64 - s + s = 64 by omega]
  rw [e, Nat.mod_mul, Nat.mul_add_mod, Nat.mod_eq_of_lt hl, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hl, Nat.add_zero, Nat.mul_comm, Nat.add_comm]

theorem shl_ok (m : M) {t : Nat} (ht : 0 < t ∧ t < 64) :
    T b (.block (shl t)) m fun m' => (∀ i < 9, (m'.g (A i)).toNat = shlW t (fun i => (m.g (A i)).toNat) i) ∧ Kp (XR A) nW m m' := by
  unfold shl
  rw [List.map_eq_flatMap]
  refine T.app (T.mono (T.each (fun k m' => (∀ j < 9, (m'.g (A j)).toNat = if 8 < j + k then shlW t (fun i => (m.g (A i)).toNat) j else (m.g (A j)).toNat) ∧ Kp (XR A) nW m m')
    (fun k hk m1 ⟨a1, k1⟩ => ?_) ⟨fun j hj => by rw [ite_eq_right (by omega)], Kp.refl _ _ _⟩) fun m1 ⟨a1, k1⟩ => ?_)
  · refine T.run (m' := m1.set (A (8 - k)) ((m1.g (A (8 - k)) ++ m1.g (A (7 - k))).extractLsb' (64 - t) 64)) ?_
      ⟨fun j hj => ?_, k1.trans (kp_set _ _ _) (fun r hr => List.mem_singleton.mp hr ▸ mem_XR (by omega)) fun _ h => h⟩
    · simp only [run, ex, show 64 - t < 64 by omega, ite_true, Option.bind_some]
    · simp only [M.set]
      by_cases h : j = 8 - k
      · subst h
        rw [ite_eq_left rfl, ite_eq_left (by omega), extr_val (by omega), a1 _ (by omega), a1 _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega), shlW, ite_eq_right (by omega),
          show 64 - (64 - t) = t by omega, show 8 - k - 1 = 7 - k by omega]
      · rw [ite_eq_right (A_ne hj (by omega) h), a1 j hj]
        exact ite_congr (propext ⟨fun h => by omega, fun h => by omega⟩) (fun _ => rfl) fun _ => rfl
  · refine T.run (m' := m1.set (A 0) (m1.g (A 0) <<< t)) (by simp only [run, ex, ht.2, ite_true, Option.bind_some])
      ⟨fun j hj => ?_, k1.trans (kp_set _ _ _) (fun r hr => List.mem_singleton.mp hr ▸ mem_XR (by omega)) fun _ h => h⟩
    simp only [M.set]
    by_cases h : j = 0
    · subst h
      rw [ite_eq_left rfl, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, a1 0 hj, ite_eq_right (by omega), shlW, ite_eq_left rfl, Nat.add_zero,
        show 2 ^ 64 = 2 ^ (64 - t) * 2 ^ t by rw [← Nat.pow_add, show 64 - t + t = 64 by omega], Nat.mul_mod_mul_right]
    · rw [ite_eq_right (A_ne hj (by decide) h), a1 j hj, ite_eq_left (by omega)]

theorem B_xr {i : Nat} (hi : i < 9) : B i ∈ XR B := mem_XR hi

theorem subc (x y : BitVec 64) (c : Bool) : (y + ~~~x + BitVec.ofNat 64 c.toNat).toNat + x.toNat + (if c then 0 else 1) =
    y.toNat + (if decide (2 ^ 64 ≤ y.toNat + (~~~x).toNat + c.toNat) then 0 else 2 ^ 64) := by
  have := x.isLt; have := y.isLt
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_ofNat]
  cases c <;> simp only [Bool.toNat_true, Bool.toNat_false, ite_true, Bool.false_eq_true, ite_false, decide_eq_true_eq] <;> split <;> omega

theorem sumN_congr {f g : Nat → Nat} : ∀ {n : Nat}, (∀ i < n, f i = g i) → sumN f n = sumN g n
  | 0, _ => rfl
  | n + 1, h => by rw [sumN, sumN, sumN_congr fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)]

theorem chain_eq {X B' U V b' u v s s' : Nat} (h : B' + U = V + X * s) (k : b' + u + s = v + s') : B' + b' * X + (U + u * X) = V + v * X + X * s' := by
  have := congrArg (X * ·) k
  simp only [Nat.mul_add] at this
  rw [Nat.mul_comm b', Nat.mul_comm u, Nat.mul_comm v]
  omega

theorem tail_eq (S X k : Nat) (c : Bool) : S + X ^ k * (if c then 0 else X) = S + X ^ (k + 1) * (if decide (k + 1 = 0) || c then 0 else 1) := by
  cases c <;> simp [Nat.pow_succ]

/-- `B` less `A`, in `B`. -/
theorem subs_ok' {m : M} {u v : Nat → Nat} (hu : ∀ i < 9, (m.g (A i)).toNat = u i) (hv : ∀ i < 9, (m.g (B i)).toNat = v i) :
    T b (.block ((List.range 9).map (fun i => if i = 0 then .subs .x (B i) (B i) (A i) else .sbcs .x (B i) (B i) (A i)))) m fun m' =>
      (∃ c : Nat, wnum (fun i => (m'.g (B i)).toNat) + wnum u = wnum v + (2 ^ 64) ^ 9 * c) ∧ Kp (XR B) nW m m' := by
  have hAB : ∀ i < 9, ∀ j < 9, A i ≠ B j := by decide
  rw [List.map_eq_flatMap]
  refine T.mono (T.each (fun k m' => (∀ j < 9, k ≤ j → (m'.g (B j)).toNat = v j) ∧
    (sumN (fun i => (m'.g (B i)).toNat * (2 ^ 64) ^ i) k + sumN (fun i => u i * (2 ^ 64) ^ i) k = sumN (fun i => v i * (2 ^ 64) ^ i) k + (2 ^ 64) ^ k * (if k = 0 || m'.c then 0 else 1)) ∧ Kp (XR B) nW m m')
    (fun k hk m1 ⟨b1, e1, k1⟩ => ?_) ⟨fun j hj _ => hv j hj, rfl, Kp.refl _ _ _⟩) fun m1 ⟨_, e1, k1⟩ => ⟨⟨_, e1⟩, k1⟩
  generalize hc : (decide (k = 0) || m1.c) = c at e1
  have hA : (m1.g (A k)).toNat = u k := by
    rw [k1.g _ fun h => ?_, hu k hk]
    obtain ⟨j, hj, e⟩ := List.mem_map.mp h
    exact hAB k hk j (List.mem_range.mp hj) e.symm
  refine T.run (m' := m1.awc (B k) (m1.g (B k)) (~~~m1.g (A k)) c) ?_ ⟨fun j hj hkj => ?_, ?_, ?_⟩
  · by_cases h : k = 0
    · rw [ite_eq_left h]
      simp only [h, decide_true, Bool.true_or] at hc
      simp only [run, ex, Option.bind_some, ← hc]
    · rw [ite_eq_right h]
      simp only [h, decide_false, Bool.false_or] at hc
      simp only [run, ex, Option.bind_some, ← hc]
  · simp only [M.awc, M.set]
    rw [ite_eq_right (B_ne j hj k hk (by omega))]
    exact b1 j hj (by omega)
  · simp only [sumN, M.awc, M.set, ite_true]
    rw [sumN_congr (g := fun i => (m1.g (B i)).toNat * (2 ^ 64) ^ i) fun i hi => by rw [ite_eq_right (B_ne i (by omega) k hk (by omega))]]
    have e2 := subc (m1.g (A k)) (m1.g (B k)) c
    rw [hA] at e2
    have e3 := chain_eq e1 (e2.trans (congrArg (· + _) (b1 k hk (Nat.le_refl k))))
    exact e3.trans (tail_eq _ _ _ _)
  · exact k1.trans (rs' := [B k]) (W' := nW) ⟨fun r hr => ite_eq_right fun e => hr (List.mem_singleton.mpr e), rfl, fun _ _ => rfl⟩ (fun r hr => List.mem_singleton.mp hr ▸ B_xr hk) fun _ h => h

theorem wnum_odd (w : Nat → Nat) : wnum w % 2 = w 0 % 2 := by
  simp only [wnum, sumN, Nat.reducePow]
  omega

theorem wnum_lt {w : Nat → Nat} (h : ∀ i < 9, w i < 2 ^ 64) : wnum w < (2 ^ 64) ^ 9 := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide); have h4 := h 4 (by decide)
  have h5 := h 5 (by decide); have h6 := h 6 (by decide); have h7 := h 7 (by decide); have h8 := h 8 (by decide)
  simp only [wnum, sumN, Nat.reducePow] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢
  omega

theorem wnum_top {w : Nat → Nat} (h : wnum w < (2 ^ 64) ^ 8 * 2 ^ 9) : w 8 / 2 ^ 9 = 0 := by
  simp only [wnum, sumN, Nat.reducePow] at h ⊢
  omega

theorem shlW_t {t : Nat} (ht : t = 1 ∨ t = 55) {w : Nat → Nat} (h : w 8 / 2 ^ 9 = 0) : wnum (shlW t w) = wnum w * 2 ^ t := by
  rcases ht with rfl | rfl
  · simp only [wnum, sumN, shlW, Nat.reduceEqDiff, ite_true, ite_false, Nat.reduceSub, Nat.reducePow] at h ⊢
    omega
  · have e := shlW_55 w
    rw [h] at e
    omega

/-- The digits' words. -/
theorem digits_ok {m : M} (h0 : m.g .x0 = b.base) {k n : Nat} (hk : k < 56) (hn : n < 56) {t o : Nat} (ht : t = 1 ∨ t = 55) (ho : o < 56) :
    T b (.block (digits k n t o)) m fun m' => (wnum (m.sl k) < wnum (m.sl n) → wnum (m.sl n) < (2 ^ 64) ^ 8 * 2 ^ 9 → wnum (m'.sl o) = OddWin.oddK (wnum (m.sl n)) (wnum (m.sl k)) * 2 ^ t) ∧
      Kp stepR (slW o) m m' := by
  unfold digits
  simp only [List.append_assoc]
  refine T.app (T.mono (lod_ok xA h0 hk) fun m1 ⟨a1, k1⟩ => ?_)
  refine T.app (T.mono (lod_ok xB ((k1.g _ (by decide)).trans h0) hn) fun m2 ⟨a2, k2⟩ => ?_)
  have hu : ∀ i < 9, (m2.g (A i)).toNat = m.sl k i := fun i hi => by rw [k2.g _ ((by decide : ∀ i < 9, A i ∉ frmR B) i hi), a1 i hi]
  have hv : ∀ i < 9, (m2.g (B i)).toNat = m.sl n i := fun i hi => by rw [a2 i hi, k1.w _ id]
  refine T.app (T.mono (subs_ok' hu hv) fun m3 ⟨⟨c, e3⟩, k3⟩ => ?_)
  have hu3 : ∀ i < 9, (m3.g (A i)).toNat = m.sl k i := fun i hi => by rw [k3.g _ ((by decide : ∀ i < 9, A i ∉ XR B) i hi), hu i hi]
  let m4 := ((m3.set T1 1#64).set T0 (m3.g (A 0) &&& 1#64)).awc T0 (m3.g (A 0) &&& 1#64) (~~~1#64) true
  refine T.app (T.run (m' := m4) rfl ?_)
  have hA4 : ∀ i < 9, m4.g (A i) = m3.g (A i) := fun i hi => by
    have h0 : A i ≠ T0 := fun e => xA.ne i hi (by rw [e]; simp)
    have h1 : A i ≠ T1 := fun e => xA.ne i hi (by rw [e]; simp)
    simp only [m4, M.awc, M.set, h0, h1, ite_false]
  have hB4 : ∀ i < 9, m4.g (B i) = m3.g (B i) := fun i hi => by
    have h0 : B i ≠ T0 := fun e => xB.ne i hi (by rw [e]; simp)
    have h1 : B i ≠ T1 := fun e => xB.ne i hi (by rw [e]; simp)
    simp only [m4, M.awc, M.set, h0, h1, ite_false]
  have hc : m4.c = decide (m.sl k 0 % 2 = 1) := by
    show decide (2 ^ 64 ≤ (m3.g (A 0) &&& 1#64).toNat + (~~~1#64).toNat + true.toNat) = _
    rw [BitVec.toNat_and, hu3 0 (by decide), show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod, show (~~~1#64).toNat = 2 ^ 64 - 2 from rfl]
    exact decide_eq_decide.mpr ⟨fun h => by simp only [Bool.toNat_true] at h; omega, fun h => by simp only [Bool.toNat_true]; omega⟩
  have k4 : Kp [T0, T1] nW m3 m4 := ⟨fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [m4, M.awc, M.set, hr.1, hr.2, ite_false], rfl, fun _ _ => rfl⟩
  clear_value m4
  rw [List.map_eq_flatMap]
  refine T.app (T.mono (T.each (fun i m' => (∀ j < 9, m'.g (A j) = if j < i then (if m4.c then m3.g (A j) else m3.g (B j)) else m3.g (A j)) ∧ m'.c = m4.c ∧ Kp (XR A) nW m4 m')
    (fun i hi m5 ⟨a5, c5, k5⟩ => ?_) ⟨fun j hj => by rw [ite_eq_right (Nat.not_lt_zero j)]; exact hA4 j hj, rfl, Kp.refl _ _ _⟩) fun m5 ⟨a5, _, k5⟩ => ?_)
  · refine T.run rfl ⟨fun j hj => ?_, c5, k5.trans (kp_set _ _ _) (fun r hr => List.mem_singleton.mp hr ▸ mem_XR hi) fun _ h => h⟩
    simp only [M.set]
    by_cases h : j = i
    · subst h
      rw [ite_eq_left rfl, ite_eq_left (Nat.lt_succ_self j), c5, a5 j hj, ite_eq_right (Nat.lt_irrefl j), k5.g _ ((by decide : ∀ i < 9, B i ∉ XR A) j hj), hB4 j hj]
    · rw [ite_eq_right (A_ne hj hi h), a5 j hj]
      exact ite_congr (propext ⟨fun h => by omega, fun h => by omega⟩) (fun _ => rfl) fun _ => rfl
  refine T.app (T.mono (shl_ok m5 (t := t) (by omega)) fun m6 ⟨a6, k6⟩ => ?_)
  have x6 : m6.g .x0 = b.base := by rw [k6.g _ (by decide), k5.g _ (by decide), k4.g _ (by decide), k3.g _ (by decide), k2.g _ (by decide), k1.g _ (by decide), h0]
  refine T.mono (sto_ok x6 (n := o) ho) fun m7 ⟨a7, k7⟩ => ⟨fun hl hn => ?_, ?_⟩
  · have e7 : wnum (m7.sl o) = wnum (shlW t fun i => (m5.g (A i)).toNat) := wnum_congr fun i hi => (congrArg BitVec.toNat (a7 i hi)).trans (a6 i hi)
    have e5 : wnum (fun i => (m5.g (A i)).toNat) = OddWin.oddK (wnum (m.sl n)) (wnum (m.sl k)) := by
      unfold OddWin.oddK
      rw [wnum_odd, hc] at *
      by_cases ho : m.sl k 0 % 2 = 1
      · rw [ite_eq_left ho]
        exact wnum_congr fun i hi => by rw [a5 i hi, ite_eq_left hi, decide_eq_true ho, ite_eq_left rfl, hu3 i hi]
      · rw [ite_eq_right ho]
        have e : wnum (fun i => (m5.g (A i)).toNat) = wnum fun i => (m3.g (B i)).toNat :=
          wnum_congr fun i hi => by rw [a5 i hi, ite_eq_left hi, decide_eq_false ho, ite_eq_right Bool.false_ne_true]
        have hlt := wnum_lt (w := fun i => (m3.g (B i)).toNat) fun i _ => (m3.g (B i)).isLt
        rw [e]
        rcases Nat.eq_zero_or_pos c with rfl | hc
        · omega
        · have : (2 ^ 64) ^ 9 * 1 ≤ (2 ^ 64) ^ 9 * c := Nat.mul_le_mul_left _ hc
          generalize (2 ^ 64) ^ 9 * c = X at e3 this
          generalize (2 ^ 64) ^ 9 = Y at hlt this
          omega
    have hl5 : wnum (fun i => (m5.g (A i)).toNat) < (2 ^ 64) ^ 8 * 2 ^ 9 := by
      rw [e5]
      unfold OddWin.oddK
      split
      · exact Nat.lt_trans hl hn
      · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hn
    rw [e7, ← e5]
    exact shlW_t ht (wnum_top hl5)
  · have fA : ∀ r ∈ frmR A, r ∈ stepR := by decide
    have f1 := (k1.mono (rs' := stepR) fA fun _ h => h).trans k2 (by decide) fun _ h => h
    have f2 := ((f1.trans k3 (by decide) fun _ h => h).trans k4 (by decide) fun _ h => h).trans k5 (by decide) fun _ h => h
    exact (f2.trans k6 (by decide) fun _ h => h).tr k7 (by decide)

abbrev dup2 (x : BitVec 64) : BitVec 128 := ofVDwords x x

theorem ixd_bv : ∀ e < 32, (BitVec.ofNat 64 e ^^^ (BitVec.ofNat 64 e >>> 4 - 1#64)) &&& 15#64 = BitVec.ofNat 64 (OddWin.ix e) := by decide

theorem half_bv : ∀ e < 32, BitVec.ofNat 64 e >>> 1 = BitVec.ofNat 64 (e / 2) := by decide

abbrev dgR : List Reg := T1 :: B 0 :: frmR A

theorem digit_ok {m : M} (h0 : m.g .x0 = b.base) :
    T b (.block digit) m fun m' => m'.g (B 0) = BitVec.ofNat 64 (m.sl 15 8 / 2 ^ 59 / 2) ∧ m'.v .v24 = dup2 (BitVec.ofNat 64 (OddWin.ix (m.sl 15 8 / 2 ^ 59))) ∧
      wnum (m'.sl 15) + m.sl 15 8 / 2 ^ 59 * (2 ^ 64) ^ 9 = wnum (m.sl 15) * 32 ∧ Kv dgR [.v24] (slW 15) m m' := by
  unfold digit
  simp only [List.append_assoc]
  refine T.app (T.mono (lod_ok xA h0 (n := 15) (by decide)) fun m1 ⟨a1, k1⟩ => ?_)
  have a8 : m1.g (A 8) = m.w (9 * 15 + 8) := a1 8 (by decide)
  have hB : ∀ i < 9, A i ≠ B 0 := by decide
  have eB : m1.g (A 8) >>> 59 = BitVec.ofNat 64 (m.sl 15 8 / 2 ^ 59) := by
    rw [a8]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (m.w (9 * 15 + 8)).isLt)).symm
  refine T.app (T.run rfl (T.app (T.mono (shl_ok _ (t := 5) (by decide)) fun m2 ⟨a2, k2⟩ => ?_)))
  have kB := kp_set m1 (B 0) (m1.g (A 8) >>> 59)
  have x2 : m2.g .x0 = b.base := by rw [k2.g _ (by decide), kB.g _ (by decide), k1.g _ (by decide), h0]
  refine T.app (T.mono (sto_ok x2 (n := 15) (by decide)) fun m3 ⟨a3, k3⟩ => ?_)
  have b3 : m3.g (B 0) = BitVec.ofNat 64 (m.sl 15 8 / 2 ^ 59) := by
    rw [k3.g _ (by decide), k2.g _ (by decide), ← eB]
    simp only [M.set, ite_true]
  have hs : wnum (m3.sl 15) = wnum (shlW 5 (m.sl 15)) := wnum_congr fun i hi => by
    refine (congrArg BitVec.toNat (a3 i hi)).trans ((a2 i hi).trans ?_)
    have e (j : Nat) (hj : j < 9) : ((m1.set (B 0) (m1.g (A 8) >>> 59)).g (A j)).toNat = m.sl 15 j := by
      rw [kB.g _ fun h => hB j hj (List.mem_singleton.mp h), a1 j hj]
    unfold shlW
    dsimp only
    rw [e i hi, e (i - 1) (by omega)]
  have he : m.sl 15 8 / 2 ^ 59 < 32 := by
    have : m.sl 15 8 < 2 ^ 64 := (m.w (9 * 15 + 8)).isLt
    omega
  refine T.run rfl ⟨?_, ?_, ?_, ?_⟩
  · show m3.g (B 0) >>> 1 = _
    rw [b3, half_bv _ he]
  · show ofVDwords ((m3.g (B 0) ^^^ (m3.g (B 0) >>> 4 - 1#64)) &&& 15#64) ((m3.g (B 0) ^^^ (m3.g (B 0) >>> 4 - 1#64)) &&& 15#64) = _
    rw [b3, ixd_bv _ he]
  · show wnum (m3.sl 15) + _ = _
    rw [hs]; exact shlW_5 _
  · have f1 := (k1.mono (rs' := dgR) (by decide) fun _ h => h).trans kB (by decide) fun _ h => h
    have f2 := (f1.trans k2 (by decide) fun _ h => h).tr k3 (by decide)
    refine (f2.kv [.v24]).trans (rs' := [T0, T1, B 0]) (vs' := [.v24]) (W' := nW) ⟨fun r hr => ?_, fun r hr => ?_, fun _ _ => rfl⟩ (by decide) (fun _ h => h) fun _ h => absurd h id
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [M.setV, M.set, hr.1, hr.2.1, hr.2.2, ite_false]
    · exact ite_eq_right fun e => hr (List.mem_singleton.mpr e)

/-! ## The entry -/

theorem cmeq_dup2 (x y : BitVec 64) : VArr.d2.map2 (fun w x y => if x = y then BitVec.allOnes w else 0) (dup2 x) (dup2 y) = if x = y then BitVec.allOnes 128 else 0 := by
  simp only [VArr.map2, vdword_ofVDwords_0, vdword_ofVDwords_1]
  by_cases h : x = y
  · simp only [h, ite_true]; decide
  · simp only [h, ite_false]; decide

theorem bit_mask (d n : BitVec 128) (c : Prop) [Decidable c] : VSelOp.bit.eval d n (if c then BitVec.allOnes 128 else 0) = if c then n else d := by
  by_cases hc : c
  · simp only [hc, ite_true, VSelOp.eval, BitVec.and_allOnes, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  · simp [hc, VSelOp.eval]

theorem M.vs (m : M) (r : VReg) (x : BitVec 128) : (m.setV r x).v r = x := ite_eq_left rfl
theorem M.vn (m : M) {r r' : VReg} (x : BitVec 128) (h : r' ≠ r) : (m.setV r x).v r' = m.v r' := ite_eq_right h

abbrev selV : List VReg := [.v17, .v18, .v19, .v20] ++ (List.range 9).map Q

theorem Q_ne : ∀ i < 9, ∀ j < 9, i ≠ j → Q i ≠ Q j := by decide
theorem Q_mem {i : Nat} (hi : i < 9) : Q i ∈ selV := List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr hi))
theorem Q_nq : ∀ i < 9, Q i ∉ [.v17, .v18, .v19, .v20, .v24, .v30] := by decide

/-- Pair `i` of words of the two slots from slot `n`. -/
def M.pr (m : M) (n i : Nat) : BitVec 128 := ofVDwords (m.w (9 * n + 2 * i)) (m.w (9 * n + 2 * i + 1))

theorem pr_congr {m m' : M} (h : ∀ i, m'.w i = m.w i) (n i : Nat) : m'.pr n i = m.pr n i := by unfold M.pr; rw [h, h]

/-- What a selection has after `j` entries. -/
structure SInv (b : Area) (x : Nat) (m₀ : M) (j : Nat) (m : M) : Prop where
  t0 : m.g T0 = b.base + BitVec.ofNat 64 (8 * (9 * (26 + 3 * j)))
  a : m.v .v24 = dup2 (BitVec.ofNat 64 x)
  c : m.v .v19 = dup2 (BitVec.ofNat 64 j)
  o : m.v .v20 = dup2 1
  q : ∀ i < 9, m.v (Q i) = if x < j then m₀.pr (26 + 3 * x) i else 0
  fr : Kv [T0, T1] selV nW m₀ m

theorem sel1_ok {x j : Nat} {m₀ m : M} (hb : 666 ≤ b.n) (hx : x < 16) (hj : j < 16) (I : SInv b x m₀ j m) :
    T b (.block (([.vop (.cmeq .d2 .v18 .v19 .v24), .vop (.add .d2 .v19 .v19 .v20)] : List Instr) ++
      ((List.range 9).flatMap fun i => [.ldrq .v17 T0 (16 * i), .vop (.bsel .bit (Q i) .v17 .v18)]) ++ ([.addImm .x T0 T0 216] : List Instr))) m (SInv b x m₀ (j + 1)) := by
  have e18 : VArr.d2.map2 (fun w x y => if x = y then BitVec.allOnes w else 0) (m.v .v19) (m.v .v24) = if j = x then BitVec.allOnes 128 else 0 := by
    rw [I.c, I.a, cmeq_dup2]
    refine ite_congr (propext ⟨fun h => ?_, fun h => h ▸ rfl⟩) (fun _ => rfl) fun _ => rfl
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    omega
  have e19 : VArr.d2.map2 (fun _ x y => x + y) (m.v .v19) (m.v .v20) = dup2 (BitVec.ofNat 64 (j + 1)) := by
    rw [I.c, I.o]
    simp only [VArr.map2, vdword_ofVDwords_0, vdword_ofVDwords_1, BitVec.ofNat_add]
    rfl
  let m1 := (m.setV .v18 (if j = x then BitVec.allOnes 128 else 0)).setV .v19 (dup2 (BitVec.ofNat 64 (j + 1)))
  rw [List.append_assoc]
  refine T.app (T.run (m' := m1) ?_ ?_)
  · simp only [run, ex, VOp.eval, M.st, Option.map_some, Option.bind_some, e18]
    rw [show (m.setV .v18 (if j = x then BitVec.allOnes 128 else 0)).v .v19 = m.v .v19 from rfl, show (m.setV .v18 (if j = x then BitVec.allOnes 128 else 0)).v .v20 = m.v .v20 from rfl, e19]
  have k1 : Kv [T0, T1] selV nW m m1 := ⟨fun _ _ => rfl, fun r hr => (ite_eq_right fun e => hr (by rw [e]; decide)).trans (ite_eq_right fun e => hr (by rw [e]; decide)), fun _ _ => rfl⟩
  refine T.app (T.mono (T.each (fun i m' => (∀ n < 9, m'.v (Q n) = if x < j + (if n < i then 1 else 0) then m₀.pr (26 + 3 * x) n else 0) ∧ m'.v .v18 = m1.v .v18 ∧
    m'.v .v19 = m1.v .v19 ∧ m'.v .v20 = m1.v .v20 ∧ m'.v .v24 = m1.v .v24 ∧ m'.g = m.g ∧ Kv [T0, T1] selV nW m₀ m') (fun i hi m2 ⟨q2, a2, c2, o2, d2, g2, k2⟩ => ?_)
    ⟨fun n hn => ?_, rfl, rfl, rfl, rfl, rfl, I.fr.trans k1 (fun _ h => h) (fun _ h => h) fun _ h => h⟩) fun m2 ⟨q2, a2, c2, o2, d2, g2, k2⟩ => ?_)
  · have t0 : m2.g T0 = b.base + BitVec.ofNat 64 (8 * (9 * (26 + 3 * j))) := by rw [g2]; exact I.t0
    have hq := Q_nq i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    refine T.cons (m' := m2.setV .v17 (m2.pr (26 + 3 * j) i)) ?_ (T.cons (m' := (m2.setV .v17 (m2.pr (26 + 3 * j) i)).setV (Q i) (if j = x then m2.pr (26 + 3 * j) i else m2.v (Q i))) ?_ (T.nil ⟨fun n hn => ?_, ?_, ?_, ?_, ?_, g2, ?_⟩))
    · simp only [ex, show 16 * i % 16 = 0 by omega, ite_true, ix_atN (o := 16 * i) t0 (2 * i) (by omega) (by omega), ix_atN (o := 16 * i + 8) t0 (2 * i + 1) (by omega) (by omega)]
      rfl
    · simp only [ex, VOp.eval, M.st, Option.map_some, M.setV, ite_true, hq.1, ite_false]
      rw [show (if VReg.v18 = VReg.v17 then m2.pr (26 + 3 * j) i else m2.v .v18) = if j = x then BitVec.allOnes 128 else 0 from a2, bit_mask]
    · have en : ∀ r, r ≠ Q i → r ≠ .v17 → ((m2.setV .v17 (m2.pr (26 + 3 * j) i)).setV (Q i) (if j = x then m2.pr (26 + 3 * j) i else m2.v (Q i))).v r = m2.v r := fun r h1 h2 => (ite_eq_right h1).trans (ite_eq_right h2)
      by_cases e : n = i
      · subst e
        refine (ite_eq_left rfl).trans ?_
        rw [q2 n hi, ite_eq_right (Nat.lt_irrefl n), ite_eq_left (Nat.lt_succ_self n)]
        by_cases hx' : j = x
        · rw [ite_eq_left hx', ite_eq_left (by omega), ← hx']
          exact pr_congr (fun i => k2.w i id) _ _
        · rw [ite_eq_right hx']
          exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl
      · have h17 := Q_nq n hn
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h17
        rw [en _ (Q_ne n hn i hi e) h17.1, q2 n hn]
        exact ite_congr (propext (by split <;> split <;> omega)) (fun _ => rfl) fun _ => rfl
    · exact ((M.vn _ _ (Ne.symm hq.2.1)).trans (M.vn _ _ (by decide))).trans a2
    · exact ((M.vn _ _ (Ne.symm hq.2.2.1)).trans (M.vn _ _ (by decide))).trans c2
    · exact ((M.vn _ _ (Ne.symm hq.2.2.2.1)).trans (M.vn _ _ (by decide))).trans o2
    · exact ((M.vn _ _ (Ne.symm hq.2.2.2.2.1)).trans (M.vn _ _ (by decide))).trans d2
    · refine ⟨k2.g, fun r hr => ((M.vn _ _ fun e => hr (by rw [e]; exact Q_mem hi)).trans (M.vn _ _ fun e => hr (by rw [e]; decide))).trans (k2.v r hr), k2.w⟩
  · have hq := Q_nq n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    exact ((ite_eq_right hq.2.2.1).trans (ite_eq_right hq.2.1)).trans ((I.q n hn).trans (ite_congr rfl (fun _ => rfl) fun _ => rfl))
  · refine T.run rfl ⟨?_, d2.trans ?_, c2.trans ?_, o2.trans ?_, fun i hi => ?_, ?_⟩
    · show m2.g T0 + 216#64 = _
      rw [show m2.g T0 = m.g T0 by rw [g2], I.t0, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (b.base + BitVec.ofNat 64 ·) (by omega)
    · exact ((M.vn _ _ (by decide)).trans (M.vn _ _ (by decide))).trans I.a
    · exact M.vs _ _ _
    · exact ((M.vn _ _ (by decide)).trans (M.vn _ _ (by decide))).trans I.o
    · refine (q2 i hi).trans (ite_congr ?_ (fun _ => rfl) fun _ => rfl)
      rw [ite_eq_left hi]
    · exact ⟨fun r hr => (ite_eq_right fun e => hr (by rw [e]; decide)).trans (k2.g r hr), k2.v, k2.w⟩

theorem T.eachI {f : Nat → Instr} (I : Nat → M → Prop) {n : Nat} (h : ∀ i < n, ∀ m, I i m → ∃ m', ex b (f i) m = some m' ∧ I (i + 1) m') {m : M} (h0 : I 0 m) :
    T b (.block ((List.range n).map f)) m (I n) := by
  rw [List.map_eq_flatMap]
  exact T.each I (fun i hi m hm => have ⟨_, e, k⟩ := h i hi m hm; T.cons e (T.nil k)) h0

abbrev entW : Nat → Prop := fun j => 117 ≤ j ∧ j < 135

/-- The selection: the entry whose number is in both lanes of `v24`. -/
theorem select_ok {m : M} (h0 : m.g .x0 = b.base) (hb : 666 ≤ b.n) {x : Nat} (hx : x < 16) (ha : m.v .v24 = dup2 (BitVec.ofNat 64 x)) :
    T b (.block select) m fun m' => Sm m' 13 m (26 + 3 * x) ∧ Sm m' 14 m (27 + 3 * x) ∧ Kv [T0, T1] selV entW m m' := by
  unfold select
  simp only [List.append_assoc]
  obtain ⟨m1, hm⟩ : ∃ m1 : M, (((m.set T0 (m.g .x0 + 1872#64)).set T1 1).setV .v20 (dup2 1)).setV .v19 0 = m1 := ⟨_, rfl⟩
  refine T.app (T.run (m' := m1) (by rw [← hm]; rfl) ?_)
  have t1 : m1.g T0 = b.base + BitVec.ofNat 64 (8 * (9 * (26 + 3 * 0))) := by rw [← hm, ← h0]; rfl
  have a1 : m1.v .v24 = dup2 (BitVec.ofNat 64 x) := by rw [← hm]; exact ha
  have c1 : m1.v .v19 = dup2 (BitVec.ofNat 64 0) := by rw [← hm]; exact (M.vs _ _ _).trans (by decide : (0 : BitVec 128) = dup2 (BitVec.ofNat 64 0))
  have o1 : m1.v .v20 = dup2 1 := by rw [← hm]; exact (M.vn _ _ (by decide)).trans (M.vs _ _ _)
  have k1 : Kv [T0, T1] selV nW m m1 := by
    rw [← hm]
    exact ⟨fun r hr => (ite_eq_right fun e => hr (by rw [e]; decide)).trans (ite_eq_right fun e => hr (by rw [e]; decide)),
      fun r hr => (M.vn _ _ fun e => hr (by rw [e]; decide)).trans (M.vn _ _ fun e => hr (by rw [e]; decide)), fun _ _ => rfl⟩
  clear hm
  refine T.app (T.mono (T.eachI (fun i m' => m'.g = m1.g ∧ (∀ r, (∀ n < 9, r ≠ Q n) → m'.v r = m1.v r) ∧ (∀ n < i, m'.v (Q n) = 0) ∧ m'.w = m1.w ∧ i ≤ 9)
    (fun i hi m' ⟨g, v, q, w, _⟩ => ⟨m'.setV (Q i) 0, rfl, g, fun r hr => (M.vn _ _ (hr i hi)).trans (v r hr), fun n hn => ?_, w, hi⟩) ⟨rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), rfl, by decide⟩) fun m2 ⟨g2, v2, q2, w2, _⟩ => ?_)
  · by_cases e : n = i
    · subst e; exact M.vs _ _ _
    · exact (M.vn _ _ (Q_ne n (by omega) i hi e)).trans (q n (by omega))
  have I0 : SInv b x m 0 m2 := ⟨by rw [g2]; exact t1, (v2 _ (by decide)).trans a1, (v2 _ (by decide)).trans c1, (v2 _ (by decide)).trans o1, q2,
    k1.trans (rs' := []) (vs' := selV) (W' := nW) ⟨fun _ _ => by rw [g2], fun r hr => v2 r fun n hn e => hr (by rw [e]; exact Q_mem hn), fun _ _ => by rw [w2]⟩ (by simp) (fun _ h => h) fun _ h => h⟩
  refine T.app (T.mono (T.each (SInv b x m) (fun j hj m' I => sel1_ok hb hx hj I) I0) fun m3 I => ?_)
  have x3 : m3.g .x0 = b.base := (I.fr.g _ (by decide)).trans h0
  obtain ⟨m4, hm⟩ : ∃ m4 : M, m3.set T0 (m3.g .x0 + 936#64) = m4 := ⟨_, rfl⟩
  refine T.app (T.run (m' := m4) (by rw [← hm]; rfl) ?_)
  have t4 : m4.g T0 = b.base + BitVec.ofNat 64 (8 * 117) := by rw [← hm, ← x3]; rfl
  have v4 : m4.v = m3.v := by rw [← hm]; rfl
  have w4 : m4.w = m3.w := by rw [← hm]; rfl
  have g4 : ∀ r, r ≠ T0 → m4.g r = m3.g r := fun r hr => by rw [← hm]; exact ite_eq_right hr
  clear hm
  refine T.mono (T.eachI (fun i m' => m'.g = m4.g ∧ m'.v = m3.v ∧ (∀ j, ¬ (117 ≤ j ∧ j < 135) → m'.w j = m.w j) ∧ (∀ n < 2 * i, m'.w (117 + n) = m.w (9 * (26 + 3 * x) + n)))
    (fun i hi m' ⟨g, v, w, q⟩ => ⟨(m'.put (117 + 2 * i) (vdword (m'.v (Q i)) 0)).put (117 + (2 * i + 1)) (vdword (m'.v (Q i)) 1), ?_, g, v, fun j hj => ?_, fun n hn => ?_⟩)
    ⟨rfl, v4, fun j _ => by rw [w4]; exact I.fr.w _ id, fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun m5 ⟨g5, v5, w5, q5⟩ => ?_
  · have t := (congrFun g T0).trans t4
    simp only [ex, show 16 * i % 16 = 0 by omega, ite_true, ix_atA (o := 16 * i) t (2 * i) (by omega) (by omega), ix_atA (o := 16 * i + 8) t (2 * i + 1) (by omega) (by omega)]
  · exact (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (w j hj))
  · have e : m'.v (Q i) = m.pr (26 + 3 * x) i := by rw [v]; exact (I.q i hi).trans (ite_eq_left hx)
    by_cases h1 : n = 2 * i + 1
    · subst h1
      refine (ite_eq_left rfl).trans ?_
      rw [e]; exact vdword_ofVDwords_1 _ _
    · refine (ite_eq_right (by omega)).trans ?_
      by_cases h2 : n = 2 * i
      · subst h2
        refine (ite_eq_left rfl).trans ?_
        rw [e]; exact vdword_ofVDwords_0 _ _
      · exact (ite_eq_right (by omega)).trans (q n (by omega))
  · refine ⟨fun i hi => q5 i (by omega), fun i hi => ?_, fun r hr => ?_, fun r hr => by rw [v5]; exact I.fr.v r hr, fun j hj => w5 j hj⟩
    · rw [show 9 * 14 + i = 117 + (9 + i) by omega, q5 _ (by omega)]
      exact congrArg m.w (by omega)
    · rw [g5, g4 r fun e => hr (by rw [e]; decide)]; exact I.fr.g r hr

/-- The entry's `y`, or its negative. -/
theorem neg_ok (H : Crv C) {m : M} (h0 : m.g .x0 = b.base) {e : Nat} (he : e < 16) (hb : m.g (B 0) = BitVec.ofNat 64 e) (hl : ∀ i < 9, m.sl 14 i < 2 ^ 59) :
    T b (.block neg) m fun m' => (∀ i < 9, m'.sl 14 i < 2 ^ 60) ∧ ev C.p m' 14 = (if 8 ≤ e then ev C.p m 14 else - ev C.p m 14) ∧ Kp (T1 :: frmR A) (slW 14) m m' := by
  unfold neg
  simp only [List.append_assoc]
  refine T.app (T.mono (lod_ok xA h0 (n := 14) (by decide)) fun m1 ⟨a1, k1⟩ => ?_)
  refine T.app (T.mono (bias_ok m1 (.inl ⟨rfl, rfl⟩)) fun m2 ⟨b2, k2⟩ => ?_)
  let m3 := (m2.set T1 8#64).awc T0 (m2.g (B 0)) (~~~8#64) true
  refine T.app (T.run (m' := m3) rfl ?_)
  have k3 : Kp [T0, T1] nW m2 m3 := ⟨fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [m3, M.awc, M.set, hr.1, hr.2, ite_false], rfl, fun _ _ => rfl⟩
  have hc : m3.c = decide (8 ≤ e) := by
    show decide (2 ^ 64 ≤ (m2.g (B 0)).toNat + (~~~8#64).toNat + true.toNat) = _
    rw [k2.g _ (by decide), k1.g _ (by decide), hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (~~~8#64).toNat = 2 ^ 64 - 9 from rfl]
    exact decide_eq_decide.mpr ⟨fun h => by simp only [Bool.toNat_true] at h; omega, fun h => by simp only [Bool.toNat_true]; omega⟩
  clear_value m3
  let v (j : Nat) : Nat := if 8 ≤ e then m.sl 14 j else bi 4 j - m.sl 14 j
  have a3 (j : Nat) (hj : j < 9) : (m3.g (A j)).toNat = m.sl 14 j := by
    rw [k3.g _ ((by decide : ∀ j < 9, A j ∉ [T0, T1]) j hj), k2.g _ ((by decide : ∀ j < 9, A j ∉ [AL, AH]) j hj), a1 j hj]
  have b3 (j : Nat) : (m3.g (biasR j)).toNat = bi 4 j := (⟨by rw [k3.g _ (by decide)]; exact b2.l, by rw [k3.g _ (by decide)]; exact b2.h⟩ : Bias 4 m3).reg j
  refine T.app (T.mono (T.each (fun i m' => (∀ j < 9, (m'.g (A j)).toNat = if j < i then v j else m.sl 14 j) ∧ m'.c = m3.c ∧ Kp ((T0 :: XR A)) nW m3 m')
    (fun i hi m5 ⟨a5, c5, k5⟩ => ?_) ⟨fun j hj => by rw [ite_eq_right (Nat.not_lt_zero j)]; exact a3 j hj, rfl, Kp.refl _ _ _⟩) fun m5 ⟨a5, _, k5⟩ => ?_)
  · refine T.run rfl ⟨fun j hj => ?_, c5, ?_⟩
    · have hT : (m5.set T0 (m5.g (biasR i) - m5.g (A i))).g (A i) = m5.g (A i) := ite_eq_right ((by decide : ∀ i < 9, A i ≠ T0) i hi)
      simp only [M.set, ite_true, (by decide : ∀ i < 9, A i ≠ T0) i hi, ite_false, c5, hc]
      by_cases h : j = i
      · subst h
        rw [ite_eq_left rfl, ite_eq_left (Nat.lt_succ_self j)]
        have ea : (m5.g (A j)).toNat = m.sl 14 j := by rw [a5 j hj, ite_eq_right (Nat.lt_irrefl j)]
        by_cases h8 : 8 ≤ e
        · simp only [h8, decide_true, ite_true, v]; exact ea
        · simp only [h8, decide_false, Bool.false_eq_true, ite_false, v]
          rw [BitVec.toNat_sub, ea, k5.g _ ((by decide : ∀ j < 9, biasR j ∉ (T0 :: XR A)) j hj), b3 j]
          have := hl j hj
          have : bi 4 j = 2 ^ 60 - 8 ∨ bi 4 j = 2 ^ 60 - 4 := by unfold bi; split <;> simp
          omega
      · rw [ite_eq_right (A_ne hj hi h), ite_eq_right ((by decide : ∀ i < 9, A i ≠ T0) j hj), a5 j hj]
        exact ite_congr (propext ⟨fun h => by omega, fun h => by omega⟩) (fun _ => rfl) fun _ => rfl
    · exact (k5.trans (kp_set _ _ _) (fun r hr => List.mem_singleton.mp hr ▸ by decide) fun _ h => h).trans (kp_set _ _ _) (fun r hr => List.mem_singleton.mp hr ▸ List.mem_cons_of_mem _ (mem_XR hi)) fun _ h => h
  · have x5 : m5.g .x0 = b.base := by rw [k5.g _ (by decide), k3.g _ (by decide), k2.g _ (by decide), k1.g _ (by decide), h0]
    refine T.mono (sto_ok x5 (n := 14) (by decide)) fun m6 ⟨a6, k6⟩ => ?_
    have hv (i : Nat) (hi : i < 9) : m6.sl 14 i = v i := (congrArg BitVec.toNat (a6 i hi)).trans ((a5 i hi).trans (ite_eq_left hi))
    have hb4 (i : Nat) : bi 4 i = 2 ^ 60 - 8 ∨ bi 4 i = 2 ^ 60 - 4 := by unfold bi; split <;> simp
    refine ⟨fun i hi => ?_, ?_, ?_⟩
    · have := hl i hi
      have := hb4 i
      rw [hv i hi]
      simp only [v]
      split <;> omega
    · refine (congrArg (Fin.ofNat C.p) (num_congr hv)).trans ?_
      by_cases h8 : 8 ≤ e
      · simp only [h8, ite_true, v]; rfl
      · simp only [h8, ite_false, v]
        have := el_form (p := C.p) H.z rfl (l := fun n i => if n = 0 then 0 else m.sl 14 i) (f := .diff 0 1) (by decide) (by
          intro n hn i hi
          have := hl i hi
          have : 2 ^ 59 ≤ lm n := by unfold lm; split <;> decide
          split <;> omega)
        refine Eq.trans ?_ (this.trans ?_)
        · exact congrArg (Fin.ofNat C.p) (num_congr fun i _ => by simp [limF])
        · have z : el C.p (fun _ => 0) = 0 := congrArg (Fin.ofNat C.p) (show num (fun _ => 0) = 0 by simp only [num, sumN, Nat.zero_mul, Nat.add_zero])
          show el C.p (fun _ => 0) - ev C.p m 14 = _
          rw [z]
          grind
    · have f1 := (k1.mono (rs' := T1 :: frmR A) (by decide) fun _ h => h).trans k2 (by decide) fun _ h => h
      exact ((f1.trans k3 (by decide) fun _ h => h).trans k5 (by decide) fun _ h => h).tr k6 (by decide)

/-! ## The loop -/

abbrev pkR : List Reg := dgR ++ [.x14, .x15]
abbrev pkW : Nat → Prop := fun j => 117 ≤ j ∧ j < 144
abbrev lpV : List VReg := selV ++ [.v24, .v26, .v30, .v31]

/-- The next digit's entry in slots 13 and 14. -/
structure Pick (rs : List Reg) (b : Area) (C : Curve) (m m' : M) : Prop where
  cx : Cx b m'
  ln0 : m'.ln 0 = m.ln 0
  ln1 : m'.ln 1 = m.ln 1
  bx : ∀ i < 9, m'.sl 13 i < 2 ^ 59
  by' : ∀ i < 9, m'.sl 14 i < 2 ^ 60
  x : ev C.p m' 13 = ev C.p m (26 + 3 * OddWin.ix (m.sl 15 8 / 2 ^ 59))
  y : ev C.p m' 14 = if 16 ≤ m.sl 15 8 / 2 ^ 59 then ev C.p m (27 + 3 * OddWin.ix (m.sl 15 8 / 2 ^ 59)) else - ev C.p m (27 + 3 * OddWin.ix (m.sl 15 8 / 2 ^ 59))
  k : wnum (m'.sl 15) + m.sl 15 8 / 2 ^ 59 * (2 ^ 64) ^ 9 = wnum (m.sl 15) * 32
  fr : Kv rs lpV pkW m m'

theorem pick_ok (H : Crv C) {m : M} (c : Cx b m) (hb : 666 ≤ b.n) (ht : Tb m 15) :
    T b (.block (([.umov .x .x14 .v30 0, .umov .x .x15 .v30 1] : List Instr) ++ digit ++ select ++ neg ++ ([.vop (.ins .d2 .v30 0 .x14), .vop (.ins .d2 .v30 1 .x15)] : List Instr))) m (Pick pkR b C m) := by
  have he : m.sl 15 8 / 2 ^ 59 < 32 := by
    have : m.sl 15 8 < 2 ^ 64 := (m.w (9 * 15 + 8)).isLt
    omega
  have hi : OddWin.ix (m.sl 15 8 / 2 ^ 59) < 16 := by unfold OddWin.ix; split <;> omega
  simp only [List.append_assoc]
  obtain ⟨m1, hm⟩ : ∃ m1 : M, (m.set .x14 (m.ln 0)).set .x15 (m.ln 1) = m1 := ⟨_, rfl⟩
  refine T.app (T.run (m' := m1) (by rw [← hm]; rfl) ?_)
  have k1 : Kv pkR lpV pkW m m1 := by
    rw [← hm]
    exact ⟨fun r hr => (ite_eq_right fun e => hr (by rw [e]; decide)).trans (ite_eq_right fun e => hr (by rw [e]; decide)), fun _ _ => rfl, fun _ _ => rfl⟩
  have w1 : m1.w = m.w := by rw [← hm]; rfl
  have g14 : m1.g .x14 = m.ln 0 := by rw [← hm]; rfl
  have g15 : m1.g .x15 = m.ln 1 := by rw [← hm]; rfl
  clear hm
  have s1 (n : Nat) : m1.sl n = m.sl n := funext fun i => congrArg (fun w : Nat → BitVec 64 => (w (9 * n + i)).toNat) w1
  refine T.app (T.mono (digit_ok ((k1.g _ (by decide)).trans c.x0)) fun m2 ⟨b2, d2, q2, k2⟩ => ?_)
  rw [s1] at b2 d2 q2
  generalize hE : m.sl 15 8 / 2 ^ 59 = e at *
  have x2 : m2.g .x0 = b.base := by rw [k2.g _ (by decide), k1.g _ (by decide), c.x0]
  refine T.app (T.mono (select_ok x2 hb hi d2) fun m3 ⟨a3, c3, k3⟩ => ?_)
  have sm (n : Nat) (hn : 26 ≤ n) : Sm m2 n m n := (k2.sm fun i hi => by simp only [slW]; omega).trans fun i _ => by rw [w1]
  have a3 := a3.trans (sm _ (by omega))
  have c3 := c3.trans (sm _ (by omega))
  refine T.app (T.mono (neg_ok H ((k3.g _ (by decide)).trans x2) (e := e / 2) (by omega) ((k3.g _ (by decide)).trans b2) (c3.lt (ht _ (by omega) (by omega) (by omega)))) fun m4 ⟨a4, c4, k4⟩ => ?_)
  have h14 : m4.g .x14 = m.ln 0 := by rw [k4.g _ (by decide), k3.g _ (by decide), k2.g _ (by decide), g14]
  have h15 : m4.g .x15 = m.ln 1 := by rw [k4.g _ (by decide), k3.g _ (by decide), k2.g _ (by decide), g15]
  have k5 := kv_setV m4 .v30 (setLane (m4.v .v30) 64 0 (m4.g .x14))
  refine T.cons (ins_ex (by decide)) (T.cons (ins_ex (by decide)) (T.nil ?_))
  have l0 : (m4.setV .v30 (setLane (m4.v .v30) 64 0 (m4.g .x14))).ln 0 = m.ln 0 := (ln_set _ (by decide) (by decide) _).trans h14
  generalize m4.setV .v30 (setLane (m4.v .v30) 64 0 (m4.g .x14)) = m5 at *
  have k6 := kv_setV m5 .v30 (setLane (m5.v .v30) 64 1 (m5.g .x15))
  have l1 : (m5.setV .v30 (setLane (m5.v .v30) 64 1 (m5.g .x15))).ln 0 = m.ln 0 ∧ (m5.setV .v30 (setLane (m5.v .v30) 64 1 (m5.g .x15))).ln 1 = m.ln 1 :=
    ⟨(ln_set _ (by decide) (by decide) _).trans l0, (ln_set _ (by decide) (by decide) _).trans ((k5.g _ (by decide)).trans h15)⟩
  generalize m5.setV .v30 (setLane (m5.v .v30) 64 1 (m5.g .x15)) = m6 at *
  have s6 (n : Nat) : Sm m6 n m4 n := (k6.sm fun _ _ => id).trans (k5.sm fun _ _ => id)
  have fr : Kv pkR lpV pkW m m6 := by
    have f1 := (k1.trans k2 (by decide) (by decide) fun j hj => by simp only [slW] at hj; omega).trans k3 (by decide) (by decide) fun j hj => by omega
    exact ((f1.trans (k4.kv []) (by decide) (by simp) fun j hj => by simp only [slW] at hj; omega).trans k5 (by simp) (by decide) fun _ h => absurd h id).trans k6 (by simp) (by decide) fun _ h => absurd h id
  have t3 : Sm m6 13 m (26 + 3 * OddWin.ix e) := ((s6 _).trans (k4.sm fun i hi => by simp only [slW]; omega)).trans a3
  refine ⟨c.kv fr (by decide) (by decide), l1.1, l1.2, t3.lt (ht _ (by omega) (by omega) (by omega)), (s6 _).lt a4, by rw [hE]; exact t3.ev, ?_, ?_, fr⟩
  · rw [hE, (s6 _).ev, c4, c3.ev]
    exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl
  · rw [hE, ← q2]
    have t : Sm m6 15 m2 15 := ((s6 _).trans (k4.sm fun i hi => by simp only [slW]; omega)).trans (k3.sm fun i hi => by simp only [entW]; omega)
    exact congrArg (· + _) (wnum_congr fun i hi => congrArg BitVec.toNat (t i hi))

/-- The call of the entry's selection, which changes `x30` too. -/
theorem pickF_ok (H : Crv C) {m : M} (c : Cx b m) (hb : 666 ≤ b.n) (ht : Tb m 15) : T b pick m (Pick (.x30 :: pkR) b C m) := by
  refine T.call fun n gn vn wn => ?_
  have cn : Cx b n := ⟨(gn _ (by decide) (by decide) (by decide)).trans c.x0, (congrArg _ (gn _ (by decide) (by decide) (by decide))).trans c.msk⟩
  have sl : n.sl = m.sl := funext fun j => funext fun i => by unfold M.sl M.l; rw [wn]
  have hev : ev C.p n = ev C.p m := funext fun j => by unfold ev; rw [sl]
  have ln (i : Nat) : n.ln i = m.ln i := by unfold M.ln; rw [vn]
  have tn : Tb n 15 := by unfold Tb; rw [sl]; exact ht
  refine T.mono (pick_ok H cn hb tn) fun m' p => ⟨p.fr.g .x30 (by decide), ?_⟩
  have l0 := p.ln0
  have l1 := p.ln1
  have x := p.x
  have y := p.y
  have k := p.k
  rw [ln] at l0 l1
  rw [sl, hev] at x y
  rw [sl] at k
  refine ⟨p.cx, l0, l1, p.bx, p.by', x, y, k, ⟨fun r hr => ?_, fun r hr => (p.fr.v r hr).trans (by rw [vn]), fun i hi => (p.fr.w i hi).trans (by rw [wn])⟩⟩
  have h30 : r ≠ .x30 := fun e => hr (by rw [e]; exact List.mem_cons_self ..)
  have hk : r ∉ pkR := fun e => hr (List.mem_cons_of_mem _ e)
  refine (p.fr.g r hk).trans (gn r h30 (fun e => hk (by rw [e]; decide)) fun e => hk (by rw [e]; decide))

/-- A digit's window, on top of the scalar's bits that are left. -/
theorem win_bits {k j : Nat} (hj : 1 ≤ j) (hj' : j ≤ 104) {R : Nat} (hR : R = (2 ^ 64) ^ 9) :
    k * (2 ^ 55 * 32 ^ (104 - j)) % R * 32 / R = k / 2 / 32 ^ (j - 1) % 32 ∧
      k * (2 ^ 55 * 32 ^ (104 - j)) % R * 32 % R = k * (2 ^ 55 * 32 ^ (104 - (j - 1))) % R := by
  have e : R = 2 ^ 55 * 32 ^ (104 - j) * (2 * 32 ^ (j - 1) * 32) := by
    have h : (32 : Nat) ^ 104 = 32 ^ (104 - j) * (32 ^ (j - 1) * 32) := by rw [← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
    rw [hR, show ((2 : Nat) ^ 64) ^ 9 = 2 ^ 55 * 32 ^ 104 * 2 by decide, h]
    grind
  have hD : 0 < 2 ^ 55 * 32 ^ (104 - j) := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  constructor
  · generalize 2 ^ 55 * 32 ^ (104 - j) = D at e hD
    rw [e, Nat.mul_comm k, Nat.mul_mod_mul_left, ← Nat.mul_assoc D, Nat.mul_div_mul_right _ _ (by decide), Nat.mul_div_mul_left _ _ hD, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul]
  · rw [Nat.mod_mul_mod, show 104 - (j - 1) = 104 - j + 1 by omega, Nat.pow_add 32 (104 - j) 1, Nat.pow_one, ← Nat.mul_assoc (2 ^ 55) (32 ^ (104 - j)) 32, ← Nat.mul_assoc k _ 32]

/-- The vector registers a doubling may write: all but `v8`–`v15` and `v30`. -/
abbrev dblV : List VReg := [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23, .v24, .v25, .v26, .v27,
  .v28, .v29, .v31]
/-- The words a doubling may write: the steps', and words 144 to 233, between slot 15 and the table. -/
abbrev dblW : Nat → Prop := fun j => j < 117 ∨ 144 ≤ j ∧ j < 234
/-- The vector registers the loop writes. -/
abbrev lpW : List VReg := lpV ++ [.v21, .v22, .v23, .v25, .v26, .v27, .v28, .v29]
/-- The words the loop writes. -/
abbrev lpWW : Nat → Prop := fun j => j < 234

/-- With `j` digits left. -/
structure LInv (b : Area) (P : Point C) (k : Nat) (V : Prop) (m₀ : M) (j : Nat) (m : M) : Prop where
  t : Tbl b 16 P m
  ln0 : m.ln 0 = BitVec.ofNat 64 j
  ln1 : m.ln 1 = m₀.ln 1
  bd : Bd accV m
  le : j ≤ 104
  a : V → InvJ C (ev C.p m 4) (ev C.p m 5) (ev C.p m 6) (mul (OddWin.oS 105 k j) P)
  d : V → wnum (m.sl 15) = k * (2 ^ 55 * 32 ^ (104 - j)) % (2 ^ 64) ^ 9
  fr : Kv tR lpW lpWW m₀ m

/-- A doubling of the accumulator, which writes no more than `dblV` and `dblW`. -/
def DblOk (C : Curve) (b : Area) (D : Prog isa) : Prop :=
  ∀ m : M, Cx b m → Bd accV m → T b D m fun m' => Cx b m' ∧ Bd accV m' ∧
    (ev C.p m' 4, ev C.p m' 5, ev C.p m' 6) = dblJF (ev C.p m 4) (ev C.p m 5) (ev C.p m 6) ∧ Kv stepR dblV dblW m m'

theorem dbl1_dok (H : Crv C) : DblOk C b dbl1 := fun m c hB =>
  T.mono (dbl1_ok H c hB) fun m' ⟨b1, ⟨d1, _⟩, k1⟩ => ⟨c.kv k1 (by decide) (by decide), fun i hi => b1 i ((by decide : ∀ i ∈ accV, i ∈ [4, 5, 6, 8, 10]) i hi), d1,
    (Kv.refl stepR dblV dblW m).trans k1 (fun _ h => h) (by decide) fun _ h => .inl h⟩

/-- The words a mixed addition may write: a doubling's, and slot 13. -/
abbrev mdW : Nat → Prop := fun j => j < 126 ∨ 144 ≤ j ∧ j < 234

/-- A mixed addition of the affine point in slots 13 and 14 to the accumulator, which writes no more than `dblV` and `mdW`. -/
def MaddOk (C : Curve) (b : Area) (A : Prog isa) : Prop :=
  ∀ m : M, Cx b m → Bd [4, 5, 6, 13, 14] m → T b A m fun m' => Cx b m' ∧ Bd accV m' ∧
    (ev C.p m' 4, ev C.p m' 5, ev C.p m' 6) = maddJF (ev C.p m 4) (ev C.p m 5) (ev C.p m 6) (ev C.p m 13) (ev C.p m 14) ∧
    Kv stepR dblV mdW m m'

theorem madd1_mok (H : Crv C) : MaddOk C b madd1 := fun m c hB =>
  T.mono (steps_ev H.z rfl (maddS 13 14) c.x0 c.msk hB (by decide)) fun m' ⟨b', e', k⟩ =>
    ⟨c.kp k (by decide) (by decide), fun n hn => b' n ((by decide : ∀ n ∈ accV, n ∈ outV [4, 5, 6, 13, 14] (maddS 13 14)) n hn),
      by rw [e' 4 (by decide), e' 5 (by decide), e' 6 (by decide)]; exact maddS_ev _,
      (Kv.refl stepR dblV mdW m).trans (k.kv []) (fun _ h => h) (by simp) fun j hj => .inl (by simp only [stW] at hj; omega)⟩

theorem dblP (H : Crv C) {D : Prog isa} (hD : DblOk C b D) {P : Point C} (hP : onCurve C P = true) {m : M} (c : Cx b m) (hB : Bd accV m) {V : Prop} {k : Nat}
    (h : V → InvJ C (ev C.p m 4) (ev C.p m 5) (ev C.p m 6) (mul k P)) :
    T b D m fun m' => Cx b m' ∧ Bd accV m' ∧ (V → InvJ C (ev C.p m' 4) (ev C.p m' 5) (ev C.p m' 6) (mul (2 * k) P)) ∧ Kv stepR dblV dblW m m' :=
  T.mono (hD m c hB) fun m' ⟨c1, b1, d1, k1⟩ => ⟨c1, b1, fun hv => by
    have := (h hv).dbl' H.law H.am3 (H.law.onCurve_mul hP _) d1
    rwa [H.law.add_mul_mul hP, ← Nat.two_mul] at this, k1⟩

theorem body_ok (H : Crv C) {D : Prog isa} (hD : DblOk C b D) {A : Prog isa} (hA : MaddOk C b A) {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity) (hb : 666 ≤ b.n) {k : Nat} {V : Prop} (hk : V → k % 2 = 1 ∧ k < C.n) {m₀ m : M} {j : Nat}
    (I : LInv b P k V m₀ (j + 1) m) : T b (body D A) m fun m' => LInv b P k V m₀ j m' ∧ (m'.g T0 = 0 ↔ j = 0) := by
  have hj := I.le
  refine T.seq (T.mono (pickF_ok H I.t.cx hb I.t.tb) fun m1 p => ?_)
  have s1 (n : Nat) (h : n < 13 ∨ 16 ≤ n) : Sm m1 n m n := p.fr.sm fun i hi => by simp only [pkW]; omega
  have b1 : Bd accV m1 := fun n hn => (s1 n (.inl ((by decide : ∀ n ∈ accV, n < 13) n hn))).lt (I.bd n hn)
  have a1 : V → InvJ C (ev C.p m1 4) (ev C.p m1 5) (ev C.p m1 6) (mul (OddWin.oS 105 k (j + 1)) P) := fun hv => by
    rw [(s1 4 (by decide)).ev, (s1 5 (by decide)).ev, (s1 6 (by decide)).ev]; exact I.a hv
  refine T.seq (T.mono (dblP H hD hP p.cx b1 a1) fun m2 ⟨c2, b2, a2, k2⟩ => ?_)
  refine T.seq (T.mono (dblP H hD hP c2 b2 a2) fun m3 ⟨c3, b3, a3, k3⟩ => ?_)
  refine T.seq (T.mono (dblP H hD hP c3 b3 a3) fun m4 ⟨c4, b4, a4, k4⟩ => ?_)
  refine T.seq (T.mono (dblP H hD hP c4 b4 a4) fun m₅ ⟨c₅, b₅, a₅, k₅⟩ => ?_)
  refine T.seq (T.mono (dblP H hD hP c₅ b₅ a₅) fun m5 ⟨c5, b5, a5, k5⟩ => ?_)
  have kd := (((k2.trans k3 (fun _ h => h) (fun _ h => h) fun _ h => h).trans k4 (fun _ h => h) (fun _ h => h) fun _ h => h).trans k₅ (fun _ h => h) (fun _ h => h) fun _ h => h).trans k5 (fun _ h => h) (fun _ h => h) fun _ h => h
  have s5 (n : Nat) (h : 13 ≤ n) (h' : n < 74) (h'' : n < 16 ∨ 26 ≤ n) : Sm m5 n m1 n := kd.sm fun i hi => by simp only [dblW]; omega
  have B5 : Bd [4, 5, 6, 13, 14] m5 := fun n hn i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl
    · exact b5 4 (by decide) i hi
    · exact b5 5 (by decide) i hi
    · exact b5 6 (by decide) i hi
    · exact (s5 13 (by decide) (by decide) (by decide)).lt p.bx i hi
    · exact (s5 14 (by decide) (by decide) (by decide)).lt p.by' i hi
  refine T.seq (T.mono (hA m5 c5 B5) fun m6 ⟨c6, b6, e6, k6⟩ => ?_)
  have l5 : m6.v .v30 = m1.v .v30 := by rw [k6.v _ (by decide)]; exact kd.v _ (by decide)
  refine T.mono (next_ok m6 (k := j) ?_ (by omega)) fun m7 ⟨n0, n1, n2, k7⟩ => ⟨?_, n2⟩
  · exact (congrArg (BitVec.extractLsb' (64 * 0) 64) l5).trans (p.ln0.trans I.ln0)
  have s7 (n : Nat) : Sm m7 n m6 n := k7.sm fun _ _ => id
  have s6 (n : Nat) (h : 15 ≤ n) (h' : n < 74) (h'' : n < 16 ∨ 26 ≤ n) : Sm m7 n m1 n := ((s7 n).trans (k6.sm fun i hi => by simp only [mdW]; omega)).trans (s5 n (by omega) h' h'')
  have fr : Kv tR lpW lpWW m m7 := by
    have f1 := ((Kv.refl tR lpW lpWW m).trans p.fr (by decide) (by decide) fun _ h => by have := h.2; omega).trans kd (by decide) (by decide) fun j hj => by simp only [dblW] at hj; omega
    exact (f1.trans k6 (by decide) (by decide) fun j hj => by simp only [mdW] at hj; omega).trans k7 (by decide) (by decide) fun _ h => absurd h id
  have tb {n : Nat} (h : 26 ≤ n) (h' : n < 74) : Sm m7 n m n := (s6 n (by omega) h' (.inr h)).trans (s1 n (.inr (by omega)))
  have hw : wnum (m1.sl 15) < (2 ^ 64) ^ 9 := wnum_lt fun i _ => (m1.w _).isLt
  have hq : m.sl 15 8 / 2 ^ 59 = wnum (m.sl 15) * 32 / (2 ^ 64) ^ 9 ∧ wnum (m1.sl 15) = wnum (m.sl 15) * 32 % (2 ^ 64) ^ 9 := by
    rw [← p.k]
    generalize (2 ^ 64) ^ 9 = R at hw
    exact ⟨by rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hw, Nat.zero_add], by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw]⟩
  refine ⟨⟨c6.kv k7 (by decide) (by decide), fun n h1 h2 h3 => (tb (by omega) (by omega)).lt (I.t.tb n h1 h2 h3), fun i hi => ?_⟩, n0,
    n1.trans ((congrArg (BitVec.extractLsb' (64 * 1) 64) l5).trans (p.ln1.trans I.ln1)), fun n hn => (s7 n).lt (b6 n hn), by omega, fun hv => ?_, fun hv => ?_,
    I.fr.trans fr (fun _ h => h) (fun _ h => h) fun _ h => h⟩
  · unfold Ent
    rw [(tb (by omega) (by omega)).ev, (tb (by omega) (by omega)).ev]
    exact I.t.e i hi
  · obtain ⟨hk1, hk2⟩ := hk hv
    have w := win_bits (k := k) (j := j + 1) (by omega) hj (R := (2 ^ 64) ^ 9) rfl
    have hd := I.d hv
    have hoe : m.sl 15 8 / 2 ^ 59 = OddWin.oe 105 k j := by rw [hq.1, hd, w.1, OddWin.oe_bits hk1 (by omega)]; rfl
    have px := p.x
    have py := p.y
    rw [hoe] at px py
    have hix : OddWin.ix (OddWin.oe 105 k j) < 16 := by have := OddWin.oe_lt 105 k j; unfold OddWin.ix; split <;> omega
    have hE := I.t.e _ hix
    unfold Ent at hE
    rw [← px] at hE
    have hE := OddWin.ent_pt py hE
    rw [← (s5 13 (by decide) (by decide) (by decide)).ev, ← (s5 14 (by decide) (by decide) (by decide)).ev] at hE
    obtain ⟨q0, q1, -⟩ := OddWin.loop_noexc (J := 105) (j := j) H.law H.ord hP hP0 H.n2 H.n5 H.n1 hk1 hk2 (by omega)
    have a5 := a5 hv
    rw [show 2 * (2 * (2 * (2 * (2 * OddWin.oS 105 k (j + 1))))) = 32 * OddWin.oS 105 k (j + 1) by omega] at a5
    have := a5.maddE H.law H.am3 (H.law.onCurve_mul hP _) (OddWin.onCurve_oddPt H.law hP 105 k j) q0 q1 hE
    rw [OddWin.win_add H.law hP hk1 (by omega)] at this
    rw [Prod.mk.injEq, Prod.mk.injEq] at e6
    rw [(s7 4).ev, (s7 5).ev, (s7 6).ev, e6.1, e6.2.1, e6.2.2]
    exact this
  · have e15 : wnum (m7.sl 15) = wnum (m1.sl 15) := wnum_congr fun i hi => congrArg BitVec.toNat (s6 15 (by decide) (by decide) (by decide) i hi)
    rw [e15, hq.2, I.d hv]
    exact (win_bits (k := k) (j := j + 1) (by omega) hj (R := (2 ^ 64) ^ 9) rfl).2

abbrev mlW : Nat → Prop := fun j => j < 234

/-- What the multiplication leaves: the result's `X`, and its `Z²`. -/
structure Mul (P : Point C) (K : Nat) (m m' : M) : Prop where
  ln1 : m'.ln 1 = m.ln 1
  r : ∃ X Y Z, Two C m' 16 X ∧ Two C m' 18 (Z * Z) ∧ (1 ≤ K → K < C.n → InvJ C X Y Z (mul (OddWin.oddK C.n K) P))
  fr : Kv tR lpW mlW m m'

theorem mult_ok (H : Crv C) {D : Prog isa} (hD : DblOk C b D) {A : Prog isa} (hA : MaddOk C b A) {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity) (hb : 666 ≤ b.n) {m : M} (t : Tbl b 16 P m) (hn : wnum (m.sl 19) = C.n) :
    T b (mult D A) m (Mul P (wnum (m.sl 18)) m) := by
  refine T.seq ?_
  simp only [List.append_assoc]
  refine T.app (T.mono (digits_ok t.cx.x0 (k := 18) (n := 19) (by decide) (by decide) (.inr rfl) (by decide)) fun m1 ⟨q1, k1⟩ => ?_)
  rw [hn] at q1
  generalize wnum (m.sl 18) = K at *
  have c1 := t.cx.kp k1 (by decide) (by decide)
  refine T.app (T.mono (cp_ok c1.x0 (n := 26) (o := 4) (by decide) (by decide)) fun m2 ⟨s2, k2⟩ => ?_)
  have c2 := c1.kp k2 (by decide) (by decide)
  refine T.app (T.mono (cp_ok c2.x0 (n := 27) (o := 5) (by decide) (by decide)) fun m3 ⟨s3, k3⟩ => ?_)
  have c3 := c2.kp k3 (by decide) (by decide)
  refine T.app (T.mono (one_ok c3.x0 (n := 6) (by decide)) fun m4 ⟨s4, k4⟩ => ?_)
  have c4 := c3.kp k4 (by decide) (by decide)
  refine T.mono (cnt_ok m4 (n := 104) (by decide)) fun m5 ⟨n0, n1, k5⟩ => ?_
  have f5 : Kv tR lpW lpWW m m5 := by
    have f1 := ((Kv.refl tR lpW lpWW m).trans (k1.kv []) (by decide) (by simp) fun j hj => by simp only [slW] at hj; omega).trans (k2.kv []) (by decide) (by simp) fun j hj => by simp only [slW] at hj; omega
    exact ((f1.trans (k3.kv []) (by decide) (by simp) fun j hj => by simp only [slW] at hj; omega).trans (k4.kv []) (by decide) (by simp) fun j hj => by simp only [slW] at hj; omega).trans k5 (by decide) (by decide) fun _ h => absurd h id
  have a (n : Nat) (h : 26 ≤ n ∧ n < 74) : Sm m5 n m n := f5.sm fun i hi => by simp only [lpWW]; omega
  have a4 : Sm m5 4 m 26 := (k5.sm fun _ _ => id).trans ((k4.sm (by intro i hi; simp only [slW]; omega)).trans ((k3.sm (by intro i hi; simp only [slW]; omega)).trans (s2.trans (k1.sm (by intro i hi; simp only [slW]; omega)))))
  have a5 : Sm m5 5 m 27 := (k5.sm fun _ _ => id).trans ((k4.sm (by intro i hi; simp only [slW]; omega)).trans (s3.trans ((k2.sm (by intro i hi; simp only [slW]; omega)).trans (k1.sm (by intro i hi; simp only [slW]; omega)))))
  have a6 : Sm m5 6 m4 6 := k5.sm fun _ _ => id
  have a15 : Sm m5 15 m1 15 := (k5.sm fun _ _ => id).trans ((k4.sm (by intro i hi; simp only [slW]; omega)).trans ((k3.sm (by intro i hi; simp only [slW]; omega)).trans (k2.sm (by intro i hi; simp only [slW]; omega))))
  have e6 : ev C.p m5 6 = 1 := a6.ev.trans ((congrArg (Fin.ofNat C.p) (num_congr s4)).trans (by rw [show num (fun i => if i = 0 then 1 else 0) = 1 by decide]; rfl))
  have hK (hv : 1 ≤ K ∧ K < C.n) : OddWin.oddK C.n K % 2 = 1 ∧ OddWin.oddK C.n K < C.n := ⟨OddWin.oddK_odd H.n2 (by omega), (OddWin.oddK_lt hv.1 hv.2).2⟩
  have I0 : LInv b P (OddWin.oddK C.n K) (1 ≤ K ∧ K < C.n) m (103 + 1) m5 := by
    refine ⟨⟨c4.kv k5 (by decide) (by decide), fun n h1 h2 h3 => (a n (by omega)).lt (t.tb n h1 h2 h3), fun i hi => ?_⟩, n0, n1.trans ?_, fun n hn => ?_, by decide, fun hv => ?_, fun hv => ?_, f5⟩
    · unfold Ent
      rw [(a _ (by omega)).ev, (a _ (by omega)).ev]
      exact t.e i hi
    · exact congrArg (BitVec.extractLsb' (64 * 1) 64) ((congrFun k4.v _).trans ((congrFun k3.v _).trans ((congrFun k2.v _).trans (congrFun k1.v _))))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl
      · exact a4.lt (t.tb 26 (by decide) (by decide) (by decide))
      · exact a5.lt (t.tb 27 (by decide) (by decide) (by decide))
      · exact a6.lt fun i hi => by rw [s4 i hi]; split <;> decide
    · obtain ⟨h1, h2⟩ := hK hv
      rw [show (103 + 1 : Nat) = 105 - 1 from rfl, (OddWin.oe_top (J := 105) h1 (by decide) (Nat.le_trans (Nat.le_of_lt (Nat.lt_trans h2 H.n4)) (by decide))).2, a4.ev, a5.ev, e6]
      exact t.e 0 (by decide)
    · have h2 := Nat.lt_trans (hK hv).2 H.n4
      refine ((wnum_congr fun i hi => congrArg BitVec.toNat (a15 i hi)).trans (q1 hv.2 H.n4)).trans ?_
      rw [show 2 ^ 55 * 32 ^ (104 - (103 + 1)) = 2 ^ 55 by decide, Nat.mod_eq_of_lt]
      rw [show ((2 : Nat) ^ 64) ^ 9 = (2 ^ 64) ^ 8 * 2 ^ 9 * 2 ^ 55 by decide]
      exact Nat.mul_lt_mul_of_pos_right h2 (by decide)
  refine T.seq (T.mono (T.loop (LInv b P (OddWin.oddK C.n K) (1 ≤ K ∧ K < C.n) m) (fun i m' I => body_ok H hD hA hP hP0 hb hK I) (fun _ h => h) I0) fun m6 I => ?_)
  refine T.seq (T.mono (steps_ev H.z rfl [⟨7, .sc 1 6, none, .no⟩] I.t.cx.x0 I.t.cx.msk I.bd (by decide)) fun m7 ⟨b7, e7, k7⟩ => ?_)
  have v7 : m7.ln 1 = m.ln 1 := (congrArg (BitVec.extractLsb' (64 * 1) 64) (congrFun k7.v _)).trans I.ln1
  have c7 := I.t.cx.kp k7 (by decide) (by decide)
  refine T.app (T.mono (words_ok c7.x0 (n := 4) (o := 16) (by decide) (by decide)) fun m8 ⟨s8, k8⟩ => ?_)
  have c8 := c7.kp k8 (by decide) (by decide)
  refine T.mono (words_ok c8.x0 (n := 7) (o := 18) (by decide) (by decide)) fun m9 ⟨s9, k9⟩ => ?_
  have x8 := words_ev H (b7 4 (by decide)) s8
  have t7 : Sm m8 7 m7 7 := k8.sm fun i hi => by omega
  have x9 := words_ev H (t7.lt (b7 7 (by decide))) s9
  have o1 : Fin.ofNat C.p 1 = 1 := rfl
  rw [t7.ev, e7 7 (by decide)] at x9
  rw [e7 4 (by decide)] at x8
  have z7 : evs (ev C.p m6) [⟨7, .sc 1 6, none, .no⟩] 7 = ev C.p m6 6 * ev C.p m6 6 := by
    simp only [evs, upd, Step.ev, Fo.ev, Ad.ev, ite_true, o1]
    grind
  have z4 : evs (ev C.p m6) [⟨7, .sc 1 6, none, .no⟩] 4 = ev C.p m6 4 := rfl
  rw [z7] at x9
  rw [z4] at x8
  refine ⟨?_, ⟨_, ev C.p m6 5, _, x8.sm (k9.sm fun i hi => by omega) (k9.sm fun i hi => by omega), x9, fun h1 h2 => ?_⟩, ?_⟩
  · exact (congrArg (BitVec.extractLsb' (64 * 1) 64) ((congrFun k9.v _).trans (congrFun k8.v _))).trans v7
  · have := I.a ⟨h1, h2⟩
    rwa [OddWin.oS_zero (hK ⟨h1, h2⟩).1 (by decide)] at this
  · have f1 := ((Kv.refl tR lpW mlW m).trans I.fr (fun _ h => h) (fun _ h => h) fun j hj => by simp only [lpWW] at hj; omega).trans (k7.kv []) (by decide) (by simp) fun j hj => by simp only [stW] at hj; omega
    exact (f1.trans (k8.kv []) (by decide) (by simp) fun j hj => by omega).trans (k9.kv []) (by decide) (by simp) fun j hj => by omega

end VG.Proof.Fe58.AArch64
