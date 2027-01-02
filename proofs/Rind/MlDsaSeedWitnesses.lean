module
public import Rind.KeccakPacked
public import Rind.MlDsaSample
@[expose] public section

open rind.spec rind.spec.mldsa
namespace rind.witness.mlDsa

/-! Prove the rejection bounds for the zero seed once per parameter set.
Only the counts need evaluation, which `Rind.KeccakPacked` makes cheap. The key
bytes stay symbolic. -/

def seed := List.replicate 32 (0 : Byte)

def expanded (p : Params) (ξ : List Byte) := H (ξ ++ integerToBytes p.k 1 ++ integerToBytes p.ℓ 1) 128

private theorem mapSome {α : Type} (l : List Nat) (f : Nat → Option α)
    (h : ∀ i ∈ l, ∃ v, f i = some v) : ∃ vs, l.mapM f = some vs := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons i l ih =>
    obtain ⟨v, hv⟩ := h i (by simp)
    obtain ⟨vs, hvs⟩ := ih fun j hj => h j (by simp [hj])
    exact ⟨v :: vs, by simp [List.mapM_cons, hv, hvs]⟩

def enoughA (b : Bounds) (p : Params) (ξ : List Byte) (i j : Nat) : Prop :=
  256 ≤ (accepted (G ((expanded p ξ).take 32 ++ integerToBytes j 1 ++ integerToBytes i 1) b.rejNTT)).length

def enoughS (b : Bounds) (p : Params) (ξ : List Byte) (i : Nat) : Prop :=
  256 ≤ (etaAccepted p.η (H (((expanded p ξ).drop 32).take 64 ++ integerToBytes i 2) b.rejBounded)).length

theorem keygen (b : Bounds) (p : Params) (ξ : List Byte) (ha : ∀ i < p.k, ∀ j < p.ℓ, enoughA b p ξ i j)
    (hs : ∀ i < p.ℓ + p.k, enoughS b p ξ i) :
    ∃ pk sk, keyGenInternal p b ξ = some (pk, sk) := by
  have hA : ∃ a, expandA p b ((expanded p ξ).take 32) = some a := by
    unfold expandA
    apply mapSome
    intro i hi
    apply mapSome
    intro j hj
    have hh := ha i (List.mem_range.mp hi) j (List.mem_range.mp hj)
    unfold enoughA at hh
    simp only [rejNTTPoly, rejNTTLoop_eq _ [] (by simp), List.nil_append, ite_eq_left hh]
    exact ⟨_, rfl⟩
  let rho := ((expanded p ξ).drop 32).take 64
  have hS (i : Nat) (hi : i < p.ℓ + p.k) :
      ∃ v, rejBoundedPoly p.η b.rejBounded (rho ++ integerToBytes i 2) = some v := by
    have hh := hs i hi
    unfold enoughS at hh
    simp only [rejBoundedPoly, rejBoundedLoop_eq _ _ [] (by simp), List.nil_append, rho, ite_eq_left hh]
    exact ⟨_, rfl⟩
  obtain ⟨a, ha'⟩ := hA
  obtain ⟨s1, h1⟩ := mapSome (List.range p.ℓ) (fun i =>
    rejBoundedPoly p.η b.rejBounded (rho ++ integerToBytes i 2))
    (fun i hi => hS i (by rw [List.mem_range] at hi; omega))
  obtain ⟨s2, h2⟩ := mapSome (List.range p.k) (fun i =>
    rejBoundedPoly p.η b.rejBounded (rho ++ integerToBytes (i + p.ℓ) 2))
    (fun i hi => hS _ (by rw [List.mem_range] at hi; omega))
  have hS' : expandS p b rho = some (s1, s2) := by
    simp [expandS, h1, h2]
  unfold rho expanded at hS'
  unfold expanded at ha'
  simp only [keyGenInternal, ha', hS', Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  exact ⟨_, _, rfl⟩

/-! ## Counts the kernel can evaluate -/

open rind.spec.packed

/-- `acc` and how many of the first `n` 3-byte groups of `s` `CoeffFromThreeBytes` accepts. -/
def countA : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n + 1, s, acc => countA n (Nat.shiftRight s 24) (bif Nat.ble (Nat.mod s 0x800000) 8380416 then Nat.succ acc else acc)

/-- `acc` and how many of the first `n` nibbles of `s` are below `lim`. -/
def countS (lim : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n + 1, s, acc => countS lim n (Nat.shiftRight s 4) (bif Nat.blt (Nat.mod s 16) lim then Nat.succ acc else acc)

/-- `count` over `b` whole blocks of `w` units squeezed from `s`, then `t` more. -/
def countBlocks (count : Nat → Nat → Nat → Nat) (w t : Nat) : Nat → Nat → Nat → Nat
  | 0, s, acc => count t s acc
  | b + 1, s, acc => countBlocks count w t b (perm s) (count w s acc)

theorem countA_eq (n s acc : Nat) (r : List Byte) :
    countA n s acc + (accepted r).length = acc + (accepted (toBytes (3 * n) s ++ r)).length := by
  induction n generalizing s acc with
  | zero => rfl
  | succ n ih =>
    have hs : Nat.shiftRight (Nat.shiftRight (Nat.shiftRight s 8) 8) 8 = Nat.shiftRight s 24 := by
      change ((s >>> 8) >>> 8) >>> 8 = s >>> 24
      rw [← Nat.shiftRight_add, ← Nat.shiftRight_add]
    have hz : (coeffFromThreeBytes (BitVec.ofNat 8 s) (BitVec.ofNat 8 (s >>> 8)) (BitVec.ofNat 8 ((s >>> 8) >>> 8))).toList.length
        = bif Nat.ble (Nat.mod s 0x800000) 8380416 then 1 else 0 := by
      have e : 2 ^ 16 * (if (BitVec.ofNat 8 ((s >>> 8) >>> 8)).toNat > 127 then (BitVec.ofNat 8 ((s >>> 8) >>> 8)).toNat - 128
          else (BitVec.ofNat 8 ((s >>> 8) >>> 8)).toNat) + 2 ^ 8 * (BitVec.ofNat 8 (s >>> 8)).toNat + (BitVec.ofNat 8 s).toNat
          = s % 0x800000 := by
        simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
        split <;> omega
      change _ = bif Nat.ble (s % 0x800000) 8380416 then 1 else 0
      simp only [coeffFromThreeBytes, e]
      by_cases h : s % 0x800000 < q
      · rw [dite_eq_left h, show Nat.ble (s % 0x800000) 8380416 = true from Nat.ble_eq_true_of_le (by simp only [q] at h; omega)]; rfl
      · rw [dite_eq_right h, show Nat.ble (s % 0x800000) 8380416 = false from
          Bool.eq_false_iff.2 fun hb => h (by have := Nat.le_of_ble_eq_true hb; simp only [q]; omega)]; rfl
    rw [countA, ih, show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by omega, toBytes, toBytes, toBytes, hs]
    simp only [List.cons_append, accepted, List.length_append]
    rw [show (coeffFromThreeBytes (BitVec.ofNat 8 s) (BitVec.ofNat 8 (Nat.shiftRight s 8))
      (BitVec.ofNat 8 (Nat.shiftRight (Nat.shiftRight s 8) 8))).toList.length = _ from hz]
    cases Nat.ble (Nat.mod s 0x800000) 8380416 <;> simp; omega

theorem countS_eq (η lim : Nat) (h : ∀ b < 16, (coeffFromHalfByte η b).toList.length = bif Nat.blt b lim then 1 else 0)
    (n s acc : Nat) (r : List Byte) :
    countS lim (2 * n) s acc + (etaAccepted η r).length = acc + (etaAccepted η (toBytes n s ++ r)).length := by
  induction n generalizing s acc with
  | zero => rfl
  | succ n ih =>
    have h1 := h (s % 16) (Nat.mod_lt _ (by decide))
    have h2 := h (s / 16 % 16) (Nat.mod_lt _ (by decide))
    have e1 : (BitVec.ofNat 8 s).toNat % 16 = s % 16 := by simp only [BitVec.toNat_ofNat]; omega
    have e2 : (BitVec.ofNat 8 s).toNat / 16 = s / 16 % 16 := by simp only [BitVec.toNat_ofNat]; omega
    have hs : Nat.shiftRight (Nat.shiftRight s 4) 4 = Nat.shiftRight s 8 := (Nat.shiftRight_add s 4 4).symm
    have hm : Nat.mod (Nat.shiftRight s 4) 16 = s / 16 % 16 := congrArg (· % 16) (Nat.shiftRight_eq_div_pow s 4)
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, countS, countS, hs, ih, toBytes, List.cons_append, etaAccepted_cons,
      e1, e2, List.length_append, List.length_append, h1, h2, hm, show Nat.mod s 16 = s % 16 from rfl]
    cases Nat.blt (s % 16) lim <;> cases Nat.blt (s / 16 % 16) lim <;> simp <;> omega

/-- `len` adds up over the bytes `count` counts in units of which `w` make a block. -/
theorem countBlocks_eq (len : List Byte → Nat) (count : Nat → Nat → Nat → Nat) (R w t m : Nat)
    (hR : 0 < R ∧ R ≤ 200) (hm : m ≤ R) (hlen : len [] = 0)
    (hw : ∀ s acc r, count w s acc + len r = acc + len (toBytes R s ++ r))
    (ht : ∀ s acc r, count t s acc + len r = acc + len (toBytes m s ++ r))
    (b : Nat) (S : List Byte) (hS : S.length = 200) (acc : Nat) :
    countBlocks count w t b (ofBytes S) acc = acc + len (squeeze R (R * b + m) S) := by
  induction b generalizing S acc with
  | zero =>
    have := ht (ofBytes S) acc []
    rw [hlen, List.append_nil, Nat.add_zero] at this
    rw [countBlocks, this, Nat.mul_zero, Nat.zero_add, squeeze_first _ _ _ hm]
  | succ b ih =>
    rw [countBlocks, perm_ofBytes S (by omega), ih _ (length_keccakF S), hw,
      show R * (b + 1) + m = R + (R * b + m) by rw [Nat.mul_add]; omega, squeeze_add _ _ _ hR.1,
      squeeze_first _ _ _ (le_refl R)]

theorem enoughG (M : List Byte) (h : (Nat.blt M.length 168 &&
      Nat.ble 256 (countBlocks countA 56 18 5 (perm (start 168 shakePad M)) 0)) = true) :
    256 ≤ (accepted (G M 894)).length := by
  rw [Bool.and_eq_true] at h
  have ⟨hl, hs⟩ := absorb_short 168 shakePad M (Nat.le_of_ble_eq_true h.1) (by decide)
  have := countBlocks_eq (fun l => (accepted l).length) countA 168 56 18 54 (by decide) (by decide) rfl
    (countA_eq 56) (countA_eq 18) 5 _ hl 0
  rw [← hs, this, Nat.zero_add] at h
  exact Nat.le_of_ble_eq_true h.2

theorem enoughH (η lim : Nat) (M : List Byte)
    (hη : ∀ b < 16, (coeffFromHalfByte η b).toList.length = bif Nat.blt b lim then 1 else 0)
    (h : (Nat.blt M.length 136 &&
      Nat.ble 256 (countBlocks (countS lim) 272 146 3 (perm (start 136 shakePad M)) 0)) = true) :
    256 ≤ (etaAccepted η (H M 481)).length := by
  rw [Bool.and_eq_true] at h
  have ⟨hl, hs⟩ := absorb_short 136 shakePad M (Nat.le_of_ble_eq_true h.1) (by decide)
  have := countBlocks_eq (fun l => (etaAccepted η l).length) (countS lim) 136 272 146 73 (by decide) (by decide) rfl
    (countS_eq η lim hη 136) (countS_eq η lim hη 73) 3 _ hl 0
  rw [← hs, this, Nat.zero_add] at h
  exact Nat.le_of_ble_eq_true h.2

theorem H_128 (M : List Byte) (h : M.length < 136) : H M 128 = toBytes 128 (perm (start 136 shakePad M)) := by
  have ⟨_, hs⟩ := absorb_short 136 shakePad M h (by decide)
  rw [← hs]
  exact squeeze_first _ _ _ (by decide)

end rind.witness.mlDsa
