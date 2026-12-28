module
public import Rind.Armv7.ChaCha20.Types
public import Rind.Armv7.Poly1305
public import Rind.Armv7.Poly1305Encoding
@[expose] public section
open Aeneas Aeneas.Std

/-!
# What armv7's Poly1305 routines compute, as HOL Light states it

The definitions transliterate `proofs/hol-light/armv7/poly1305_limbs.ml`'s and
`poly1305_arm.ml`'s over one lane's five digits, `Limbs` standing for HOL
Light's tuple of five numbers. `Rind.Armv7.Generated.Poly1305` states the
assembly's results with them, so an axiom there means what its theorem does
only as far as these do.

The theorems are `POLY1305_ADDMUL26`, `POLY1305_GROUPS_FIELD`, and
`POLY1305_RUN_FIELD`, proven here in Lean: the digits stay below `2 ^ 27`, and
modulo `2 ^ 130 - 5` a call folds its blocks into each lane as `absorb` does.
-/

namespace rind.armv7.chacha20

instance : Inhabited low.arm.poly1305_arm.Fe1305x2 := ⟨⟨Std.Array.repeat 12#usize 0#u32⟩⟩

end rind.armv7.chacha20

namespace rind.armv7.poly1305
open rind.spec

/-- `poly1305_bounded`: every digit is below `2 ^ n`. -/
def Limbs.Bounded (n : Nat) (x : Limbs) : Prop :=
  x.a < 2^n ∧ x.b < 2^n ∧ x.c < 2^n ∧ x.d < 2^n ∧ x.e < 2^n

instance (n : Nat) (x : Limbs) : Decidable (x.Bounded n) := by
  unfold Limbs.Bounded; infer_instance

/-- `poly1305_add26`: digitwise addition. -/
def Limbs.plus (x y : Limbs) : Limbs :=
  ⟨x.a+y.a, x.b+y.b, x.c+y.c, x.d+y.d, x.e+y.e⟩

theorem Limbs.Bounded.weaken {x : Limbs} {m n : Nat} (h : x.Bounded m) (le : m ≤ n) :
    x.Bounded n := by
  have hpow : 2^m ≤ 2^n := Nat.pow_le_pow_right (by decide) le
  obtain ⟨a,b,c,d,e⟩ := h
  exact ⟨lt_of_lt_of_le a hpow, lt_of_lt_of_le b hpow, lt_of_lt_of_le c hpow,
    lt_of_lt_of_le d hpow, lt_of_lt_of_le e hpow⟩

theorem Limbs.plus_bound {x y : Limbs} (hx : x.Bounded 27) (hy : y.Bounded 27) :
    (x.plus y).Bounded 28 := by
  obtain ⟨a,b,c,d,e⟩ := hx
  obtain ⟨f,g,h,i,j⟩ := hy
  simp only [Limbs.Bounded, Limbs.plus]
  omega

theorem Limbs.plus_value (x y : Limbs) : (x.plus y).value = x.value + y.value := by
  simp only [Limbs.plus, Limbs.value]
  omega

/-- `poly1305_convolution`: the product's digits, those past `2 ^ 130` folded by 5. -/
def convolution (x y : Limbs) : Limbs :=
  ⟨x.a*y.a + 5*(x.b*y.e + x.c*y.d + x.d*y.c + x.e*y.b),
   x.a*y.b + x.b*y.a + 5*(x.c*y.e + x.d*y.d + x.e*y.c),
   x.a*y.c + x.b*y.b + x.c*y.a + 5*(x.d*y.e + x.e*y.d),
   x.a*y.d + x.b*y.c + x.c*y.b + x.d*y.a + 5*(x.e*y.e),
   x.a*y.e + x.b*y.d + x.c*y.c + x.d*y.b + x.e*y.a⟩

/-- `poly1305_carry26`: the two interleaved carry chains, from digits 0 and 3. -/
def carry26 (x : Limbs) : Limbs :=
  let t1 := x.b + x.a / 2^26
  let t4 := x.e + x.d / 2^26
  let t2 := x.c + t1 / 2^26
  let t0 := x.a % 2^26 + 5*(t4 / 2^26)
  let t3 := x.d % 2^26 + t2 / 2^26
  ⟨t0 % 2^26, t1 % 2^26 + t0 / 2^26, t2 % 2^26, t3 % 2^26, t4 % 2^26 + t3 / 2^26⟩

/-- `poly1305_addmul26`: `(x + c) * y`, carried. -/
def addmul26 (x y c : Limbs) : Limbs := carry26 (convolution (x.plus c) y)

/-- `poly1305_split26`: the radix-26 digits of `m`, the last unreduced. -/
def split26 (m : Nat) : Limbs :=
  ⟨m % 2^26, (m / 2^26) % 2^26, (m / 2^52) % 2^26, (m / 2^78) % 2^26, m / 2^104⟩

/-- `poly1305_msg_digits` of `poly1305_words128`: a block's four words at their
bit positions within the digits, and the one bit above the block. -/
def msgDigits (m : BitVec 128) : Limbs :=
  ⟨(m.extractLsb' 0 32).toNat, 2^6 * (m.extractLsb' 32 32).toNat, 2^12 * (m.extractLsb' 64 32).toNat,
   2^18 * (m.extractLsb' 96 32).toNat, 2^24⟩

/-- `poly1305_pair_step`: one block into a lane. -/
def pairStep (h k : Limbs) (m : BitVec 128) : Limbs := carry26 ((convolution h k).plus (msgDigits m))

/-- `poly1305_group_step`: two of a lane's blocks at once, `l` the square of `k`. -/
def groupStep (h k l : Limbs) (m n : BitVec 128) : Limbs :=
  carry26 (((convolution h l).plus (convolution (split26 (m.toNat + 2^128)) k)).plus (msgDigits n))

/-- `poly1305_block_at` of a memory that holds `b` at the pointer and zero
past it: the sixteen bytes in front, little-endian. -/
def blockAt (b : List (BitVec 8)) : BitVec 128 := BitVec.ofNat 128 (poly1305.leNum (b.take 16))

/-- `n` groups of 64 bytes through a step that takes the bytes at its group.
The step is a parameter so that the kernel checks the equations below without
unfolding the arithmetic in it. -/
def foldGroups (f : Limbs → List (BitVec 8) → Limbs) : Nat → List (BitVec 8) → Limbs → Limbs
  | 0, _, h => h
  | n+1, b, h => foldGroups f n (b.drop 64) (f h b)

/-- `poly1305_groups`: one lane over `n` groups of 64 bytes. -/
def groups (n : Nat) (b : List (BitVec 8)) (h a k : Limbs) : Limbs :=
  foldGroups (fun h b => groupStep h a k (blockAt b) (blockAt (b.drop 32))) n b h

/-- `poly1305_tail`: the pair of blocks after the groups, if more than 32 bytes are left. -/
def tail (t : Nat) (b : List (BitVec 8)) (h a : Limbs) : Limbs :=
  if 32 < t then pairStep h a (blockAt b) else h

/-- `poly1305_run`: one lane over `n` groups and the `t` bytes after them. -/
def run (n t : Nat) (b : List (BitVec 8)) (h a k : Limbs) : Limbs :=
  tail t (b.drop (64*n)) (groups n b h a k) a

/-! ## The arithmetic -/

theorem convolution_mod (x y : Limbs) : (convolution x y).value ≡ x.value * y.value [MOD poly1305.p] := by
  have h : (convolution x y).value + poly1305.p * (x.b*y.e + x.c*y.d + x.d*y.c + x.e*y.b +
      2^26*(x.c*y.e + x.d*y.d + x.e*y.c) + 2^52*(x.d*y.e + x.e*y.d) + 2^78*(x.e*y.e)) = x.value * y.value := by
    simp only [convolution, Limbs.value, poly1305.p]
    norm_num
    ring
  rw [← h]
  exact (Nat.add_mul_mod_self_left _ _ _).symm

theorem convolution_bound {x y : Limbs} (hx : x.Bounded 28) (hy : y.Bounded 27) :
    (convolution x y).Bounded 60 := by
  obtain ⟨xa, xb, xc, xd, xe⟩ := hx
  obtain ⟨ya, yb, yc, yd, ye⟩ := hy
  have m {u v : Nat} (hu : u < 2^28) (hv : v < 2^27) : u * v < 2^55 := by
    have := Nat.mul_lt_mul'' hu hv
    rwa [← pow_add] at this
  simp only [Limbs.Bounded, convolution]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := m xa ya; have := m xb ye; have := m xc yd; have := m xd yc; have := m xe yb; omega
  · have := m xa yb; have := m xb ya; have := m xc ye; have := m xd yd; have := m xe yc; omega
  · have := m xa yc; have := m xb yb; have := m xc ya; have := m xd ye; have := m xe yd; omega
  · have := m xa yd; have := m xb yc; have := m xc yb; have := m xd ya; have := m xe ye; omega
  · have := m xa ye; have := m xb yd; have := m xc yc; have := m xd yb; have := m xe ya; omega

theorem carry26_mod (x : Limbs) : (carry26 x).value ≡ x.value [MOD poly1305.p] := by
  simp only [Nat.ModEq, Limbs.value, carry26, poly1305.p]
  omega

theorem carry26_bound {x : Limbs} (h : x.Bounded 62) : (carry26 x).Bounded 27 := by
  simp only [Limbs.Bounded, carry26] at h ⊢
  omega

/-- `POLY1305_ADDMUL26`. -/
theorem addmul26_spec {x y c : Limbs} (hs : (x.plus c).Bounded 28) (hy : y.Bounded 27) :
    (addmul26 x y c).Bounded 27 ∧
      (addmul26 x y c).value ≡ (x.value + c.value) * y.value [MOD poly1305.p] := by
  refine ⟨carry26_bound ((convolution_bound hs hy).weaken (by decide)), ?_⟩
  rw [← Limbs.plus_value]
  exact (carry26_mod _).trans (convolution_mod _ _)

theorem split26_spec {m : Nat} (h : m < 2^130) : (split26 m).Bounded 28 ∧ (split26 m).value = m := by
  simp only [Limbs.Bounded, Limbs.value, split26]
  omega

theorem msgDigits_spec (m : BitVec 128) :
    (msgDigits m).Bounded 50 ∧ (msgDigits m).value = m.toNat + 2^128 := by
  have := m.isLt
  simp only [Limbs.Bounded, Limbs.value, msgDigits, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega

/-- `POLY1305_PAIR_STEP`. -/
theorem pairStep_spec {h k : Limbs} (hh : h.Bounded 28) (hk : k.Bounded 27) (m : BitVec 128) :
    (pairStep h k m).Bounded 27 ∧
      (pairStep h k m).value ≡ h.value * k.value + (m.toNat + 2^128) [MOD poly1305.p] := by
  have hc := convolution_bound hh hk
  obtain ⟨hm, hv⟩ := msgDigits_spec m
  constructor
  · apply carry26_bound
    simp only [Limbs.Bounded, Limbs.plus] at hc hm ⊢
    omega
  · refine (carry26_mod _).trans ?_
    rw [Limbs.plus_value, hv]
    exact (convolution_mod h k).add_right _

/-- `POLY1305_GROUP_STEP`. -/
theorem groupStep_spec {h k l : Limbs} (hh : h.Bounded 28) (hk : k.Bounded 27) (hl : l.Bounded 27)
    (m n : BitVec 128) :
    (groupStep h k l m n).Bounded 27 ∧
      (groupStep h k l m n).value ≡
        h.value * l.value + (m.toNat + 2^128) * k.value + (n.toNat + 2^128) [MOD poly1305.p] := by
  have hm := m.isLt
  obtain ⟨sb, sv⟩ := split26_spec (m := m.toNat + 2^128) (by omega)
  have hc := convolution_bound hh hl
  have hd := convolution_bound sb hk
  obtain ⟨nb, nv⟩ := msgDigits_spec n
  constructor
  · apply carry26_bound
    simp only [Limbs.Bounded, Limbs.plus] at hc hd nb ⊢
    omega
  · refine (carry26_mod _).trans ?_
    rw [Limbs.plus_value, Limbs.plus_value, nv]
    refine Nat.ModEq.add_right _ ((convolution_mod h l).add ?_)
    have h := convolution_mod (split26 (m.toNat + 2^128)) k
    rw [sv] at h
    exact h

/-! ## A call -/

theorem foldGroups_succ (f : Limbs → List (BitVec 8) → Limbs) (n : Nat) (b : List (BitVec 8)) (h : Limbs) :
    foldGroups f (n+1) b h = foldGroups f n (b.drop 64) (f h b) := rfl

theorem groups_zero (b : List (BitVec 8)) (h a k : Limbs) : groups 0 b h a k = h := rfl

theorem groups_succ (n : Nat) (b : List (BitVec 8)) (h a k : Limbs) :
    groups (n+1) b h a k =
      groups n (b.drop 64) (groupStep h a k (blockAt b) (blockAt (b.drop 32))) a k :=
  foldGroups_succ _ n b h

theorem run_zero_of_lt {t : Nat} (ht : 32 < t) (b : List (BitVec 8)) (h a k : Limbs) :
    run 0 t b h a k = pairStep h a (blockAt b) := by
  unfold run
  rw [groups_zero, Nat.mul_zero, List.drop_zero]
  exact ite_eq_left ht

theorem run_zero_of_not_lt {t : Nat} (ht : ¬ 32 < t) (b : List (BitVec 8)) (h a k : Limbs) :
    run 0 t b h a k = h := by
  unfold run
  rw [groups_zero]
  exact ite_eq_right ht

theorem run_succ (n t : Nat) (b : List (BitVec 8)) (h a k : Limbs) :
    run (n+1) t b h a k =
      run n t (b.drop 64) (groupStep h a k (blockAt b) (blockAt (b.drop 32))) a k := by
  unfold run
  rw [groups_succ, List.drop_drop, show 64*(n+1) = 64 + 64*n by omega]

theorem run_bound {t : Nat} {a k : Limbs} (ha : a.Bounded 27) (hk : k.Bounded 27) :
    ∀ (n : Nat) (b : List (BitVec 8)) (h : Limbs), h.Bounded 28 → (n ≠ 0 ∨ 32 < t) →
      (run n t b h a k).Bounded 27
  | 0, b, h, hh, ht => by
    have ht : 32 < t := by omega
    rw [run_zero_of_lt ht]
    exact (pairStep_spec hh ha _).1
  | n+1, b, h, hh, _ => by
    rw [run_succ]
    have hs := (groupStep_spec hh ha hk (blockAt b) (blockAt (b.drop 32))).1
    by_cases hn : n ≠ 0 ∨ 32 < t
    · exact run_bound ha hk n _ _ (hs.weaken (by decide)) hn
    · obtain ⟨rfl, ht⟩ : n = 0 ∧ ¬ 32 < t := by omega
      rw [run_zero_of_not_lt ht]
      exact hs

/-- A whole block in the message is `block`, with its high one bit. -/
theorem blockAt_block (msg : List (BitVec 8)) {o j : Nat} (ho : o = 16*j) (hl : o + 16 ≤ msg.length) :
    (blockAt (msg.drop o)).toNat + 2^128 = block msg j := by
  subst ho
  have len : ((msg.drop (16*j)).take 16).length = 16 := by
    simp only [List.length_take, List.length_drop]; omega
  have lt := poly1305.leNum_lt ((msg.drop (16*j)).take 16)
  rw [len] at lt
  simp only [blockAt, block, len, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_eq lt (by decide))]

/-- `POLY1305_RUN_FIELD` for both lanes: over a table holding `r ^ 2` and
`r ^ 4`, a call folds its pairs of blocks as `absorb` does. -/
theorem run_absorb (r t : Nat) (msg : List (BitVec 8)) {a₀ a₁ k₀ k₁ : Limbs}
    (ba₀ : a₀.Bounded 27) (ba₁ : a₁.Bounded 27) (bk₀ : k₀.Bounded 27) (bk₁ : k₁.Bounded 27)
    (ha₀ : a₀.value ≡ r^2 [MOD poly1305.p]) (ha₁ : a₁.value ≡ r^2 [MOD poly1305.p])
    (hk₀ : k₀.value ≡ r^4 [MOD poly1305.p]) (hk₁ : k₁.value ≡ r^4 [MOD poly1305.p]) :
    ∀ (n i x y : Nat) (h₀ h₁ : Limbs), h₀.Bounded 28 → h₁.Bounded 28 →
      h₀.value ≡ x [MOD poly1305.p] → h₁.value ≡ y [MOD poly1305.p] →
      32*i + 64*n + (if 32 < t then 32 else 0) ≤ msg.length →
      (run n t (msg.drop (32*i)) h₀ a₀ k₀).value ≡
          (absorb r msg (2*n + if 32 < t then 1 else 0) i x y).1 [MOD poly1305.p] ∧
        (run n t (msg.drop (32*i + 16)) h₁ a₁ k₁).value ≡
          (absorb r msg (2*n + if 32 < t then 1 else 0) i x y).2 [MOD poly1305.p]
  | 0, i, x, y, h₀, h₁, bh₀, bh₁, hx, hy, hl => by
    by_cases ht : 32 < t
    · rw [ite_eq_left ht] at hl
      rw [run_zero_of_lt ht, run_zero_of_lt ht, ite_eq_left ht, Nat.mul_zero, Nat.zero_add, absorb]
      have e₀ := blockAt_block msg (o := 32*i) (j := 2*i) (by omega) (by omega)
      have e₁ := blockAt_block msg (o := 32*i + 16) (j := 2*i + 1) (by omega) (by omega)
      constructor
      · refine ((pairStep_spec bh₀ ba₀ _).2.trans ?_).trans (Nat.mod_modEq _ _).symm
        rw [e₀]
        exact (hx.mul ha₀).add_right _
      · refine ((pairStep_spec bh₁ ba₁ _).2.trans ?_).trans (Nat.mod_modEq _ _).symm
        rw [e₁]
        exact (hy.mul ha₁).add_right _
    · rw [run_zero_of_not_lt ht, run_zero_of_not_lt ht, ite_eq_right ht, absorb]
      exact ⟨hx, hy⟩
  | n+1, i, x, y, h₀, h₁, bh₀, bh₁, hx, hy, hl => by
    have e₀ := blockAt_block msg (o := 32*i) (j := 2*i) (by omega) (by omega)
    have e₁ := blockAt_block msg (o := 32*i + 16) (j := 2*i + 1) (by omega) (by omega)
    have e₂ := blockAt_block msg (o := 32*i + 32) (j := 2*i + 2) (by omega) (by omega)
    have e₃ := blockAt_block msg (o := 32*i + 16 + 32) (j := 2*i + 3) (by omega) (by omega)
    obtain ⟨b₀, s₀⟩ := groupStep_spec bh₀ ba₀ bk₀ (blockAt (msg.drop (32*i))) (blockAt (msg.drop (32*i + 32)))
    obtain ⟨b₁, s₁⟩ :=
      groupStep_spec bh₁ ba₁ bk₁ (blockAt (msg.drop (32*i + 16))) (blockAt (msg.drop (32*i + 16 + 32)))
    rw [e₀, e₂] at s₀
    rw [e₁, e₃] at s₁
    have ih := run_absorb r t msg ba₀ ba₁ bk₀ bk₁ ha₀ ha₁ hk₀ hk₁ n (i+2)
      ((x*r^4 + block msg (2*i)*r^2 + block msg (2*i+2)) % poly1305.p)
      ((y*r^4 + block msg (2*i+1)*r^2 + block msg (2*i+3)) % poly1305.p)
      _ _ (b₀.weaken (by decide)) (b₁.weaken (by decide))
      ((s₀.trans (((hx.mul hk₀).add ((Nat.ModEq.refl _).mul ha₀)).add_right _)).trans (Nat.mod_modEq _ _).symm)
      ((s₁.trans (((hy.mul hk₁).add ((Nat.ModEq.refl _).mul ha₁)).add_right _)).trans (Nat.mod_modEq _ _).symm)
      (by omega)
    rw [run_succ, run_succ, List.drop_drop, List.drop_drop, List.drop_drop, List.drop_drop]
    rw [show 2*(n+1) + (if 32 < t then 1 else 0) = (2*n + if 32 < t then 1 else 0) + 2 by omega]
    simp only [show 32*(i+2) = 32*i + 64 by omega, show 32*i + 64 + 16 = 32*i + 16 + 64 by omega] at ih
    simpa only [absorb] using ih

end rind.armv7.poly1305
