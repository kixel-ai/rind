module
public import Rind.Armv7.ChaCha20.Funs
public import Rind.Armv7.Poly1305Encoding
public import Rind.Armv7.Poly1305
public import Rind.Armv7.Poly1305Hol
public import Rind.Armv7.Generated.Poly1305
@[expose] public section
open rind.armv7.chacha20

open Aeneas Aeneas.Std Result

namespace rind.armv7.poly1305
open low.arm.poly1305_arm

/-- The ten live words of the aligned field-element pair, five per lane. -/
def lane (h : Fe1305x2) (i : Fin 2) : Limbs :=
  let v := h.v.val
  ⟨v[i.val]!.val, v[i.val+2]!.val, v[i.val+4]!.val, v[i.val+6]!.val, v[i.val+8]!.val⟩

/-!
`Rind.Armv7.Generated.Poly1305` states both calls of `openssl_poly1305_neon2_addmulmod`
from `OPENSSL_POLY1305_NEON2_ADDMULMOD_CORRECT` and the call of
`openssl_poly1305_neon2_blocks` from `OPENSSL_POLY1305_NEON2_BLOCKS_CORRECT`, in
rind's armv7 HOL Light proof. The first theorem keeps no two of the routine's
four pointers apart, so it covers squaring, which passes one input twice, and
the accumulator's update, which writes over its first input. The theorems here
restate the axioms modulo `2 ^ 130 - 5`; the bounds are the numerical premises
that remain for callers to prove.
-/

/-- The two words of one 64-bit read, below `2 ^ 32`. -/
theorem words_of_pair {hi lo : BitVec 32} {x y : Nat} (hx : x < 2^32) (hy : y < 2^32)
    (h : hi ++ lo = BitVec.ofNat 32 y ++ BitVec.ofNat 32 x) : lo.toNat = x ∧ hi.toNat = y := by
  have l := congrArg (BitVec.extractLsb' 0 32) h
  have u := congrArg (BitVec.extractLsb' 32 32) h
  rw [BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_right] at l
  rw [BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_left] at u
  rw [l, u, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  exact ⟨rfl, rfl⟩

/-- The five 64-bit reads that `poly1305_memory` states, as the two lanes. -/
theorem lanes_of_pairs {r : Fe1305x2} {x y : Limbs} (hx : x.Bounded 27) (hy : y.Bounded 27)
    (h : (((r.v.val[1]!).bv ++ (r.v.val[0]!).bv) = ((BitVec.ofNat 32 y.a) ++ (BitVec.ofNat 32 x.a))) ∧
      (((r.v.val[3]!).bv ++ (r.v.val[2]!).bv) = ((BitVec.ofNat 32 y.b) ++ (BitVec.ofNat 32 x.b))) ∧
      (((r.v.val[5]!).bv ++ (r.v.val[4]!).bv) = ((BitVec.ofNat 32 y.c) ++ (BitVec.ofNat 32 x.c))) ∧
      (((r.v.val[7]!).bv ++ (r.v.val[6]!).bv) = ((BitVec.ofNat 32 y.d) ++ (BitVec.ofNat 32 x.d))) ∧
      (((r.v.val[9]!).bv ++ (r.v.val[8]!).bv) = ((BitVec.ofNat 32 y.e) ++ (BitVec.ofNat 32 x.e)))) :
    lane r 0 = x ∧ lane r 1 = y := by
  obtain ⟨xa, xb, xc, xd, xe⟩ := hx
  obtain ⟨ya, yb, yc, yd, ye⟩ := hy
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  obtain ⟨a0, a1⟩ := words_of_pair (by omega) (by omega) h0
  obtain ⟨b0, b1⟩ := words_of_pair (by omega) (by omega) h1
  obtain ⟨c0, c1⟩ := words_of_pair (by omega) (by omega) h2
  obtain ⟨d0, d1⟩ := words_of_pair (by omega) (by omega) h3
  obtain ⟨e0, e1⟩ := words_of_pair (by omega) (by omega) h4
  obtain ⟨x0, x1, x2, x3, x4⟩ := x
  obtain ⟨y0, y1, y2, y3, y4⟩ := y
  constructor
  · show (⟨(r.v.val[0]!).bv.toNat, (r.v.val[2]!).bv.toNat, (r.v.val[4]!).bv.toNat, (r.v.val[6]!).bv.toNat, (r.v.val[8]!).bv.toNat⟩ : Limbs) = _
    rw [a0, b0, c0, d0, e0]
  · show (⟨(r.v.val[1]!).bv.toNat, (r.v.val[3]!).bv.toNat, (r.v.val[5]!).bv.toNat, (r.v.val[7]!).bv.toNat, (r.v.val[9]!).bv.toNat⟩ : Limbs) = _
    rw [a1, b1, c1, d1, e1]

/-- The digits of `ZERO`. -/
def zeroLimbs : Limbs := ⟨0, 0, 0, 0, 0⟩

/-- Squaring passes x twice, a zero addend, and a separate destination. -/
@[step] theorem square_spec (out x : Fe1305x2) (hx : ∀ i, (lane x i).Bounded 27) :
    square out x ⦃ r => ∀ i, (lane r i).Bounded 27 ∧
      (lane r i).value ≡ (lane x i).value^2 [MOD rind.spec.poly1305.p] ⦄ := by
  have hs (i) : ((lane x i).plus zeroLimbs).Bounded 28 := (hx i).weaken (by decide)
  have h0 := addmul26_spec (hs 0) (hx 0)
  have h1 := addmul26_spec (hs 1) (hx 1)
  apply WP.spec_mono (poly1305_square_spec_generated out x (hs 0) (hs 1) (hx 0) (hx 1))
  intro r hr
  obtain ⟨e0, e1⟩ := lanes_of_pairs (r := r) h0.1 h1.1 hr
  have fin (z : Limbs) : (z.value + zeroLimbs.value) * z.value = z.value^2 := by
    simp only [zeroLimbs, Limbs.value]; ring
  rw [fin] at h0 h1
  intro i
  match i with
  | 0 => rw [e0]; exact h0
  | 1 => rw [e1]; exact h1

/-- The in-place accumulator passes itself as both output and first input. -/
@[step] theorem addmulmod_spec (h y c : Fe1305x2)
    (hs : ∀ i, ((lane h i).plus (lane c i)).Bounded 28) (hy : ∀ i, (lane y i).Bounded 27) :
    addmulmod h y c ⦃ r => ∀ i, (lane r i).Bounded 27 ∧
      (lane r i).value ≡ ((lane h i).value + (lane c i).value) * (lane y i).value [MOD rind.spec.poly1305.p] ⦄ := by
  have h0 := addmul26_spec (hs 0) (hy 0)
  have h1 := addmul26_spec (hs 1) (hy 1)
  apply WP.spec_mono (poly1305_addmulmod_spec_generated h y c (hs 0) (hs 1) (hy 0) (hy 1))
  intro r hr
  obtain ⟨e0, e1⟩ := lanes_of_pairs (r := r) h0.1 h1.1 hr
  intro i
  match i with
  | 0 => rw [e0]; exact h0
  | 1 => rw [e1]; exact h1

/-- The powers of the clamped key at offsets 0 and 48 in the assembly table. -/
def powers (pre : Std.Array Fe1305x2 2#usize) (r : Nat) : Prop :=
  have len : pre.val.length = 2 := pre.property
  ∀ i : Fin 2,
    (lane (pre.val[0]'(by omega)) i).Bounded 27 ∧ (lane (pre.val[1]'(by omega)) i).Bounded 27 ∧
    (lane (pre.val[0]'(by omega)) i).value ≡ r^2 [MOD rind.spec.poly1305.p] ∧
    (lane (pre.val[1]'(by omega)) i).value ≡ r^4 [MOD rind.spec.poly1305.p]

/-- `pre`'s entry `i`, as the generated axiom reads it. -/
abbrev precompLane (pre : Std.Array Fe1305x2 2#usize) (i : Nat) : Fe1305x2 := pre.val[i]!

/-- `absorb` reads only the pairs it consumes, so a prefix holding them will do. -/
theorem absorb_take (r : Nat) (msg : List (BitVec 8)) (len : Nat) :
    ∀ n i a b, 32*(i+n) ≤ len → absorb r (msg.take len) n i a b = absorb r msg n i a b := by
  have at_block (j : Nat) (hj : 16*j + 16 ≤ len) : block (msg.take len) j = block msg j := by
    simp only [block, List.drop_take, List.take_take, show min 16 (len - 16*j) = 16 by omega]
  intro n
  induction n using Nat.twoStepInduction with
  | zero => intros; rfl
  | one => intro i a b h; simp only [absorb, at_block _ (by omega : 16*(2*i) + 16 ≤ len),
      at_block _ (by omega : 16*(2*i+1) + 16 ≤ len)]
  | more n ih _ =>
    intro i a b h
    simp only [absorb, at_block _ (by omega : 16*(2*i) + 16 ≤ len), at_block _ (by omega : 16*(2*i+1) + 16 ≤ len),
      at_block _ (by omega : 16*(2*i+2) + 16 ≤ len), at_block _ (by omega : 16*(2*i+3) + 16 ≤ len)]
    exact ih _ _ _ (by omega)

/-- The assembly call on the first `len` bytes of `input`, at most one MiB,
as `blocks` passes it. `blocks_consumed` gives the consumed pair count and the
bytes left, and `run_absorb` the two lanes of `absorb` for a table containing
r² and r⁴. -/
theorem neon2_blocks_spec (h : Fe1305x2) (pre : Std.Array Fe1305x2 2#usize) (input : Slice U8)
    (len : Usize) (r : Nat) (hp : powers pre r) (hh : ∀ i, (lane h i).Bounded 28)
    (hl : 32 < len.val) (hin : len.val ≤ input.val.length) (hcap : len.val ≤ 2^20) :
    neon2_blocks h pre input len ⦃ left out =>
      let count := bufferedPairs len.val
      let z := absorb r (input.val.map U8.bv) count 0 (lane h 0).value (lane h 1).value
      left.val = len.val - 32*count ∧ (∀ i, (lane out i).Bounded 27) ∧
      (lane out 0).value ≡ z.1 [MOD rind.spec.poly1305.p] ∧
      (lane out 1).value ≡ z.2 [MOD rind.spec.poly1305.p] ⦄ := by
  have hlen : (input.val.map U8.bv).length = input.val.length := List.length_map ..
  have htake : (input.val.take len.val).map U8.bv = (input.val.map U8.bv).take len.val := List.map_take ..
  have p0 : precompLane pre 0 = pre.val[0]'(by have := pre.property; simp_all) := getElem!_pos ..
  have p1 : precompLane pre 1 = pre.val[1]'(by have := pre.property; simp_all) := getElem!_pos ..
  have hp (i) : (lane (precompLane pre 0) i).Bounded 27 ∧ (lane (precompLane pre 1) i).Bounded 27 ∧
      (lane (precompLane pre 0) i).value ≡ r^2 [MOD rind.spec.poly1305.p] ∧
      (lane (precompLane pre 1) i).value ≡ r^4 [MOD rind.spec.poly1305.p] := by
    rw [p0, p1]; exact hp i
  obtain ⟨a0, k0, va0, vk0⟩ := hp 0
  obtain ⟨a1, k1, va1, vk1⟩ := hp 1
  set n := (len.val - 1) / 64 with hn
  set t := len.val - 64*n with ht
  have hnt : n ≠ 0 ∨ 32 < t := by omega
  have b0 := run_bound a0 k0 n (((input.val.take len.val).map U8.bv)) _ (hh 0) hnt
  have b1 := run_bound a1 k1 n (((input.val.take len.val).map U8.bv).drop 16) _ (hh 1) hnt
  apply WP.spec_mono (poly1305_blocks_spec_generated h pre input len hin (by omega) (hh 0) (hh 1) a0 a1 k0 k1)
  rintro ⟨left, out⟩ ⟨hleft, hr⟩
  obtain ⟨e0, e1⟩ := lanes_of_pairs (r := out) b0 b1 hr
  have hcount : 2*n + (if 32 < t then 1 else 0) = bufferedPairs len.val := (blocks_consumed len.val).1
  have hv := run_absorb r t ((input.val.map U8.bv).take len.val) a0 a1 k0 k1 va0 va1 vk0 vk1 n 0
    (lane h 0).value (lane h 1).value _ _ (hh 0) (hh 1) (Nat.ModEq.refl _) (Nat.ModEq.refl _)
    (by simp only [List.length_take, hlen]; split <;> omega)
  rw [hcount, absorb_take r _ _ _ _ _ _ (by simp only [bufferedPairs]; omega)] at hv
  simp only [Nat.mul_zero, Nat.zero_add, List.drop_zero, ← htake] at hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [BitVec.toNat_ofNat] at hleft
    simp only [bufferedPairs]
    split at hleft <;> omega
  · intro i
    match i with
    | 0 => rw [e0]; exact b0
    | 1 => rw [e1]; exact b1
  · rw [e0]; exact hv.1
  · rw [e1]; exact hv.2

/-- `blocks` caps its input at one MiB and returns the bytes the assembly consumed. -/
theorem blocks_spec (h : Fe1305x2) (pre : Std.Array Fe1305x2 2#usize) (input : Slice U8)
    (r : Nat) (hp : powers pre r) (hh : ∀ i, (lane h i).Bounded 28)
    (hl : 32 < input.val.length) :
    blocks h pre input ⦃ used out =>
      let count := bufferedPairs (min input.val.length (2^20))
      let z := absorb r (input.val.map U8.bv) count 0 (lane h 0).value (lane h 1).value
      used.val = 32*count ∧ (∀ i, (lane out i).Bounded 27) ∧
      (lane out 0).value ≡ z.1 [MOD rind.spec.poly1305.p] ∧
      (lane out 1).value ≡ z.2 [MOD rind.spec.poly1305.p] ⦄ := by
  unfold blocks
  step as ⟨cap, hcap⟩
  · rcases System.Platform.numBits_eq with hb | hb <;> simp [hb]
  have hcap' : cap.val = 2^20 := by
    rw [hcap, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  simp only [lift, bind_ok]
  set len := core.cmp.impls.OrdUsize.min input.len cap
  have hlen : len.val = min input.val.length (2^20) := by
    simp only [len, core.cmp.impls.OrdUsize.min_val, hcap']
    scalar_tac
  step with neon2_blocks_spec h pre input len r hp hh (by omega) (by omega) (by omega)
    as ⟨left, out, hleft, hb, h0, h1⟩
  have e : (core.cmp.impls.OrdUsize.min input.len cap).val = min input.val.length (2^20) := hlen
  rw [e] at hleft h0 h1
  have fits : 32 * bufferedPairs (min input.val.length (2^20)) ≤ min input.val.length (2^20) := by
    unfold bufferedPairs; omega
  step as ⟨used, hused⟩
  exact ⟨by omega, hb, h0, h1⟩

end rind.armv7.poly1305
