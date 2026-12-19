module

public import VerifiedGarbage.Proof.Fe58.AArch64.Model
public import VerifiedGarbage.Impl.Fe58.AArch64.P521
public import VerifiedGarbage.Proof.Weierstrass.JacMadd
public import VerifiedGarbage.Proof.Weierstrass.JacCoZ
import VerifiedGarbage.Proof.Framework.Omega

/-!
# P-521's field steps in nine limbs of 58 bits (AArch64)

The products, then what a list of steps (`Impl/Fe58/AArch64/P521.lean`) does
to the field elements in the area's slots.
-/

-- separate module: the field code's proofs, which a change to the loop's does not rebuild
@[expose] public section

namespace VG.Proof.Fe58.AArch64

open VG VG.AArch64 VG.Impl.Fe58.AArch64

variable {b : Area}

/-- The number in two registers. -/
def M.two (m : M) (h l : Reg) : Nat := (m.g l).toNat + 2 ^ 64 * (m.g h).toNat

/-- The column's sum is `N`, modulo `2^128`. -/
def Col (m : M) (N : Nat) : Prop := m.two AH AL = N % 2 ^ 128

theorem add2 (x y : BitVec 64) (c : Bool) (u v : BitVec 64) : (x + y + BitVec.ofNat 64 c.toNat).toNat +
    2 ^ 64 * (u + v + BitVec.ofNat 64 (decide (2 ^ 64 ≤ x.toNat + y.toNat + c.toNat)).toNat).toNat =
    (x.toNat + 2 ^ 64 * u.toNat + (y.toNat + 2 ^ 64 * v.toNat) + c.toNat) % 2 ^ 128 := by
  have := x.isLt; have := y.isLt; have := u.isLt; have := v.isLt; have := c.toNat_le
  generalize c.toNat = n at *
  by_cases h : 2 ^ 64 ≤ x.toNat + y.toNat + n <;>
    simp only [h, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega

theorem sub2 (x y : BitVec 64) (u v : BitVec 64) : (x + ~~~y + BitVec.ofNat 64 true.toNat).toNat +
    2 ^ 64 * (u + ~~~v + BitVec.ofNat 64 (decide (2 ^ 64 ≤ x.toNat + (~~~y).toNat + true.toNat)).toNat).toNat =
    (x.toNat + 2 ^ 64 * u.toNat + (2 ^ 128 - (y.toNat + 2 ^ 64 * v.toNat))) % 2 ^ 128 := by
  rw [add2]
  have := y.isLt; have := v.isLt
  simp only [BitVec.toNat_not, Bool.toNat_true]
  exact congrArg (· % 2 ^ 128) (by omega)

theorem mulhl (x y : BitVec 64) : (x * y).toNat + 2 ^ 64 * (BitVec.ofNat 64 (x.toNat * y.toNat / 2 ^ 64)).toNat = x.toNat * y.toNat := by
  have h : x.toNat * y.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' x.isLt y.isLt
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
  generalize x.toNat * y.toNat = n at h
  omega

/-- The registers of a column's sum. -/
abbrev colR : List Reg := [T0, T1, T2, AL, AH]

theorem mac_ok {m : M} {N : Nat} (h : Col m N) (x y : Reg) (hx : x ≠ T2) (hy : y ≠ T2) :
    T b (.block (mac x y)) m fun m' => Col m' (N + (m.g x).toNat * (m.g y).toNat) ∧ Kp colR nW m m' := by
  refine T.run rfl ⟨?_, ⟨fun r hr => ?_, rfl, fun _ _ => rfl⟩⟩
  · unfold Col M.two at h ⊢
    simp only [M.awc, M.set, hx, hy, ite_true, ite_false, reduceCtorEq]
    have e := add2 (m.g AL) (m.g x * m.g y) false (m.g AH) (BitVec.ofNat 64 ((m.g x).toNat * (m.g y).toNat / 2 ^ 64))
    rw [mulhl, h] at e
    refine e.trans ?_
    simp only [Bool.toNat_false, Nat.add_zero, Nat.mod_add_mod]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [M.awc, M.set, hr, ite_false]

/-- What a product reads: the operands' limbs, the pointers and the mask. The result goes to word `u`, through `P`, which is at
word `v`: `OP`, at `u`, by default. -/
structure Opd (b : Area) (u : Nat) (a c : Nat → Nat) (m : M) (P : Reg := OP) (v : Nat := u) : Prop where
  a : ∀ i < 9, (m.g (A i)).toNat = a i
  c : ∀ i < 9, (m.g (B i)).toNat = c i
  x0 : m.g .x0 = b.base
  op : m.g P = b.base + BitVec.ofNat 64 (8 * v)
  msk : (m.g MK).toNat = 2 ^ 58 - 1
  pr : P = OP ∨ P = .x0 := by exact .inl rfl

/-- The registers a product changes. -/
abbrev mulR : List Reg := [T0, T1, T2, AL, AH, PE, HP]

theorem A_mulR : ∀ i < 9, A i ∉ mulR := by decide
theorem B_mulR : ∀ i < 9, B i ∉ mulR := by decide

theorem Opd.pm {u v : Nat} {a c : Nat → Nat} {m : M} {P : Reg} (h : Opd b u a c m P v) : P ∉ mulR := by
  rcases h.pr with e | e <;> (rw [e]; decide)

theorem Opd.kp {u v : Nat} {a c : Nat → Nat} {m m' : M} {P : Reg} (h : Opd b u a c m P v) {rs : List Reg} {W : Nat → Prop} (k : Kp rs W m m')
    (hr : ∀ r ∈ rs, r ∈ mulR) : Opd b u a c m' P v :=
  ⟨fun i hi => by rw [k.g _ fun c => A_mulR i hi (hr _ c)]; exact h.a i hi, fun i hi => by rw [k.g _ fun c => B_mulR i hi (hr _ c)]; exact h.c i hi,
    (k.g _ fun c => absurd (hr _ c) (by decide)).trans h.x0, (k.g _ fun c => h.pm (hr _ c)).trans h.op,
    by rw [k.g _ fun c => absurd (hr _ c) (by decide)]; exact h.msk, h.pr⟩

theorem mac2_ok {u pv : Nat} {P : Reg} {a c : Nat → Nat} {m : M} (h : Opd b u a c m P pv) (ha : ∀ i < 9, a i < 2 ^ 61) (hc : ∀ i < 9, c i < 2 ^ 61)
    {N : Nat} (hN : Col m N) (p : Nat × Nat) (hp : p.1 < 9 ∧ p.2 < 9) :
    T b (.block (mac2 p)) m fun m' => Col m' (N + (a p.1 + a p.2) * (c p.1 + c p.2)) ∧ Kp colR nW m m' := by
  refine T.app (T.run rfl ?_)
  have hA := fun i hi => A_mulR i hi
  have hB := fun i hi => B_mulR i hi
  have hb1 : B p.1 ≠ T0 := fun e => B_mulR _ hp.1 (by rw [e]; decide)
  have hb2 : B p.2 ≠ T0 := fun e => B_mulR _ hp.2 (by rw [e]; decide)
  refine T.mono (mac_ok (N := N) ?_ T0 T1 (by decide) (by decide)) fun m' ⟨hm, k⟩ => ⟨?_, ?_⟩
  · exact hN
  · have e1 := h.a _ hp.1; have e2 := h.a _ hp.2; have e3 := h.c _ hp.1; have e4 := h.c _ hp.2
    have l1 := ha _ hp.1; have l2 := ha _ hp.2; have l3 := hc _ hp.1; have l4 := hc _ hp.2
    simp only [M.set, ite_true, ite_false, reduceCtorEq, hb1, hb2, BitVec.toNat_add, e1, e2, e3, e4] at hm
    rw [Nat.mod_eq_of_lt (a := a _ + a _) (by omega), Nat.mod_eq_of_lt (a := c _ + c _) (by omega)] at hm
    exact hm
  · refine Kp.trans (rs := colR) (W := nW) ?_ k (fun _ h => h) (fun _ h => h)
    refine ⟨fun r hr => ?_, rfl, fun _ _ => rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [M.set, hr, ite_false]

/-- The sum of `(a_i + a_j) (c_i + c_j)` over pairs. -/
def psum (a c : Nat → Nat) (ps : List (Nat × Nat)) : Nat := (ps.map fun p => (a p.1 + a p.2) * (c p.1 + c p.2)).sum

theorem mac2s_ok {u pv : Nat} {P : Reg} {a c : Nat → Nat} (ha : ∀ i < 9, a i < 2 ^ 61) (hc : ∀ i < 9, c i < 2 ^ 61) : ∀ (ps : List (Nat × Nat)) (m : M) (N : Nat),
    Opd b u a c m P pv → Col m N → (∀ p ∈ ps, p.1 < 9 ∧ p.2 < 9) →
    T b (.block (ps.flatMap mac2)) m fun m' => Col m' (N + psum a c ps) ∧ Kp colR nW m m'
  | [], m, N, _, hN, _ => T.nil ⟨hN, Kp.refl _ _ _⟩
  | p :: ps, m, N, h, hN, hp => by
    refine T.app (T.mono (mac2_ok h ha hc hN p (hp _ List.mem_cons_self)) fun m' ⟨h', k⟩ => ?_)
    refine T.mono (mac2s_ok ha hc ps m' _ (h.kp k (by decide)) h' fun q hq => hp q (List.mem_cons_of_mem _ hq)) fun m'' ⟨h'', k'⟩ =>
      ⟨?_, k.trans k' (fun _ h => h) fun _ h => h⟩
    rw [Nat.add_assoc] at h''
    exact h''

theorem dbl_ok {m : M} {N : Nat} (h : Col m N) : T b (.block dbl) m fun m' => Col m' (2 * N) ∧ Kp colR nW m m' := by
  refine T.run rfl ⟨?_, ⟨fun r hr => ?_, rfl, fun _ _ => rfl⟩⟩
  · unfold Col M.two at h ⊢
    simp only [M.set, ite_true, ite_false, reduceCtorEq, BitVec.extractLsb'_toNat, BitVec.toNat_append, BitVec.toNat_shiftLeft]
    have := (m.g AL).isLt; have := (m.g AH).isLt
    rw [← Nat.shiftLeft_add_eq_or_of_lt (m.g AL).isLt, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [M.set, hr, ite_false]

/-! ## Pairs of registers -/

theorem add_ok (m : M) {l h x y : Reg} (hl : h ≠ l) (hy : y ≠ l) :
    T b (.block [.adds .x l l x, .adc .x h h y]) m fun m' => m'.two h l = (m.two h l + m.two y x) % 2 ^ 128 ∧ Kp [l, h] nW m m' := by
  refine T.run rfl ⟨?_, ⟨fun r hr => ?_, rfl, fun _ _ => rfl⟩⟩
  · unfold M.two
    simp only [M.awc, M.set, hl, hl.symm, hy, ite_true, ite_false]
    exact add2 (m.g l) (m.g x) false (m.g h) (m.g y)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [M.awc, M.set, hr, ite_false]

theorem sub_ok (m : M) {l h x y : Reg} (hl : h ≠ l) (hy : y ≠ l) :
    T b (.block [.subs .x l l x, .sbc .x h h y]) m fun m' => m'.two h l = (m.two h l + (2 ^ 128 - m.two y x)) % 2 ^ 128 ∧ Kp [l, h] nW m m' := by
  refine T.run rfl ⟨?_, ⟨fun r hr => ?_, rfl, fun _ _ => rfl⟩⟩
  · unfold M.two
    simp only [M.awc, M.set, hl, hl.symm, hy, ite_true, ite_false]
    exact sub2 (m.g l) (m.g x) (m.g h) (m.g y)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [M.awc, M.set, hr, ite_false]

/-- The number in words `2 i` and `2 i + 1`. -/
def M.dw (m : M) (i : Nat) : Nat := (m.w (2 * i)).toNat + 2 ^ 64 * (m.w (2 * i + 1)).toNat

theorem x0_atA {m : M} (h : m.g .x0 = b.base) : m.g .x0 = b.base + BitVec.ofNat 64 (8 * 0) := by rw [h]; exact (BitVec.add_zero b.base).symm
theorem x0_at {b : Addr} {m : M} (h : m.g .x0 = b) : m.g .x0 = b + BitVec.ofNat 64 (8 * 0) := by rw [h]; exact (BitVec.add_zero b).symm

theorem stp_ok {m : M} (h0 : m.g .x0 = b.base) (l h : Reg) {i o : Nat} (hi : i < 32) (ho : o = 16 * i) :
    T b (.block [.stp l h .x0 o]) m fun m' => m'.dw i = m.two h l ∧ Kp [] (fun j => j = 2 * i ∨ j = 2 * i + 1) m m' ∧ m'.g = m.g := by
  subst ho
  refine T.run (m' := (m.put (2 * i) (m.g l)).put (2 * i + 1) (m.g h)) ?_ ⟨?_, ⟨fun _ _ => rfl, rfl, fun j hj => ?_⟩, rfl⟩
  · have e1 := ix_atA (x0_atA h0) (2 * i) (show 16 * i = 8 * (2 * i) by omega_using []) (by omega_using [hi])
    have e2 := ix_atA (x0_atA h0) (2 * i + 1) (show 16 * i + 8 = 8 * (2 * i + 1) by omega_using []) (by omega_using [hi])
    rw [Nat.zero_add] at e1 e2
    simp only [run, ex, e1, e2, show 16 * i ≤ 504 by omega_using [hi], ite_true, Option.bind_some]
  · simp only [M.dw, M.put, M.two, ite_true, show ¬ 2 * i = 2 * i + 1 by omega_using [], ite_false]
  · rw [not_or] at hj
    simp only [M.put, hj.1, hj.2, ite_false]

theorem ldp_ok {m : M} (h0 : m.g .x0 = b.base) {l h : Reg} (hl : l ≠ h) {i o : Nat} (hi : i < 32) (ho : o = 16 * i) :
    T b (.block [.ldp l h .x0 o]) m fun m' => m'.two h l = m.dw i ∧ Kp [l, h] nW m m' := by
  subst ho
  refine T.run (m' := (m.set l (m.w (2 * i))).set h (m.w (2 * i + 1))) ?_ ⟨?_, ⟨fun r hr => ?_, rfl, fun _ _ => rfl⟩⟩
  · have e1 := ix_atA (x0_atA h0) (2 * i) (show 16 * i = 8 * (2 * i) by omega_using []) (by omega_using [hi])
    have e2 := ix_atA (x0_atA h0) (2 * i + 1) (show 16 * i + 8 = 8 * (2 * i + 1) by omega_using []) (by omega_using [hi])
    rw [Nat.zero_add] at e1 e2
    simp only [run, ex, e1, e2, show l ≠ h ∧ 16 * i ≤ 504 from ⟨hl, by omega_using [hi]⟩, ne_eq, not_false_eq_true, and_self, ite_true, Option.bind_some]
  · simp only [M.dw, M.set, M.two, hl, ite_true, ite_false]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [M.set, hr, ite_false]

theorem mul_ok (m : M) {l h x y : Reg} (hl : l ≠ h) (hx : x ≠ l) (hy : y ≠ l) :
    T b (.block [.mul .x l x y, .umulh h x y]) m fun m' => m'.two h l = (m.g x).toNat * (m.g y).toNat ∧ Kp [l, h] nW m m' := by
  refine T.run rfl ⟨?_, ⟨fun r hr => ?_, rfl, fun _ _ => rfl⟩⟩
  · unfold M.two
    simp only [M.set, hl, hx, hy, ite_true, ite_false]
    exact mulhl _ _
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [M.set, hr, ite_false]

theorem Kp.two {rs : List Reg} {W : Nat → Prop} {m m' : M} (k : Kp rs W m m') {l h : Reg} (hl : l ∉ rs) (hh : h ∉ rs) : m'.two h l = m.two h l := by
  simp only [M.two, k.g _ hl, k.g _ hh]
theorem Kp.dw {rs : List Reg} {W : Nat → Prop} {m m' : M} (k : Kp rs W m m') {i : Nat} (h1 : ¬ W (2 * i)) (h2 : ¬ W (2 * i + 1)) : m'.dw i = m.dw i := by
  simp only [M.dw, k.w _ h1, k.w _ h2]

/-! ## The product -/

/-- `Σ_{i < n} f i`. -/
def sumN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumN f n + f n

/-- The words of the scratch. -/
abbrev scrW : Nat → Prop := fun i => i < 36

theorem prods_ok {u pv : Nat} {P : Reg} {a c : Nat → Nat} {m : M} (h : Opd b u a c m P pv) :
    T b (.block prods) m fun m' => (m'.two HP PE = sumN (fun i => a i * c i) 9 % 2 ^ 128 ∧ ∀ i < 9, m'.dw i = a i * c i) ∧ Kp mulR scrW m m' := by
  have hA := A_mulR
  have hB := B_mulR
  have key : ∀ n ≤ 8, T b (.block (([.mul .x PE (A 0) (B 0), .umulh HP (A 0) (B 0), .stp PE HP .x0 SCR] : List Instr) ++
      (List.range n).flatMap fun i => [.mul .x T0 (A (i + 1)) (B (i + 1)), .umulh T1 (A (i + 1)) (B (i + 1)), .stp T0 T1 .x0 (SCR + 16 * (i + 1)),
        .adds .x PE PE T0, .adc .x HP HP T1])) m fun m' =>
      (m'.two HP PE = sumN (fun i => a i * c i) (n + 1) % 2 ^ 128 ∧ ∀ i < n + 1, m'.dw i = a i * c i) ∧ Kp mulR scrW m m' := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [List.range_zero, List.flatMap_nil, List.append_nil]
      refine T.app (is := [.mul .x PE (A 0) (B 0), .umulh HP (A 0) (B 0)]) (T.mono (mul_ok m (by decide) (by decide) (by decide)) fun m₁ ⟨e1, k1⟩ => ?_)
      refine T.mono (stp_ok ((h.kp k1 (by decide)).x0) PE HP (i := 0) (by decide) rfl) fun m₂ ⟨e2, k2, _⟩ => ⟨⟨?_, fun i hi => ?_⟩, ?_⟩
      · have hl : (m.g (A 0)).toNat * (m.g (B 0)).toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' (BitVec.isLt _) (BitVec.isLt _)
        rw [k2.two (by decide) (by decide), e1, ← Nat.mod_eq_of_lt hl, h.a 0 (by decide), h.c 0 (by decide)]
        simp only [sumN, Nat.zero_add]
      · obtain rfl : i = 0 := by omega
        rw [e2, e1, h.a 0 (by decide), h.c 0 (by decide)]
      · exact (k1.mono (by decide) (fun _ h => absurd h id)).trans k2 (by simp) (fun i hi => by omega)
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.flatMap_append, ← List.append_assoc]
      refine T.app (T.mono (ih (by omega)) fun m₁ ⟨⟨s1, d1⟩, k1⟩ => ?_)
      rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have h1 := h.kp k1 (fun _ h => h)
      have nA : A (n + 1) ≠ T0 := fun e => A_mulR (n + 1) (by omega) (by rw [e]; decide)
      have nB : B (n + 1) ≠ T0 := fun e => B_mulR (n + 1) (by omega) (by rw [e]; decide)
      refine T.app (is := [.mul .x T0 _ _, .umulh T1 _ _]) (T.mono (mul_ok m₁ (by decide) nA nB) fun m₂ ⟨e2, k2⟩ => ?_)
      refine T.app (is := [.stp ..]) (T.mono (stp_ok ((h1.kp k2 (by decide)).x0) T0 T1 (i := n + 1) (by omega) (by simp only [SCR, Nat.zero_add])) fun m₃ ⟨e3, k3, _⟩ => ?_)
      refine T.mono (add_ok m₃ (by decide) (by decide)) fun m₄ ⟨e4, k4⟩ => ⟨⟨?_, fun i hi => ?_⟩, ?_⟩
      · rw [e4, k3.two (by decide) (by decide), k3.two (by decide) (by decide), k2.two (by decide) (by decide), e2, s1, h1.a _ (by omega), h1.c _ (by omega), Nat.mod_add_mod]
        rfl
      · rw [k4.dw id id]
        by_cases hin : i = n + 1
        · rw [hin, e3, e2, h1.a _ (by omega), h1.c _ (by omega)]
        · rw [k3.dw (by omega) (by omega), k2.dw id id, d1 i (by omega)]
      · exact ((k1.trans k2 (by decide) (fun _ h => absurd h id)).trans k3 (by simp) (fun i hi => by omega)).trans k4 (by decide) (fun _ h => absurd h id)
  exact key 8 (Nat.le_refl 8)

theorem sumN_le {f : Nat → Nat} {n k : Nat} (h : n ≤ k) : sumN f n ≤ sumN f k := by
  induction k with
  | zero => obtain rfl : n = 0 := by omega
            exact Nat.le_refl _
  | succ k ih =>
    by_cases e : n = k + 1
    · exact e ▸ Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

/-- What is subtracted from column `k`, for the products `d`. -/
def subT (d : Nat → Nat) (k : Nat) : Nat := 2 * sumN d 9 - sumN d (k + 1)

theorem subs_ok {u pv : Nat} {P : Reg} {a c d : Nat → Nat} {m : M} (h : Opd b u a c m P pv) (hs : m.two HP PE = sumN d 9 % 2 ^ 128) (hd : ∀ i < 9, m.dw i = d i) :
    T b (.block subs) m fun m' => ((∀ i < 9, m'.dw i = d i) ∧ ∀ i < 9, m'.dw (9 + i) = subT d i % 2 ^ 128) ∧ Kp mulR scrW m m' := by
  have key : ∀ n ≤ 9, T b (.block (([.adds .x PE PE PE, .adc .x HP HP HP] : List Instr) ++
      (List.range n).flatMap fun k => [.ldp T0 T1 .x0 (SCR + 16 * k), .subs .x PE PE T0, .sbc .x HP HP T1, .stp PE HP .x0 (SUB + 16 * k)])) m fun m' =>
      m'.two HP PE = (2 * sumN d 9 - sumN d n) % 2 ^ 128 ∧ ((∀ i < 9, m'.dw i = d i) ∧ ∀ i < n, m'.dw (9 + i) = subT d i % 2 ^ 128) ∧ Kp mulR scrW m m' := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [List.range_zero, List.flatMap_nil, List.append_nil]
      refine T.mono (add_ok m (by decide) (by decide)) fun m₁ ⟨e1, k1⟩ => ⟨?_, ⟨fun i hi => ?_, fun i hi => by omega⟩, k1.mono (by decide) (fun _ h => absurd h id)⟩
      · rw [e1, hs, ← Nat.add_mod, Nat.two_mul]
        rfl
      · rw [k1.dw id id, hd i hi]
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.flatMap_append, ← List.append_assoc]
      refine T.app (T.mono (ih (by omega)) fun m₁ ⟨s1, ⟨d1, f1⟩, k1⟩ => ?_)
      rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have h1 := h.kp k1 (fun _ h => h)
      refine T.app (is := [.ldp ..]) (T.mono (ldp_ok h1.x0 (by decide) (i := n) (by omega) (by simp only [SCR, Nat.zero_add])) fun m₂ ⟨e2, k2⟩ => ?_)
      refine T.app (is := [.subs .x PE PE T0, .sbc .x HP HP T1]) (T.mono (sub_ok m₂ (by decide) (by decide)) fun m₃ ⟨e3, k3⟩ => ?_)
      refine T.mono (stp_ok (((h1.kp k2 (by decide)).kp k3 (by decide)).x0) PE HP (i := 9 + n) (by omega) (by simp only [SUB]; omega)) fun m₄ ⟨e4, k4, _⟩ => ?_
      have e : m₃.two HP PE = (2 * sumN d 9 - sumN d (n + 1)) % 2 ^ 128 := by
        rw [e3, k2.two (by decide) (by decide), e2, s1, d1 n (by omega)]
        have hl : d n < 2 ^ 128 := by
          rw [← d1 n (by omega)]
          have := (m₁.w (2 * n)).isLt; have := (m₁.w (2 * n + 1)).isLt
          unfold M.dw
          omega
        have hle : sumN d (n + 1) ≤ sumN d 9 := sumN_le (by omega)
        simp only [sumN] at hle ⊢
        omega
      refine ⟨by rw [k4.two (by decide) (by decide), e], ⟨fun i hi => ?_, fun i hi => ?_⟩, ?_⟩
      · rw [k4.dw (by omega) (by omega), k3.dw id id, k2.dw id id, d1 i hi]
      · by_cases hin : i = n
        · rw [hin, e4, e, subT]
        · rw [k4.dw (by omega) (by omega), k3.dw id id, k2.dw id id, f1 i (by omega)]
      · exact ((k1.trans k2 (by decide) (fun _ h => absurd h id)).trans k3 (by decide) (fun _ h => absurd h id)).trans k4 (by simp) (fun i hi => by omega)
  exact T.mono (key 9 (Nat.le_refl 9)) fun _ ⟨_, h⟩ => h

/-- Column `k` of the product modulo `x^9 - 2`. -/
def col (a c : Nat → Nat) (k : Nat) : Nat :=
  sumN (fun i => a i * c (k - i)) (k + 1) + 2 * sumN (fun i => a (k + 1 + i) * c (8 - i)) (8 - k)

/-- Column `k`: what its instructions sum up, and what they subtract. -/
theorem col_eq (a c : Nat → Nat) : ∀ k < 9, 2 * ((if k % 2 = 0 then a (mid k) * c (mid k) else 2 * (a (mid k) * c (mid k))) + psum a c (pairs (k + 9))) + psum a c (pairs k) =
    col a c k + subT (fun i => a i * c i) k := by
  have key : ∀ {x y z w : Nat}, y ≤ z → x + y = w + 2 * z → x = w + (2 * z - y) := fun _ _ => by omega
  intro k hk
  refine key (sumN_le (by omega)) ?_
  match k, hk with
  | 0, _ =>
    simp only [show pairs (0 + 9) = [(1, 8), (2, 7), (3, 6), (4, 5)] from rfl, show pairs 0 = [] from rfl, psum, col, sumN, mid, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.mul_add, Nat.add_mul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, Nat.reduceDiv, ite_true]
    omega
  | 1, _ =>
    simp only [show pairs (1 + 9) = [(2, 8), (3, 7), (4, 6)] from rfl, show pairs 1 = [(0, 1)] from rfl, psum, col, sumN, mid, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.mul_add, Nat.add_mul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, Nat.reduceDiv, ite_false, Nat.reduceEqDiff]
    omega
  | 2, _ =>
    simp only [show pairs (2 + 9) = [(3, 8), (4, 7), (5, 6)] from rfl, show pairs 2 = [(0, 2)] from rfl, psum, col, sumN, mid, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.mul_add, Nat.add_mul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, Nat.reduceDiv, ite_true]
    omega
  | 3, _ =>
    simp only [show pairs (3 + 9) = [(4, 8), (5, 7)] from rfl, show pairs 3 = [(0, 3), (1, 2)] from rfl, psum, col, sumN, mid, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.mul_add, Nat.add_mul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, Nat.reduceDiv, ite_false, Nat.reduceEqDiff]
    omega
  | 4, _ =>
    simp only [show pairs (4 + 9) = [(5, 8), (6, 7)] from rfl, show pairs 4 = [(0, 4), (1, 3)] from rfl, psum, col, sumN, mid, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.mul_add, Nat.add_mul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, Nat.reduceDiv, ite_true]
    omega
  | 5, _ =>
    simp only [show pairs (5 + 9) = [(6, 8)] from rfl, show pairs 5 = [(0, 5), (1, 4), (2, 3)] from rfl, psum, col, sumN, mid, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.mul_add, Nat.add_mul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, Nat.reduceDiv, ite_false, Nat.reduceEqDiff]
    omega
  | 6, _ =>
    simp only [show pairs (6 + 9) = [(7, 8)] from rfl, show pairs 6 = [(0, 6), (1, 5), (2, 4)] from rfl, psum, col, sumN, mid, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.mul_add, Nat.add_mul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, Nat.reduceDiv, ite_true]
    omega
  | 7, _ =>
    simp only [show pairs (7 + 9) = [] from rfl, show pairs 7 = [(0, 7), (1, 6), (2, 5), (3, 4)] from rfl, psum, col, sumN, mid, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.mul_add, Nat.add_mul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, Nat.reduceDiv, ite_false, Nat.reduceEqDiff]
    omega
  | 8, _ =>
    simp only [show pairs (8 + 9) = [] from rfl, show pairs 8 = [(0, 8), (1, 7), (2, 6), (3, 5)] from rfl, psum, col, sumN, mid, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.mul_add, Nat.add_mul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, Nat.reduceDiv, ite_true]
    omega

/-- The product of two numbers of nine limbs, from its columns. -/
theorem prod_eq (a c : Nat → Nat) (x : Nat) :
    sumN (fun i => a i * x ^ i) 9 * sumN (fun i => c i * x ^ i) 9 + 2 * sumN (fun k => sumN (fun i => a (k + 1 + i) * c (8 - i)) (8 - k) * x ^ k) 8 =
      sumN (fun k => col a c k * x ^ k) 9 + x ^ 9 * sumN (fun k => sumN (fun i => a (k + 1 + i) * c (8 - i)) (8 - k) * x ^ k) 8 := by
  simp only [sumN, col, Nat.reduceAdd, Nat.reduceSub]
  grind

/-- What the products' columns need from memory. -/
structure Mem9 (d : Nat → Nat) (m : M) : Prop where
  dw : ∀ i < 9, m.dw i = d i
  s : ∀ i < 9, m.dw (9 + i) = subT d i % 2 ^ 128

theorem pairs_lt (k : Nat) : ∀ p ∈ pairs k, p.1 < 9 ∧ p.2 < 9 := fun p hp => by
  simp only [pairs, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hp
  omega

theorem mid_lt {k : Nat} (hk : k < 9) : mid k < 9 := by unfold mid; split <;> omega

theorem colM_ok {u pv : Nat} {P : Reg} {a c : Nat → Nat} (ha : ∀ i < 9, a i < 2 ^ 61) (hc : ∀ i < 9, c i < 2 ^ 61) {m : M} (h : Opd b u a c m P pv)
    (hm : Mem9 (fun i => a i * c i) m) {k : Nat} (hk : k < 9) :
    T b (.block (colM k)) m fun m' => Col m' (col a c k) ∧ Kp colR nW m m' := by
  have nn {i : Nat} (h : nW i) : nW i := h
  unfold colM
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
  refine T.app (T.mono (ldp_ok h.x0 (by decide) (i := mid k) (by have := mid_lt hk; omega) (by simp only [SCR, Nat.zero_add])) fun m₁ ⟨e1, k1⟩ => ?_)
  have c1 : Col m₁ (a (mid k) * c (mid k)) := by
    unfold Col
    rw [e1, Nat.mod_eq_of_lt, hm.dw _ (mid_lt hk)]
    rw [← hm.dw _ (mid_lt hk)]
    have := (m.w (2 * mid k)).isLt; have := (m.w (2 * mid k + 1)).isLt
    unfold M.dw
    omega
  refine T.app (T.mono (Q := fun m' => Col m' (if k % 2 = 0 then a (mid k) * c (mid k) else 2 * (a (mid k) * c (mid k))) ∧ Kp colR nW m m') ?_ fun m₂ ⟨c2, k2⟩ => ?_)
  · split
    · exact T.nil ⟨c1, k1.mono (by decide) fun _ h => h⟩
    · exact T.mono (dbl_ok c1) fun m₂ ⟨c2, k2⟩ => ⟨c2, (k1.mono (by decide) fun _ h => h).trans k2 (fun _ h => h) fun _ h => h⟩
  refine T.app (T.mono (mac2s_ok ha hc _ m₂ _ (h.kp k2 (by decide)) c2 (pairs_lt _)) fun m₃ ⟨c3, k3⟩ => ?_)
  have k3 := k2.trans k3 (fun _ h => h) fun _ h => h
  refine T.app (T.mono (dbl_ok c3) fun m₄ ⟨c4, k4⟩ => ?_)
  have k4 := k3.trans k4 (fun _ h => h) fun _ h => h
  refine T.app (T.mono (mac2s_ok ha hc _ m₄ _ (h.kp k4 (by decide)) c4 (pairs_lt _)) fun m₅ ⟨c5, k5⟩ => ?_)
  have k5 := k4.trans k5 (fun _ h => h) fun _ h => h
  refine T.app (is := [.ldp ..]) (T.mono (ldp_ok ((h.kp k5 (by decide)).x0) (by decide) (i := 9 + k) (by omega) (by simp only [SUB]; omega)) fun m₆ ⟨e6, k6⟩ => ?_)
  refine T.mono (sub_ok m₆ (by decide) (by decide)) fun m₇ ⟨e7, k7⟩ => ⟨?_, (k5.trans k6 (by decide) fun _ h => h).trans k7 (by decide) fun _ h => h⟩
  unfold Col at c5 ⊢
  rw [e7, k6.two (by decide) (by decide), e6, c5, k5.dw id id, hm.s k hk, col_eq a c k hk]
  generalize subT _ k = t
  omega

/-! ## Carries -/

/-- What goes out of column `k - 1`, for the columns' sums `y`. -/
def car (y : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (y k + car y k) / 2 ^ 58

/-- Limb `k`. -/
def lim (y : Nat → Nat) (k : Nat) : Nat := (y k + car y k) % 2 ^ 58

theorem car_lt {y : Nat → Nat} (n : Nat) (hy : ∀ i < n, y i < 2 ^ 127 + 2 ^ 64) : ∀ k ≤ n, car y k < 2 ^ 70
  | 0, _ => show 0 < 2 ^ 70 by decide
  | k + 1, hk => by
    have h1 := car_lt n hy k (by omega)
    have h2 := hy k (by omega)
    simp only [car]
    omega

theorem tele {x : Nat} {r y c : Nat → Nat} (h0 : c 0 = 0) (h : ∀ i, r i + x * c (i + 1) = y i + c i) (n : Nat) :
    sumN (fun i => r i * x ^ i) n + x ^ n * c n = sumN (fun i => y i * x ^ i) n := by
  induction n with
  | zero => simp only [sumN, h0, Nat.mul_zero]
  | succ n ih =>
    simp only [sumN]
    rw [← ih, Nat.pow_succ]
    have := congrArg (x ^ n * ·) (h n)
    simp only [Nat.mul_add, ← Nat.mul_assoc] at this
    rw [Nat.mul_comm (r n), Nat.mul_comm (y n)]
    omega

theorem lim_sum (y : Nat → Nat) (n : Nat) : sumN (fun i => lim y i * (2 ^ 58) ^ i) n + (2 ^ 58) ^ n * car y n = sumN (fun i => y i * (2 ^ 58) ^ i) n :=
  tele rfl (fun _ => Nat.mod_add_div ..) n

theorem and_msk {x y : BitVec 64} (h : y.toNat = 2 ^ 58 - 1) : (x &&& y).toNat = x.toNat % 2 ^ 58 := by
  rw [BitVec.toNat_and, h, Nat.and_two_pow_sub_one_eq_mod]

/-- The words of a result and of the number added. -/
structure Rng (u : Nat) : Prop where
  lo : 36 ≤ u
  hi : u + 9 ≤ 512
  ad : u + 9 ≤ 108 ∨ 117 ≤ u

theorem carry_ok {u pv : Nat} {P : Reg} (hu : Rng u) {a c : Nat → Nat} {m : M} (h : Opd b u a c m P pv) (ad : Bool) {k C e ci : Nat} (hk : k < 9) (hC : Col m C) (hl : C < 2 ^ 127)
    (hci : ci < 2 ^ 70) (h0 : if k = 0 then ci = 0 else m.two HP PE = ci) (he : if ad then (m.w (108 + k)).toNat = e else e = 0)
    {o : Nat} (ho : 8 * pv + o = 8 * u := by omega) :
    T b (.block (carry ad k P o)) m fun m' => ((m'.w (u + k)).toNat = (C + e + ci) % 2 ^ 58 ∧ m'.two HP PE = (C + e + ci) / 2 ^ 58) ∧
      Kp mulR (fun j => j = u + k) m m' := by
  have e64 : e < 2 ^ 64 := by
    split at he
    · exact he ▸ BitVec.isLt _
    · omega
  unfold carry
  rw [List.append_assoc]
  refine T.app (T.mono (Q := fun m' => m'.two AH AL = C + e ∧ Kp colR nW m m') ?_ fun m₁ ⟨c1, k1⟩ => ?_)
  · unfold Col at hC
    rw [Nat.mod_eq_of_lt (by omega)] at hC
    split
    · rename_i hd
      rw [hd] at he
      have i1 := ix_atA (x0_atA h.x0) (108 + k) (show VAD + 8 * k = 8 * (108 + k) by simp only [VAD]; omega) (by omega)
      rw [Nat.zero_add] at i1
      refine T.app (is := [.ldr .x T0 .x0 _, .movz .x T1 0 0]) (T.run (m' := (m.set T0 (m.w (108 + k))).set T1 0) ?_ ?_)
      · simp only [run, ex, i1, Option.map_some, Option.bind_some]
        rfl
      · refine T.mono (add_ok _ (by decide) (by decide)) fun m₂ ⟨e2, k2⟩ => ⟨?_, ?_⟩
        · rw [e2]
          have hx : ((m.set T0 (m.w (108 + k))).set T1 0).two AH AL = m.two AH AL := rfl
          have hy : ((m.set T0 (m.w (108 + k))).set T1 0).two T1 T0 = e := he
          rw [hx, hy, hC, Nat.mod_eq_of_lt (by omega)]
        · refine Kp.trans (rs := colR) (W := nW) ?_ k2 (by decide) (fun _ h => h)
          refine ⟨fun r hr => ?_, rfl, fun _ _ => rfl⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          simp only [M.set, hr, ite_false]
    · rename_i hd
      simp only [hd, ite_false, Bool.false_eq_true] at he
      exact T.nil ⟨by rw [hC, he]; rfl, Kp.refl _ _ _⟩
  refine T.app (T.mono (Q := fun m' => m'.two AH AL = C + e + ci ∧ Kp colR nW m m') ?_ fun m₂ ⟨c2, k2⟩ => ?_)
  · split
    · rename_i hk0
      simp only [hk0, ite_true] at h0
      exact T.nil ⟨by rw [c1, h0]; rfl, k1⟩
    · rename_i hk0
      simp only [hk0, ite_false] at h0
      refine T.mono (add_ok _ (by decide) (by decide)) fun m₂ ⟨e2, k2⟩ => ⟨?_, k1.trans k2 (by decide) fun _ h => h⟩
      rw [e2, c1, k1.two (by decide) (by decide), h0, Nat.mod_eq_of_lt (by omega)]
  have h2 := h.kp k2 (by decide)
  have hP : ((m₂.set T0 (m₂.g AL &&& m₂.g MK)).set PE ((m₂.g AH ++ m₂.g AL).extractLsb' 58 64)).g P = b.base + BitVec.ofNat 64 (8 * pv) := by
    have := h2.pm
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at this
    simp only [M.set, this.1, this.2.2.2.2.2.1, ite_false]
    exact h2.op
  have i1 := ix_atA (m := ((m₂.set T0 (m₂.g AL &&& m₂.g MK)).set PE ((m₂.g AH ++ m₂.g AL).extractLsb' 58 64))) (o := o + 8 * k) hP (u - pv + k) (by omega) (by have := hu.hi; omega)
  rw [show pv + (u - pv + k) = u + k by omega] at i1
  refine T.run (m' := (((m₂.set T0 (m₂.g AL &&& m₂.g MK)).set PE ((m₂.g AH ++ m₂.g AL).extractLsb' 58 64)).put (u + k) (m₂.g AL &&& m₂.g MK)).set HP (m₂.g AH >>> 58)) ?_ ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [run, ex, Option.bind_some, show 58 < 64 from by decide, ite_true, M.set, reduceCtorEq, ite_false] at i1 ⊢
    rw [i1]
    rfl
  · simp only [M.set, M.put, ite_true, and_msk h2.msk, ← c2, M.two]
    omega
  · rw [← c2]
    simp only [M.two, M.set, M.put, ite_true, ite_false, reduceCtorEq, BitVec.extractLsb'_toNat, BitVec.toNat_append, BitVec.toNat_ushiftRight]
    have := (m₂.g AL).isLt; have := (m₂.g AH).isLt
    rw [← Nat.shiftLeft_add_eq_or_of_lt (m₂.g AL).isLt, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    omega
  · refine Kp.trans (W := fun j => j = u + k) (k2.mono (rs' := mulR) (by decide) (fun _ h => absurd h id)) (rs' := mulR) (W' := fun j => j = u + k) ⟨fun r hr => ?_, rfl, fun j hj => ?_⟩ (fun _ h => h) (fun _ h => h)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [M.set, M.put, hr, ite_false]
    · simp only [M.set, M.put, hj, ite_false]

/-- The limbs of the number at word `u`. -/
abbrev M.l (m : M) (u i : Nat) : Nat := (m.w (u + i)).toNat

/-- The number of nine limbs. -/
def num (f : Nat → Nat) : Nat := sumN (fun i => f i * (2 ^ 58) ^ i) 9

/-- A pair of words at `n`, which is at word `u`. -/
theorem ldpA {m : M} {n l h : Reg} {u o : Nat} (hn : m.g n = b.base + BitVec.ofNat 64 (8 * u)) (i : Nat) (ho : o = 8 * i) (hl : l ≠ h) (hi : u + i + 1 < b.n ∧ i < 64) {Q : M → Prop}
    (hQ : Q ((m.set l (m.w (u + i))).set h (m.w (u + i + 1)))) : T b (.block [.ldp l h n o]) m Q := by
  refine T.run ?_ hQ
  have e0 := ix_atN hn i ho (by omega)
  have e1 := ix_atN hn (i + 1) (show o + 8 = 8 * (i + 1) by omega) (by omega)
  simp only [run, ex, e0, e1, hl, show o ≤ 504 by omega, ne_eq, not_false_eq_true, and_self, ite_true, Option.bind_some]
  rfl

theorem stpA {m : M} {n l h : Reg} {u o : Nat} (hn : m.g n = b.base + BitVec.ofNat 64 (8 * u)) (i : Nat) (ho : o = 8 * i) (hi : u + i + 1 < b.n ∧ i < 64) {Q : M → Prop}
    (hQ : Q ((m.put (u + i) (m.g l)).put (u + i + 1) (m.g h))) : T b (.block [.stp l h n o]) m Q := by
  refine T.run ?_ hQ
  have e0 := ix_atN hn i ho (by omega)
  have e1 := ix_atN hn (i + 1) (show o + 8 = 8 * (i + 1) by omega) (by omega)
  simp only [run, ex, e0, e1, show o ≤ 504 by omega, ite_true, Option.bind_some]
  rfl

theorem wrap_ok {u pv : Nat} {P : Reg} (hu : Rng u) {a c : Nat → Nat} {m : M} (h : Opd b u a c m P pv) {r₀ r₁ k : Nat} (h0 : m.l u 0 = r₀) (h1 : m.l u 1 = r₁)
    (l0 : r₀ < 2 ^ 58) (l1 : r₁ < 2 ^ 58) (hk : m.two HP PE = k) (lk : k < 2 ^ 70) {o : Nat} (ho : 8 * pv + o = 8 * u := by omega) (hw : o ≤ 504 := by omega) :
    T b (.block (wrap P o)) m fun m' => (m'.l u 0 = r₀ + 2 * k % 2 ^ 58 ∧ m'.l u 1 = r₁ + 2 * k / 2 ^ 58) ∧ Kp mulR (fun j => j = u ∨ j = u + 1) m m' := by
  have hh := hu.hi
  let x := ((m.g HP ++ m.g PE).extractLsb' 57 64)
  let y := (m.g PE <<< 1) &&& m.g MK
  let m₁ := ((((((m.set T0 (m.w (u + 0))).set T1 (m.w (u + 1))).set HP x).set PE (m.g PE <<< 1)).set PE y).set T0 (m.w (u + 0) + y)).set T1 (m.w (u + 1) + x)
  have t0 : m₁.g T0 = m.w (u + 0) + y := rfl
  have t1 : m₁.g T1 = m.w (u + 1) + x := rfl
  have := b.le
  obtain ⟨j, rfl⟩ : ∃ j, u = pv + j := ⟨u - pv, by omega⟩
  have hP : m₁.g P = b.base + BitVec.ofNat 64 (8 * pv) := by
    have := h.pm
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at this
    simp only [m₁, M.set, this.1, this.2.1, this.2.2.2.2.2.1, this.2.2.2.2.2.2, ite_false]
    exact h.op
  refine T.app (is := [.ldp ..]) (ldpA h.op j (by omega) (by decide) (by omega) ?_)
  refine T.app (is := [_, _, _, _, _]) (T.run (m' := m₁) rfl (stpA (m := m₁) (n := P) (u := pv) hP j (by omega) (by omega) ?_))
  refine ⟨⟨?_, ?_⟩, ⟨fun r hr => ?_, rfl, fun j hj => ?_⟩⟩
  · have hy : y.toNat = 2 * k % 2 ^ 58 := by
      simp only [y, and_msk h.msk, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ← hk, M.two]
      omega
    simp only [M.l, M.put, Nat.add_zero, show ¬ pv + j = pv + j + 1 by omega, ite_true, ite_false, t0, BitVec.toNat_add, hy] at h0 ⊢
    omega
  · have hx : x.toNat = 2 * k / 2 ^ 58 := by
      simp only [x, BitVec.extractLsb'_toNat, BitVec.toNat_append, ← hk, M.two] at lk ⊢
      have := (m.g PE).isLt; have := (m.g HP).isLt
      rw [← Nat.shiftLeft_add_eq_or_of_lt (m.g PE).isLt, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
      omega
    simp only [M.l, M.put, ite_true, t1, BitVec.toNat_add, hx] at h1 ⊢
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [M.set, M.put, m₁, hr, ite_false]
  · rw [not_or] at hj
    simp only [M.set, M.put, m₁, Nat.add_zero, hj.1, hj.2, ite_false]

theorem wrap_num {r r' : Nat → Nat} {c x Z : Nat} (h0 : r' 0 = r 0 + 2 * c % x) (h1 : r' 1 = r 1 + 2 * c / x) (hs : ∀ i < 9, 2 ≤ i → r' i = r i)
    (hz : Z + 2 = x ^ 9) : sumN (fun i => r' i * x ^ i) 9 + Z * c = sumN (fun i => r i * x ^ i) 9 + x ^ 9 * c := by
  have e := congrArg (· * c) hz
  have f : 2 * c % x + x * (2 * c / x) = 2 * c := Nat.mod_add_div ..
  simp only [Nat.add_mul] at e
  simp only [sumN, h0, h1, hs 2 (by decide) (by decide), hs 3 (by decide) (by decide), hs 4 (by decide) (by decide), hs 5 (by decide) (by decide),
    hs 6 (by decide) (by decide), hs 7 (by decide) (by decide), hs 8 (by decide) (by decide), Nat.add_mul, Nat.pow_zero, Nat.pow_one, Nat.mul_one, Nat.mul_comm (2 * c / x)]
  omega

/-- The columns, whose sums are `C`, and the number at `VAD`, `e`. -/
theorem cols_ok {u pv : Nat} {P : Reg} {o : Nat} (hu : Rng u) {a c e C : Nat → Nat} {I : M → Prop} (hI : ∀ m m' : M, Kp mulR (fun j => 36 ≤ j) m m' → I m → I m') {code : Nat → List Instr}
    (hcol : ∀ k < 9, ∀ m, Opd b u a c m P pv → I m → T b (.block (code k)) m fun m' => Col m' (C k) ∧ Kp colR nW m m') (hC : ∀ k < 9, C k < 2 ^ 127)
    {Z : Nat} (hZ : Z + 2 = (2 ^ 58) ^ 9)
    (ad : Bool) {m : M} (h : Opd b u a c m P pv) (hi : I m) (he : ∀ k < 9, if ad then m.l 108 k = e k else e k = 0)
    (ho : 8 * pv + o = 8 * u := by omega) (hw : o ≤ 504 := by omega) :
    T b (.block (((List.range 9).flatMap fun k => code k ++ carry ad k P o) ++ wrap P o)) m fun m' =>
      ((∀ i < 9, m'.l u i < 2 ^ 59) ∧ ∃ K, num (m'.l u) + Z * K = num (fun k => C k + e k)) ∧ Kp mulR (fun j => u ≤ j ∧ j < u + 9) m m' := by
  have e64 : ∀ k < 9, e k < 2 ^ 64 := fun k hk => by
    have := he k hk
    split at this
    · exact this ▸ BitVec.isLt _
    · omega
  let y := fun k => C k + e k
  have hy : ∀ i < 9, y i < 2 ^ 127 + 2 ^ 64 := fun i hi => by have := hC i hi; have := e64 i hi; simp only [y]; omega
  have key : ∀ n ≤ 9, T b (.block ((List.range n).flatMap fun k => code k ++ carry ad k P o)) m fun m' =>
      ((∀ i < n, m'.l u i = lim y i) ∧ (if n = 0 then True else m'.two HP PE = car y n)) ∧ Kp mulR (fun j => u ≤ j ∧ j < u + 9) m m' := by
    intro n
    induction n with
    | zero => exact fun _ => T.nil ⟨⟨fun i hi => absurd hi (Nat.not_lt_zero _), trivial⟩, Kp.refl _ _ _⟩
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine T.app (T.mono (ih (by omega)) fun m₁ ⟨⟨r1, c1⟩, k1⟩ => ?_)
      have h1 := h.kp k1 (fun _ h => h)
      have hlo := hu.lo
      have had := hu.ad
      refine T.app (T.mono (hcol n (by omega) m₁ h1 (hI m m₁ (k1.mono (fun _ h => h) fun j hj => by omega) hi)) fun m₂ ⟨c2, k2⟩ => ?_)
      refine T.mono (carry_ok hu (h1.kp k2 (by decide)) ad (by omega) c2 (hC n (by omega)) (car_lt 9 hy n (by omega)) (e := e n) ?_ ?_ ho) fun m₃ ⟨⟨r3, c3⟩, k3⟩ =>
        ⟨⟨fun i hi => ?_, ?_⟩, ?_⟩
      · by_cases hn0 : n = 0
        · simp only [hn0, ite_true]; rfl
        · simp only [hn0, ite_false] at c1 ⊢
          rw [k2.two (by decide) (by decide), c1]
      · have := he n (by omega)
        rw [k2.w _ id, k1.w _ (by omega)]
        exact this
      · by_cases hin : i = n
        · rw [hin]; exact r3
        · rw [M.l, k3.w _ (by omega), k2.w _ id]
          exact r1 i (by omega)
      · rw [ite_eq_right (Nat.succ_ne_zero n)]
        exact c3
      · exact (k1.trans k2 (by decide) (fun _ h => absurd h id)).trans k3 (fun _ h => h) (fun j hj => by omega)
  refine T.app (T.mono (key 9 (Nat.le_refl 9)) fun m₁ ⟨⟨r1, c1⟩, k1⟩ => ?_)
  have hl : ∀ i, lim y i < 2 ^ 58 := fun i => Nat.mod_lt _ (by decide)
  refine T.mono (wrap_ok hu (h.kp k1 (fun _ h => h)) (r1 0 (by decide)) (r1 1 (by decide)) (hl 0) (hl 1) c1 (car_lt 9 hy 9 (Nat.le_refl 9)) ho hw) fun m₂ ⟨⟨w0, w1⟩, k2⟩ => ?_
  have ws : ∀ i < 9, 2 ≤ i → m₂.l u i = lim y i := fun i hi h2 => by rw [M.l, k2.w _ (by omega)]; exact r1 i hi
  have hc := car_lt 9 hy 9 (Nat.le_refl 9)
  refine ⟨⟨fun i hi => ?_, car y 9, ?_⟩, k1.trans k2 (fun _ h => h) (fun j hj => by omega)⟩
  · have := hl i
    match i with
    | 0 => rw [w0]; omega
    | 1 => rw [w1]; omega
    | i + 2 => rw [ws _ hi (by omega)]; omega
  · rw [num, num, ← lim_sum y 9]
    exact wrap_num w0 w1 ws hZ

theorem sumN_add (f g : Nat → Nat) (n : Nat) : sumN (fun i => f i + g i) n = sumN f n + sumN g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN, ih]; omega

theorem sumN_lt {f : Nat → Nat} {B : Nat} (n : Nat) (h : ∀ i < n, f i ≤ B) : sumN f n ≤ n * B := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have := ih fun i hi => h i (by omega)
    have := h n (by omega)
    simp only [sumN, Nat.succ_mul]
    omega

theorem col_lt {a c : Nat → Nat} (ha : ∀ i < 9, a i < 2 ^ 61) (hc : ∀ i < 9, c i < 2 ^ 61) {k : Nat} (hk : k < 9) : col a c k < 2 ^ 127 := by
  have hm {i j : Nat} (hi : i < 9) (hj : j < 9) : a i * c j ≤ 2 ^ 61 * 2 ^ 61 := Nat.mul_le_mul (Nat.le_of_lt (ha i hi)) (Nat.le_of_lt (hc j hj))
  have h1 := sumN_lt (f := fun i => a i * c (k - i)) (k + 1) fun i hi => hm (by omega) (by omega)
  have h2 := sumN_lt (f := fun i => a (k + 1 + i) * c (8 - i)) (8 - k) fun i hi => hm (by omega) (by omega)
  unfold col
  omega

/-- What a product leaves: limbs below `2^59` of a number that is `N` modulo `Z = 2^522 - 2`. -/
structure Res (Z u N : Nat) (m : M) : Prop where
  lt : ∀ i < 9, m.l u i < 2 ^ 59
  eq : ∃ K K', num (m.l u) + Z * K = N + Z * K'

theorem res_of {u : Nat} {a c e : Nat → Nat} {Z : Nat} (hZ : Z + 2 = (2 ^ 58) ^ 9) {m : M} (hl : ∀ i < 9, m.l u i < 2 ^ 59)
    (hK : ∃ K, num (m.l u) + Z * K = num (fun k => col a c k + e k)) : Res Z u (num a * num c + num e) m := by
  obtain ⟨K, hK⟩ := hK
  have hp := prod_eq a c (2 ^ 58)
  refine ⟨hl, K + sumN (fun k => sumN (fun i => a (k + 1 + i) * c (8 - i)) (8 - k) * (2 ^ 58) ^ k) 8, 0, ?_⟩
  have hs : num (fun k => col a c k + e k) = num (col a c) + num e := by
    simp only [num, Nat.add_mul]
    exact sumN_add ..
  rw [hs] at hK
  rw [← hZ, Nat.add_mul] at hp
  unfold num at *
  rw [Nat.mul_add, ← Nat.add_assoc, hK]
  omega

theorem mulC_ok {u pv : Nat} {P : Reg} {o : Nat} (hu : Rng u) {a c e : Nat → Nat} (ha : ∀ i < 9, a i < 2 ^ 61) (hc : ∀ i < 9, c i < 2 ^ 61) {Z : Nat} (hZ : Z + 2 = (2 ^ 58) ^ 9)
    (ad : Bool) {m : M} (h : Opd b u a c m P pv) (he : ∀ k < 9, if ad then m.l 108 k = e k else e k = 0)
    (ho : 8 * pv + o = 8 * u := by omega) (hw : o ≤ 504 := by omega) :
    T b (.block (mulC ad P o)) m fun m' => Res Z u (num a * num c + num e) m' ∧ Kp mulR (fun j => j < 36 ∨ u ≤ j ∧ j < u + 9) m m' := by
  unfold mulC
  rw [List.append_assoc, List.append_assoc]
  refine T.app (T.mono (prods_ok h) fun m₁ ⟨⟨s1, d1⟩, k1⟩ => ?_)
  refine T.app (T.mono (subs_ok (h.kp k1 fun _ h => h) s1 d1) fun m₂ ⟨⟨d2, f2⟩, k2⟩ => ?_)
  have k2 := k1.trans k2 (fun _ h => h) fun _ h => h
  refine T.mono (cols_ok hu (I := Mem9 fun i => a i * c i) (fun m m' k ⟨h1, h2⟩ => ⟨fun i hi => ?_, fun i hi => ?_⟩) (fun k hk m hm hi => colM_ok ha hc hm hi hk)
    (fun k hk => col_lt ha hc hk) hZ ad (h.kp k2 fun _ h => h) ⟨d2, f2⟩ (e := e) (fun k hk => ?_) ho hw) fun m₃ ⟨⟨l3, r3⟩, k3⟩ => ⟨res_of hZ l3 r3, ?_⟩
  · rw [k.dw (by omega) (by omega)]; exact h1 i hi
  · rw [k.dw (by omega) (by omega)]; exact h2 i hi
  · rw [M.l, k2.w _ (by omega)]
    exact he k hk
  · exact (k2.mono (fun _ h => h) fun j hj => .inl hj).trans k3 (fun _ h => h) fun j hj => .inr hj

/-! ## The square -/

theorem macs_ok : ∀ (ps : List (Reg × Reg)) (m : M) (N : Nat), Col m N → (∀ p ∈ ps, p.1 ∉ colR ∧ p.2 ∉ colR) →
    T b (.block (ps.flatMap fun p => mac p.1 p.2)) m fun m' => Col m' (N + (ps.map fun p => (m.g p.1).toNat * (m.g p.2).toNat).sum) ∧ Kp colR nW m m'
  | [], _, _, hN, _ => T.nil ⟨hN, Kp.refl _ _ _⟩
  | p :: ps, m, N, hN, hp => by
    have hp1 := hp p List.mem_cons_self
    refine T.app (T.mono (mac_ok hN p.1 p.2 (fun e => hp1.1 (by rw [e]; decide)) (fun e => hp1.2 (by rw [e]; decide))) fun m' ⟨h', k⟩ => ?_)
    refine T.mono (macs_ok ps m' _ h' fun q hq => hp q (List.mem_cons_of_mem _ hq)) fun m'' ⟨h'', k'⟩ => ⟨?_, k.trans k' (fun _ h => h) fun _ h => h⟩
    have e : (ps.map fun p => (m'.g p.1).toNat * (m'.g p.2).toNat) = ps.map fun p => (m.g p.1).toNat * (m.g p.2).toNat :=
      List.map_congr_left fun q hq => by
        have hq := hp q (List.mem_cons_of_mem _ hq)
        rw [k.g _ hq.1, k.g _ hq.2]
    rw [e, Nat.add_assoc] at h''
    exact h''

theorem colS_regs : ∀ k < 9, ∀ p ∈ colS k, p.1 ∉ colR ∧ p.2 ∉ colR := by decide

theorem colS_sum {u pv : Nat} {P : Reg} {a : Nat → Nat} {m : M} (h : Opd b u a (fun i => 2 * a i) m P pv) : ∀ k < 9,
    ((colS k).map fun p => (m.g p.1).toNat * (m.g p.2).toNat).sum = col a a k := by
  have ha := fun i hi => h.a i hi
  have hc := fun i hi => h.c i hi
  intro k hk
  match k, hk with
  | 0, _ =>
    simp only [show colS 0 = [(B 1, B 8), (B 2, B 7), (B 3, B 6), (B 4, B 5), (A 0, A 0)] from rfl, col, sumN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ha 0 (by decide), hc 1 (by decide), hc 2 (by decide), hc 3 (by decide), hc 4 (by decide), hc 5 (by decide), hc 6 (by decide), hc 7 (by decide), hc 8 (by decide),
      Nat.reduceAdd, Nat.reduceSub]
    grind
  | 1, _ =>
    simp only [show colS 1 = [(B 0, A 1), (B 2, B 8), (B 3, B 7), (B 4, B 6), (B 5, A 5)] from rfl, col, sumN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ha 1 (by decide), ha 5 (by decide), hc 0 (by decide), hc 2 (by decide), hc 3 (by decide), hc 4 (by decide), hc 5 (by decide), hc 6 (by decide), hc 7 (by decide), hc 8 (by decide),
      Nat.reduceAdd, Nat.reduceSub]
    grind
  | 2, _ =>
    simp only [show colS 2 = [(B 0, A 2), (B 3, B 8), (B 4, B 7), (B 5, B 6), (A 1, A 1)] from rfl, col, sumN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ha 1 (by decide), ha 2 (by decide), hc 0 (by decide), hc 3 (by decide), hc 4 (by decide), hc 5 (by decide), hc 6 (by decide), hc 7 (by decide), hc 8 (by decide),
      Nat.reduceAdd, Nat.reduceSub]
    grind
  | 3, _ =>
    simp only [show colS 3 = [(B 0, A 3), (B 1, A 2), (B 4, B 8), (B 5, B 7), (B 6, A 6)] from rfl, col, sumN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ha 2 (by decide), ha 3 (by decide), ha 6 (by decide), hc 0 (by decide), hc 1 (by decide), hc 4 (by decide), hc 5 (by decide), hc 6 (by decide), hc 7 (by decide), hc 8 (by decide),
      Nat.reduceAdd, Nat.reduceSub]
    grind
  | 4, _ =>
    simp only [show colS 4 = [(B 0, A 4), (B 1, A 3), (B 5, B 8), (B 6, B 7), (A 2, A 2)] from rfl, col, sumN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ha 2 (by decide), ha 3 (by decide), ha 4 (by decide), hc 0 (by decide), hc 1 (by decide), hc 5 (by decide), hc 6 (by decide), hc 7 (by decide), hc 8 (by decide),
      Nat.reduceAdd, Nat.reduceSub]
    grind
  | 5, _ =>
    simp only [show colS 5 = [(B 0, A 5), (B 1, A 4), (B 2, A 3), (B 6, B 8), (B 7, A 7)] from rfl, col, sumN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ha 3 (by decide), ha 4 (by decide), ha 5 (by decide), ha 7 (by decide), hc 0 (by decide), hc 1 (by decide), hc 2 (by decide), hc 6 (by decide), hc 7 (by decide), hc 8 (by decide),
      Nat.reduceAdd, Nat.reduceSub]
    grind
  | 6, _ =>
    simp only [show colS 6 = [(B 0, A 6), (B 1, A 5), (B 2, A 4), (B 7, B 8), (A 3, A 3)] from rfl, col, sumN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ha 3 (by decide), ha 4 (by decide), ha 5 (by decide), ha 6 (by decide), hc 0 (by decide), hc 1 (by decide), hc 2 (by decide), hc 7 (by decide), hc 8 (by decide),
      Nat.reduceAdd, Nat.reduceSub]
    grind
  | 7, _ =>
    simp only [show colS 7 = [(B 0, A 7), (B 1, A 6), (B 2, A 5), (B 3, A 4), (B 8, A 8)] from rfl, col, sumN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ha 4 (by decide), ha 5 (by decide), ha 6 (by decide), ha 7 (by decide), ha 8 (by decide), hc 0 (by decide), hc 1 (by decide), hc 2 (by decide), hc 3 (by decide), hc 8 (by decide),
      Nat.reduceAdd, Nat.reduceSub]
    grind
  | 8, _ =>
    simp only [show colS 8 = [(B 0, A 8), (B 1, A 7), (B 2, A 6), (B 3, A 5), (A 4, A 4)] from rfl, col, sumN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ha 4 (by decide), ha 5 (by decide), ha 6 (by decide), ha 7 (by decide), ha 8 (by decide), hc 0 (by decide), hc 1 (by decide), hc 2 (by decide), hc 3 (by decide),
      Nat.reduceAdd, Nat.reduceSub]
    grind

/-- The registers a product changes, and its second operand's. -/
abbrev sqrR : List Reg := mulR ++ (List.range 9).map B

theorem B_ne : ∀ i < 9, ∀ j < 9, i ≠ j → B i ≠ B j := by decide
theorem A_ne_B : ∀ i < 9, ∀ j < 9, A i ≠ B j := by decide
theorem A_sqrR : ∀ i < 9, A i ∉ sqrR := by decide

theorem dbls_ok {u pv : Nat} {P : Reg} {a c : Nat → Nat} (ha : ∀ i < 9, a i < 2 ^ 61) {m : M} (h : Opd b u a c m P pv) :
    T b (.block ((List.range 9).map fun i => .add .x (B i) (A i) (A i))) m fun m' => Opd b u a (fun i => 2 * a i) m' P pv ∧ Kp sqrR nW m m' := by
  have key : ∀ n ≤ 9, T b (.block ((List.range n).map fun i => .add .x (B i) (A i) (A i))) m fun m' =>
      (∀ i < n, (m'.g (B i)).toNat = 2 * a i) ∧ Kp sqrR nW m m' := by
    intro n
    induction n with
    | zero => exact fun _ => T.nil ⟨fun i hi => absurd hi (Nat.not_lt_zero _), Kp.refl _ _ _⟩
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.map_append]
      refine T.app (T.mono (ih (by omega)) fun m₁ ⟨r1, k1⟩ => T.run (m' := m₁.set (B n) (m₁.g (A n) + m₁.g (A n))) rfl ⟨fun i hi => ?_, ?_⟩)
      · by_cases hin : i = n
        · subst hin
          have e := h.a i (by omega)
          have l := ha i (by omega)
          simp only [M.set, ite_true, k1.g _ (A_sqrR i (by omega)), BitVec.toNat_add, e]
          omega
        · simp only [M.set, B_ne i (by omega) n (by omega) hin, ite_false]
          exact r1 i (by omega)
      · refine k1.trans (rs' := [B n]) (W' := nW) ⟨fun r hr => ?_, rfl, fun _ _ => rfl⟩ (fun r hr => ?_) (fun _ h => h)
        · simp only [List.mem_singleton] at hr
          simp only [M.set, hr, ite_false]
        · rw [List.mem_singleton.mp hr]
          exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr (by omega)))
  refine T.mono (key 9 (Nat.le_refl 9)) fun m' ⟨r, k⟩ => ⟨⟨fun i hi => ?_, r, ?_, ?_, ?_, ?_⟩, k⟩
  · rw [k.g _ (A_sqrR i hi)]; exact h.a i hi
  · rw [k.g _ (by decide)]; exact h.x0
  · rw [k.g _ fun c => h.pm (List.mem_append.mp c |>.resolve_right fun c => ?_)]; exact h.op
    obtain ⟨i, hi, e⟩ := List.mem_map.mp c
    rcases h.pr with p | p <;> (rw [p] at e; exact absurd e ((by decide : ∀ i < 9, B i ≠ _) i (List.mem_range.mp hi)))
  · rw [k.g _ (by decide)]; exact h.msk
  · exact h.pr

theorem colS_ok {u pv : Nat} {P : Reg} {a : Nat → Nat} {m : M} (h : Opd b u a (fun i => 2 * a i) m P pv) {k : Nat} (hk : k < 9) :
    T b (.block (match colS k with
      | [] => []
      | p :: ps => ([.mul .x AL p.1 p.2, .umulh AH p.1 p.2] : List Instr) ++ ps.flatMap fun p => mac p.1 p.2)) m fun m' =>
      Col m' (col a a k) ∧ Kp colR nW m m' := by
  have hr := colS_regs k hk
  have hs := colS_sum h k hk
  have hne : colS k ≠ [] := by simp [colS]
  match hc : colS k with
  | [] => exact absurd hc hne
  | p :: ps =>
    rw [hc] at hr hs
    have hp := hr p List.mem_cons_self
    refine T.app (T.mono (mul_ok m (by decide) (fun e => hp.1 (by rw [e]; decide)) (fun e => hp.2 (by rw [e]; decide))) fun m₁ ⟨e1, k1⟩ => ?_)
    have k1 : Kp colR nW m m₁ := k1.mono (by decide) fun _ h => h
    have c1 : Col m₁ ((m.g p.1).toNat * (m.g p.2).toNat) := by
      unfold Col
      have hl : (m.g p.1).toNat * (m.g p.2).toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' (BitVec.isLt _) (BitVec.isLt _)
      rw [e1, Nat.mod_eq_of_lt hl]
    refine T.mono (macs_ok ps m₁ _ c1 fun q hq => hr q (List.mem_cons_of_mem _ hq)) fun m₂ ⟨c2, k2⟩ => ⟨?_, k1.trans k2 (fun _ h => h) fun _ h => h⟩
    have e : (ps.map fun p => (m₁.g p.1).toNat * (m₁.g p.2).toNat) = ps.map fun p => (m.g p.1).toNat * (m.g p.2).toNat :=
      List.map_congr_left fun q hq => by
        have hq := hr q (List.mem_cons_of_mem _ hq)
        rw [k1.g _ hq.1, k1.g _ hq.2]
    rw [e] at c2
    rw [← hs]
    exact c2

theorem sqrC_ok {u pv : Nat} {P : Reg} {o : Nat} (hu : Rng u) {a c e : Nat → Nat} (ha : ∀ i < 9, a i < 2 ^ 61) {Z : Nat} (hZ : Z + 2 = (2 ^ 58) ^ 9)
    (ad : Bool) {m : M} (h : Opd b u a c m P pv) (he : ∀ k < 9, if ad then m.l 108 k = e k else e k = 0)
    (ho : 8 * pv + o = 8 * u := by omega) (hw : o ≤ 504 := by omega) :
    T b (.block (sqrC ad P o)) m fun m' => Res Z u (num a * num a + num e) m' ∧ Kp sqrR (fun j => u ≤ j ∧ j < u + 9) m m' := by
  unfold sqrC
  rw [List.append_assoc]
  refine T.app (T.mono (dbls_ok ha h) fun m₁ ⟨h1, k1⟩ => ?_)
  refine T.mono (cols_ok hu (I := fun _ => True) (fun _ _ _ _ => trivial) (fun k hk m hm _ => colS_ok hm hk)
    (fun k hk => col_lt ha ha hk) hZ ad h1 trivial (e := e) (fun k hk => ?_) ho hw) fun m₃ ⟨⟨l3, r3⟩, k3⟩ => ⟨res_of hZ l3 r3, ?_⟩
  · rw [M.l, k1.w _ id]
    exact he k hk
  · exact (k1.mono (fun _ h => h) fun _ h => absurd h id).trans k3 (fun _ h => List.mem_append_left _ h) fun j hj => hj


/-! ## Operands -/

/-- Nine registers that operands are loaded into. -/
structure Xr (X : Nat → Reg) : Prop where
  inj : ∀ i < 9, ∀ j < 9, i ≠ j → X i ≠ X j
  ne : ∀ i < 9, X i ∉ [T0, T1, OP, AL, AH, .x0, MK, .x30]

theorem xA : Xr A := ⟨by decide, by decide⟩
theorem xB : Xr B := ⟨by decide, by decide⟩

/-- What loading an operand changes. -/
abbrev frmR (X : Nat → Reg) : List Reg := [T0, OP, AL, AH] ++ (List.range 9).map X

theorem mem_frmR {X : Nat → Reg} {i : Nat} (hi : i < 9) : X i ∈ frmR X := List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr hi))

theorem slot_ptr {m : M} (h0 : m.g .x0 = b.base) {n : Nat} : m.g .x0 + BitVec.ofNat 64 (72 * n) = b.base + BitVec.ofNat 64 (8 * (9 * n)) := by
  rw [h0, ← Nat.mul_assoc]

abbrev XR (X : Nat → Reg) : List Reg := (List.range 9).map X

theorem mem_XR {X : Nat → Reg} {i : Nat} (hi : i < 9) : X i ∈ XR X := List.mem_map_of_mem (List.mem_range.mpr hi)

/-- Nine words into registers. -/
theorem ld9_ok {X : Nat → Reg} (hX : ∀ i < 9, ∀ j < 9, i ≠ j → X i ≠ X j) {m : M} {n : Reg} (hn : n ∉ XR X) {u o k : Nat} (h0 : m.g n = b.base + BitVec.ofNat 64 (8 * u))
    (ho : o = 8 * k) (hu : u + k + 9 ≤ b.n ∧ k ≤ 56) :
    T b (.block (ld9 X n o)) m fun m' => (∀ i < 9, m'.g (X i) = m.w (u + k + i)) ∧ Kp (XR X) nW m m' := by
  have key : ∀ c ≤ 4, T b (.block ((List.range c).map (fun i => .ldp (X (2 * i)) (X (2 * i + 1)) n (o + 8 * (2 * i))))) m fun m' =>
      (∀ i < 2 * c, m'.g (X i) = m.w (u + k + i)) ∧ Kp (XR X) nW m m' := by
    intro c
    induction c with
    | zero => exact fun _ => T.nil ⟨fun i hi => absurd hi (Nat.not_lt_zero _), Kp.refl _ _ _⟩
    | succ c ih =>
      intro hc
      rw [List.range_succ, List.map_append]
      refine T.app (T.mono (ih (by omega)) fun m₁ ⟨r1, k1⟩ => ?_)
      refine ldpA (u := u) ((k1.g _ hn).trans h0) (k + 2 * c) (by omega) (hX _ (by omega) _ (by omega) (by omega)) (by omega) ⟨fun i hi => ?_, k1.trans (rs' := [X (2 * c), X (2 * c + 1)]) (W' := nW) ⟨fun r hr => ?_, rfl, fun _ _ => rfl⟩ (fun r hr => ?_) (fun _ h => h)⟩
      · simp only [M.set]
        by_cases h1 : i = 2 * c + 1
        · simp only [h1, ite_true, k1.w _ id, Nat.add_assoc]
        · by_cases h2 : i = 2 * c
          · simp only [h2, hX (2 * c) (by omega) (2 * c + 1) (by omega) (by omega), ite_true, ite_false, k1.w _ id, Nat.add_assoc]
          · simp only [hX i (by omega) (2 * c + 1) (by omega) h1, hX i (by omega) (2 * c) (by omega) h2, ite_false]
            exact r1 i (by omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp only [M.set, hr, ite_false]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h <;> rw [h] <;> exact mem_XR (by omega)
  refine T.app (T.mono (key 4 (Nat.le_refl 4)) fun m₁ ⟨r1, k1⟩ => ?_)
  have i8 := ix_atN ((k1.g _ hn).trans h0) (k + 8) (show o + 8 * 8 = 8 * (k + 8) by omega) (by omega)
  refine T.run (m' := m₁.set (X 8) (m₁.w (u + (k + 8)))) ?_ ⟨fun i hi => ?_, k1.trans (rs' := [X 8]) (W' := nW) ⟨fun r hr => ?_, rfl, fun _ _ => rfl⟩ (fun r hr => ?_) (fun _ h => h)⟩
  · simp only [run, ex, i8, Option.map_some, Option.bind_some]
  · by_cases h8 : i = 8
    · simp only [M.set, h8, ite_true, k1.w _ id, Nat.add_assoc]
    · simp only [M.set, hX i hi 8 (by decide) h8, ite_false]
      exact r1 i (by omega)
  · simp only [List.mem_singleton] at hr
    simp only [M.set, hr, ite_false]
  · rw [List.mem_singleton.mp hr]
    exact mem_XR (by decide)

/-- The registers `A` to nine words. -/
theorem st9_ok {m : M} {n : Reg} {u o k : Nat} (h0 : m.g n = b.base + BitVec.ofNat 64 (8 * u)) (ho : o = 8 * k) (hu : u + k + 9 ≤ b.n ∧ k ≤ 56) :
    T b (.block (st9 n o)) m fun m' => (∀ i < 9, m'.w (u + k + i) = m.g (A i)) ∧ Kp [] (fun j => u + k ≤ j ∧ j < u + k + 9) m m' := by
  have key : ∀ c ≤ 4, T b (.block ((List.range c).map (fun i => .stp (A (2 * i)) (A (2 * i + 1)) n (o + 8 * (2 * i))))) m fun m' =>
      (∀ i < 2 * c, m'.w (u + k + i) = m.g (A i)) ∧ Kp [] (fun j => u + k ≤ j ∧ j < u + k + 9) m m' := by
    intro c
    induction c with
    | zero => exact fun _ => T.nil ⟨fun i hi => absurd hi (Nat.not_lt_zero _), Kp.refl _ _ _⟩
    | succ c ih =>
      intro hc
      rw [List.range_succ, List.map_append]
      refine T.app (T.mono (ih (by omega)) fun m₁ ⟨r1, k1⟩ => ?_)
      refine stpA (u := u) ((k1.g _ (by simp)).trans h0) (k + 2 * c) (by omega) (by omega) ⟨fun i hi => ?_, k1.trans (rs' := []) (W' := fun j => u + k ≤ j ∧ j < u + k + 9) ⟨fun _ _ => rfl, rfl, fun j hj => ?_⟩ (by simp) (fun _ h => h)⟩
      · simp only [M.put]
        by_cases h1 : i = 2 * c + 1
        · rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), h1]
          exact k1.g _ (by simp)
        · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
          by_cases h2 : i = 2 * c
          · rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), h2]
            exact k1.g _ (by simp)
          · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
            exact r1 i (by omega)
      · simp only [M.put]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  refine T.app (T.mono (key 4 (Nat.le_refl 4)) fun m₁ ⟨r1, k1⟩ => ?_)
  have i8 := ix_atN ((k1.g _ (by simp)).trans h0) (k + 8) (show o + 8 * 8 = 8 * (k + 8) by omega) (by omega)
  refine T.run (m' := m₁.put (u + (k + 8)) (m₁.g (A 8))) ?_ ⟨fun i hi => ?_, k1.trans (rs' := []) (W' := fun j => u + k ≤ j ∧ j < u + k + 9) ⟨fun _ _ => rfl, rfl, fun j hj => ?_⟩ (by simp) (fun _ h => h)⟩
  · simp only [run, ex, i8, Option.map_some, Option.bind_some]
  · simp only [M.put]
    by_cases h8 : i = 8
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), h8]
      exact k1.g _ (by simp)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      exact r1 i (by omega)
  · simp only [M.put]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

theorem slp_ok {m : M} (h0 : m.g .x0 = b.base) {n : Nat} (hn : n < 56) :
    ex b (.addImm .x OP .x0 (72 * n)) m = some (m.set OP (b.base + BitVec.ofNat 64 (8 * (9 * n)))) := by
  simp only [ex, show 72 * n < 4096 by omega, ite_true, slot_ptr h0]

theorem kp_set (m : M) (r : Reg) (x : BitVec 64) : Kp [r] nW m (m.set r x) := ⟨fun r' hr => by
  simp only [List.mem_singleton] at hr
  simp only [M.set, hr, ite_false], rfl, fun _ _ => rfl⟩

theorem kp_set2 (m : M) (r : Reg) (x y : BitVec 64) : Kp [r] nW m ((m.set r x).set r y) := ⟨fun r' hr => by
  simp only [List.mem_singleton] at hr
  simp only [M.set, hr, ite_false], rfl, fun _ _ => rfl⟩

theorem lod_ok {X : Nat → Reg} (hX : Xr X) {m : M} (h0 : m.g .x0 = b.base) {n : Nat} (hn : n < 56) :
    T b (.block (lod X n)) m fun m' => (∀ i < 9, m'.g (X i) = m.w (9 * n + i)) ∧ Kp (frmR X) nW m m' := by
  refine T.cons (slp_ok h0 hn) (T.mono (ld9_ok (u := 9 * n) (k := 0) hX.inj (fun h => ?_) (by simp only [M.set, ite_true]) rfl (by have := b.le; omega)) fun m₁ ⟨r1, k1⟩ =>
    ⟨r1, (kp_set _ _ _).mono (rs' := frmR X) (by simp) (fun _ h => h) |>.trans k1 (fun r hr => List.mem_append_right _ hr) fun _ h => h⟩)
  obtain ⟨i, hi, e⟩ := List.mem_map.mp h
  exact hX.ne i (List.mem_range.mp hi) (by rw [e]; simp)

/-- The registers `A` to a slot. -/
theorem sto_ok {m : M} (h0 : m.g .x0 = b.base) {n : Nat} (hn : n < 56) :
    T b (.block (sto n)) m fun m' => (∀ i < 9, m'.w (9 * n + i) = m.g (A i)) ∧ Kp [OP] (fun j => 9 * n ≤ j ∧ j < 9 * n + 9) m m' := by
  refine T.cons (slp_ok h0 hn) (T.mono (st9_ok (u := 9 * n) (k := 0) (by simp only [M.set, ite_true]) rfl (by have := b.le; omega)) fun m₁ ⟨r1, k1⟩ =>
    ⟨fun i hi => (r1 i hi).trans ((kp_set _ _ _).g _ ((by decide : ∀ i < 9, A i ∉ [OP]) i hi)), (kp_set _ _ _).mono (W' := fun j => 9 * n ≤ j ∧ j < 9 * n + 9) (fun _ h => h) (fun _ h => absurd h id) |>.trans k1 (by simp) fun _ h => h⟩)

/-- Code for each limb, in `T0` and its register. -/
theorem lanes_ok {X : Nat → Reg} (hX : Xr X) {code : Nat → List Instr} {w : Nat → Nat} {m : M}
    (h : ∀ i < 9, ∀ m', Kp (frmR X) nW m m' → m'.g .x0 = m.g .x0 → m'.g AL = m.g AL → m'.g AH = m.g AH → m'.g (X i) = m.g (X i) →
      T b (.block (code i)) m' fun m'' => (m''.g (X i)).toNat = w i ∧ Kp [T0, X i] nW m' m'') :
    T b (.block ((List.range 9).flatMap code)) m fun m' => (∀ i < 9, (m'.g (X i)).toNat = w i) ∧ Kp (frmR X) nW m m' := by
  have hne {r : Reg} (hr : r ∈ [T0, T1, OP, AL, AH, .x0, MK, .x30]) {i : Nat} (hi : i < 9) (h0 : r ≠ T0) : r ∉ [T0, X i] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨h0, fun e => hX.ne i hi (e ▸ hr)⟩
  have key : ∀ n ≤ 9, T b (.block ((List.range n).flatMap code)) m fun m' =>
      (∀ i < n, (m'.g (X i)).toNat = w i) ∧ (∀ i < 9, n ≤ i → m'.g (X i) = m.g (X i)) ∧ (m'.g .x0 = m.g .x0 ∧ m'.g AL = m.g AL ∧ m'.g AH = m.g AH) ∧ Kp (frmR X) nW m m' := by
    intro n
    induction n with
    | zero => exact fun _ => T.nil ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ => rfl, ⟨rfl, rfl, rfl⟩, Kp.refl _ _ _⟩
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine T.app (T.mono (ih (by omega)) fun m₁ ⟨r1, o1, ⟨c0, c1, c2⟩, k1⟩ => ?_)
      refine T.mono (h n (by omega) m₁ k1 c0 c1 c2 (o1 n (by omega) (Nat.le_refl _))) fun m₂ ⟨r2, k2⟩ => ⟨fun i hi => ?_, fun i hi hin => ?_, ⟨?_, ?_, ?_⟩, ?_⟩
      · by_cases hin : i = n
        · rw [hin, r2]
        · rw [k2.g, r1 i (by omega)]
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨fun e => hX.ne i (by omega) (by rw [e]; simp), hX.inj i (by omega) n (by omega) hin⟩
      · rw [k2.g, o1 i hi (by omega)]
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun e => hX.ne i (by omega) (by rw [e]; simp), hX.inj i (by omega) n (by omega) (by omega)⟩
      · rw [k2.g _ (hne (by simp) (by omega) (by decide)), c0]
      · rw [k2.g _ (hne (by simp) (by omega) (by decide)), c1]
      · rw [k2.g _ (hne (by simp) (by omega) (by decide)), c2]
      · refine k1.trans k2 (fun r hr => ?_) (fun _ h => h)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h <;> rw [h]
        · simp
        · exact mem_frmR (by omega)
  exact T.mono (key 9 (Nat.le_refl 9)) fun _ ⟨h1, _, _, h2⟩ => ⟨h1, h2⟩

/-- Limb `i` of `c` times `2^522 - 2`. -/
def bi (c i : Nat) : Nat := if i = 0 then c * 2 ^ 58 - 2 * c else c * 2 ^ 58 - c

/-- The limbs of an operand, for the slots' limbs `l`. -/
def limF (l : Nat → Nat → Nat) : Fo → Nat → Nat
  | .sc c n, i => c * l n i
  | .sum n k, i => l n i + l k i
  | .diff n k, i => l n i + bi 4 i - l k i

/-- A slot that an operand can be in. -/
def okN (n : Nat) : Bool := 4 ≤ n && n < 56 && n != 12

/-- The slots an operand reads. -/
def rdF : Fo → List Nat
  | .sc _ n => [n]
  | .sum n k | .diff n k => [n, k]

/-- What a slot's limbs are below: the entry's `y` (slot 14) may have been negated. -/
def lm (n : Nat) : Nat := if n = 14 then 2 ^ 60 else 2 ^ 59

theorem lm_ne {n : Nat} (h : (n != 14) = true) : lm n = 2 ^ 59 := by
  rw [lm, ite_eq_right_of_eq_false _ _ (eq_false (bne_iff_ne.mp h))]

def okF : Fo → Bool
  | .sc c n => 1 ≤ c && c ≤ 4 && (n != 14 || c ≤ 2)
  | .sum n k | .diff n k => n != 14 && k != 14

theorem sc_lt {c n x : Nat} (h : c ≤ 4) (h' : (n != 14 || decide (c ≤ 2)) = true) (hx : x < lm n) : c * x < 2 ^ 61 := by
  have e : c * x ≤ c * (lm n - 1) := Nat.mul_le_mul_left _ (by omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h'
  rcases h' with h' | h'
  · rw [lm_ne h'] at e hx
    omega
  · have : lm n ≤ 2 ^ 60 := by unfold lm; split <;> simp
    have : c * (lm n - 1) ≤ 2 * (lm n - 1) := Nat.mul_le_mul_right _ h'
    omega

/-- The limbs of slot `n`. -/
abbrev M.sl (m : M) (n i : Nat) : Nat := m.l (9 * n) i

theorem times_ok {X : Nat → Reg} (hX : Xr X) {i c : Nat} (hi : i < 9) (hc : 1 ≤ c ∧ c ≤ 4) {m : M} (hl : c * (m.g (X i)).toNat < 2 ^ 61) :
    T b (.block (times c (X i))) m fun m' => (m'.g (X i)).toNat = c * (m.g (X i)).toNat ∧ Kp [T0, X i] nW m m' := by
  have h0 : X i ≠ T0 := fun e => hX.ne i hi (by rw [e]; simp)
  have kp {x : BitVec 64} : Kp [T0, X i] nW m (m.set (X i) x) := ⟨fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [M.set, hr, ite_false], rfl, fun _ _ => rfl⟩
  match c, hc with
  | 1, _ => exact T.nil ⟨by omega, Kp.refl _ _ _⟩
  | 2, _ =>
    refine T.run (m' := m.set (X i) (m.g (X i) <<< 1)) rfl ⟨?_, kp⟩
    simp only [M.set, ite_true, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  | 3, _ =>
    refine T.run rfl ⟨?_, ⟨fun r hr => ?_, rfl, fun _ _ => rfl⟩⟩
    · simp only [M.set, ite_true, h0, ite_false, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [M.set, hr, ite_false]
  | 4, _ =>
    refine T.run (m' := m.set (X i) (m.g (X i) <<< 2)) rfl ⟨?_, kp⟩
    simp only [M.set, ite_true, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega

/-- The bias in `AL` and `AH`. -/
structure Bias (c : Nat) (m : M) : Prop where
  l : (m.g AL).toNat = bi c 0
  h : (m.g AH).toNat = bi c 1

theorem Bias.reg {c : Nat} {m : M} (h : Bias c m) (i : Nat) : (m.g (biasR i)).toNat = bi c i := by
  unfold biasR
  split
  · rename_i e; rw [h.l, e]
  · rename_i e; rw [h.h]; simp only [bi, e, ite_false]; rfl

theorem bias_ok (m : M) {c h : Nat} (hc : c = 4 ∧ h = 12 ∨ c = 8 ∧ h = 13) : T b (.block (bias c h)) m fun m' => Bias c m' ∧ Kp [AL, AH] nW m m' := by
  refine T.run rfl ⟨?_, ⟨fun r hr => ?_, rfl, fun _ _ => rfl⟩⟩
  · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by simp [M.set, bi], by simp [M.set, bi]⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [M.set, hr, ite_false]

theorem x0_ldr {m : M} (h0 : m.g .x0 = b.base) {n i : Nat} (hn : n < 56) (hi : i < 9) : ex b (.ldr .x T0 .x0 (72 * n + 8 * i)) m = some (m.set T0 (m.w (9 * n + i))) := by
  have e := ix_atA (x0_atA h0) (9 * n + i) (show 72 * n + 8 * i = 8 * (9 * n + i) by omega) (by omega)
  rw [Nat.zero_add] at e
  simp only [ex, e, Option.map_some]

theorem form_ok {X : Nat → Reg} (hX : Xr X) {m : M} (h0 : m.g .x0 = b.base) {f : Fo} (hf : okF f = true) (hr : ∀ n ∈ rdF f, okN n = true ∧ ∀ i < 9, m.sl n i < lm n) :
    T b (.block (form X f)) m fun m' => (∀ i < 9, (m'.g (X i)).toNat = limF m.sl f i) ∧ Kp (frmR X) nW m m' := by
  have lt {n : Nat} (h : okN n = true) : n < 56 := by
    simp only [okN, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.2
  have ks {m' m'' : M} {i : Nat} {x : BitVec 64} (k : Kp [T0, X i] nW m' m'') : Kp [T0, X i] nW m' (m''.set (X i) x) := ⟨fun r hr => by
    rw [← k.g r hr]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [M.set, hr, ite_false], k.v, k.w⟩
  have kt {m' : M} {i : Nat} {x : BitVec 64} : Kp [T0, X i] nW m' (m'.set T0 x) := ⟨fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [M.set, hr, ite_false], rfl, fun _ _ => rfl⟩
  have x0 : Reg.x0 ∉ frmR X := by
    intro h
    rcases List.mem_append.mp h with h | h
    · exact absurd h (by decide)
    · obtain ⟨i, hi, e⟩ := List.mem_map.mp h
      exact hX.ne i (List.mem_range.mp hi) (by rw [e]; simp)
  match f, hf, hr with
  | .sc c n, hf, hr =>
    simp only [okF, Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨o1, l1⟩ := hr n List.mem_cons_self
    refine T.app (T.mono (lod_ok hX h0 (lt o1)) fun m₁ ⟨r1, k1⟩ => ?_)
    refine T.mono (lanes_ok hX (w := limF m.sl (.sc c n)) fun i hi m' k' _ _ _ hx => ?_) fun m₂ ⟨r2, k2⟩ => ⟨r2, k1.trans k2 (fun _ h => h) fun _ h => h⟩
    have e : (m'.g (X i)).toNat = m.sl n i := by rw [hx, r1 i hi]
    refine T.mono (times_ok hX hi hf.1 (by rw [e]; exact sc_lt hf.1.2 hf.2 (l1 i hi))) fun m₂ ⟨r2, k2⟩ => ⟨by rw [r2, e]; rfl, k2⟩
  | .sum n k, hf, hr =>
    simp only [okF, Bool.and_eq_true] at hf
    obtain ⟨o1, l1⟩ := hr n List.mem_cons_self
    obtain ⟨o2, l2⟩ := hr k (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [lm_ne hf.1] at l1
    rw [lm_ne hf.2] at l2
    refine T.app (T.mono (lod_ok hX h0 (lt o1)) fun m₁ ⟨r1, k1⟩ => ?_)
    refine T.mono (lanes_ok hX (w := limF m.sl (.sum n k)) fun i hi m' k' hx0 _ _ hx => ?_) fun m₂ ⟨r2, k2⟩ => ⟨r2, k1.trans k2 (fun _ h => h) fun _ h => h⟩
    have hT : X i ≠ T0 := fun e => hX.ne i hi (by rw [e]; simp)
    refine T.cons (x0_ldr (hx0.trans ((k1.g _ x0).trans h0)) (lt o2) hi) (T.run rfl ⟨?_, ks kt⟩)
    have := l1 i hi; have := l2 i hi
    simp only [M.set, ite_true, hT, ite_false, BitVec.toNat_add, hx, r1 i hi, k'.w _ id, k1.w _ id, limF, M.sl, M.l] at *
    omega
  | .diff n k, hf, hr =>
    simp only [okF, Bool.and_eq_true] at hf
    obtain ⟨o1, l1⟩ := hr n List.mem_cons_self
    obtain ⟨o2, l2⟩ := hr k (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [lm_ne hf.1] at l1
    rw [lm_ne hf.2] at l2
    simp only [form, List.append_assoc]
    refine T.app (T.mono (lod_ok hX h0 (lt o1)) fun m₁ ⟨r1, k1⟩ => ?_)
    refine T.app (T.mono (bias_ok m₁ (.inl ⟨rfl, rfl⟩)) fun m₂ ⟨b2, k2⟩ => ?_)
    have k2' := k1.trans k2 (by simp) fun _ h => h
    refine T.mono (lanes_ok hX (w := limF m.sl (.diff n k)) fun i hi m' k' hx0 hL hH hx => ?_) fun m₂ ⟨r2, k2⟩ => ⟨r2, k2'.trans k2 (fun _ h => h) fun _ h => h⟩
    have hT : X i ≠ T0 := fun e => hX.ne i hi (by rw [e]; simp)
    have hb : biasR i ≠ T0 := by unfold biasR; split <;> decide
    have hb' : (m'.g (biasR i)).toNat = bi 4 i := (⟨by rw [hL]; exact b2.l, by rw [hH]; exact b2.h⟩ : Bias 4 m').reg i
    refine T.cons (x0_ldr (hx0.trans ((k2'.g _ x0).trans h0)) (lt o2) hi) (T.run rfl ⟨?_, ks (ks kt)⟩)
    have := l1 i hi; have := l2 i hi
    have e : m₂.g (X i) = m₁.g (X i) := k2.g _ fun h => hX.ne i hi ((by decide : ∀ r ∈ [AL, AH], r ∈ [T0, T1, OP, AL, AH, .x0, MK, .x30]) _ h)
    simp only [M.set, ite_true, hT, hT.symm, hb, ite_false, BitVec.toNat_add, BitVec.toNat_sub, hb', hx, e, r1 i hi, k'.w _ id, k2'.w _ id, limF, M.sl, M.l] at *
    have : bi 4 i = 2 ^ 60 - 8 ∨ bi 4 i = 2 ^ 60 - 4 := by unfold bi; split <;> simp
    omega

/-! ## What is added -/

def limA (l : Nat → Nat → Nat) : Ad → Nat → Nat
  | .no, _ => 0
  | .one c n, i => bi 8 i - c * l n i
  | .two c n d k, i => bi 8 i - c * l n i - d * l k i

def rdA : Ad → List Nat
  | .no => []
  | .one _ n => [n]
  | .two _ n _ k => [n, k]

def okA : Ad → Bool
  | .no => true
  | .one c n => n != 14 && 1 ≤ c && c ≤ 2
  | .two c n d k => n != 14 && k != 14 && 1 ≤ c && c ≤ 2 && 1 ≤ d && c + d ≤ 3

/-- The words of `VAD`. -/
abbrev vadW : Nat → Prop := fun j => 108 ≤ j ∧ j < 117

theorem x0_str {m : M} (h0 : m.g .x0 = b.base) {i : Nat} (hi : i < 9) : ex b (.str .x T0 .x0 (VAD + 8 * i)) m = some (m.put (108 + i) (m.g T0)) := by
  have e := ix_atA (x0_atA h0) (108 + i) (show VAD + 8 * i = 8 * (108 + i) by simp only [VAD]; omega) (by omega)
  rw [Nat.zero_add] at e
  simp only [ex, e, Option.map_some]

/-- Each limb computed in `T0` and stored. -/
theorem stos_ok {code : Nat → List Instr} {w : Nat → Nat} {m : M} (h0 : m.g .x0 = b.base)
    (h : ∀ i < 9, ∀ m', Kp [T0] vadW m m' → T b (.block (code i)) m' fun m'' => (m''.g T0).toNat = w i ∧ Kp [T0] nW m' m'') :
    T b (.block ((List.range 9).flatMap fun i => code i ++ ([.str .x T0 .x0 (VAD + 8 * i)] : List Instr))) m fun m' => (∀ i < 9, m'.l 108 i = w i) ∧ Kp [T0] vadW m m' := by
  have key : ∀ n ≤ 9, T b (.block ((List.range n).flatMap fun i => code i ++ ([.str .x T0 .x0 (VAD + 8 * i)] : List Instr))) m fun m' =>
      (∀ i < n, m'.l 108 i = w i) ∧ Kp [T0] vadW m m' := by
    intro n
    induction n with
    | zero => exact fun _ => T.nil ⟨fun i hi => absurd hi (Nat.not_lt_zero _), Kp.refl _ _ _⟩
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine T.app (T.mono (ih (by omega)) fun m₁ ⟨r1, k1⟩ => ?_)
      refine T.app (T.mono (h n (by omega) m₁ k1) fun m₂ ⟨r2, k2⟩ => ?_)
      have k2' := k1.trans k2 (fun _ h => h) fun _ h => absurd h id
      refine T.cons (x0_str ((k2'.g _ (by decide)).trans h0) (by omega)) (T.nil ⟨fun i hi => ?_, k2'.trans (rs' := []) (W' := vadW) ⟨fun _ _ => rfl, rfl, fun j hj => ?_⟩ (by simp) fun _ h => h⟩)
      · by_cases hin : i = n
        · simp only [M.l, M.put, hin, ite_true, r2]
        · simp only [M.l, M.put, show ¬ 108 + i = 108 + n by omega, ite_false, k2.w _ id]
          exact r1 i (by omega)
      · simp only [M.put, show ¬ j = 108 + n by omega, ite_false]
  exact key 9 (Nat.le_refl 9)

/-- What a step changes before the product. -/
abbrev preR : List Reg := frmR A ++ frmR B

theorem addend_ok {m : M} (h0 : m.g .x0 = b.base) {a : Ad} (ha : okA a = true) (hr : ∀ n ∈ rdA a, okN n = true ∧ ∀ i < 9, m.sl n i < lm n) :
    T b (.block (addend a)) m fun m' => (∀ i < 9, if a != .no then m'.l 108 i = limA m.sl a i else limA m.sl a i = 0) ∧ Kp preR vadW m m' := by
  match a, ha, hr with
  | .no, _, _ => exact T.nil ⟨fun _ _ => rfl, Kp.refl _ _ _⟩
  | .one c n, ha, hr =>
    simp only [okA, Bool.and_eq_true, decide_eq_true_eq] at ha
    simp only [addend, List.append_assoc]
    refine T.app (T.mono (form_ok xA h0 (f := .sc c n) (by simp [okF]; omega) hr) fun m₁ ⟨r1, k1⟩ => ?_)
    refine T.app (T.mono (bias_ok m₁ (.inr ⟨rfl, rfl⟩)) fun m₂ ⟨b2, k2⟩ => ?_)
    have k2' := k1.trans k2 (by decide) fun _ h => h
    refine T.mono (stos_ok (code := fun i => [.sub .x T0 (biasR i) (A i)]) (w := limA m.sl (.one c n)) ((k2'.g _ (by decide)).trans h0) fun i hi m' k' => ?_) fun m₃ ⟨r3, k3⟩ =>
      ⟨r3, ((k2'.mono (rs' := preR) (by decide) fun _ h => absurd h id).trans k3 (by decide) fun _ h => h)⟩
    refine T.run rfl ⟨?_, ⟨fun r hr => ?_, rfl, fun _ _ => rfl⟩⟩
    · have hb' : (m'.g (biasR i)).toNat = bi 8 i := (⟨by rw [k'.g _ (by decide)]; exact b2.l, by rw [k'.g _ (by decide)]; exact b2.h⟩ : Bias 8 m').reg i
      have ea : (m'.g (A i)).toNat = c * m.sl n i := by rw [k'.g _ fun h => xA.ne i hi (by rw [List.mem_singleton.mp h]; simp), k2.g _ ((by decide : ∀ i < 9, A i ∉ [AL, AH]) i hi)]; exact r1 i hi
      have l1 := (hr n List.mem_cons_self).2 i hi
      rw [lm_ne ha.1.1] at l1
      have : bi 8 i = 2 ^ 61 - 16 ∨ bi 8 i = 2 ^ 61 - 8 := by unfold bi; split <;> simp
      have : c * m.sl n i ≤ 2 * m.sl n i := Nat.mul_le_mul_right _ ha.2
      simp only [M.set, ite_true, BitVec.toNat_sub, hb', ea, limA]
      omega
    · simp only [List.mem_singleton] at hr
      simp only [M.set, hr, ite_false]
  | .two c n d k, ha, hr =>
    simp only [okA, Bool.and_eq_true, decide_eq_true_eq] at ha
    simp only [addend, List.append_assoc]
    have hk := hr k (List.mem_cons_of_mem _ List.mem_cons_self)
    refine T.app (T.mono (form_ok xA h0 (f := .sc c n) (by simp [okF]; omega) (by simpa [rdF] using hr n List.mem_cons_self)) fun m₁ ⟨r1, k1⟩ => ?_)
    have w1 : m₁.sl = m.sl := by funext x y; exact congrArg BitVec.toNat (k1.w _ id)
    refine T.app (T.mono (form_ok xB ((k1.g _ (by decide)).trans h0) (f := .sc d k) (by simp [okF]; omega) (by rw [w1]; simpa [rdF] using hk)) fun m₂ ⟨r2, k2⟩ => ?_)
    refine T.app (T.mono (bias_ok m₂ (.inr ⟨rfl, rfl⟩)) fun m₃ ⟨b3, k3⟩ => ?_)
    have k2' := (k1.mono (rs' := preR) (by decide) fun _ h => h).trans k2 (by decide) fun _ h => h
    have k3' := k2'.trans k3 (by decide) fun _ h => h
    refine T.mono (stos_ok (code := fun i => [.sub .x T0 (biasR i) (A i), .sub .x T0 T0 (B i)]) (w := limA m.sl (.two c n d k)) ((k3'.g _ (by decide)).trans h0) fun i hi m' k' => ?_)
      fun m₃ ⟨r3, k3⟩ => ⟨r3, ((k3'.mono (fun _ h => h) fun _ h => absurd h id).trans k3 (by decide) fun _ h => h)⟩
    refine T.run rfl ⟨?_, ⟨fun r hr => ?_, rfl, fun _ _ => rfl⟩⟩
    · have hb' : (m'.g (biasR i)).toNat = bi 8 i := (⟨by rw [k'.g _ (by decide)]; exact b3.l, by rw [k'.g _ (by decide)]; exact b3.h⟩ : Bias 8 m').reg i
      have ea : (m'.g (A i)).toNat = c * m.sl n i := by
        rw [k'.g _ fun h => xA.ne i hi (by rw [List.mem_singleton.mp h]; simp), k3.g _ ((by decide : ∀ i < 9, A i ∉ [AL, AH]) i hi),
          k2.g _ ((by decide : ∀ i < 9, A i ∉ frmR B) i hi)]
        exact r1 i hi
      have eb : (m'.g (B i)).toNat = d * m.sl k i := by
        rw [k'.g _ fun h => xB.ne i hi (by rw [List.mem_singleton.mp h]; simp), k3.g _ ((by decide : ∀ i < 9, B i ∉ [AL, AH]) i hi), r2 i hi, w1]
        rfl
      have hB : B i ≠ T0 := fun e => xB.ne i hi (by rw [e]; simp)
      have l1 := (hr n List.mem_cons_self).2 i hi
      have l2 := hk.2 i hi
      rw [lm_ne ha.1.1.1.1.1] at l1
      rw [lm_ne ha.1.1.1.1.2] at l2
      have : bi 8 i = 2 ^ 61 - 16 ∨ bi 8 i = 2 ^ 61 - 8 := by unfold bi; split <;> simp
      have u1 : c * m.sl n i ≤ c * (2 ^ 59 - 1) := Nat.mul_le_mul_left _ (by omega)
      have u2 : d * m.sl k i ≤ d * (2 ^ 59 - 1) := Nat.mul_le_mul_left _ (by omega)
      simp only [M.set, ite_true, hB, ite_false, BitVec.toNat_sub, hb', ea, eb, limA]
      omega
    · simp only [List.mem_singleton] at hr
      simp only [M.set, hr, ite_false]

/-! ## In the field -/

section
variable {p : Nat} [NeZero p]

theorem fa (x y : Nat) : Fin.ofNat p (x + y) = Fin.ofNat p x + Fin.ofNat p y := Fin.ext (Nat.add_mod x y p)
theorem fm (x y : Nat) : Fin.ofNat p (x * y) = Fin.ofNat p x * Fin.ofNat p y := Fin.ext (Nat.mul_mod x y p)
theorem fz (x : Nat) : Fin.ofNat p (2 * p * x) = 0 := Fin.ext (by
  show 2 * p * x % p = 0 % p
  rw [Nat.mul_comm 2 p, Nat.mul_assoc, Nat.mul_mod_right, Nat.zero_mod])

/-- The field element in a slot. -/
def el (p : Nat) [NeZero p] (l : Nat → Nat) : Fin p := Fin.ofNat p (num l)

theorem num_add (f g : Nat → Nat) : num (fun i => f i + g i) = num f + num g := by
  simp only [num, Nat.add_mul]
  exact sumN_add ..

theorem num_mul (c : Nat) (f : Nat → Nat) : num (fun i => c * f i) = c * num f := by
  simp only [num, sumN, Nat.mul_add, Nat.mul_assoc, Nat.mul_zero]

theorem num_congr {f g : Nat → Nat} (h : ∀ i < 9, f i = g i) : num f = num g := by
  simp only [num, sumN, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide), h 8 (by decide)]

theorem num_bi {Z c : Nat} (hc : c = 4 ∨ c = 8) (hZ : Z + 2 = (2 ^ 58) ^ 9) : num (bi c) = Z * c := by
  have h4 : num (bi 4) + 2 * 4 = (2 ^ 58) ^ 9 * 4 := by decide +kernel
  have h8 : num (bi 8) + 2 * 8 = (2 ^ 58) ^ 9 * 8 := by decide +kernel
  rw [← hZ, Nat.add_mul] at h4 h8
  rcases hc with rfl | rfl
  · exact Nat.add_right_cancel h4
  · exact Nat.add_right_cancel h8

/-- An operand, for the slots' elements. -/
def Fo.ev (E : Nat → Fin p) : Fo → Fin p
  | .sc c n => Fin.ofNat p c * E n
  | .sum n k => E n + E k
  | .diff n k => E n - E k

def Ad.ev (E : Nat → Fin p) : Ad → Fin p
  | .no => 0
  | .one c n => - (Fin.ofNat p c * E n)
  | .two c n d k => - (Fin.ofNat p c * E n) - Fin.ofNat p d * E k

theorem el_form {Z : Nat} (hZ : Z + 2 = (2 ^ 58) ^ 9) (hp : Z = 2 * p) {l : Nat → Nat → Nat} {f : Fo} (hf : okF f = true) (hl : ∀ n ∈ rdF f, ∀ i < 9, l n i < lm n) :
    el p (limF l f) = VG.Proof.Fe58.AArch64.Fo.ev (fun n => el p (l n)) f := by
  match f, hf, hl with
  | .sc c n, _, _ => exact (congrArg (Fin.ofNat p) (num_mul c (l n))).trans (fm ..)
  | .sum n k, _, _ => exact (congrArg (Fin.ofNat p) (num_add ..)).trans (fa ..)
  | .diff n k, hf, hl =>
    simp only [okF, Bool.and_eq_true] at hf
    have e : num (limF l (.diff n k)) + num (l k) = num (l n) + Z * 4 := by
      rw [← num_bi (.inl rfl) hZ, ← num_add, ← num_add]
      refine num_congr fun i hi => ?_
      have h := hl k (List.mem_cons_of_mem _ List.mem_cons_self) i hi
      rw [lm_ne hf.2] at h
      have : bi 4 i = 2 ^ 60 - 8 ∨ bi 4 i = 2 ^ 60 - 4 := by unfold bi; split <;> simp
      simp only [limF]
      omega
    have e := congrArg (Fin.ofNat p) e
    rw [fa, fa, hp, fz] at e
    unfold Fo.ev el
    grind

theorem el_add {Z : Nat} (hZ : Z + 2 = (2 ^ 58) ^ 9) (hp : Z = 2 * p) {l : Nat → Nat → Nat} {a : Ad} (ha : okA a = true) (hl : ∀ n ∈ rdA a, ∀ i < 9, l n i < lm n) :
    el p (limA l a) = VG.Proof.Fe58.AArch64.Ad.ev (fun n => el p (l n)) a := by
  match a, ha, hl with
  | .no, _, _ =>
    have e : num (limA l .no) = 0 := by simp only [num, sumN, limA, Nat.zero_mul, Nat.add_zero]
    exact congrArg (Fin.ofNat p) e
  | .one c n, ha, hl =>
    simp only [okA, Bool.and_eq_true, decide_eq_true_eq] at ha
    have e : num (limA l (.one c n)) + c * num (l n) = Z * 8 := by
      rw [← num_bi (.inr rfl) hZ, ← num_mul, ← num_add]
      refine num_congr fun i hi => ?_
      have h := hl n List.mem_cons_self i hi
      rw [lm_ne ha.1.1] at h
      have : c * l n i ≤ 2 * l n i := Nat.mul_le_mul_right _ ha.2
      have : bi 8 i = 2 ^ 61 - 16 ∨ bi 8 i = 2 ^ 61 - 8 := by unfold bi; split <;> simp
      simp only [limA]
      omega
    have e := congrArg (Fin.ofNat p) e
    rw [fa, fm, hp, fz] at e
    unfold Ad.ev el
    grind
  | .two c n d k, ha, hl =>
    simp only [okA, Bool.and_eq_true, decide_eq_true_eq] at ha
    have e : num (limA l (.two c n d k)) + c * num (l n) + d * num (l k) = Z * 8 := by
      rw [← num_bi (.inr rfl) hZ, ← num_mul, ← num_mul, ← num_add, ← num_add]
      refine num_congr fun i hi => ?_
      have h := hl n List.mem_cons_self i hi
      have h' := hl k (List.mem_cons_of_mem _ List.mem_cons_self) i hi
      rw [lm_ne ha.1.1.1.1.1] at h
      rw [lm_ne ha.1.1.1.1.2] at h'
      have u1 : c * l n i ≤ c * (2 ^ 59 - 1) := Nat.mul_le_mul_left _ (by omega)
      have u2 : d * l k i ≤ d * (2 ^ 59 - 1) := Nat.mul_le_mul_left _ (by omega)
      have : bi 8 i = 2 ^ 61 - 16 ∨ bi 8 i = 2 ^ 61 - 8 := by unfold bi; split <;> simp
      simp only [limA]
      omega
    have e := congrArg (Fin.ofNat p) e
    rw [fa, fa, fm, fm, hp, fz] at e
    unfold Ad.ev el
    grind

/-- The steps' slots. -/
structure Sv (E : Nat → Fin p) (V : List Nat) (m : M) : Prop where
  ok : ∀ n ∈ V, okN n = true
  lt : ∀ n ∈ V, ∀ i < 9, m.sl n i < lm n
  el : ∀ n ∈ V, el p (m.sl n) = E n

/-- The registers that stay as they are. -/
abbrev stepR : List Reg := preR ++ mulR ++ [.x30]

/-- What a step leaves. -/
def Step.ev (E : Nat → Fin p) (s : Step) : Fin p :=
  (match s.f with
    | some f => Fo.ev E s.e * Fo.ev E f
    | none => Fo.ev E s.e * Fo.ev E s.e) + Ad.ev E s.ad

def rdS (s : Step) : List Nat := rdF s.e ++ (match s.f with | some f => rdF f | none => []) ++ rdA s.ad
def okS (s : Step) : Bool := (okN s.o && s.o != 14) && okF s.e && (match s.f with | some f => okF f | none => true) && okA s.ad

/-- What a slot and the scratch have in memory. -/
def wrS (o : Nat) : Nat → Prop := fun j => j < 36 ∨ vadW j ∨ 9 * o ≤ j ∧ j < 9 * o + 9

/-- The elements after a step. -/
def upd (E : Nat → Fin p) (o : Nat) (x : Fin p) : Nat → Fin p := fun n => if n = o then x else E n

theorem okN_rng {n : Nat} (h : okN n = true) : Rng (9 * n) := by
  simp only [okN, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  exact ⟨by omega, by omega, by omega⟩

theorem Sv.congr {E : Nat → Fin p} {V : List Nat} {m m' : M} (h : Sv E V m) (hw : ∀ n ∈ V, ∀ i < 9, m'.w (9 * n + i) = m.w (9 * n + i)) : Sv E V m' :=
  ⟨h.ok, fun n hn i hi => Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg BitVec.toNat (hw n hn i hi))) (h.lt n hn i hi), fun n hn => by
    rw [← h.el n hn]
    exact congrArg (Fin.ofNat p) (num_congr fun i hi => congrArg BitVec.toNat (hw n hn i hi))⟩

theorem limF_congr {l l' : Nat → Nat → Nat} {f : Fo} (h : ∀ n ∈ rdF f, ∀ i < 9, l n i = l' n i) : ∀ i < 9, limF l f i = limF l' f i := by
  intro i hi
  match f, h with
  | .sc c n, h => simp only [limF, h n List.mem_cons_self i hi]
  | .sum n k, h | .diff n k, h => simp only [limF, h n List.mem_cons_self i hi, h k (List.mem_cons_of_mem _ List.mem_cons_self) i hi]

theorem limF_lt {l : Nat → Nat → Nat} {f : Fo} (hf : okF f = true) (h : ∀ n ∈ rdF f, ∀ i < 9, l n i < lm n) : ∀ i < 9, limF l f i < 2 ^ 61 := by
  intro i hi
  match f, hf, h with
  | .sc c n, hf, h =>
    simp only [okF, Bool.and_eq_true, decide_eq_true_eq] at hf
    exact sc_lt hf.1.2 hf.2 (h n List.mem_cons_self i hi)
  | .sum n k, hf, h | .diff n k, hf, h =>
    simp only [okF, Bool.and_eq_true] at hf
    have h1 := h n List.mem_cons_self i hi
    have h2 := h k (List.mem_cons_of_mem _ List.mem_cons_self) i hi
    rw [lm_ne hf.1] at h1
    rw [lm_ne hf.2] at h2
    have : bi 4 i = 2 ^ 60 - 8 ∨ bi 4 i = 2 ^ 60 - 4 := by unfold bi; split <;> simp
    simp only [limF]
    omega

theorem Res.el {Z u N : Nat} {m : M} (hp : Z = 2 * p) (h : Res Z u N m) : el p (m.l u) = Fin.ofNat p N := by
  obtain ⟨K, K', e⟩ := h.eq
  have e := congrArg (Fin.ofNat p) e
  rw [fa, fa, hp, fz, fz] at e
  unfold VG.Proof.Fe58.AArch64.el
  grind

/-- What a step leaves before its product. -/
structure Pre (b : Area) (l : Nat → Nat → Nat) (s : Step) (m m' : M) : Prop where
  a : ∀ i < 9, (m'.g (A i)).toNat = limF l s.e i
  f : ∀ f, s.f = some f → ∀ i < 9, (m'.g (B i)).toNat = limF l f i
  ad : ∀ i < 9, if s.ad != .no then m'.l 108 i = limA l s.ad i else limA l s.ad i = 0
  op : m'.g OP = b.base + BitVec.ofNat 64 (8 * (9 * s.o))
  kp : Kp preR vadW m m'

theorem pre_ok {m : M} (h0 : m.g .x0 = b.base) {s : Step} (hs : okS s = true) (rd : ∀ n ∈ rdS s, okN n = true ∧ ∀ i < 9, m.sl n i < lm n) :
    T b (.block (addend s.ad ++ (match s.f with | some f => form B f | none => []) ++ form A s.e ++ ([.addImm .x OP .x0 (72 * s.o)] : List Instr))) m (Pre b m.sl s m) := by
  obtain ⟨o, e, f, ad⟩ := s
  simp only [okS, Bool.and_eq_true] at hs
  obtain ⟨⟨⟨ho, he⟩, hf⟩, ha⟩ := hs
  have sl {m' : M} (k : Kp preR vadW m m') {n : Nat} (hn : okN n = true) : ∀ i < 9, m'.sl n i = m.sl n i := fun i hi =>
    congrArg BitVec.toNat (k.w _ fun h => by have := (okN_rng hn).ad; omega)
  have rdE : ∀ n ∈ rdF e, n ∈ rdS ⟨o, e, f, ad⟩ := fun n hn => List.mem_append_left _ (List.mem_append_left _ hn)
  have rdA' : ∀ n ∈ rdA ad, n ∈ rdS ⟨o, e, f, ad⟩ := fun n hn => List.mem_append_right _ hn
  simp only [List.append_assoc]
  refine T.app (T.mono (addend_ok h0 ha fun n hn => rd n (rdA' n hn)) fun m₁ ⟨r1, k1⟩ => ?_)
  refine T.app (T.mono (Q := fun m' => (∀ g, f = some g → ∀ i < 9, (m'.g (B i)).toNat = limF m.sl g i) ∧ Kp preR nW m₁ m') ?_ fun m₂ ⟨r2, k2⟩ => ?_)
  · match f, hf, rd with
    | none, _, _ => exact T.nil ⟨fun _ h => by simp at h, Kp.refl _ _ _⟩
    | some g, hf, rd =>
      have rg : ∀ n ∈ rdF g, okN n = true ∧ ∀ i < 9, m.sl n i < lm n := fun n hn => rd n (List.mem_append_left _ (List.mem_append_right _ hn))
      refine T.mono (form_ok xB ((k1.g _ (by decide)).trans h0) hf fun n hn => ⟨(rg n hn).1, fun i hi => by rw [sl k1 (rg n hn).1 i hi]; exact (rg n hn).2 i hi⟩) fun m₂ ⟨r2, k2⟩ =>
        ⟨fun g' e => ?_, k2.mono (by decide) fun _ h => h⟩
      obtain rfl := Option.some.inj e
      exact fun i hi => (r2 i hi).trans (limF_congr (fun n hn => sl k1 (rg n hn).1) i hi)
  have k2' := k1.trans k2 (fun _ h => h) fun _ h => absurd h id
  have re : ∀ n ∈ rdF e, okN n = true ∧ ∀ i < 9, m.sl n i < lm n := fun n hn => rd n (rdE n hn)
  refine T.app (T.mono (form_ok xA ((k2'.g _ (by decide)).trans h0) he fun n hn => ⟨(re n hn).1, fun i hi => by rw [sl k2' (re n hn).1 i hi]; exact (re n hn).2 i hi⟩) fun m₃ ⟨r3, k3⟩ => ?_)
  have k3' := k2'.trans k3 (by decide) fun _ h => absurd h id
  have ho' : 72 * o < 4096 := by have := (okN_rng ho.1).hi; omega
  have kk : Kp [OP] nW m₃ (m₃.set OP (m₃.g .x0 + BitVec.ofNat 64 (72 * o))) := ⟨fun r hr => by
    simp only [List.mem_singleton] at hr
    simp only [M.set, hr, ite_false], rfl, fun _ _ => rfl⟩
  refine T.run (m' := m₃.set OP (m₃.g .x0 + BitVec.ofNat 64 (72 * o))) ?_ ⟨fun i hi => ?_, fun g hg i hi => ?_, fun i hi => ?_, ?_, k3'.trans kk (by decide) fun _ h => absurd h id⟩
  · simp only [run, ex, ho', ite_true, Option.bind_some]
  · rw [kk.g _ ((by decide : ∀ i < 9, A i ∉ [OP]) i hi), r3 i hi]
    exact limF_congr (fun n hn => sl k2' (re n hn).1) i hi
  · rw [kk.g _ ((by decide : ∀ i < 9, B i ∉ [OP]) i hi), k3.g _ ((by decide : ∀ i < 9, B i ∉ frmR A) i hi)]
    exact r2 g hg i hi
  · have e : (m₃.set OP (m₃.g .x0 + BitVec.ofNat 64 (72 * o))).l 108 i = m₁.l 108 i := congrArg BitVec.toNat ((k3.w _ id).trans (k2.w _ id))
    rw [e]
    exact r1 i hi
  · exact slot_ptr ((k3'.g _ (by decide)).trans h0)

theorem evF {E : Nat → Fin p} {V : List Nat} {m : M} (hV : Sv E V m) {f : Fo} (hr : ∀ n ∈ rdF f, n ∈ V) :
    VG.Proof.Fe58.AArch64.Fo.ev (fun n => VG.Proof.Fe58.AArch64.el p (m.sl n)) f = VG.Proof.Fe58.AArch64.Fo.ev E f := by
  match f, hr with
  | .sc c n, hr => simp only [Fo.ev, hV.el n (hr n List.mem_cons_self)]
  | .sum n k, hr | .diff n k, hr => simp only [Fo.ev, hV.el n (hr n List.mem_cons_self), hV.el k (hr k (List.mem_cons_of_mem _ List.mem_cons_self))]

theorem evA {E : Nat → Fin p} {V : List Nat} {m : M} (hV : Sv E V m) {a : Ad} (hr : ∀ n ∈ rdA a, n ∈ V) :
    VG.Proof.Fe58.AArch64.Ad.ev (fun n => VG.Proof.Fe58.AArch64.el p (m.sl n)) a = VG.Proof.Fe58.AArch64.Ad.ev E a := by
  match a, hr with
  | .no, _ => simp only [Ad.ev]
  | .one c n, hr => simp only [Ad.ev, hV.el n (hr n List.mem_cons_self)]
  | .two c n d k, hr => simp only [Ad.ev, hV.el n (hr n List.mem_cons_self), hV.el k (hr k (List.mem_cons_of_mem _ List.mem_cons_self))]

/-- A slot written. -/
theorem Sv.out {Z : Nat} (hp : Z = 2 * p) {E : Nat → Fin p} {V : List Nat} {m : M} (hV : Sv E V m) {o N : Nat} {x : Fin p} (ho : okN o = true) (h14 : (o != 14) = true) {m' : M}
    (q : Res Z (9 * o) N m') (k : ∀ j, ¬ wrS o j → m'.w j = m.w j) (hN : Fin.ofNat p N = x) : Sv (upd E o x) (o :: V) m' := by
  have old : ∀ n ∈ V, n ≠ o → ∀ i < 9, m'.w (9 * n + i) = m.w (9 * n + i) := fun n hn ne i hi => k _ fun c => by
    have := okN_rng (hV.ok n hn)
    have := this.lo
    have := (okN_rng (hV.ok n hn)).ad
    rcases c with c | c | c <;> omega
  refine ⟨fun n hn => ?_, fun n hn i hi => ?_, fun n hn => ?_⟩
  · rcases List.mem_cons.mp hn with rfl | hn
    · exact ho
    · exact hV.ok n hn
  · by_cases e : n = o
    · rw [e, lm_ne h14]; exact q.lt i hi
    · have hn := (List.mem_cons.mp hn).resolve_left e
      exact Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg BitVec.toNat (old n hn e i hi))) (hV.lt n hn i hi)
  · by_cases e : n = o
    · rw [e, upd, ite_eq_left_of_eq_true _ _ (eq_true rfl), ← hN]
      exact q.el hp
    · have hn := (List.mem_cons.mp hn).resolve_left e
      rw [upd, ite_eq_right_of_eq_false _ _ (eq_false e), ← hV.el n hn]
      exact congrArg (Fin.ofNat p) (num_congr fun i hi => congrArg BitVec.toNat (old n hn e i hi))

theorem step_ok {Z : Nat} (hZ : Z + 2 = (2 ^ 58) ^ 9) (hp : Z = 2 * p) {E : Nat → Fin p} {V : List Nat} {m : M} (h0 : m.g .x0 = b.base) (hM : (m.g MK).toNat = 2 ^ 58 - 1)
    (hV : Sv E V m) {s : Step} (hs : okS s = true) (hr : ∀ n ∈ rdS s, n ∈ V) :
    T b (Impl.Fe58.AArch64.step s) m fun m' => Sv (upd E s.o (Step.ev E s)) (s.o :: V) m' ∧ Kp stepR (wrS s.o) m m' := by
  have rd : ∀ n ∈ rdS s, okN n = true ∧ ∀ i < 9, m.sl n i < lm n := fun n hn => ⟨hV.ok n (hr n hn), hV.lt n (hr n hn)⟩
  refine T.seq (T.mono (pre_ok h0 hs rd) fun m₁ h => ?_)
  obtain ⟨o, e, f, ad⟩ := s
  simp only [okS, Bool.and_eq_true] at hs
  obtain ⟨⟨⟨ho, he⟩, hf⟩, ha⟩ := hs
  have re : ∀ n ∈ rdF e, n ∈ rdS ⟨o, e, f, ad⟩ := fun n hn => List.mem_append_left _ (List.mem_append_left _ hn)
  have ra : ∀ n ∈ rdA ad, n ∈ rdS ⟨o, e, f, ad⟩ := fun n hn => List.mem_append_right _ hn
  have le := limF_lt he fun n hn => (rd n (re n hn)).2
  have Ee : el p (limF m.sl e) = Fo.ev E e := (el_form hZ hp he fun n hn => (rd n (re n hn)).2).trans (evF hV fun n hn => hr n (re n hn))
  have Ea : el p (limA m.sl ad) = Ad.ev E ad := (el_add hZ hp ha fun n hn => (rd n (ra n hn)).2).trans (evA hV fun n hn => hr n (ra n hn))
  obtain ⟨ho, h14⟩ := ho
  have ho' := okN_rng ho
  have ex : ∀ k < 9, if ad != .no then m₁.l 108 k = limA m.sl ad k else limA m.sl ad k = 0 := h.ad
  have out (N : Nat) (m' : M) (q : Res Z (9 * o) N m') (k : Kp stepR (wrS o) m m') (hN : Fin.ofNat p N = Step.ev E ⟨o, e, f, ad⟩) :
      Sv (upd E o (Step.ev E ⟨o, e, f, ad⟩)) (o :: V) m' ∧ Kp stepR (wrS o) m m' := ⟨hV.out hp ho h14 q k.w hN, k⟩
  refine T.call fun m₂ g2 v2 w2 => ?_
  have k2 : Kp [.x30, .x16, .x17] nW m₁ m₂ := ⟨fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact g2 r hr.1 hr.2.1 hr.2.2, v2, fun i _ => congrFun w2 i⟩
  have k2' := (h.kp.mono (rs' := stepR) (W' := wrS o) (fun _ h => List.mem_append_left _ (List.mem_append_left _ h)) fun _ h => .inr (.inl h)).trans k2 (by decide) fun _ h => absurd h id
  have ex : ∀ k < 9, if ad != .no then m₂.l 108 k = limA m.sl ad k else limA m.sl ad k = 0 := fun k hk => by
    rw [show m₂.l 108 k = m₁.l 108 k from congrArg BitVec.toNat (congrFun w2 _)]
    exact ex k hk
  have hA : ∀ i < 9, (m₂.g (A i)).toNat = limF m.sl e i := fun i hi => by
    rw [k2.g _ ((by decide : ∀ i < 9, A i ∉ [.x30, .x16, .x17]) i hi)]
    exact h.a i hi
  have hx0 : m₂.g .x0 = b.base := (k2'.g _ (by decide)).trans h0
  have hop : m₂.g OP = b.base + BitVec.ofNat 64 (8 * (9 * o)) := (k2.g _ (by decide)).trans h.op
  have hmk : (m₂.g MK).toNat = 2 ^ 58 - 1 := by rw [k2'.g _ (by decide)]; exact hM
  match f, hf, h.f, rd, out with
  | some f, hf, hB, rd, out =>
    have rf : ∀ n ∈ rdF f, n ∈ rdS ⟨o, e, some f, ad⟩ := fun n hn => List.mem_append_left _ (List.mem_append_right _ hn)
    have Ef : el p (limF m.sl f) = Fo.ev E f := (el_form hZ hp hf fun n hn => (rd n (rf n hn)).2).trans (evF hV fun n hn => hr n (rf n hn))
    have hB : ∀ i < 9, (m₂.g (B i)).toNat = limF m.sl f i := fun i hi => by
      rw [k2.g _ ((by decide : ∀ i < 9, B i ∉ [.x30, .x16, .x17]) i hi)]
      exact hB f rfl i hi
    refine T.mono (mulC_ok ho' le (limF_lt hf fun n hn => (rd n (rf n hn)).2) hZ (ad != .no) ⟨hA, hB, hx0, hop, hmk, .inl rfl⟩ ex) fun m' ⟨q, k⟩ => ⟨k.g _ (by decide), ?_⟩
    refine out _ _ q (k2'.trans k (fun _ h => List.mem_append_left _ (List.mem_append_right _ h)) fun j hj => hj.elim .inl fun h => .inr (.inr h)) ?_
    rw [fa, fm]
    exact congr (congrArg HAdd.hAdd (congr (congrArg HMul.hMul Ee) Ef)) Ea
  | none, _, _, _, out =>
    refine T.mono (sqrC_ok (c := fun i => (m₂.g (B i)).toNat) ho' le hZ (ad != .no) ⟨hA, fun _ _ => rfl, hx0, hop, hmk, .inl rfl⟩ ex) fun m' ⟨q, k⟩ => ⟨k.g _ (by decide), ?_⟩
    refine out _ _ q (k2'.trans k (by decide) fun j hj => .inr (.inr hj)) ?_
    rw [fa, fm]
    exact congr (congrArg HAdd.hAdd (congr (congrArg HMul.hMul Ee) Ee)) Ea

/-! ## Lists of steps -/

/-- The elements after steps. -/
def evs (E : Nat → Fin p) : List Step → Nat → Fin p
  | [] => E
  | s :: ss => evs (upd E s.o (VG.Proof.Fe58.AArch64.Step.ev E s)) ss

/-- The steps read only slots with an element, those of `V` and their own, and write slots 4 to 11. -/
def okSs (V : List Nat) : List Step → Bool
  | [] => true
  | s :: ss => okS s && s.o < 12 && (rdS s).all V.contains && okSs (s.o :: V) ss

/-- The slots with an element after steps. -/
def outV (V : List Nat) : List Step → List Nat
  | [] => V
  | s :: ss => outV (s.o :: V) ss

/-- The words that steps write. -/
abbrev stW : Nat → Prop := fun j => j < 117

theorem steps_ok {Z : Nat} (hZ : Z + 2 = (2 ^ 58) ^ 9) (hp : Z = 2 * p) : ∀ (ss : List Step) {E : Nat → Fin p} {V : List Nat} {m : M}, m.g .x0 = b.base →
    (m.g MK).toNat = 2 ^ 58 - 1 → Sv E V m → okSs V ss = true →
    T b (steps ss) m fun m' => Sv (evs E ss) (outV V ss) m' ∧ Kp stepR stW m m'
  | [], _, _, _, _, _, hV, _ => T.nil ⟨hV, Kp.refl _ _ _⟩
  | s :: ss, E, V, m, h0, hM, hV, hs => by
    simp only [okSs, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hs
    have one : T b (Impl.Fe58.AArch64.step s) m fun m' => Sv (upd E s.o (Step.ev E s)) (s.o :: V) m' ∧ Kp stepR stW m m' :=
      T.mono (step_ok hZ hp h0 hM hV h1 fun n hn => by simpa using List.all_eq_true.mp h3 n hn) fun m' ⟨q, k⟩ =>
        ⟨q, k.mono (fun _ h => h) fun j hj => by rcases hj with h | h | h <;> show j < 117 <;> omega⟩
    match ss, h4 with
    | [], _ => exact one
    | s' :: ss, h4 =>
      refine T.seq (T.mono one fun m₁ ⟨q, k⟩ => T.mono (steps_ok hZ hp (s' :: ss) ((k.g _ (by decide)).trans h0) (by rw [k.g _ (by decide)]; exact hM) q h4) fun m₂ ⟨q', k'⟩ =>
        ⟨q', k.trans k' (fun _ h => h) fun _ h => h⟩)

/-- The element in slot `n`. -/
abbrev ev (p : Nat) [NeZero p] (m : M) (n : Nat) : Fin p := el p (m.sl n)

/-- The slots' limbs are in their bounds. -/
def Bd (V : List Nat) (m : M) : Prop := ∀ n ∈ V, ∀ i < 9, m.sl n i < lm n

theorem steps_ev {Z : Nat} (hZ : Z + 2 = (2 ^ 58) ^ 9) (hp : Z = 2 * p) (ss : List Step) {V : List Nat} {m : M} (h0 : m.g .x0 = b.base)
    (hM : (m.g MK).toNat = 2 ^ 58 - 1) (hB : Bd V m) (hs : (V.all okN && okSs V ss) = true) :
    T b (steps ss) m fun m' => Bd (outV V ss) m' ∧ (∀ n ∈ outV V ss, ev p m' n = evs (ev p m) ss n) ∧ Kp stepR stW m m' := by
  rw [Bool.and_eq_true] at hs
  exact T.mono (steps_ok hZ hp ss h0 hM ⟨fun n hn => List.all_eq_true.mp hs.1 n hn, hB, fun _ _ => rfl⟩ hs.2) fun m' ⟨q, k⟩ => ⟨q.lt, q.el, k⟩

/-! ## The formulas -/

open VG.Proof.Weierstrass in
theorem dblS_ev (E : Nat → Fin p) : (evs E dblS 4, evs E dblS 5, evs E dblS 6) = dblJF (E 4) (E 5) (E 6) ∧ evs E dblS 8 = E 5 * E 5 ∧
    evs E dblS 10 = E 4 * E 5 * E 5 * 4 ∧ ∀ n, 12 ≤ n → evs E dblS n = E n := by
  have o1 : Fin.ofNat p 1 = 1 := rfl
  have o2 : Fin.ofNat p 2 = 2 := rfl
  have o3 : Fin.ofNat p 3 = 3 := rfl
  have o4 : Fin.ofNat p 4 = 4 := rfl
  refine ⟨?_, ?_, ?_, fun n hn => ?_⟩
  · simp only [evs, dblS, upd, Step.ev, Fo.ev, Ad.ev, dblJF, Nat.reduceEqDiff, ite_true, ite_false, o1, o2, o3, o4, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> grind
  · simp only [evs, dblS, upd, Step.ev, Fo.ev, Ad.ev, Nat.reduceEqDiff, ite_true, ite_false, o1]
    grind
  · simp only [evs, dblS, upd, Step.ev, Fo.ev, Ad.ev, Nat.reduceEqDiff, ite_true, ite_false, o1, o4]
    grind
  · have h (k : Nat) (hk : k < 12) : ¬ n = k := by omega
    simp only [evs, dblS, upd, h 4, h 5, h 6, h 7, h 8, h 9, h 10, h 11, Nat.reduceLT, ite_false]

open VG.Proof.Weierstrass in
theorem maddS_ev (E : Nat → Fin p) : (evs E (maddS 13 14) 4, evs E (maddS 13 14) 5, evs E (maddS 13 14) 6) = maddJF (E 4) (E 5) (E 6) (E 13) (E 14) := by
  have o1 : Fin.ofNat p 1 = 1 := rfl
  have o2 : Fin.ofNat p 2 = 2 := rfl
  simp only [evs, maddS, upd, Step.ev, Fo.ev, Ad.ev, maddJF, Nat.reduceEqDiff, ite_true, ite_false, o1, o2, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind

open VG.Proof.Weierstrass in
/-- The next sum, the doubled point (its `V` in slot 8), and `Z`, which is the next one's. -/
theorem zadduS_ev (E : Nat → Fin p) {z : Fin p} (hz : E 6 = z * (E 4 - E 10)) :
    ((evs E zadduS 10, evs E zadduS 11, E 6), (evs E zadduS 4, evs E zadduS 8)) = zadduF (E 4) (E 5) (E 10) (E 11) z ∧
      evs E zadduS 6 = E 6 * (evs E zadduS 4 - evs E zadduS 10) := by
  have o1 : Fin.ofNat p 1 = 1 := rfl
  constructor
  · simp only [evs, zadduS, upd, Step.ev, Fo.ev, Ad.ev, zadduF, Nat.reduceEqDiff, ite_true, ite_false, o1, Prod.mk.injEq]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> grind
  · simp only [evs, zadduS, upd, Step.ev, Fo.ev, Ad.ev, Nat.reduceEqDiff, ite_true, ite_false, o1]
    grind

theorem affS_ev (E : Nat → Fin p) : evs E affS 6 = E 6 * (E 4 - E 10) ∧ evs E affS 10 = E 10 * (evs E affS 6 * evs E affS 6) ∧
    evs E affS 11 = E 11 * (evs E affS 6 * evs E affS 6 * evs E affS 6) := by
  have o1 : Fin.ofNat p 1 = 1 := rfl
  simp only [evs, affS, upd, Step.ev, Fo.ev, Ad.ev, Nat.reduceEqDiff, ite_true, ite_false, o1]
  refine ⟨?_, ?_, ?_⟩ <;> grind


end

end VG.Proof.Fe58.AArch64
