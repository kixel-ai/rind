module
public import Rind.Aarch64.Asm
public import VerifiedGarbage.Proof.Framework.Semantics
public import RindIsa.AArch64.BignumMux
@[expose] public section

/-! Total correctness for the inline bignum blocks. Only the public loop counters,
pointers and permissions matter here. Stores preserve permissions, so buffers
may overlap and no invariant on the data or arithmetic result is needed. -/

open VG VG.AArch64 Rind.AArch64 rind.aarch64.asm

namespace rind.aarch64.bignum

abbrev num (s : S) (r : Reg) := (s.vg.gpr r).toNat

/-- A nonempty buffer is aligned, does not wrap and permits each limb access.
An empty buffer needs no region. -/
def Limbs (rs : List Region) (a : Addr) (k : Nat) : Prop :=
  (0 < k → a.toNat % 8 = 0) ∧ a.toNat + 8 * k ≤ 2^64 ∧
    ∀ i < k, InRegions rs (a + BitVec.ofNat 64 (8 * i)) 8

abbrev Read (s : S) (r : Reg) := Limbs (s.vg.rd ++ s.vg.wr) (s.vg.gpr r)
abbrev Write (s : S) (r : Reg) := Limbs s.vg.wr (s.vg.gpr r)

/-- Shared entry registers for modular addition, subtraction and Montgomery multiplication. -/
def Four (k : Nat) (s : S) :=
  num s .x0 = k ∧ Write s .x1 k ∧ Read s .x2 k ∧ Read s .x3 k ∧ Read s .x4 k

variable {s : S} {r : Reg} {rs : List Region} {a x : Addr} {k i : Nat}

theorem Limbs.read (h : Write s r k) : Read s r k := by
  refine ⟨h.1, h.2.1, fun j hj => ?_⟩
  obtain ⟨b, hb, ok⟩ := h.2.2 j hj
  exact ⟨b, List.mem_append_right _ hb, ok⟩

theorem Limbs.scaled (h : Limbs rs a k) (hx : x.toNat < k) :
    InRegions rs (a + (x <<< 3)) 8 := by
  rw [show x <<< 3 = BitVec.ofNat 64 (8 * x.toNat) by bv_omega]
  exact h.2.2 _ hx

theorem Limbs.base (h : Limbs rs a k) (hk : 0 < k) : InRegions rs a 8 := by
  simpa using h.2.2 0 hk

/-- Count from i to k. The branch after the increment tests whether another
iteration remains. WP.loop inducts on the remaining number of iterations. -/
theorem walkTo {body : Prog I} {c : I.Cond} {Q : S → Prop} (P : Nat → S → Prop) (hi : i < k)
    (init : P i s)
    (body_ok : ∀ j t, j < k → P j t → WP I body t fun u =>
      P (j+1) u ∧ I.eval c u = some (decide (j+1 < k)))
    (done : ∀ t, P k t → Q t) : WP I (.loop body c) s Q := by
  refine WP.loop (M := I) (fun n (t : S) => ∃ j < k, n = k-j ∧ P j t) ?_ (k-i) s ⟨i, hi, rfl, init⟩
  rintro _ t ⟨j, hj, rfl, h⟩
  apply (body_ok j t hj h).mono
  rintro u ⟨inv, test⟩
  by_cases more : j+1 < k
  · exact .inr ⟨by simpa [more] using test, k-(j+1), by omega, j+1, more, rfl, inv⟩
  · exact .inl ⟨by simpa [more] using test, done u (by rwa [← show j+1 = k by omega])⟩

theorem straight {is : List Ins} {u : S} {tr : List Leak} {Q : S → Prop}
    (e : execBlock I is s = some (u, tr)) (h : Q u) : WP I (.block is) s Q :=
  ⟨_, _, .block e, h⟩

-- Keep the complemented immediate out of symbolic states. Reducing
-- Nat.add with a second operand of 2^64 - 1 is prohibitively expensive.
theorem clearSub (s : S) (d : Reg) : Rind.AArch64.exec (.subsZeros d) s =
    some {s with vg := {s.vg.write .x d 0 with c := true, zf := true, nf := false, vf := false}} := by
  rfl

theorem regAligned (r : Reg) (s : S) : (Rind.AArch64.Base.reg r).aligned s = true := rfl

macro "limb_block" : tactic => `(tactic| (
  apply straight
  · rw [execBlock_acc]
    a64_run [↓clearSub, regAligned, Rind.AArch64.Base.addr,
      VG.AArch64.addr, Size.bytes, BitVec.add_zero]
    rfl))

theorem zero (s : S) (r : Reg) :
    I.eval (.vg (.zero .x r)) s = some (decide (num s r = 0)) := rfl

theorem skipOne {body : Prog I} {c : I.Cond} {r : Reg} (P : Nat → S → Prop)
    (hk : 0 < k) (test : s.vg.gpr r = a - 1) (ha : a.toNat = k) (init : P 1 s)
    (body_ok : ∀ j t, 1 ≤ j → j < k → P j t → WP I body t fun u =>
      P (j+1) u ∧ I.eval c u = some (decide (j+1 < k))) :
    WP I (.ite (.vg (.zero .x r)) (.block []) (.loop body c)) s (P k) := by
  refine WP.ite _ (zero s r) ?_ ?_
  · intro h
    simp only [decide_eq_true_eq, num, test] at h
    exact .block_nil (by rwa [show k = 1 by bv_omega])
  intro h
  simp only [decide_eq_false_iff_not, num, test] at h
  have gt : 1 < k := by bv_omega
  refine walkTo (fun j t => 1 ≤ j ∧ P j t) gt ⟨le_rfl, init⟩ ?_ (fun _ hn => hn.2)
  rintro j t hj ⟨lo, inv⟩
  exact (body_ok j t lo hj inv).mono fun _ h' => ⟨⟨by omega, h'.1⟩, h'.2⟩

/-- SBCS with XZR only affects flags. Abstract its constant second operand
for continuations that do not use those flags in an address or branch. -/
theorem borrow {is : List Ins} {Q : S → Prop}
    (h : ∀ b : Addr, WP I (.block is)
      {s with vg := s.vg.flagsAdd (s.vg.gpr r) b s.vg.c} Q) :
    WP I (.block (.sbcsFlags r :: is)) s Q := by
  apply WP.block_append (M := I) (l₁ := [.sbcsFlags r]) (l₂ := is)
  exact ⟨_, _, .block rfl, h (~~~0#64)⟩

theorem previous (hx : x.toNat = i) (lo : 1 ≤ i) (hi : i ≤ k) : (x-1).toNat < k := by
  bv_omega

theorem more {j : Nat} {y : Addr} (hx : x.toNat = j) (hy : y.toNat = k) (hj : j < k) :
    (x + 1).toNat = j+1 ∧
    some (!carry (x + 1) (~~~y) true) = some (decide (j+1 < k)) ∧
    some ((x + 1 - y) != 0) = some (decide (j+1 < k)) := by
  have inc : (x+1).toNat = j+1 := by bv_omega
  refine ⟨inc, ?_, ?_⟩
  all_goals
    apply congrArg some
    apply Bool.eq_iff_iff.mpr
    simp [carry]; bv_omega

theorem dec {j : Nat} (hx : x.toNat = k-j) (hj : j < k) :
    (x - 1).toNat = k-(j+1) := by bv_omega

theorem Limbs.offset (h : Limbs rs a k) (hx : x = BitVec.ofNat 64 (8*i)) (hi : i < k) :
    InRegions rs (a + x) 8 := hx.symm ▸ h.2.2 i hi

theorem bump (hx : x = BitVec.ofNat 64 (8*i)) :
    x + 8 = BitVec.ofNat 64 (8*(i+1)) := by rw [hx, Nat.mul_add, Nat.mul_one, BitVec.ofNat_add]; rfl

theorem nz (x : Addr) {p : Prop} [Decidable p] (h : x.toNat ≠ 0 ↔ p) :
    some (x != 0) = some (decide p) := by
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [← h]; bv_omega

theorem latch {j k : Nat} (x : Addr) (h : x.toNat = k-(j+1)) :
    some (x != 0) = some (decide (j+1 < k)) := nz x (by omega)

end rind.aarch64.bignum

open rind.aarch64.bignum
namespace rind.aarch64.bignumMux

def Buffers (k : Nat) (s : S) : Prop :=
  Write s .x2 k ∧ Read s .x3 k ∧ Read s .x4 k

def Pre (s : S) := Buffers (num s .x1) s

private theorem select {s : S} {Q : S → Prop}
    (post : ∀ b : Addr, Q {s with vg := s.vg.flagsAdd (s.vg.gpr .x0) b true}) :
    WP I (.block [.cmpImm .x0 0]) s Q :=
  ⟨_, _, .block rfl, post (~~~0#64)⟩

theorem wp (s : S) (h : Pre s) : WP I BignumMux.prog s (fun _ => True) := by
  let k := num s .x1
  refine WP.ite _ (zero s .x1) (fun _ => .block_nil trivial) ?_
  intro ne
  have pos : 0 < k := by simp at ne; omega
  apply WP.seq
  apply select
  intro ones
  refine walkTo (fun j t => Buffers k t ∧ num t .x1 = k-j) pos ?_ ?_ (fun _ _ => trivial)
  · exact ⟨h, rfl⟩
  rintro j t hj ⟨⟨z, a, b⟩, cnt⟩
  have sub := dec cnt hj
  have idx : (t.vg.gpr .x1 - 1).toNat < k := by omega
  have ra := a.scaled idx
  have rb := b.scaled idx
  have wz := z.scaled idx
  limb_block
  refine ⟨⟨⟨z, a, b⟩, sub⟩, ?_⟩
  exact latch (t.vg.gpr .x1 - 1) sub

end rind.aarch64.bignumMux
