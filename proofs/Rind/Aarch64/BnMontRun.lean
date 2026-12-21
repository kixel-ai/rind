module
public import Rind.Aarch64.BnMontMemory
@[expose] public section

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm
namespace rind.aarch64.bn

/-- A finite path, composed by extending any continuation at its end. -/
def Walk (l : Label) (s : S) (r : Label) (u : S) (t : List Leak) : Prop :=
  ∀ {v rest}, Run (some r) u rest v → Run (some l) s (t ++ rest) v

variable {l r d : Label} {s u v : S} {t t' : List Leak}

theorem Walk.trans (h : Walk l s r u t) (h' : Walk r u d v t') :
    Walk l s d v (t ++ t') := by
  intro w rest hrest
  rw [List.append_assoc]
  exact h (h' hrest)

theorem Walk.one {b : List Leak} (h : execBlock I (piece l).1 s = some (u, t))
    (e : (piece l).2.next u = some (b, some r)) : Walk l s r u (t ++ b) :=
  fun hn => Run.step h e hn

theorem run_det {l : Option Label} (h : Run l s t u) (h' : Run l s t' v) : t = t' ∧ u = v := by
  induction h generalizing t' v with
  | stop => cases h'; exact ⟨rfl, rfl⟩
  | step hx he _ ih =>
    cases h' with
    | step hx' he' rest =>
      rw [hx] at hx'
      cases hx'
      rw [he] at he'
      cases he'
      obtain ⟨rfl, rfl⟩ := ih rest
      exact ⟨rfl, rfl⟩

def atLoop (l r : Label) (j endIdx : Nat) : Label := if j < endIdx then l else r

def traces (T : Nat → List Leak) (j n : Nat) := (List.range' j n).flatMap T

/-- Allows the head to skip the loop entirely, in particular for k = 2. -/
theorem walk_loop (l r : Label) (Inv : Nat → S → Prop) (T : Nat → List Leak) (endIdx : Nat)
    (step : ∀ j s, j < endIdx → Inv j s →
      ∃ u, Walk l s (atLoop l r (j+1) endIdx) u (T j) ∧ Inv (j+1) u)
    (j : Nat) (hj : j ≤ endIdx) (start : Inv j s) :
    ∃ u, Walk (atLoop l r j endIdx) s r u (traces T j (endIdx-j)) ∧ Inv endIdx u := by
  generalize hn : endIdx-j = n
  induction n generalizing j s with
  | zero =>
    have hj' : j = endIdx := by omega
    subst j
    exact ⟨s, by simp [atLoop, traces, Walk], start⟩
  | succ n ih =>
    have h : j < endIdx := by omega
    obtain ⟨u, hu, iu⟩ := step j s h start
    obtain ⟨v, hv, iv⟩ := ih (j+1) (by omega) iu (by omega)
    rw [show atLoop l r j endIdx = l by simp [atLoop,h], traces, List.range'_succ, List.flatMap_cons]
    exact ⟨v, hu.trans hv, iv⟩

theorem ptr_add (a : Addr) (j : Nat) : ptr a j + 8 = ptr a (j+1) := (ptr_succ _ _).symm
theorem ptr_back (a : Addr) (j : Nat) : ptr a (j+1) + 8 - 16 = ptr a j := by rw [ptr_succ]; bv_omega
theorem ptr_rewind (a : Addr) (k : Nat) : ptr a k - bytes k = a := BitVec.add_sub_cancel _ _
theorem bytes_dec (n : Nat) : bytes (n+1) - 8 = bytes n := by
  rw [bytes, bytes, Nat.mul_succ, BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
theorem bytes_nz {j k : Nat} (hk : k < 2^58) (hj : j ≤ k) :
    (bytes (k-j) != 0) = decide (j < k) := by
  have he : (bytes (k-j)).toNat = 8*(k-j) := by rw [bytes, BitVec.toNat_ofNat]; omega
  by_cases h : j < k
  · have : bytes (k-j) ≠ 0 := by intro hh; rw [hh, show (0 : W).toNat = 0 from rfl] at he; omega
    exact (bne_iff_ne.mpr this).trans (decide_eq_true h).symm
  · rw [show k-j = 0 by omega, decide_eq_false h]; rfl

theorem nz_exit {n : Reg} {j k : Nat} (hk : k < 2^58) (hj : j ≤ k) (h : u.vg.gpr n = bytes (k-j)) :
    (Exit.branch (.vg (.nonzero .x n)) l r).next u =
      some ([.branch (decide (j < k))], some (atLoop l r j k)) := by
  simp only [Exit.next, VG.AArch64.eval, read_x, h, bytes_nz hk hj,
    Option.map_some, decide_eq_true_eq, atLoop]

theorem zero_exit {n : Reg} {k : Nat} (hk : k < 2^58) (h : u.vg.gpr n = bytes k) :
    (Exit.branch (.vg (.zero .x n)) r l).next u =
      some ([.branch (decide (k = 0))], some (atLoop l r 0 k)) := by
  have he := bytes_nz hk (Nat.zero_le k)
  rw [Nat.sub_zero] at he
  simp only [Exit.next, VG.AArch64.eval, read_x, h, Option.map_some, atLoop]
  by_cases hz : k = 0
  · subst k; rfl
  · have hn : 0 < k := by omega
    rw [decide_eq_true hn, bne_iff_ne] at he
    rw [show (bytes k == (0 : W)) = false from beq_eq_false_iff_ne.mpr he, decide_eq_false hz, ite_eq_left hn]
    rfl

/-- Untouched registers and VG metadata throughout the body. -/
def Preserved (s u : S) :=
  u.vg.gpr .x25 = s.vg.gpr .x25 ∧ u.vg.gpr .x26 = s.vg.gpr .x26 ∧
  u.vg.gpr .x27 = s.vg.gpr .x27 ∧ u.vg.gpr .x28 = s.vg.gpr .x28 ∧
  u.vg.gpr .x30 = s.vg.gpr .x30 ∧ u.vg.v = s.vg.v ∧ others u.vg = others s.vg

structure Live (p : Args) (s u : S) : Prop where
  regs : Preserved s u
  fp : u.x29 = p.fp
  sp : u.vg.sp = p.tp
  mem : Safe p s u.vg.mem

theorem Live.rd {p : Args} (h : Live p s u) : u.vg.rd = s.vg.rd :=
  congrArg (fun o => o.2.1) h.regs.2.2.2.2.2.2
theorem Live.wr {p : Args} (h : Live p s u) : u.vg.wr = s.vg.wr :=
  congrArg (fun o => o.2.2.1) h.regs.2.2.2.2.2.2

set_option hygiene false in
macro "mont_run " "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (rw [execBlock_acc]
   a64_run [$xs,*, VG.AArch64.addr, VG.AArch64.Size.bytes, BitVec.setWidth_eq, BitVec.ofNat_eq_ofNat,
     BitVec.add_zero, BitVec.sub_zero, Nat.reduceLeDiff, Option.elim, Rind.AArch64.FrameBase.addr,
     Rind.AArch64.FrameBase.aligned, show (Rind.AArch64.FrameBase.sp == .fp) = false by decide,
     show (Rind.AArch64.FrameBase.fp == .fp) = true by decide, beq_self_eq_true, Bool.false_or,
     Bool.true_or, Bool.true_eq, CondCode.holds, Fin.val_ofNat, Nat.reduceMod]
   rfl))

set_option hygiene false in
macro "mont_out " "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (try simp (config := { maxSteps := 4000000 }) only [$xs,*, gpr_write, v_write, mem_write, sp_write,
     others_write, gpr_addWithCarry, v_addWithCarry, mem_addWithCarry, sp_addWithCarry, others_addWithCarry,
     gpr_flagsAdd, v_flagsAdd, mem_flagsAdd, sp_flagsAdd, others_flagsAdd, gpr_setMem, v_setMem, mem_setMem,
     sp_setMem, others_setMem, c_addWithCarry, c_flagsAdd, c_write, c_setMem, reduceCtorEq, ↓reduceIte,
     BitVec.setWidth_eq, BitVec.ofNat_eq_ofNat, BitVec.add_zero, Option.elim, Fin.val_ofNat, Nat.reduceMod,
     adcV, Bool.toNat_false, Nat.reduceMul, Nat.reduceAdd, and_self, true_and, and_true]
   try rfl))

end rind.aarch64.bn
