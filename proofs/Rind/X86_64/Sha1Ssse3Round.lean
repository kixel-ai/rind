module
public import Rind.X86_64.Sha1Round
public import RindIsa.X86_64.Sha1Ssse3
import Rind.X86_64.Sha1Ssse3Schedule
import VerifiedGarbage.Proof.Framework.AddrArith
@[expose] public section

/-!
# The scalar half of aws-lc's SSSE3 SHA-1 rounds

Each round adds a word W[i] + K that the vector half left on the stack. The
round function is split over two rounds: a round leaves the xor that the next
needs in a scratch register, and rotates b (then c) only partly or keeps it
xored with its neighbour. `Regs` gives what the registers hold between rounds
in terms of FIPS 180-4's a to e.
-/

namespace rind.x86_64.sha1ssse3

open VG.X86_64 hiding word
open VG Rind.X86_64.Sha1Ssse3 rind.x86_64.asm rind.spec.holSha1
open rind.x86_64.sha1 (word at4 vectors sf_setReg sf_setFlags sf_arithFlags sf_setMem vectors_setReg vectors_setFlags
  vectors_arithFlags vectors_setMem)

/-- The part of the round function that round `i - 1` leaves for round `i`. -/
def scratch (i : Nat) (b c d : BitVec 32) : BitVec 32 :=
  if i < 19 then (b &&& (c ^^^ d)) ^^^ d else if i = 19 then b &&& (c ^^^ d)
  else if i < 40 then b ^^^ d else if i < 60 then b ^^^ c else if i < 80 then b ^^^ d else b

/-- The registers before round `i`, given FIPS 180-4's working variables. -/
structure Regs (s : S) (i : Nat) (a b c d e : BitVec 32) : Prop where
  ha : word s (v i 0) = a
  hb : word s (v i 1) = b.rotateLeft (if i < 19 then 30 else 5)
  hc : word s (v i 2) = if 40 ≤ i ∧ i < 60 then c ^^^ d else c
  hd : word s (v i 3) = d
  he : word s (v i 4) = e
  ht : word s (t i) = scratch i b c d
  next : i < 19 → word s (t (i + 1)) = a

/-- What the scalar half of a round keeps: all but seven registers and the flags. -/
def kept (s : S) := (s.vg.mem, s.vg.rd, s.vg.wr, s.lo, s.k, s.vg.syms, vectors s.vg, s.vg.gpr .rsp, s.vg.gpr .r8,
  s.vg.gpr .r9, s.vg.gpr .r10, s.vg.gpr .r11, s.vg.gpr .r12, s.vg.gpr .r13, s.vg.gpr .r14, s.vg.gpr .r15)

/-! ## The round functions, as the instructions compute them -/

theorem choose_eq (b c d : BitVec 32) : (b &&& (c ^^^ d)) ^^^ d = rind.spec.s2n.choose b c d := by
  unfold rind.spec.s2n.choose; ext i hi; simp; cases b[i] <;> cases c[i] <;> cases d[i] <;> rfl

theorem parity_eq (b c d : BitVec 32) : (b ^^^ d) ^^^ c = b ^^^ (c ^^^ d) := by ac_rfl

theorem majority_eq (b c d : BitVec 32) : ((b ^^^ c) &&& (c ^^^ d)) ^^^ c = rind.spec.s2n.maj b c d := by
  unfold rind.spec.s2n.maj; ext i hi; simp; cases b[i] <;> cases c[i] <;> cases d[i] <;> rfl

theorem f_choose {i : Nat} (h : i < 20) (b c d : BitVec 32) : f i b c d = (b &&& (c ^^^ d)) ^^^ d := by
  rw [choose_eq, f, ite_eq_left h]

theorem f_majority {i : Nat} (h : 40 ≤ i ∧ i < 60) (b c d : BitVec 32) :
    f i b c d = ((b ^^^ c) &&& (c ^^^ d)) ^^^ c := by
  rw [majority_eq, f, ite_eq_right (by omega), ite_eq_left h]

theorem f_parity {i : Nat} (h : 20 ≤ i) (h' : ¬ (40 ≤ i ∧ i < 60)) (b c d : BitVec 32) :
    f i b c d = (b ^^^ d) ^^^ c := by
  rw [parity_eq, f, ite_eq_right (by omega), ite_eq_right h']

/-- The instructions add W[t] + K, the round function and a's rotation in this order. -/
theorem sum_eq (a e g x : BitVec 32) : e + x + g + a = e + (a + (g + x)) := by ac_rfl

theorem xor_xor (x y : BitVec 32) : x ^^^ y ^^^ y = x := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem ror_rol (x : BitVec 32) : (x.rotateLeft 5).rotateRight 7 = x.rotateLeft 30 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_rotateLeft, BitVec.getLsbD_rotateRight, Nat.reduceMod, Nat.reduceSub]
  split_ifs <;> (try simp (disch := omega) only [decide_eq_true, Bool.true_and]) <;>
    first | omega | exact congrArg x.getLsbD (by omega)

theorem ror_two (x : BitVec 32) : x.rotateRight 2 = x.rotateLeft 30 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_rotateLeft, BitVec.getLsbD_rotateRight, Nat.reduceMod, Nat.reduceSub, hi,
    decide_true, Bool.true_and]

/-! ## The seven instruction sequences -/

theorem next_regs : ∀ i : Fin 80,
    v (i.val + 1) 0 = v i 4 ∧ v (i.val + 1) 1 = v i 0 ∧ v (i.val + 1) 2 = v i 1 ∧
    v (i.val + 1) 3 = v i 2 ∧ v (i.val + 1) 4 = v i 3 ∧ t (i.val + 1 + 1) = t i := by decide +kernel

theorem v_ne (i j : Nat) : (v i j = .rsp) = False := by
  simp only [v, eq_iff_iff, iff_false]
  have : (j + 5 - i % 5) % 5 < 5 := Nat.mod_lt _ (by decide)
  generalize (j + 5 - i % 5) % 5 = n at this
  interval_cases n <;> simp

theorem t_ne (i : Nat) : (t i = .rsp) = False := by unfold t; split <;> simp

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

/-- A round's result. -/
def After (s : S) (i : Nat) (x a b c d e : BitVec 32) (u : S) : Prop :=
  Regs u (i + 1) (e + (a.rotateLeft 5 + (f i b c d + x))) a (b.rotateLeft 30) c d ∧ kept u = kept s

local syntax "round_run " ident " [" Lean.Parser.Tactic.simpLemma,* "]" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| round_run $i:ident [$xs,*] [$ys,*]) => `(tactic| (
    apply runs_of_eq
    · rw [execBlock_acc]
      simp (disch := no_recover first
        | assumption
        | decide
        | (clear * - $i; revert $i; decide +kernel)
        | (simp only [rd_setReg, rd_arithFlags, rd_setFlags, wr_setReg, wr_arithFlags, wr_setFlags]; assumption)) only
        [$xs,*, Rind.X86_64.Sha1Ssse3.round, choose, parity, majority, addWord, slot, mov, alu, ror, m, execAcc_cons,
         execAcc_nil, List.cons_append, List.nil_append, v_ne, t_ne, Rind.X86_64.exec, Rind.X86_64.addrs,
         VG.X86_64.exec, VG.X86_64.addrs, execAlu32, execShift32, readSrc32, srcAddrs, State.ea, State.setReg32,
         load32_of, Option.map_some, Option.bind_some, low_extend, written, different, gpr_setFlags, gpr_arithFlags,
         mem_setReg, mem_arithFlags, mem_setFlags, rd_setReg, rd_arithFlags, rd_setFlags, wr_setReg, wr_arithFlags,
         wr_setFlags, BitVec.ofInt_natCast, zf_setReg, zf_setFlags, zf_arithFlags, sf_setReg, sf_setFlags,
         sf_arithFlags, reduceCtorEq, ne_eq, not_false_eq_true, and_self, Nat.reduceLeDiff, Nat.reduceEqDiff,
         ↓reduceIte]
      rfl
    · refine ⟨?_, ?_⟩
      · constructor <;> simp (disch := no_recover first | decide | (clear * - $i; revert $i; decide +kernel)) only
          [$ys,*, next_regs $i, word, written, different, gpr_setFlags, gpr_arithFlags, low_extend, sum_eq, xor_xor,
           ror_rol, scratch, imp_true_iff]
      · simp (disch := no_recover first | decide | (clear * - $i; revert $i; decide +kernel)) only
          [kept, different, gpr_setFlags, gpr_arithFlags, mem_setReg, mem_arithFlags, mem_setFlags, rd_setReg,
           rd_arithFlags, rd_setFlags, wr_setReg, wr_arithFlags, wr_setFlags, vectors_setReg, vectors_setFlags,
           vectors_arithFlags]
        rfl))

variable {a b c d e : BitVec 32}

section
variable (s : S) (i : Fin 80) (r : Regs s i a b c d e)
  (h : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rsp + BitVec.ofNat 64 (4 * (i.val % 16))) 4)
include r h

theorem choose_run (hi : i.val < 18) : ∃ u, Runs (Rind.X86_64.Sha1Ssse3.round i) s u ∧
    After s i (s.vg.mem.readW (at4 (s.vg.gpr .rsp) (i.val % 16)) 32) a b c d e u := by
  obtain ⟨ha, hb, hc, hd, he, ht, hu⟩ := r
  have hu := hu (by omega)
  simp only [word, scratch, ite_eq_left (show i.val < 19 by omega),
    ite_eq_right (show ¬ (40 ≤ i.val ∧ i.val < 60) by omega)] at ha hb hc hd he ht hu
  round_run i [ite_eq_left (show i.val < 20 by omega), ite_eq_left (show i.val < 19 by omega), ite_eq_left hi]
    [ha, hb, hc, hd, he, ht, hu, at4, f_choose (show i.val < 20 by omega), ite_eq_left (show i.val + 1 < 19 by omega),
     ite_eq_right (show ¬ (40 ≤ i.val + 1 ∧ i.val + 1 < 60) by omega)]

theorem last_choose_run (hi : i.val = 18) : ∃ u, Runs (Rind.X86_64.Sha1Ssse3.round i) s u ∧
    After s i (s.vg.mem.readW (at4 (s.vg.gpr .rsp) (i.val % 16)) 32) a b c d e u := by
  obtain ⟨ha, hb, hc, hd, he, ht, hu⟩ := r
  have hu := hu (by omega)
  simp only [word, scratch, ite_eq_left (show i.val < 19 by omega), ite_eq_right (show ¬ (40 ≤ i.val ∧ i.val < 60) by omega)] at ha hb hc hd he ht hu
  round_run i [ite_eq_left (show i.val < 20 by omega), ite_eq_left (show i.val < 19 by omega), ite_eq_right (show ¬ (i.val < 18) by omega)]
    [ha, hb, hc, hd, he, ht, hu, at4, eq_false (show ¬ i.val + 1 < 19 by omega), false_imp_iff, ite_false, f_choose (show i.val < 20 by omega), ite_eq_right (show ¬ (i.val + 1 < 19) by omega), ite_eq_left (show i.val + 1 = 19 by omega), ite_eq_right (show ¬ (40 ≤ i.val + 1 ∧ i.val + 1 < 60) by omega)]

theorem turn_run (hi : i.val = 19) : ∃ u, Runs (Rind.X86_64.Sha1Ssse3.round i) s u ∧
    After s i (s.vg.mem.readW (at4 (s.vg.gpr .rsp) (i.val % 16)) 32) a b c d e u := by
  obtain ⟨ha, hb, hc, hd, he, ht, hu⟩ := r
  clear hu
  simp only [word, scratch, ite_eq_right (show ¬ (i.val < 19) by omega), ite_eq_left (show i.val = 19 by omega), ite_eq_right (show ¬ (40 ≤ i.val ∧ i.val < 60) by omega)] at ha hb hc hd he ht
  round_run i [ite_eq_left (show i.val < 20 by omega), ite_eq_right (show ¬ (i.val < 19) by omega)]
    [ha, hb, hc, hd, he, ht, at4, eq_false (show ¬ i.val + 1 < 19 by omega), false_imp_iff, ite_false, f_choose (show i.val < 20 by omega), ite_eq_right (show ¬ (i.val + 1 < 19) by omega), ite_eq_right (show ¬ (i.val + 1 = 19) by omega), ite_eq_left (show i.val + 1 < 40 by omega), ite_eq_right (show ¬ (40 ≤ i.val + 1 ∧ i.val + 1 < 60) by omega)]

theorem parity_run (hi : 20 ≤ i.val ∧ i.val < 39) : ∃ u, Runs (Rind.X86_64.Sha1Ssse3.round i) s u ∧
    After s i (s.vg.mem.readW (at4 (s.vg.gpr .rsp) (i.val % 16)) 32) a b c d e u := by
  obtain ⟨ha, hb, hc, hd, he, ht, hu⟩ := r
  clear hu
  simp only [word, scratch, ite_eq_right (show ¬ (i.val < 19) by omega), ite_eq_right (show ¬ (i.val = 19) by omega), ite_eq_left (show i.val < 40 by omega), ite_eq_right (show ¬ (40 ≤ i.val ∧ i.val < 60) by omega)] at ha hb hc hd he ht
  round_run i [ite_eq_right (show ¬ (i.val < 20) by omega), ite_eq_right (show ¬ (39 ≤ i.val ∧ i.val < 60) by omega), ite_eq_left (show i.val < 79 by omega)]
    [ha, hb, hc, hd, he, ht, at4, eq_false (show ¬ i.val + 1 < 19 by omega), false_imp_iff, ite_false, f_parity (show 20 ≤ i.val by omega) (show ¬ (40 ≤ i.val ∧ i.val < 60) by omega), ite_eq_right (show ¬ (i.val + 1 < 19) by omega), ite_eq_right (show ¬ (i.val + 1 = 19) by omega), ite_eq_left (show i.val + 1 < 40 by omega), ite_eq_right (show ¬ (40 ≤ i.val + 1 ∧ i.val + 1 < 60) by omega)]

theorem first_majority_run (hi : i.val = 39) : ∃ u, Runs (Rind.X86_64.Sha1Ssse3.round i) s u ∧
    After s i (s.vg.mem.readW (at4 (s.vg.gpr .rsp) (i.val % 16)) 32) a b c d e u := by
  obtain ⟨ha, hb, hc, hd, he, ht, hu⟩ := r
  clear hu
  simp only [word, scratch, ite_eq_right (show ¬ (i.val < 19) by omega), ite_eq_right (show ¬ (i.val = 19) by omega), ite_eq_left (show i.val < 40 by omega), ite_eq_right (show ¬ (40 ≤ i.val ∧ i.val < 60) by omega)] at ha hb hc hd he ht
  round_run i [ite_eq_right (show ¬ (i.val < 20) by omega), ite_eq_left (show 39 ≤ i.val ∧ i.val < 60 by omega), ite_eq_left (show i.val = 39 by omega), ite_eq_right (show ¬ (i.val = 59) by omega)]
    [ha, hb, hc, hd, he, ht, at4, eq_false (show ¬ i.val + 1 < 19 by omega), false_imp_iff, ite_false, f_parity (show 20 ≤ i.val by omega) (show ¬ (40 ≤ i.val ∧ i.val < 60) by omega), ite_eq_right (show ¬ (i.val + 1 < 19) by omega), ite_eq_right (show ¬ (i.val + 1 = 19) by omega), ite_eq_right (show ¬ (i.val + 1 < 40) by omega), ite_eq_left (show i.val + 1 < 60 by omega), ite_eq_left (show 40 ≤ i.val + 1 ∧ i.val + 1 < 60 by omega)]

theorem majority_run (hi : 40 ≤ i.val ∧ i.val < 59) : ∃ u, Runs (Rind.X86_64.Sha1Ssse3.round i) s u ∧
    After s i (s.vg.mem.readW (at4 (s.vg.gpr .rsp) (i.val % 16)) 32) a b c d e u := by
  obtain ⟨ha, hb, hc, hd, he, ht, hu⟩ := r
  clear hu
  simp only [word, scratch, ite_eq_right (show ¬ (i.val < 19) by omega), ite_eq_right (show ¬ (i.val = 19) by omega), ite_eq_right (show ¬ (i.val < 40) by omega), ite_eq_left (show i.val < 60 by omega), ite_eq_left (show 40 ≤ i.val ∧ i.val < 60 by omega)] at ha hb hc hd he ht
  round_run i [ite_eq_right (show ¬ (i.val < 20) by omega), ite_eq_left (show 39 ≤ i.val ∧ i.val < 60 by omega), ite_eq_right (show ¬ (i.val = 39) by omega), ite_eq_right (show ¬ (i.val = 59) by omega)]
    [ha, hb, hc, hd, he, ht, at4, eq_false (show ¬ i.val + 1 < 19 by omega), false_imp_iff, ite_false, f_majority (show 40 ≤ i.val ∧ i.val < 60 by omega), ite_eq_right (show ¬ (i.val + 1 < 19) by omega), ite_eq_right (show ¬ (i.val + 1 = 19) by omega), ite_eq_right (show ¬ (i.val + 1 < 40) by omega), ite_eq_left (show i.val + 1 < 60 by omega), ite_eq_left (show 40 ≤ i.val + 1 ∧ i.val + 1 < 60 by omega)]

theorem last_majority_run (hi : i.val = 59) : ∃ u, Runs (Rind.X86_64.Sha1Ssse3.round i) s u ∧
    After s i (s.vg.mem.readW (at4 (s.vg.gpr .rsp) (i.val % 16)) 32) a b c d e u := by
  obtain ⟨ha, hb, hc, hd, he, ht, hu⟩ := r
  clear hu
  simp only [word, scratch, ite_eq_right (show ¬ (i.val < 19) by omega), ite_eq_right (show ¬ (i.val = 19) by omega), ite_eq_right (show ¬ (i.val < 40) by omega), ite_eq_left (show i.val < 60 by omega), ite_eq_left (show 40 ≤ i.val ∧ i.val < 60 by omega)] at ha hb hc hd he ht
  round_run i [ite_eq_right (show ¬ (i.val < 20) by omega), ite_eq_left (show 39 ≤ i.val ∧ i.val < 60 by omega), ite_eq_right (show ¬ (i.val = 39) by omega), ite_eq_left (show i.val = 59 by omega)]
    [ha, hb, hc, hd, he, ht, at4, eq_false (show ¬ i.val + 1 < 19 by omega), false_imp_iff, ite_false, f_majority (show 40 ≤ i.val ∧ i.val < 60 by omega), ite_eq_right (show ¬ (i.val + 1 < 19) by omega), ite_eq_right (show ¬ (i.val + 1 = 19) by omega), ite_eq_right (show ¬ (i.val + 1 < 40) by omega), ite_eq_right (show ¬ (i.val + 1 < 60) by omega), ite_eq_left (show i.val + 1 < 80 by omega), ite_eq_right (show ¬ (40 ≤ i.val + 1 ∧ i.val + 1 < 60) by omega)]

theorem late_parity_run (hi : 60 ≤ i.val ∧ i.val < 79) : ∃ u, Runs (Rind.X86_64.Sha1Ssse3.round i) s u ∧
    After s i (s.vg.mem.readW (at4 (s.vg.gpr .rsp) (i.val % 16)) 32) a b c d e u := by
  obtain ⟨ha, hb, hc, hd, he, ht, hu⟩ := r
  clear hu
  simp only [word, scratch, ite_eq_right (show ¬ (i.val < 19) by omega), ite_eq_right (show ¬ (i.val = 19) by omega), ite_eq_right (show ¬ (i.val < 40) by omega), ite_eq_right (show ¬ (i.val < 60) by omega), ite_eq_left (show i.val < 80 by omega), ite_eq_right (show ¬ (40 ≤ i.val ∧ i.val < 60) by omega)] at ha hb hc hd he ht
  round_run i [ite_eq_right (show ¬ (i.val < 20) by omega), ite_eq_right (show ¬ (39 ≤ i.val ∧ i.val < 60) by omega), ite_eq_left (show i.val < 79 by omega)]
    [ha, hb, hc, hd, he, ht, at4, eq_false (show ¬ i.val + 1 < 19 by omega), false_imp_iff, ite_false, f_parity (show 20 ≤ i.val by omega) (show ¬ (40 ≤ i.val ∧ i.val < 60) by omega), ite_eq_right (show ¬ (i.val + 1 < 19) by omega), ite_eq_right (show ¬ (i.val + 1 = 19) by omega), ite_eq_right (show ¬ (i.val + 1 < 40) by omega), ite_eq_right (show ¬ (i.val + 1 < 60) by omega), ite_eq_left (show i.val + 1 < 80 by omega), ite_eq_right (show ¬ (40 ≤ i.val + 1 ∧ i.val + 1 < 60) by omega)]

theorem last_run (hi : i.val = 79) : ∃ u, Runs (Rind.X86_64.Sha1Ssse3.round i) s u ∧
    After s i (s.vg.mem.readW (at4 (s.vg.gpr .rsp) (i.val % 16)) 32) a b c d e u := by
  obtain ⟨ha, hb, hc, hd, he, ht, hu⟩ := r
  clear hu
  simp only [word, scratch, ite_eq_right (show ¬ (i.val < 19) by omega), ite_eq_right (show ¬ (i.val = 19) by omega), ite_eq_right (show ¬ (i.val < 40) by omega), ite_eq_right (show ¬ (i.val < 60) by omega), ite_eq_left (show i.val < 80 by omega), ite_eq_right (show ¬ (40 ≤ i.val ∧ i.val < 60) by omega)] at ha hb hc hd he ht
  round_run i [ite_eq_right (show ¬ (i.val < 20) by omega), ite_eq_right (show ¬ (39 ≤ i.val ∧ i.val < 60) by omega), ite_eq_right (show ¬ (i.val < 79) by omega)]
    [ha, hb, hc, hd, he, ht, at4, eq_false (show ¬ i.val + 1 < 19 by omega), false_imp_iff, ite_false, f_parity (show 20 ≤ i.val by omega) (show ¬ (40 ≤ i.val ∧ i.val < 60) by omega), ite_eq_right (show ¬ (i.val + 1 < 19) by omega), ite_eq_right (show ¬ (i.val + 1 = 19) by omega), ite_eq_right (show ¬ (i.val + 1 < 40) by omega), ite_eq_right (show ¬ (i.val + 1 < 60) by omega), ite_eq_right (show ¬ (i.val + 1 < 80) by omega), ite_eq_right (show ¬ (40 ≤ i.val + 1 ∧ i.val + 1 < 60) by omega)]

/-- A round is FIPS 180-4's working step on the word it reads. -/
theorem round_run : ∃ u, Runs (Rind.X86_64.Sha1Ssse3.round i) s u ∧
    After s i (s.vg.mem.readW (at4 (s.vg.gpr .rsp) (i.val % 16)) 32) a b c d e u := by
  have := i.isLt
  rcases (by omega : i.val < 18 ∨ i.val = 18 ∨ i.val = 19 ∨ (20 ≤ i.val ∧ i.val < 39) ∨ i.val = 39 ∨
    (40 ≤ i.val ∧ i.val < 59) ∨ i.val = 59 ∨ (60 ≤ i.val ∧ i.val < 79) ∨ i.val = 79) with
    hi | hi | hi | hi | hi | hi | hi | hi | hi
  · exact choose_run s i r h hi
  · exact last_choose_run s i r h hi
  · exact turn_run s i r h hi
  · exact parity_run s i r h hi
  · exact first_majority_run s i r h hi
  · exact majority_run s i r h hi
  · exact last_majority_run s i r h hi
  · exact late_parity_run s i r h hi
  · exact last_run s i r h hi

end

end rind.x86_64.sha1ssse3
