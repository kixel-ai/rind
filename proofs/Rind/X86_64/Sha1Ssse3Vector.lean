module
public import Rind.X86_64.Sha1Ssse3Round
public import Rind.X86_64.Sha1Ssse3Schedule
public import Rind.X86_64.Sha2Schedule
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.AddrArith
@[expose] public section

/-!
# The vector half of aws-lc's SSSE3 SHA-1 rounds

`Vec` gives the vector registers before each of the sixteen groups that
compute the schedule: the last seven groups of words, the next one in part,
and the constants to add. Every group stores the four words that the rounds
read three groups later.
-/

namespace rind.x86_64.sha1ssse3

open VG.X86_64 hiding word
open VG Rind.X86_64.Sha1Ssse3 rind.x86_64.asm rind.spec.holSha1
open rind.x86_64.sha2asm (swapMask)

/-- Group `q`'s place on the stack at `a`. -/
def quadAt (a : Addr) (q : Nat) : Addr := a + BitVec.ofNat 64 (16 * (q % 4))

/-- The constants of rounds 20`i` on, or at 4 the byte swap, given the table's middle. -/
def keyAt (a : Addr) (i : Nat) : Addr := a + BitVec.ofInt 64 (32 * ↑i - 64)

/-- Rounds `4q` to `4q + 3`'s constant in each lane. -/
def constant (q : Nat) : BitVec 128 := ofDwords (k (4 * q)) (k (4 * q)) (k (4 * q)) (k (4 * q))

/-- W + K for rounds `4q` to `4q + 3`. -/
def keyed (M : List (BitVec 32)) (q : Nat) : BitVec 128 := XBinOp.eval .paddd (constant q) (quad M q)

/-- The upper parts of the vector registers and the control register, which no instruction here touches. -/
def upper (g : State) := (g.ymmHi, g.zmmHi, g.ymmH, g.zmmHiH, g.mxcsr)

/-- What the vector half of a group keeps: all but the XMM registers and memory. -/
def still (s : S) := (s.vg.gpr, s.vg.rd, s.vg.wr, s.lo, s.k, s.vg.syms, upper s.vg)

/-- The table is readable at `r14`, its middle. -/
structure Table (s : S) : Prop where
  align : ∀ i < 5, (keyAt (s.vg.gpr .r14) i).toNat % 16 = 0
  read : ∀ i < 5, InRegions (s.vg.rd ++ s.vg.wr) (keyAt (s.vg.gpr .r14) i) 16
  key : ∀ i < 4, s.vg.mem.readW (keyAt (s.vg.gpr .r14) i) 128 = constant (5 * i)
  swap : s.vg.mem.readW (keyAt (s.vg.gpr .r14) 4) 128 = swapMask

/-- The sixteen words on the stack are writable. -/
structure Stack (s : S) : Prop where
  align : ∀ q, (quadAt (s.vg.gpr .rsp) q).toNat % 16 = 0
  write : ∀ q, InRegions s.vg.wr (quadAt (s.vg.gpr .rsp) q) 16
  apart : ∀ i < 5, (⟨keyAt (s.vg.gpr .r14) i, 16⟩ : Region).Disjoint ⟨s.vg.gpr .rsp, 64⟩

theorem quad_in (a : Addr) (q : Nat) : (⟨a, 64⟩ : Region).Contains (quadAt a q) 16 := by
  simp only [Region.Contains, quadAt, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
  omega

theorem Stack.key {s : S} (h : Stack s) (q : Nat) {i : Nat} (hi : i < 5) (g : Mem) (x : BitVec 128) :
    (g.writeW (quadAt (s.vg.gpr .rsp) q) x).readW (keyAt (s.vg.gpr .r14) i) 128 =
      g.readW (keyAt (s.vg.gpr .r14) i) 128 :=
  (VG.Frame.refl [⟨s.vg.gpr .rsp, 64⟩] g |>.writeW (List.mem_singleton_self _) x (quad_in _ q)).readW
    (r := ⟨keyAt (s.vg.gpr .r14) i, 16⟩) (Region.contains_self _ _)
    (by simpa only [List.mem_singleton, forall_eq] using h.apart i hi) (by decide)

/-! ## The instructions -/

section
variable (g : State) (d : XReg) (v : BitVec 128) (a : Mem)
theorem xmm_other (r : XReg) (h : r ≠ d) : (g.setXmm d v).xmm r = g.xmm r := by simp [State.setXmm, h]
theorem xmm_self : (g.setXmm d v).xmm d = v := by simp [State.setXmm]
theorem gpr_setXmm : (g.setXmm d v).gpr = g.gpr := rfl
theorem mem_setXmm : (g.setXmm d v).mem = g.mem := rfl
theorem rd_setXmm : (g.setXmm d v).rd = g.rd := rfl
theorem wr_setXmm : (g.setXmm d v).wr = g.wr := rfl
theorem syms_setXmm : (g.setXmm d v).syms = g.syms := rfl
theorem upper_setXmm : upper (g.setXmm d v) = upper g := rfl
theorem upper_setMem : upper (setMem g a) = upper g := rfl
theorem syms_setMem : (setMem g a).syms = g.syms := rfl
theorem load128_of {a : Addr} (h : InRegions (g.rd ++ g.wr) a 16) : g.load128 a = some (g.mem.readW a 128) := by
  simp [State.load128, h]
theorem store128_of {a : Addr} {v : BitVec 128} (h : InRegions g.wr a 16) :
    g.store128 a v = some (setMem g (g.mem.writeW a v)) := by
  simp [State.store128, h, setMem]
end

theorem readW_writeW_128 (g : Mem) (a : Addr) (v : BitVec 128) : (g.writeW a v).readW a 128 = v :=
  Mem.readW_writeW_self g a 16 v (by decide)

theorem quad_apart (a : Addr) {p q : Nat} (h : p % 4 ≠ q % 4) :
    16 ≤ (quadAt a q - quadAt a p).toNat ∧ 16 ≤ (quadAt a p - quadAt a q).toNat := by
  simp only [quadAt, Offset.add_sub_add_left, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- What group `j` of the first sixteen leaves, given the words `x` it stores. -/
structure Moved (s u : S) (j : Nat) (x new c : BitVec 128) : Prop where
  new : u.vg.xmm (w (j + 4)) = new
  key : u.vg.xmm (y (j + 2)) = c
  msg : ∀ i ∈ [0, 1, 2, 3, 6, 7], u.vg.xmm (w (j + i)) = s.vg.xmm (w (j + i))
  mem : u.vg.mem = s.vg.mem.writeW (quadAt (s.vg.gpr .rsp) (j + 3)) x
  still : still u = still s

theorem moved_iff {s u : S} {j : Nat} {x new c : BitVec 128} : Moved s u j x new c ↔
    u.vg.xmm (w (j + 4)) = new ∧ u.vg.xmm (y (j + 2)) = c ∧
    (∀ i ∈ [0, 1, 2, 3, 6, 7], u.vg.xmm (w (j + i)) = s.vg.xmm (w (j + i))) ∧
    u.vg.mem = s.vg.mem.writeW (quadAt (s.vg.gpr .rsp) (j + 3)) x ∧ still u = still s :=
  ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

local syntax "vector_run " ident " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| vector_run $j:ident [$xs,*]) => `(tactic| (
    apply runs_of_eq
    · rw [execBlock_acc]
      simp (disch := no_recover first
        | assumption
        | decide
        | (clear * - $j; revert $j; decide +kernel)
        | (simp only [rd_setXmm, rd_setMem, wr_setXmm, wr_setMem]; assumption)) only
        [$xs,*, key, save, bin, shift, x, m, List.cons_append, List.nil_append, execAcc_cons, execAcc_nil,
         Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec, VG.X86_64.addrs, XOp.exec, State.ea, eval_movdqa,
         gpr_setXmm, mem_setXmm, gpr_setMem, mem_setMem, xmm_setMem, xmm_other, xmm_self, BitVec.ofInt_natCast,
         load128_of, store128_of, Option.map_some, ↓reduceIte]
      rfl
    · simp (disch := no_recover first | decide | (clear * - $j; revert $j; decide +kernel)) only
        [$xs,*, moved_iff, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, forall_const, and_true, Nat.add_zero, still,
         gpr_setXmm, mem_setXmm, rd_setXmm, wr_setXmm, syms_setXmm, upper_setXmm, gpr_setMem, mem_setMem, rd_setMem,
         wr_setMem, syms_setMem, upper_setMem, xmm_setMem, xmm_other, xmm_self]
      repeat' apply And.intro
      all_goals first | trivial | rfl))

variable {s : S} {a b c d kw : BitVec 128}

theorem expand_run (j : Fin 16) (h4 : j.val < 4) (tb : Table s) (st : Stack s) (ha : s.vg.xmm (w j) = a)
    (hb : s.vg.xmm (w (j + 1)) = b) (hc : s.vg.xmm (w (j + 2)) = c) (hd : s.vg.xmm (y j) = d)
    (hw : s.vg.xmm (y (j + 1)) = kw) (hn : s.vg.xmm (w (j + 4)) = shufDwords a 238) :
    ∃ u, Runs (Rind.X86_64.Sha1Ssse3.expand j) s u ∧
      Moved s u j kw (sha1ssse3.expand a b c d)
        (if j.val < 3 then XBinOp.eval .paddd (constant (j + 4)) (sha1ssse3.expand a b c d) else constant (j + 4)) ∧
      if j.val < 3 then u.vg.xmm (w (j + 5)) = shufDwords b 238 ∧ u.vg.xmm (y (j + 1)) = sha1ssse3.expand a b c d
      else u.vg.xmm (w (j + 5)) = s.vg.xmm (w (j + 5)) ^^^ b ∧ u.vg.xmm (y (j + 1)) = shufDwords (s.vg.xmm (w (j + 3))) 238 := by
  have sa := st.align (j + 3)
  have sw := st.write (j + 3)
  have ka := tb.align ((j + 4) / 5) (by omega)
  have kr := tb.read ((j + 4) / 5) (by omega)
  have kv := tb.key ((j + 4) / 5) (by omega)
  rw [show constant (5 * ((j.val + 4) / 5)) = constant (j + 4) by
    clear * - j h4; revert h4; revert j; decide +kernel] at kv
  have kv : (s.vg.mem.writeW (quadAt (s.vg.gpr .rsp) (j + 3)) kw).readW (keyAt (s.vg.gpr .r14) ((j + 4) / 5)) 128 =
      constant (j + 4) := by
    rw [st.key _ (by omega), kv]
  simp only [quadAt, keyAt] at sa sw ka kr kv
  by_cases h : j.val < 3
  · simp only [h, ↓reduceIte]
    vector_run j [Rind.X86_64.Sha1Ssse3.expand, h, ha, hb, hc, hd, hw, hn, sa, ka, kv, quadAt]
  · simp only [h, ↓reduceIte]
    vector_run j [Rind.X86_64.Sha1Ssse3.expand, h, ha, hb, hc, hd, hw, hn, sa, ka, kv, quadAt]

theorem extend_run (j : Fin 16) (h4 : 4 ≤ j.val) (tb : Table s) (st : Stack s) (ha : s.vg.xmm (w (j + 4)) = a)
    (hb : s.vg.xmm (w (j + 5)) = b) (hc : s.vg.xmm (y j) = shufDwords c 238) (hd : s.vg.xmm (w (j + 3)) = d)
    (hw : s.vg.xmm (y (j + 1)) = constant (j + 3)) :
    ∃ u, Runs (Rind.X86_64.Sha1Ssse3.extend j) s u ∧
      Moved s u j (XBinOp.eval .paddd (constant (j + 3)) d) (sha1ssse3.extend a b c d) (constant (j + 4)) ∧
      (j.val < 15 → u.vg.xmm (w (j + 5)) = b ^^^ s.vg.xmm (w (j + 1)) ∧ u.vg.xmm (y (j + 1)) = shufDwords d 238) := by
  have sa := st.align (j + 3)
  have sw := st.write (j + 3)
  have ka := tb.align ((j + 4) / 5) (by omega)
  have kr := tb.read ((j + 4) / 5) (by omega)
  have kv := tb.key ((j + 4) / 5) (by omega)
  rw [show constant (5 * ((j.val + 4) / 5)) = constant (j + 4) by
    clear * - j; revert j; decide +kernel] at kv
  simp only [quadAt, keyAt] at sa sw ka kr kv
  have same (h : ¬ j.val % 5 = 1) : constant (j + 3) = constant (j + 4) := by
    clear * - j h h4; revert h h4; revert j; decide +kernel
  by_cases h5 : j.val % 5 = 1 <;> by_cases h : j.val < 15
  · simp only [h, true_imp_iff]
    vector_run j [Rind.X86_64.Sha1Ssse3.extend, h5, h, ha, hb, hc, hd, hw, sa, ka, kv, quadAt]
  · omega
  · simp only [h, true_imp_iff]
    vector_run j [Rind.X86_64.Sha1Ssse3.extend, h5, h, ha, hb, hc, hd, hw, sa, quadAt, ← same h5]
  · simp only [h, false_imp_iff, and_true]
    vector_run j [Rind.X86_64.Sha1Ssse3.extend, h5, h, ha, hb, hc, hd, hw, sa, quadAt, ← same h5]

/-! ## The schedule -/

/-- The groups the rounds from `4j` on read. The last three groups make no more. -/
def Ring (M : List (BitVec 32)) (g : Mem) (a : Addr) (j : Nat) : Prop :=
  ∀ q, j ≤ q → q < j + 3 → q < 20 → g.readW (quadAt a q) 128 = keyed M q

/-- The vector registers before group `j` of the first sixteen. -/
structure Vec (M : List (BitVec 32)) (u : S) (j : Nat) : Prop where
  msg : ∀ q, j ≤ q + 3 → q ≤ j + 3 → u.vg.xmm (w q) = quad M q
  early : j < 4 → u.vg.xmm (w (j + 4)) = shufDwords (quad M j) 238 ∧ u.vg.xmm (y j) = quad M (j + 3) ∧
    u.vg.xmm (y (j + 1)) = keyed M (j + 3)
  late : 4 ≤ j → u.vg.xmm (y (j + 1)) = constant (j + 3)
  part : 4 ≤ j → j < 16 → u.vg.xmm (w (j + 4)) = quad M (j - 4) ^^^ quad M j ∧
    u.vg.xmm (y j) = shufDwords (quad M (j + 2)) 238
  ring : Ring M u.vg.mem (u.vg.gpr .rsp) j

theorem w_eq {p q : Nat} (h : p % 8 = q % 8) : w p = w q := by unfold w; rw [h]
theorem y_eq {p q : Nat} (h : p % 3 = q % 3) : y p = y q := by unfold y; rw [h]

variable {M : List (BitVec 32)} {u : S}

theorem Ring.store {g : Mem} {a : Addr} {j : Nat} (h : Ring M g a j) :
    Ring M (g.writeW (quadAt a (j + 3)) (keyed M (j + 3))) a (j + 1) := by
  intro q lo hi lt
  by_cases e : q = j + 3
  · subst e; exact readW_writeW_128 ..
  · rw [readW_writeW_disj _ _ _ _ _ (quad_apart a (by omega))]
    exact h q (by omega) (by omega) lt

/-- One of the first sixteen groups of rounds computes one group of the schedule. -/
theorem Vec.step {j : Nat} (hj : j < 16) (h : Vec M s j) (tb : Table s) (st : Stack s) :
    ∃ u, Runs (schedule j) s u ∧ Vec M u (j + 1) ∧ still u = still s ∧
      u.vg.mem = s.vg.mem.writeW (quadAt (s.vg.gpr .rsp) (j + 3)) (keyed M (j + 3)) := by
  have msg {u : S} {x c : BitVec 128} (m : Moved s u j x (quad M (j + 4)) c) :
      ∀ q, j + 1 ≤ q + 3 → q ≤ j + 1 + 3 → u.vg.xmm (w q) = quad M q := by
    intro q lo hi
    by_cases e : q = j + 4
    · subst e; exact m.new
    · obtain ⟨i, hi, hq⟩ : ∃ i ∈ [0, 1, 2, 3, 6, 7], q % 8 = (j + i) % 8 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]; omega
      rw [w_eq hq, m.msg i hi, ← w_eq hq]
      exact h.msg q (by omega) (by omega)
  have sp {u : S} (e : still u = still s) : u.vg.gpr .rsp = s.vg.gpr .rsp := congrArg (·.1 .rsp) e
  unfold schedule
  by_cases h4 : j < 4
  · obtain ⟨hn, hd, hw⟩ := h.early h4
    obtain ⟨u, run, m, t⟩ := expand_run ⟨j, hj⟩ h4 tb st (h.msg j (by omega) (by omega))
      (h.msg (j + 1) (by omega) (by omega)) (h.msg (j + 2) (by omega) (by omega)) hd hw hn
    simp only [expand_eq] at m t
    refine ⟨u, by rw [ite_eq_left h4]; exact run, ⟨msg m, ?_, ?_, ?_, ?_⟩, m.still, m.mem⟩
    · intro lt
      have h3 : j < 3 := by omega
      simp only [h3, ↓reduceIte] at t
      have key := m.key
      simp only [h3, ↓reduceIte] at key
      exact ⟨t.1, t.2, key⟩
    · intro le
      have h3 : ¬ j < 3 := by omega
      have key := m.key
      simp only [h3, ↓reduceIte] at key
      exact key
    · intro le lt
      have h3 : j = 3 := by omega
      simp only [show ¬ j < 3 by omega, ↓reduceIte] at t
      subst h3
      refine ⟨t.1.trans ?_, t.2.trans ?_⟩
      · rw [show w (3 + 5) = w 0 from rfl, h.msg 0 (by omega) (by omega)]
      · rw [show w (3 + 3) = w 6 from rfl, h.msg 6 (by omega) (by omega)]
    · rw [m.mem, sp m.still]; exact h.ring.store
  · have ge : 4 ≤ j := by omega
    obtain ⟨hn, hc⟩ := h.part ge hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 4 := ⟨j - 4, by omega⟩
    obtain ⟨u, run, m, t⟩ := extend_run ⟨i + 4, hj⟩ ge tb st hn
      ((congrArg s.vg.xmm (w_eq (show (i + 4 + 5) % 8 = (i + 1) % 8 by omega))).trans
        (h.msg (i + 1) (by omega) (by omega)))
      hc (h.msg (i + 4 + 3) (by omega) (by omega)) (h.late ge)
    have e : sha1ssse3.extend (quad M (i + 4 - 4) ^^^ quad M (i + 4)) (quad M (i + 1)) (quad M (i + 4 + 2))
        (quad M (i + 4 + 3)) = quad M (i + 4 + 4) := extend_eq M i
    rw [e] at m
    refine ⟨u, by rw [ite_eq_right h4, ite_eq_left hj]; exact run, ⟨msg m, fun _ => by omega, fun _ => ?_, ?_, ?_⟩,
      m.still, m.mem⟩
    · exact m.key
    · intro _ lt
      obtain ⟨t₁, t₂⟩ := t (show i + 4 < 15 by omega)
      refine ⟨t₁.trans ?_, t₂⟩
      rw [h.msg (i + 4 + 1) (by omega) (by omega), show i + 4 + 1 - 4 = i + 1 by omega]
    · rw [m.mem, sp m.still]; exact h.ring.store

/-- The seventeenth only stores the last group. -/
theorem Vec.last (h : Vec M s 16) (st : Stack s) :
    ∃ u, Runs (schedule 16) s u ∧ Ring M u.vg.mem (u.vg.gpr .rsp) 17 ∧ still u = still s ∧
      u.vg.mem = s.vg.mem.writeW (quadAt (s.vg.gpr .rsp) (16 + 3)) (keyed M (16 + 3)) := by
  have hw : s.vg.xmm .xmm10 = constant 19 := h.late (by decide)
  have hd : s.vg.xmm .xmm3 = quad M 19 := h.msg 19 (by decide) (by decide)
  have sa := st.align 19
  have sw := st.write 19
  have st := h.ring.store
  simp only [quadAt] at sa sw
  let j : Fin 1 := 0
  rw [show schedule 16 = [x (.bin .paddd .xmm10 .xmm3), .movdqaStore (m .rsp ((16 * (19 % 4) : Nat) : Int)) .xmm10] from rfl]
  apply runs_of_eq
  · rw [execBlock_acc]
    simp (disch := no_recover first
      | assumption
      | decide
      | (simp only [rd_setXmm, wr_setXmm]; assumption)) only
      [x, m, execAcc_cons, execAcc_nil, Rind.X86_64.exec, VG.X86_64.exec, XOp.exec, State.ea, gpr_setXmm, mem_setXmm,
       xmm_self, xmm_other, BitVec.ofInt_natCast, store128_of, Option.map_some, hw, hd, sa, ↓reduceIte]
    rfl
  · exact ⟨st, rfl, rfl⟩

end rind.x86_64.sha1ssse3
