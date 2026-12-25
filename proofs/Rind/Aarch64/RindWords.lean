module
import Mathlib.Tactic.CasesM
public import Rind.Aarch64.Sail
public import Rind.Aarch64.Taint
public import Rind.Aarch64.VgWords
import VerifiedGarbage.Proof.Framework.AArch64.Inline
import VerifiedGarbage.Proof.Framework.AArch64.Syms

/-!
# Shared RindIsa word support

Every RindIsa instruction keeps the symbol map and the regions, stays inside
them, and commutes with replacing VG's unused environment inputs, so any covered and legal word discharges a
block's `Supported` obligation. `supportedCode` checks a whole program once,
independently of where it is linked.
-/

@[expose] public section
namespace ArmPilot.Routine
open VG Rind.AArch64

/-- Replace only the unused environment inputs. -/
abbrev U (u : Inputs) (g : VG.AArch64.State) : VG.AArch64.State := { g with unknowns := u }

theorem load_U (u : Inputs) (g : VG.AArch64.State) (a : Addr) (n : Nat) :
    (U u g).load a n = g.load a n := rfl

theorem store_U (u : Inputs) (g : VG.AArch64.State) (a : Addr) (n : Nat) (v : BitVec (8 * n)) :
    (U u g).store a n v = (g.store a n v).map (U u) := by
  simp only [VG.AArch64.State.store]; split <;> rfl

theorem ldVecs_U (u : Inputs) (g : VG.AArch64.State) (a : Addr) (t : VG.AArch64.VReg) (k : Nat) :
    ldVecs (U u g) a t k = (ldVecs g a t k).map (U u) := by
  induction k generalizing g a t with
  | zero => rfl
  | succ k ih =>
    simp only [ldVecs, load_U]
    cases g.load a 16 with
    | none => rfl
    | some x => exact ih (g.setV t x) _ _

theorem stVecs_U (u : Inputs) (g : VG.AArch64.State) (a : Addr) (t : VG.AArch64.VReg) (k : Nat) :
    stVecs (U u g) a t k = (stVecs g a t k).map (U u) := by
  induction k generalizing g a t with
  | zero => rfl
  | succ k ih =>
    simp only [stVecs, store_U]
    cases g.store a 16 (g.v t) with
    | none => rfl
    | some g' => exact ih g' _ _

theorem ldReps_U (u : Inputs) (g : VG.AArch64.State) (a : Addr) (t : VG.AArch64.VReg) (k : Nat) :
    ldReps (U u g) a t k = (ldReps g a t k).map (U u) := by
  induction k generalizing g a t with
  | zero => rfl
  | succ k ih =>
    simp only [ldReps, load_U]
    cases g.load a 4 with
    | none => rfl
    | some x => simp only [Option.bind_some]; exact ih (g.setV t _) _ _

theorem advance_U (u : Inputs) (g : VG.AArch64.State) (n : VG.AArch64.Reg) (base : Addr) (cnt : Nat)
    (post : Bool) :
    advance (U u g) n base cnt post = U u (advance g n base cnt post) := by
  cases post <;> rfl

private theorem loadPairW_feed (s : State) (u : Inputs) (t v n : VG.AArch64.Reg) (a : Addr)
    (post : Bool) :
    loadPairW (feed s u) t v n a post = (loadPairW s t v n a post).map (feed · u) := by
  have l (b : Addr) : (feed s u).vg.load b 4 = s.vg.load b 4 := rfl
  simp only [loadPairW, l, guard]
  split
  · cases s.vg.load a 4 <;> cases s.vg.load (a + 4) 4 <;> cases post <;> rfl
  · rfl

private theorem Base.addr_feed (b : Base) (s : State) (u : Inputs) : b.addr (feed s u) = b.addr s := by
  cases b <;> rfl

private theorem FrameBase.addr_feed (b : FrameBase) (s : State) (u : Inputs) :
    b.addr (feed s u) = b.addr s := by
  cases b <;> rfl

/-- Unfold one instruction on both sides and split its fault checks. -/
local macro "feed_step" : tactic => `(tactic| (
    simp only [Rind.AArch64.exec, feed, stD, ldD, ldQ, stQ, Base.aligned, Base.addr, FrameBase.aligned,
      FrameBase.addr] <;> (repeat' split) <;>
    (try simp only [*, ↓reduceIte, and_self, and_true, true_and, not_true_eq_false, not_false_eq_true,
      store_U, ldVecs_U, stVecs_U, ldReps_U, advance_U, Option.map_map, Option.map_bind,
      Option.bind_map, Function.comp_def, Option.map_none, Option.map_some]) <;> (repeat' split) <;>
    (try simp only [*, ↓reduceIte, Option.map_map, Option.map_bind, Option.bind_map, Function.comp_def,
      Option.map_none, Option.map_some, Option.bind_none]) <;>
    rfl))

theorem exec_feed (i : Instr) (s : State) (u : Inputs) :
    exec i (feed s u) = (exec i s).map (feed · u) := by
  cases i
  case vg j =>
    have := Linked.stable j s.vg u
    simp only [exec, Rind.AArch64.exec, feed] at this ⊢
    rw [this, Option.map_map, Option.map_map]; rfl
  case ldpW | ldpWPost => simp only [Rind.AArch64.exec, loadPairW_feed]; rfl
  case ldrReg | ldrFrame | ldpFrame =>
    have (b : Base) : b.aligned (feed s u) = b.aligned s := rfl
    have (b : FrameBase) : b.aligned (feed s u) = b.aligned s := rfl
    simp only [Rind.AArch64.exec, Base.addr_feed, FrameBase.addr_feed, *]
    split <;> simp only [Option.map_map, Option.map_none, Option.map_bind, Function.comp_def]; rfl
  case ldpSp | restorePair =>
    have sp : (feed s u).vg.sp = s.vg.sp := rfl
    have ld (a : Addr) : (feed s u).vg.load a 8 = s.vg.load a 8 := rfl
    simp only [Rind.AArch64.exec, sp, ld]
    split <;> simp only [Option.map_map, Option.map_none, Option.map_bind, Function.comp_def]; rfl
  case ccmpReg n m nzcv cc =>
    have hold : cc.holds (feed s u).vg = cc.holds s.vg := rfl
    simp only [Rind.AArch64.exec, hold, Option.map_some]
    cases cc.holds s.vg <;> rfl
  all_goals first | rfl | feed_step

theorem addrs_feed (i : Instr) (s : State) (u : Inputs) : addrs i (feed s u) = addrs i s := by
  cases i
  case vg j => cases j <;> rfl
  all_goals first
    | rfl
    | (simp only [Rind.AArch64.addrs, Base.addr_feed, FrameBase.addr_feed]; rfl)
    | simp only [Rind.AArch64.addrs, Base.addr_feed, FrameBase.addr_feed]

theorem store_some {g g' : VG.AArch64.State} {a : Addr} {n : Nat} {v : BitVec (8 * n)} :
    g.store a n v = some g' ↔ InRegions g.wr a n ∧ { g with mem := g.mem.write a n v } = g' := by
  simp only [VG.AArch64.State.store]; split <;> simp_all

section
variable (g : VG.AArch64.State)
theorem syms_write (sz r x) : (g.write sz r x).syms = g.syms := rfl
theorem syms_setV (r x) : (g.setV r x).syms = g.syms := rfl
theorem syms_flagsAdd {w} (a b : BitVec w) (c) : (g.flagsAdd a b c).syms = g.syms := rfl
theorem syms_addWithCarry (sz d a b c) : (g.addWithCarry sz d a b c).syms = g.syms := rfl
theorem syms_advance (n base cnt post) : (advance g n base cnt post).syms = g.syms := by
  cases post <;> rfl
theorem rd_write (sz r x) : (g.write sz r x).rd = g.rd := rfl
theorem rd_setV (r x) : (g.setV r x).rd = g.rd := rfl
theorem rd_flagsAdd {w} (a b : BitVec w) (c) : (g.flagsAdd a b c).rd = g.rd := rfl
theorem rd_addWithCarry (sz d a b c) : (g.addWithCarry sz d a b c).rd = g.rd := rfl
theorem rd_advance (n base cnt post) : (advance g n base cnt post).rd = g.rd := by
  cases post <;> rfl
theorem wr_write (sz r x) : (g.write sz r x).wr = g.wr := rfl
theorem wr_setV (r x) : (g.setV r x).wr = g.wr := rfl
theorem wr_flagsAdd {w} (a b : BitVec w) (c) : (g.flagsAdd a b c).wr = g.wr := rfl
theorem wr_addWithCarry (sz d a b c) : (g.addWithCarry sz d a b c).wr = g.wr := rfl
theorem wr_advance (n base cnt post) : (advance g n base cnt post).wr = g.wr := by
  cases post <;> rfl
end

/-- What no instruction changes: the symbols and the regions. -/
def Kept (g b : VG.AArch64.State) : Prop := b.syms = g.syms ∧ b.rd = g.rd ∧ b.wr = g.wr

theorem Kept.trans {g m b : VG.AArch64.State} (h : Kept g m) (k : Kept m b) : Kept g b :=
  ⟨k.1.trans h.1, k.2.1.trans h.2.1, k.2.2.trans h.2.2⟩

theorem ldVecs_kept {g b : VG.AArch64.State} {a : Addr} {t : VG.AArch64.VReg} {k : Nat} (h : ldVecs g a t k = some b) : Kept g b := by
  induction k generalizing g a t with
  | zero => obtain rfl := Option.some.inj h; exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨x, -, h⟩ := Option.bind_eq_some_iff.mp h
    exact .trans (m := g.setV t x) ⟨rfl, rfl, rfl⟩ (ih h)

theorem stVecs_kept {g b : VG.AArch64.State} {a : Addr} {t : VG.AArch64.VReg} {k : Nat} (h : stVecs g a t k = some b) : Kept g b := by
  induction k generalizing g a t with
  | zero => obtain rfl := Option.some.inj h; exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨m, one, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨-, rfl⟩ := store_some.mp one
    have kept := ih h
    exact kept

theorem ldReps_kept {g b : VG.AArch64.State} {a : Addr} {t : VG.AArch64.VReg} {k : Nat} (h : ldReps g a t k = some b) : Kept g b := by
  induction k generalizing g a t with
  | zero => obtain rfl := Option.some.inj h; exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨x, -, h⟩ := Option.bind_eq_some_iff.mp h
    exact .trans (m := g.setV t _) ⟨rfl, rfl, rfl⟩ (ih h)

local macro "kept_rw" : tactic => `(tactic|
  first
    | rw [syms_write] | rw [syms_setV] | rw [syms_flagsAdd] | rw [syms_addWithCarry] | rw [syms_advance]
    | rw [rd_write] | rw [rd_setV] | rw [rd_flagsAdd] | rw [rd_addWithCarry] | rw [rd_advance]
    | rw [wr_write] | rw [wr_setV] | rw [wr_flagsAdd] | rw [wr_addWithCarry] | rw [wr_advance])

/-- Close `Kept s b` by rewriting. `rfl` or `simp` would make the
kernel compare the updated state with the original, unfolding its values. -/
local macro "kept_close" : tactic => `(tactic| (refine ⟨?_, ?_, ?_⟩ <;> (try split) <;> (try dsimp only) <;> repeat kept_rw))

theorem exec_kept {i : Instr} {s b : State} (h : exec i s = some b) : Kept s.vg b.vg := by
  cases i
  case vg j =>
    simp only [Rind.AArch64.exec, Option.map_eq_some_iff] at h
    obtain ⟨g, hg, rfl⟩ := h
    exact ⟨VG.AArch64.exec_syms hg, (VG.AArch64.exec_regions hg).1, (VG.AArch64.exec_regions hg).2.1⟩
  case ld1 | st1 | ld4r =>
    simp only [Rind.AArch64.exec, Option.map_eq_some_iff, Option.ite_none_right_eq_some] at h
    first
      | (obtain ⟨-, g, hg, rfl⟩ := h
         first
          | refine .trans (ldVecs_kept hg) ?_
          | refine .trans (stVecs_kept hg) ?_)
      | (obtain ⟨g, hg, rfl⟩ := h; refine .trans (ldReps_kept hg) ?_)
    all_goals cases ‹Bool› <;> exact ⟨rfl, rfl, rfl⟩
  case ldpW | ldpWPost =>
    simp only [Rind.AArch64.exec, loadPairW, guard] at h
    split at h
    · simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
      casesm* _ ∧ _, ∃ _, _
      subst_vars
      kept_close
    · simp only [failure] at h; cases h
  all_goals first
    | (simp only [Rind.AArch64.exec, Option.some.injEq] at h; subst h; kept_close)
    | (simp only [Rind.AArch64.exec, stD, ldD, ldQ, stQ, store_some,
          Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
          Option.ite_none_left_eq_some, Option.some.injEq] at h
       casesm* _ ∧ _, ∃ _, _
       subst_vars
       kept_close)

theorem stable (i : Instr) : Stable i := fun s b ok =>
  ⟨exec_kept ok, fun u => ⟨by rw [exec_feed, ok]; rfl, addrs_feed i s u⟩⟩

theorem count (i : Instr) : ∃ n, ∀ s, (addrs i s).length = n := by
  cases i
  case vg j => obtain ⟨n, h⟩ := Linked.count j; exact ⟨n, fun s => h s.vg⟩
  all_goals simp only [Rind.AArch64.addrs, List.length_cons, List.length_nil, List.length_map,
    List.length_range]; exact ⟨_, fun _ => rfl⟩

/-- VG's SP transfers alone assume an aligned SP rather than checking it. -/
def ready : VG.AArch64.Instr → Bool
  | .ldrSp .. | .strSp .. => false
  | _ => true

/-- Relocated pairs and alignment padding are placed separately (`Placed`). -/
def supportedWord : Instr → Bool
  | .adrOffset .. | .vg (.adrSym ..) | .vg (.align ..) => true
  | .vg j => covered j && decide (Legal j) && ready j
  | i => rindCovered i && decide (RindLegal i)

theorem supportedWord.known {i : Instr} (enc : i.encode ≠ none) (ok : supportedWord i) :
    Bounds.Known i ∧ Bounds.table i = none := by
  unfold supportedWord at ok
  split at ok
  · exact absurd rfl enc
  · exact absurd rfl enc
  · exact absurd rfl enc
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    refine ⟨.inl ok.1, ?_⟩
    have covered := ok.1.1
    rename_i j _ _
    cases j <;> first | rfl | cases covered
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    rename_i other
    cases i <;> first | exact ⟨ok, rfl⟩ | exact (other _ rfl).elim

theorem supported {is : List Instr} (h : is.all supportedWord) : Supported is := by
  intro i hi enc
  have ok := List.all_eq_true.mp h i hi
  refine ⟨?_, ?_, stable i, ?_, count i⟩
  · unfold supportedWord at ok
    split at ok
    · exact False.elim (enc rfl)
    · exact False.elim (enc rfl)
    · exact False.elim (enc rfl)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      exact (pilot _ ok.1.1 ok.1.2).2
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      exact rindPilot _ ok.1 ok.2
  · intro a
    cases i with
    | vg j => cases j <;> first | trivial | simp [supportedWord, ready] at ok
    | _ => trivial
  · have ⟨known, plain⟩ := supportedWord.known enc ok
    intro s b w a z code run trace
    exact Bounds.stays known plain code run trace

/-- Every block of `c` is supported. Calls, branches and loops are placed
by `Layout`; frames and indirect calls are outside RindIsa. -/
def supportedCode : Prog isa → Bool
  | .block is => is.all supportedWord
  | .seq a b | .ite _ a b => supportedCode a && supportedCode b
  | .loop a _ | .call _ a => supportedCode a
  | _ => false

end ArmPilot.Routine
