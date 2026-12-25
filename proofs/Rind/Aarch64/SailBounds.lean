module
public import ArmPilot.Pilot
public import ArmPilot.Trace
public import Trial.EndToEnd
public import Mathlib.Tactic.CasesM
import all ArmPilot.Rust
import all ArmPilot.Transfer
import all ArmPilot.Pair
import all ArmPilot.Bignum
import all ArmPilot.Frame
import Std.Tactic.BVDecide
@[expose] public section

/-! # Each instruction stays in the memory its state lists

`stays`, `table_stays`, `push_stays` and `pop_stays`: a step that our own models, RindIsa and VG's, allow
loads and stores only inside the regions a call names, by the sizes that Arm's text uses. `Sail.lean` and
`VgLinked.lean` carry it along a run, and `SailRun.lean` hands it to `Trial.onSail`. -/

open VG VG.AArch64
namespace Bounds

/-- The bytes of each access, and whether it stores, as `Trial.accesses` has it of Sail's forms. A
proof's own table: nobody has to trust it. -/
def vg : Instr → Nat × Bool
  | .ldr sz .. | .ldrTbl sz .. => (sz.bytes, false) | .str sz .. => (sz.bytes, true)
  | .ldrb .. => (1, false) | .strb .. => (1, true)
  | .ldp .. | .ldrSp .. | .pop .. => (8, false) | .stp .. | .strSp .. | .push .. => (8, true)
  | .ldrq .. | .ldpq .. | .ldrqTbl .. => (16, false) | .strq .. | .stpq .. => (16, true)
  | _ => (0, false)
def bytes : Rind.AArch64.Instr → Nat × Bool
  | .vg i => vg i
  | .ldrbSp .. | .ldrbReg .. | .ldrbPreDec .. => (1, false) | .strbPostInc .. | .st1B8Post .. => (1, true)
  | .ldrSSp .. | .ld1S .. | .ldrWPost .. | .ldpW .. | .ldpWPost .. | .ld4r .. => (4, false) | .stpW .. => (4, true)
  | .ldrQPost .. | .ldpQ .. | .ldpQPost .. => (16, false) | .stpQ .. | .strQRegShl .. | .strQPost .. | .stpQPost .. => (16, true)
  | .ldrFrame sz .. => (sz.bytes, false) | .strFrame sz .. => (sz.bytes, true)
  | .loadFp .. | .ldrPost .. | .ldrPre .. | .ldrReg .. | .ldur .. | .ldpFrame .. | .restoreFrame128 | .restoreFrame16 | .ldpSp ..
  | .restorePair .. | .ldrFp | .ldpPost .. | .ldpD .. | .ldpDPost .. | .ldrD .. | .ldrRegShl .. | .ld1D .. => (8, false)
  | .saveFp .. | .strPost .. | .stur .. | .stpBack .. | .stpPost .. | .stpZeros .. | .stpFrameAt .. | .saveFrame128 | .stpSp ..
  | .savePair .. | .stpFrame | .stpDPre .. | .stpZr .. | .stpD .. | .strReg .. | .strRegShl .. | .strZeroRegShl .. => (8, true)
  | .ld1 _ a .. | .ld2Post a .. => (a.esize / 8, false) | .st1 _ a .. => (a.esize / 8, true)
  | _ => (0, false)

/-! ## The models stay in the regions -/

def may (s : State) (stores : Bool) : List Region := if stores then s.wr else s.rd ++ s.wr

theorem part {rs : List Region} {a : Addr} {n k m : Nat} (h : InRegions rs a n) (le : k + m ≤ n) : InRegions rs (a + .ofNat 64 k) m := by
  obtain ⟨r, i, c⟩ := h
  refine ⟨r, i, ?_⟩
  unfold Region.Contains at *
  have : (a + .ofNat 64 k - r.base).toNat ≤ (a - r.base).toNat + k := by
    rw [show a + .ofNat 64 k - r.base = a - r.base + .ofNat 64 k by bv_omega, BitVec.toNat_add, BitVec.toNat_ofNat]
    exact Nat.le_trans (Nat.mod_le _ _) (Nat.add_le_add_left (Nat.mod_le _ _) _)
  omega

theorem elements_part {rs : List Region} {a x : Addr} {n e c : Nat} (h : InRegions rs a n) (le : e * c ≤ n) (m : x ∈ ArmPilot.elements a e c) :
    InRegions rs x e := by
  simp only [ArmPilot.elements, List.mem_map, List.mem_range] at m
  obtain ⟨i, lt, rfl⟩ := m
  exact part h (Nat.le_trans (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ lt) le)

theorem blocks {rs : List Region} {xs : List Addr} {x : Addr} {a : VArr} (h : ∀ p ∈ xs, InRegions rs p 16)
    (m : x ∈ xs.flatMap fun base => ArmPilot.elements base (a.esize / 8) (128 / a.esize)) : InRegions rs x (a.esize / 8) := by
  obtain ⟨p, i, m⟩ := List.mem_flatMap.mp m
  exact elements_part (h p i) (by cases a <;> decide) m

theorem next (a : Addr) (n j : Nat) : a + .ofNat 64 n + .ofNat 64 (n * j) = a + .ofNat 64 (n * (j + 1)) := by
  rw [Nat.mul_succ, Nat.add_comm, BitVec.ofNat_add, BitVec.add_assoc]

theorem ldVecs {k : Nat} {g u : State} {a : Addr} {t : VReg} (h : Rind.AArch64.ldVecs g a t k = some u) :
    ∀ j < k, InRegions (g.rd ++ g.wr) (a + .ofNat 64 (16 * j)) 16 := by
  induction k generalizing g a t with
  | zero => exact fun _ lt => absurd lt (Nat.not_lt_zero _)
  | succ k ih =>
    simp only [Rind.AArch64.ldVecs, State.load, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at h
    obtain ⟨_, ⟨here, -⟩, h⟩ := h
    intro j lt
    cases j with
    | zero => simpa using here
    | succ j => exact next a 16 j ▸ ih h j (by omega)

theorem stVecs {k : Nat} {g u : State} {a : Addr} {t : VReg} (h : Rind.AArch64.stVecs g a t k = some u) :
    ∀ j < k, InRegions g.wr (a + .ofNat 64 (16 * j)) 16 := by
  induction k generalizing g a t with
  | zero => exact fun _ lt => absurd lt (Nat.not_lt_zero _)
  | succ k ih =>
    simp only [Rind.AArch64.stVecs, State.store, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨_, ⟨here, rfl⟩, h⟩ := h
    intro j lt
    cases j with
    | zero => simpa using here
    | succ j => exact next a 16 j ▸ ih h j (by omega)

theorem ldReps {k : Nat} {g u : State} {a : Addr} {t : VReg} (h : Rind.AArch64.ldReps g a t k = some u) :
    ∀ j < k, InRegions (g.rd ++ g.wr) (a + .ofNat 64 (4 * j)) 4 := by
  induction k generalizing g a t with
  | zero => exact fun _ lt => absurd lt (Nat.not_lt_zero _)
  | succ k ih =>
    simp only [Rind.AArch64.ldReps, State.load, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at h
    obtain ⟨_, ⟨here, -⟩, h⟩ := h
    intro j lt
    cases j with
    | zero => simpa using here
    | succ j => exact next a 4 j ▸ ih h j (by omega)

local macro "region" h:ident : tactic => `(tactic| (
  simp only [State.load, State.store, State.write, State.setV, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    Option.ite_none_right_eq_some, Option.ite_none_left_eq_some, Option.some.injEq, guard, Option.bind_eq_bind,
    Option.pure_def, failure, Alternative.failure] at $h:ident
  (try casesm* _ ∧ _, ∃ _, _)
  subst_vars
  simp only [List.mem_cons, List.not_mem_nil, or_false, ite_true, Bool.false_eq_true, ite_false, forall_eq_or_imp, forall_eq]
  first | assumption | exact ⟨by assumption, by assumption⟩ | (refine ⟨?_, ?_⟩ <;> simp_all) | simp_all))

theorem back (a : BitVec 64) : a - 8 = a - 16 + 8 := by bv_omega

/-- A constant table that an instruction names, which VG's model keeps apart from the regions. -/
def table : Rind.AArch64.Instr → Option (String × List (BitVec 64))
  | .vg (.ldrqTbl _ _ _ name ws) | .vg (.ldrTbl _ _ _ _ name ws) => some (name, ws)
  | _ => .none

theorem vg_inside {i : Instr} {s t : State} (l : table (.vg i) = .none) (h : exec i s = some t) :
    ∀ x ∈ addrs i s, InRegions (may s (vg i).2) x (vg i).1 := by
  cases i <;> simp only [table, reduceCtorEq] at l <;> first
    | (intro x hx; simp only [addrs, List.not_mem_nil] at hx; done)
    | (simp only [exec, reduceCtorEq] at h; done)
    | (simp only [exec, addr] at h; simp only [addrs, vg, may]; region h)

open Rind.AArch64 in
/-- Every access an instruction makes, as Arm's machine logs it, is in a region of the call. -/
theorem inside {i : Rind.AArch64.Instr} {s t : Rind.AArch64.State} (l : table i = .none) (h : Rind.AArch64.exec i s = some t) :
    ∀ x ∈ ArmPilot.accesses i (Rind.AArch64.addrs i s), InRegions (may s.vg (bytes i).2) x (bytes i).1 := by
  cases i
  case vg i =>
    simp only [Rind.AArch64.exec, Option.map_eq_some_iff] at h
    obtain ⟨u, h, -⟩ := h
    exact vg_inside l h
  case ld1 =>
    simp only [Rind.AArch64.exec, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨-, _, h, -⟩ := h
    refine fun x m => blocks (fun p i => ?_) m
    obtain ⟨j, lt, rfl⟩ := List.mem_map.mp i
    exact ldVecs h j (List.mem_range.mp lt)
  case st1 =>
    simp only [Rind.AArch64.exec, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨-, _, h, -⟩ := h
    refine fun x m => blocks (fun p i => ?_) m
    obtain ⟨j, lt, rfl⟩ := List.mem_map.mp i
    exact stVecs h j (List.mem_range.mp lt)
  case ld2Post =>
    simp only [Rind.AArch64.exec, State.load, Option.map_eq_some_iff, Option.ite_none_right_eq_some] at h
    obtain ⟨_, ⟨h, -⟩, -⟩ := h
    refine fun x m => blocks (fun p i => ?_) m
    simp only [Rind.AArch64.addrs, List.mem_cons, List.not_mem_nil, or_false] at i
    rcases i with rfl | rfl
    · exact BitVec.add_zero (s.vg.gpr _) ▸ part (k := 0) (m := 16) h (by decide)
    · exact part (k := 16) h (by decide)
  case st1B8Post =>
    simp only [Rind.AArch64.exec, State.store, Option.map_eq_some_iff, Option.ite_none_right_eq_some] at h
    obtain ⟨_, ⟨h, -⟩, -⟩ := h
    intro x m
    simp only [ArmPilot.accesses, Rind.AArch64.addrs, List.flatMap_cons, List.flatMap_nil, List.append_nil] at m
    exact elements_part (e := 1) h (by decide) m
  case ld4r =>
    simp only [Rind.AArch64.exec, Option.map_eq_some_iff] at h
    obtain ⟨_, h, -⟩ := h
    intro x m
    obtain ⟨j, lt, rfl⟩ := List.mem_map.mp m
    exact ldReps h j (List.mem_range.mp lt)
  all_goals simp only [ArmPilot.accesses]
  all_goals first
    | (intro x hx; simp only [Rind.AArch64.addrs, List.not_mem_nil] at hx; done)
    | (simp only [Rind.AArch64.exec, loadPairW, stQ, ldQ, stD, ldD] at h; simp only [Rind.AArch64.addrs, bytes, may, back]; region h)

/-! ## The words ask for the same sizes -/

/-- What the pilot proves, for both kinds of instruction. -/
def Known : Rind.AArch64.Instr → Prop
  | .vg i => ArmPilot.covered i ∧ ArmPilot.Legal i ∨ (table (.vg i)).isSome ∧ ArmPilot.Legal i
  | i => ArmPilot.rindCovered i ∧ ArmPilot.RindLegal i

/-- The word of `i` is a form whose accesses have these sizes. -/
def Asks (i : Rind.AArch64.Instr) : Prop :=
  ∀ (w : BitVec 32) (f), i.encode = some [w.toNat] → ArmPilot.dispatch w = some f → Trial.accesses f = bytes i

theorem Asks.of {i : Rind.AArch64.Instr} {f : ArmPilot.Fields} (h : ArmPilot.RindDecodes i f) (e : Trial.accesses f = bytes i) : Asks i := by
  obtain ⟨w, enc, d⟩ := h
  intro w' f' enc' d'
  obtain rfl : w' = w := BitVec.eq_of_toNat_eq (by simpa using enc'.symm.trans enc)
  rw [← e, Option.some.inj (d'.symm.trans d)]

theorem Asks.vg {i : Instr} {f : ArmPilot.Fields} (h : ArmPilot.Decodes i f) (e : Trial.accesses f = Bounds.vg i) : Asks (.vg i) := .of h e

theorem ldrbReg_word (t n m : Reg) : ArmPilot.RindDecodes (.ldrbReg t n m) (.ldrbReg (ArmPilot.reg t) (ArmPilot.reg n) 0 3 (ArmPilot.reg m) 1 0) := by
  have := ArmPilot.reg_lt t
  have := ArmPilot.reg_lt n
  have := ArmPilot.reg_lt m
  simp only [ArmPilot.RindDecodes, Rind.AArch64.Instr.encode, Enc.rdnm, Option.some.injEq, List.cons.injEq, and_true]
  apply ArmPilot.pack
  · repeat' first | apply Nat.or_lt_two_pow | omega
  · simp only [BitVec.ofNat_or, BitVec.ofNat_mul, ArmPilot.gpr]
    simp [ArmPilot.dispatch, ArmPilot.ite_eq_iff, ArmPilot.reg]
    bv_decide

theorem vg_asks {i : Instr} (h : Known (.vg i)) (mem : (vg i).1 ≠ 0) : Asks (.vg i) := by
  have size : ∀ sz : Size, 1 <<< (if sz == .x then (3 : BitVec 2) else 2).toNat = sz.bytes := by rintro ⟨⟩ <;> rfl
  have l : ArmPilot.Legal i := by rcases h with h | h <;> exact h.2
  cases i <;> simp only [vg, ne_eq, not_true_eq_false] at mem
  case ldr sz t n off => exact .vg (ArmPilot.mem_words sz t n off l).1 (congrArg (·, false) (size sz))
  case str sz t n off => exact .vg (ArmPilot.mem_words sz t n off l).2 (congrArg (·, true) (size sz))
  case ldrTbl sz t n off _ _ => exact .vg (ArmPilot.mem_words sz t n off l).1 (congrArg (·, false) (size sz))
  case ldrqTbl t n off _ _ => exact .vg (ArmPilot.vector_words t n off l).1 rfl
  case ldrb t n off => exact .vg (ArmPilot.byte_words t n off l).1 rfl
  case strb t n off => exact .vg (ArmPilot.byte_words t n off l).2.1 rfl
  case ldp t u n off => exact .vg (ArmPilot.pair_words t u n off l.2).1 rfl
  case stp t u n off => exact .vg (ArmPilot.pair_words t u n off l).2.1 rfl
  case ldrSp t off => exact .vg (ArmPilot.sp_words t off l).1 rfl
  case strSp t off => exact .vg (ArmPilot.sp_words t off l).2 rfl
  case ldrq t n off => exact .vg (ArmPilot.vector_words t n off l).1 rfl
  case strq t n off => exact .vg (ArmPilot.vector_words t n off l).2.1 rfl
  case stpq t u n off => exact .vg (ArmPilot.quad_store_word t u n off l) rfl
  case push r => exact .vg (ArmPilot.push_word r) rfl
  case pop r => exact .vg (ArmPilot.pop_word r) rfl
  case ldpq => rcases h with h | h <;> exact absurd h.1 Bool.false_ne_true

theorem asks {i : Rind.AArch64.Instr} (h : Known i) (mem : (bytes i).1 ≠ 0) : Asks i := by
  cases i
  case vg i => exact vg_asks h mem
  all_goals simp only [bytes, ne_eq, not_true_eq_false] at mem
  all_goals have l := h.2
  case ldrbSp t k => exact .of (ArmPilot.ldrbSp_word t k) rfl
  case ldrbReg t n m => exact .of (ldrbReg_word t n m) rfl
  case ldrbPreDec t n => exact .of (ArmPilot.byte_words t n 0 (by decide)).2.2.1 rfl
  case strbPostInc t n => exact .of (ArmPilot.byte_words t n 0 (by decide)).2.2.2 rfl
  case ldrSSp t k => exact .of (ArmPilot.ldrSSp_word t k) rfl
  case ld1S t n i => exact .of (ArmPilot.ld1S_word t n i) rfl
  case ldrWPost t n => exact .of (ArmPilot.word_transfers t t n 0).1 rfl
  case ldpW t u n off => exact .of (ArmPilot.word_transfers t u n off).2.1 rfl
  case ldpWPost t u n => exact .of (ArmPilot.word_transfers t u n 0).2.2.1 rfl
  case stpW t u n off => exact .of (ArmPilot.word_transfers t u n off).2.2.2 rfl
  case ldrQPost t n imm => exact .of ((ArmPilot.vector_words t n 0 (by decide)).2.2.2 imm).1 rfl
  case strQPost t n imm => exact .of ((ArmPilot.vector_words t n 0 (by decide)).2.2.2 imm).2 rfl
  case ldrD t n => exact .of (ArmPilot.vector_words t n 0 (by decide)).2.2.1 rfl
  case ldpQ t u n off => exact .of (ArmPilot.quad_words t u n off l.2).1 rfl
  case ldpQPost t u n off => exact .of ((ArmPilot.quad_words t u n off (by have := l.2; omega)).2 off rfl).1 rfl
  case stpQPost t u n off => exact .of ((ArmPilot.quad_words t u n off (by have := l; simp only [ArmPilot.RindLegal] at this; omega)).2 off rfl).2 rfl
  case stpQ t u n k =>
    have b : 16 * k.val % 16 = 0 ∧ 16 * k.val ≤ 1008 := by omega
    obtain ⟨w, enc, d⟩ := ArmPilot.quad_store_word t u n (16 * k.val) b
    refine .of ⟨w, .trans ?_ enc, d⟩ rfl
    simp only [Instr.encode, ite_eq_left b, Rind.AArch64.Instr.encode, Rind.AArch64.Instr.encode.qpair, Nat.shiftLeft_eq,
      ite_eq_left (show (↑(16 * k.val : Nat) : Int) % 16 = 0 ∧ -1024 ≤ (↑(16 * k.val : Nat) : Int) ∧ (↑(16 * k.val : Nat) : Int) < 1024 by omega),
      show (((↑(16 * k.val : Nat) : Int) / 16) % 128).toNat = 16 * k.val / 16 by omega]
  case strQRegShl t n m => exact .of (ArmPilot.strQReg_word t n m) rfl
  case ldrFrame sz t b off => exact .of (ArmPilot.frame_singles sz t b off).1 (by cases sz <;> rfl)
  case strFrame sz t b off => exact .of (ArmPilot.frame_singles sz t b off).2 (by cases sz <;> rfl)
  case ldpFrame t u b off => exact .of (ArmPilot.frame_pairs t u b off).1 rfl
  case stpFrameAt t u b off => exact .of (ArmPilot.frame_pairs t u b off).2 rfl
  case ldpSp t u off =>
    obtain ⟨w, enc, d⟩ := (ArmPilot.frame_pairs t u .sp off).1
    refine .of ⟨w, .trans ?_ enc, d⟩ rfl
    simp only [Rind.AArch64.Instr.encode, Rind.AArch64.FrameBase.index, show 0xA94003E0 = (0xA9400000 ||| (31 : Nat) <<< 5) by decide]
    ac_rfl
  case stpSp t u off =>
    obtain ⟨w, enc, d⟩ := (ArmPilot.frame_pairs t u .sp off).2
    refine .of ⟨w, .trans ?_ enc, d⟩ rfl
    simp only [Rind.AArch64.Instr.encode, Rind.AArch64.FrameBase.index, show 0xA90003E0 = (0xA9000000 ||| (31 : Nat) <<< 5) by decide]
    ac_rfl
  case loadFp k => exact .of (ArmPilot.mont_frame 0 k).2 rfl
  case saveFp k => exact .of (ArmPilot.mont_frame k 0).1 rfl
  case ldrPost t n k => exact .of (ArmPilot.mont_transfers t t n .sp k 0 0).1 rfl
  case stpBack t u n k => exact .of (ArmPilot.mont_transfers t u n .sp 0 k 0).2.1 rfl
  case stpZeros b off => exact .of (ArmPilot.mont_transfers .x0 .x0 .x0 b 0 0 off).2.2 rfl
  case ldrPre t n k => exact .of (ArmPilot.mont_new_words t t t n t 0 k 0 0).2.2.1 rfl
  case strPost t n k => exact .of (ArmPilot.mont_new_words t t t n t 0 k 0 0).2.2.2.1 rfl
  case ldur t n k => exact .of (ArmPilot.mont_new_words t t t n t 0 0 k 0).2.2.2.2.1 rfl
  case stur t n k => cases t with
    | none => exact .of (ArmPilot.sturZero_word n k) rfl
    | some t => exact .of (ArmPilot.mont_new_words t t t n t 0 0 k 0).2.2.2.2.2.1 rfl
  case stpPost t u n off => exact .of (ArmPilot.mont_new_words t t t n u 0 0 0 off).2.2.2.2.2.2 rfl
  case ldrReg t b m => exact .of (ArmPilot.direct_register_word t b m) rfl
  case ldrRegShl t n m => exact .of (ArmPilot.register_words t n m).1 rfl
  case strRegShl t n m => exact .of (ArmPilot.register_words t n m).2.1 rfl
  case strReg t n m => exact .of (ArmPilot.register_words t n m).2.2 rfl
  case strZeroRegShl n m => exact .of (ArmPilot.montgomery_words n n m).2.2 rfl
  case saveFrame128 => exact .of ⟨0xa9b87bfd, rfl, rfl⟩ rfl
  case restoreFrame128 => exact .of ⟨0xa8c87bfd, rfl, rfl⟩ rfl
  case restoreFrame16 => exact .of ⟨0xa8c17bfd, rfl, rfl⟩ rfl
  case ldrFp => exact .of ⟨0xf84107fd, rfl, rfl⟩ rfl
  case stpFrame => exact .of ArmPilot.frame_word rfl
  case savePair t u => exact .of (ArmPilot.writeback_words t u).1 rfl
  case restorePair t u => exact .of (ArmPilot.writeback_words t u).2 rfl
  case ldpPost t u n off => exact .of (ArmPilot.pair_words t u n off (by have := l.2.2.2; omega)).2.2.1 rfl
  case stpZr t off => exact .of (ArmPilot.pair_words t t t off (by have := l; simp only [ArmPilot.RindLegal] at this; omega)).2.2.2 rfl
  case ldpD t u off => exact .of (ArmPilot.double_words t u off (by have := l.2.2; omega)).1 rfl
  case stpD t u off => exact .of (ArmPilot.double_words t u off (by have := l.2; omega)).2.1 rfl
  case ldpDPost t u off => exact .of (ArmPilot.double_words t u off (by have := l.2.2; omega)).2.2.1 rfl
  case stpDPre t u off => exact .of (ArmPilot.double_words t u off (by have := l.2.2; omega)).2.2.2 rfl
  case ld1D t n post =>
    have := ArmPilot.structure_words t n .d2
    cases post
    · exact .of this.1 rfl
    · exact .of this.2.1 rfl
  case st1B8Post t n => exact .of (ArmPilot.structure_words t n .d2).2.2.1 rfl
  case ld2Post a t n => exact .of (ArmPilot.structure_words t n a).2.2.2.1 (by cases a <;> rfl)
  case ld4r t n post =>
    have := (ArmPilot.structure_words t n .d2).2.2.2.2
    cases post
    · exact .of this.1 rfl
    · exact .of this.2 rfl
  case ld1 k a t n post =>
    obtain ⟨op, h, lt⟩ : ∃ op, Rind.AArch64.ldstOpcode k = some op ∧ op < 2 ^ 4 := by
      have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by have := l; simp only [ArmPilot.RindLegal] at this; omega
      rcases this with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, by decide⟩
    have := ArmPilot.block_words t n a k op h lt
    cases post
    · exact .of this.1 (by cases a <;> rfl)
    · exact .of this.2.1 (by cases a <;> rfl)
  case st1 k a t n post =>
    obtain ⟨op, h, lt⟩ : ∃ op, Rind.AArch64.ldstOpcode k = some op ∧ op < 2 ^ 4 := by
      have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by have := l; simp only [ArmPilot.RindLegal] at this; omega
      rcases this with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, by decide⟩
    have := ArmPilot.block_words t n a k op h lt
    cases post
    · exact .of this.2.2.1 (by cases a <;> rfl)
    · exact .of this.2.2.2 (by cases a <;> rfl)

/-! ## So each step stays -/

/-- One byte of the regions `rs`: what a run's `loads` and `stores` are, taken from a model's state. -/
abbrev In (rs : List Region) (p : BitVec 64) : Prop := InRegions rs p 1

theorem none {i : Rind.AArch64.Instr} (h : Known i) (s : Rind.AArch64.State) (e : (bytes i).1 = 0) : ArmPilot.accesses i (Rind.AArch64.addrs i s) = [] := by
  cases i
  case vg i => cases i <;> first | rfl | (rcases h with h | h <;> cases h.1; done) | (simp only [bytes, vg, Size.bytes] at e; (try split at e) <;> cases e)
  case ld1 a _ _ _ | st1 a _ _ _ | ld2Post a _ _ => cases a <;> cases e
  all_goals first | rfl | (simp only [bytes, Size.bytes] at e; (try split at e) <;> cases e)

variable {a b : ArmPilot.Machine} {w : BitVec 32}

/-- A step of the pilot's stays in the regions that the model let it use. -/
theorem stays {i : Rind.AArch64.Instr} {s t : Rind.AArch64.State} (h : Known i) (l : table i = .none) (enc : i.encode = some [w.toNat])
    (ok : Rind.AArch64.exec i s = some t) (trace : b.trace = a.trace ++ ArmPilot.accesses i (Rind.AArch64.addrs i s)) :
    Trial.Stays (In (s.vg.rd ++ s.vg.wr)) (In s.vg.wr) w a b := by
  intro f d x m
  rw [trace, List.drop_left] at m
  by_cases e : (bytes i).1 = 0
  · simp only [none h s e, List.not_mem_nil] at m
  · rw [asks h e w f enc d]
    intro j lt
    have := part (k := j) (m := 1) (inside l ok x m) lt
    revert this
    cases (bytes i).2 <;> exact id

/-- A step that logs nothing stays: every other form, a branch, and the frame forms with no access. -/
theorem quiet {loads stores : BitVec 64 → Prop} (trace : b.trace = a.trace) : Trial.Stays loads stores w a b := by
  intro f _ x m
  simp only [trace, List.drop_length, List.not_mem_nil] at m

/-- Neither word of an address load loads or stores. -/
theorem address_quiet {d : Reg} {p : BitVec 64} {hi lo : BitVec 32} {a b c : ArmPilot.Machine} (words : ArmPilot.AddressWords d a.pc p hi lo)
    (first : ArmPilot.step ArmPilot.execute hi a = some b) (trace : c.trace = a.trace) {loads stores : BitVec 64 → Prop} :
    Trial.Stays loads stores hi a b ∧ Trial.Stays loads stores lo b c :=
  have same := words.silent first
  ⟨quiet same, quiet (trace.trans same.symm)⟩

/-- A load from a constant table stays in that table. -/
theorem table_stays {i : Instr} {s t : State} {name : String} {ws : List (BitVec 64)} (l : ArmPilot.Legal i) (named : table (.vg i) = some (name, ws))
    (enc : i.encode = some [w.toNat]) (ok : exec i s = some t) (trace : b.trace = a.trace ++ (addrs i s).map (s.syms name + ·)) {stores : BitVec 64 → Prop} :
    Trial.Stays (In [⟨s.syms name, 8 * ws.length⟩]) stores w a b := by
  intro f d x m
  rw [trace, List.drop_left] at m
  have ask := vg_asks (.inr ⟨by rw [named]; rfl, l⟩)
  cases i <;> simp only [table, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at named
  all_goals
    obtain ⟨rfl, rfl⟩ := named
    simp only [addrs, List.map_cons, List.map_nil, List.mem_singleton] at m
    subst m
    simp only [exec, Option.ite_none_right_eq_some] at ok
    obtain ⟨⟨-, al, lt, within⟩, -⟩ := ok
  case ldrTbl sz _ _ off _ _ =>
    rw [ask (by cases sz <;> exact Nat.succ_ne_zero _) w f enc d]
    refine fun j lt' => part (k := j) (m := 1) (n := sz.bytes) ⟨_, List.mem_singleton_self _, ?_⟩ lt'
    simp only [Region.Contains, show ∀ x y : BitVec 64, x + y - x = y by intro x y; bv_omega, BitVec.toNat_ofNat]
    refine Nat.le_trans (Nat.add_le_add_right (Nat.mod_le _ _) _) ?_
    cases sz <;> simp only [Size.bytes] at * <;> omega
  case ldrqTbl off _ _ =>
    rw [ask (Nat.succ_ne_zero _) w f enc d]
    refine fun j lt' => part (k := j) (m := 1) (n := 16) ⟨_, List.mem_singleton_self _, ?_⟩ lt'
    simp only [Region.Contains, show ∀ x y : BitVec 64, x + y - x = y by intro x y; bv_omega, BitVec.toNat_ofNat]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.mod_le _ _) _) (by omega)

/-- A push stores into the frame that it adds to the writable regions. -/
theorem push_stays {i : Instr} {s t : State} (enc : i.encode = some [w.toNat]) (ok : push i s = some t)
    (trace : b.trace = a.trace ++ addrs i s) {loads : BitVec 64 → Prop} : Trial.Stays loads (In t.wr) w a b := by
  cases i <;> simp only [push, reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at ok
  case alloc => exact quiet (by simpa only [addrs, List.append_nil] using trace)
  case push r =>
    obtain ⟨-, rfl⟩ := ok
    intro f d x m
    rw [trace, List.drop_left] at m
    obtain rfl := List.mem_singleton.mp m
    rw [(show Asks (.vg (.push r)) from Asks.vg (ArmPilot.push_word r) rfl) w f enc d]
    exact fun j lt => part (k := j) (m := 1) (n := 8) ⟨_, List.mem_cons_self, by simp [Region.Contains]⟩ lt

/-- A pop loads from the frame, the first of the writable regions. -/
theorem pop_stays {i : Instr} {saved s t : State} (enc : i.encode = some [w.toNat]) (ok : pop i saved s = some t)
    (trace : b.trace = a.trace ++ addrs i s) {stores : BitVec 64 → Prop} : Trial.Stays (In s.wr) stores w a b := by
  cases i <;> simp only [pop, reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at ok
  case free => exact quiet (by simpa only [addrs, List.append_nil] using trace)
  case pop r =>
    obtain ⟨⟨sp, wr, head⟩, -⟩ := ok
    intro f d x m
    rw [trace, List.drop_left] at m
    obtain rfl := List.mem_singleton.mp m
    rw [(show Asks (.vg (.pop r)) from Asks.vg (ArmPilot.pop_word r) rfl) w f enc d]
    exact fun j lt => part (k := j) (m := 1) (n := 8)
      ⟨_, wr ▸ List.mem_of_head? head, by simp [Region.Contains, sp]⟩ lt

end Bounds
