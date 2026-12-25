module
public import Rind.X86_64.Sha1Ssse3Loop
public import Rind.X86_64.Sha1Proof
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.X86_64.Frame
@[expose] public section

/-! # The entry and exit of aws-lc's `sha1_block_data_order_ssse3` -/

namespace rind.x86_64.sha1ssse3

open VG.X86_64 hiding word pushed
open VG Rind.X86_64.Sha1Ssse3 rind.x86_64.asm rind.x86_64.asm.stack
open rind.spec (words blocks)
open rind.spec.holSha1 (block block_words)
open rind.x86_64.sha1 (word at4 slots stateAt digest digest_keep memoryBytes_keep memoryBytes_add spilled spills
  pushed within neg_disp)

/-! ## The stack -/

/-- The five pushes, the 64 bytes below them, and up to 63 more to align the slots. -/
def room := 40 + 64 + 63

/-- The slots' address, given the caller's `rsp`. -/
def bottom (sp : Addr) : Addr := (sp - 40 + BitVec.ofInt 64 (-64)) &&& (-64 : BitVec 32).signExtend 64

/-- What the routine claims: the slots and the saved registers. -/
def claim (sp : Addr) : Region := ⟨bottom sp, sp.toNat - (bottom sp).toNat⟩

/-- The most stack it can claim. -/
def below (sp : Addr) : Region := ⟨sp - BitVec.ofNat 64 room, room⟩

variable {M : List (BitVec 32)} {s u w : S} {sp : Addr} {rest : List Region}

theorem bottom_range (h : room ≤ sp.toNat) :
    (bottom sp).toNat + 104 ≤ sp.toNat ∧ sp.toNat ≤ (bottom sp).toNat + room ∧
      (bottom sp).toNat ≤ (sp - 40 + BitVec.ofInt 64 (-64)).toNat ∧ (bottom sp).toNat % 16 = 0 := by
  obtain ⟨le, diff, al⟩ := round_down (sp - 40 + BitVec.ofInt 64 (-64))
  have e : (sp - 40 + BitVec.ofInt 64 (-64)).toNat + 104 = sp.toNat := by
    rw [show BitVec.ofInt 64 (-64) = -(64 : BitVec 64) by decide]
    unfold room at h
    bv_omega
  unfold bottom room
  exact ⟨by omega, by omega, le, al⟩

theorem claim_sub (h : room ≤ sp.toNat) : Region.Sub (claim sp) (below sp) := by
  have := bottom_range h
  intro a ha
  simp only [claim, below, Region.Contains, room] at *
  bv_omega

theorem slots_sub (h : room ≤ sp.toNat) : Region.Sub (slots (bottom sp)) (below sp) := fun a ha =>
  claim_sub h a (by
    have := bottom_range h
    simp only [Region.Contains, slots, claim] at ha ⊢; omega)

theorem saved_at (h : room ≤ sp.toNat) {k : Nat} (hk : k ≤ 40) :
    (sp - BitVec.ofNat 64 k).toNat = sp.toNat - k := by
  unfold room at h
  have e : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, e]; omega), e]

theorem in_claim (h : room ≤ sp.toNat) {k n : Nat} (hk : n ≤ k ∧ k ≤ 40) :
    (claim sp).Contains (sp - BitVec.ofNat 64 k) n := by
  obtain ⟨a, -, -, -⟩ := bottom_range h
  have e := saved_at h hk.2
  simp only [claim, Region.Contains]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, e]; omega), e]
  omega

theorem pushed_frame (h : room ≤ (s.vg.gpr .rsp).toNat) :
    VG.Frame [claim (s.vg.gpr .rsp)] s.vg.mem (pushed s) := by
  unfold pushed spills
  simp only [List.foldl_cons, List.foldl_nil]
  iterate 5 refine VG.Frame.writeW ?_ (List.mem_singleton_self _) _ (in_claim h (by decide))
  exact .refl _ _

/-- What the epilogue reads back. -/
def Saved (s : S) (m : Mem) : Prop :=
  ∀ k ∈ spills, m.readW (s.vg.gpr .rsp - BitVec.ofNat 64 k) 64 = s.vg.gpr (spilled k)

theorem pushed_saved (s : S) : Saved s (pushed s) := by
  intro k hk
  simp only [spills, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := no_recover (unfold Apart; bv_omega)) only [pushed, spills, List.foldl_cons, List.foldl_nil,
      spilled, BitVec.ofNat_eq_ofNat, readW_writeW_self, readW_writeW_sep]

theorem Saved.keep {m m' : Mem} (h : Saved s m) (hs : room ≤ (s.vg.gpr .rsp).toNat)
    (sep : (stateAt (s.vg.gpr .rdi)).Disjoint (below (s.vg.gpr .rsp)))
    (hf : VG.Frame [stateAt (s.vg.gpr .rdi), slots (bottom (s.vg.gpr .rsp))] m m') : Saved s m' := by
  have range := bottom_range hs
  intro k hk
  have b : 8 ≤ k ∧ k ≤ 40 := by simp only [spills, List.mem_cons, List.not_mem_nil, or_false] at hk; omega
  have hb := in_claim hs b
  refine (hf.readW (r := ⟨s.vg.gpr .rsp - BitVec.ofNat 64 k, 8⟩) (by simp [Region.Contains]) ?_ (by decide)).trans
    (h k hk)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  constructor
  · intro x hx hy
    refine sep x hy (claim_sub hs x ?_)
    simp only [Region.Contains, claim] at hx hb ⊢
    bv_omega
  · intro x hx hy
    simp only [Region.Contains, slots] at hx hy
    bv_omega

/-! ## Entry -/

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

/-- The registers are pushed, `r11` holds the caller's `rsp` and the slots are claimed. -/
structure Framed (s u : S) (rest : List Region) : Prop where
  sp : u.vg.gpr .rsp = bottom (s.vg.gpr .rsp)
  top : u.vg.gpr .r11 = s.vg.gpr .rsp
  regs : ∀ r ∉ [Reg.rsp, .r11], u.vg.gpr r = s.vg.gpr r
  mem : u.vg.mem = pushed s
  wr : u.vg.wr = claim (s.vg.gpr .rsp) :: rest
  other : (u.vg.rd, u.lo, upper u.vg, u.k, u.vg.syms) = (s.vg.rd, s.lo, upper s.vg, s.k, s.vg.syms)

/-- After the pushes. -/
structure Stored (s u : S) (rest : List Region) : Prop where
  sp : u.vg.gpr .rsp = s.vg.gpr .rsp - 40
  top : u.vg.gpr .r11 = s.vg.gpr .rsp
  regs : ∀ r ∉ [Reg.rsp, .r11], u.vg.gpr r = s.vg.gpr r
  mem : u.vg.mem = pushed s
  wr : u.vg.wr = ⟨s.vg.gpr .rsp - 40, 40⟩ :: rest
  other : (u.vg.rd, u.lo, upper u.vg, u.k, u.vg.syms) = (s.vg.rd, s.lo, upper s.vg, s.k, s.vg.syms)

def pushes : List Ins := saveFrame.take 6

theorem pushes_run (hw : s.vg.wr = ⟨s.vg.gpr .rsp, 0⟩ :: rest) (hl : s.lo.toNat + room ≤ (s.vg.gpr .rsp).toNat) :
    ∃ u, Runs pushes s u ∧ Stored s u rest := by
  unfold room at hl
  apply runs_of_eq
  · rw [execBlock_acc]
    rw [show pushes = [.vg (.mov .r11 (.reg .rsp)), .push .rbx, .push .rbp, .push .r12, .push .r13, .push .r14]
      from rfl, execAcc_cons, Rind.X86_64.exec, VG.X86_64.exec]
    simp only [readSrc, Option.map_some, Option.bind_some]
    rw [execAcc_cons, push_of (rest := rest) (n := 0), execAcc_cons, push_of (rest := rest) (n := 8),
      execAcc_cons, push_of (rest := rest) (n := 16), execAcc_cons, push_of (rest := rest) (n := 24),
      execAcc_cons, push_of (rest := rest) (n := 32)]
    · rfl
    all_goals
      simp -implicitDefEqProofs only [gpr_setMem, wr_setMem, gpr_grow, wr_grow, gpr_setReg,
        wr_setReg, hw, reduceCtorEq, ↓reduceIte, Nat.reduceAdd, BitVec.sub_sub, ne_eq, not_false_eq_true]
    all_goals bv_omega
  · constructor <;> first
      | rfl
      | (intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
         simp only [gpr_setMem, gpr_grow, gpr_setReg, hr, ↓reduceIte])
      | (simp -implicitDefEqProofs only [gpr_setMem, mem_setMem, wr_setMem, gpr_grow, mem_grow, wr_grow,
          gpr_setReg, mem_setReg, reduceCtorEq, ↓reduceIte, pushed, spills, spilled, List.foldl_cons,
          List.foldl_nil, BitVec.sub_sub]; rfl)

local macro "reserve_simp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp -implicitDefEqProofs only [$xs,*, execAcc_cons, execAcc_nil, Rind.X86_64.exec, VG.X86_64.exec, execAlu,
    readSrc, Option.bind_some, Option.map_some, State.ea, m, gpr_setReg, gpr_setFlags,
    gpr_arithFlags, mem_setReg, mem_setFlags, wr_setReg, wr_setFlags, rd_setReg,
    rd_setFlags, gpr_grow, wr_grow, mem_grow, rd_grow, reduceCtorEq, and_self, or_true, true_or,
    ↓reduceIte])

theorem reserve_run (h : Stored s u rest) (hl : s.lo.toNat + room ≤ (s.vg.gpr .rsp).toNat) :
    ∃ v, Runs [.leaRsp (m .rsp (-64)), .aluRsp .and (-64)] u v ∧ Framed s v rest := by
  obtain ⟨size, top, le, -⟩ := bottom_range (sp := s.vg.gpr .rsp) (by omega)
  have other := h.other
  simp only [Prod.mk.injEq] at other
  obtain ⟨rd, lo, up, k, syms⟩ := other
  unfold room at hl top
  have e' : (s.vg.gpr .rsp - 40 + BitVec.ofInt 64 (-64)).toNat + 64 = (s.vg.gpr .rsp - 40).toNat := by
    rw [show BitVec.ofInt 64 (-64) = -(64 : BitVec 64) by decide]; bv_omega
  have e : (s.vg.gpr .rsp - 40).toNat + 40 = (s.vg.gpr .rsp).toNat := by bv_omega
  have len : 40 + 64 + ((s.vg.gpr .rsp - 40 + BitVec.ofInt 64 (-64)).toNat - (bottom (s.vg.gpr .rsp)).toNat) =
      (s.vg.gpr .rsp).toNat - (bottom (s.vg.gpr .rsp)).toNat := by omega
  have fold : (s.vg.gpr .rsp - 40 + BitVec.ofInt 64 (-64)) &&& (-64 : BitVec 32).signExtend 64 =
    bottom (s.vg.gpr .rsp) := rfl
  apply runs_of_eq
  · rw [execBlock_acc]
    reserve_simp [h.sp]
    rw [moveSp_down (n := 40) (rest := rest)]
    · reserve_simp [h.sp]
      rw [moveSp_down (n := 40 + 64) (rest := rest)]
      · reserve_simp [h.sp]
        rfl
      · reserve_simp [h.sp]
        rw [show (s.vg.gpr .rsp - 40).toNat - (s.vg.gpr .rsp - 40 + BitVec.ofInt 64 (-64)).toNat = 64 by omega]
      · reserve_simp [h.sp, lo]
        exact ⟨by rw [fold]; omega, le⟩
    · reserve_simp [h.sp, h.wr]
    · reserve_simp [h.sp, lo]
      omega
  · constructor
    · reserve_simp [h.sp, fold]
    · reserve_simp [h.top]
    · intro r hr
      have := h.regs r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      reserve_simp [hr, this]
    · exact h.mem
    · reserve_simp [h.sp, fold, len, claim]
    · exact h.other

/-- The registers `main` starts from, the first block not yet loaded. -/
structure Set (s u : S) : Prop where
  a : word u .rax = (digest s.vg.mem (s.vg.gpr .rdi))[0]!
  b : word u .rbx = (digest s.vg.mem (s.vg.gpr .rdi))[1]!
  c : word u .rcx = (digest s.vg.mem (s.vg.gpr .rdi))[2]!
  d : word u .rdx = (digest s.vg.mem (s.vg.gpr .rdi))[3]!
  e : word u .rbp = (digest s.vg.mem (s.vg.gpr .rdi))[4]!
  t : word u .rsi = (digest s.vg.mem (s.vg.gpr .rdi))[1]! &&&
    ((digest s.vg.mem (s.vg.gpr .rdi))[2]! ^^^ (digest s.vg.mem (s.vg.gpr .rdi))[3]!)
  state : u.vg.gpr .r8 = s.vg.gpr .rdi
  next : u.vg.gpr .r9 = s.vg.gpr .rsi
  limit : u.vg.gpr .r10 = s.vg.gpr .rdx <<< 6 + s.vg.gpr .rsi
  table : u.vg.gpr .r14 = s.vg.syms tableName + BitVec.ofNat 64 64
  regs : ∀ r ∈ [Reg.rsp, .r11, .r15], u.vg.gpr r = s.vg.gpr r
  other : (u.vg.mem, u.vg.rd, u.vg.wr, u.lo, upper u.vg, u.k, u.vg.syms) =
    (s.vg.mem, s.vg.rd, s.vg.wr, s.lo, upper s.vg, s.k, s.vg.syms)

theorem digest_get (g : Mem) (a : Addr) {j : Nat} (h : j < 5) : (digest g a)[j]! = g.readW (at4 a j) 32 := by
  interval_cases j <;> rfl

theorem setup_run (h : ∃ r ∈ s.vg.wr, r.Contains (s.vg.gpr .rdi) 20) : ∃ u, Runs setup s u ∧ Set s u := by
  obtain ⟨r, hr, hc⟩ := h
  have read : ∀ j < 5, InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rdi + BitVec.ofNat 64 (4 * j)) 4 :=
    fun j hj => sha1.readable ⟨r, hr, within (n := 5) hc hj⟩
  have dig := fun {j} hj => digest_get s.vg.mem (s.vg.gpr .rdi) (j := j) hj
  apply runs_of_eq
  · rw [execBlock_acc]
    simp (disch := no_recover first
      | decide
      | ((try simp only [rd_setReg, wr_setReg, rd_arithFlags, wr_arithFlags, rd_setFlags, wr_setFlags]); apply read;
          decide)) only
      [setup, ready, load, v, mov, alu, m, List.cons_append, List.nil_append, execAcc_cons, execAcc_nil,
       Rind.X86_64.exec, VG.X86_64.exec, readSrc, readSrc32, execAlu, execAlu32, execShift,
       show (1 ≤ 6 ∧ 6 ≤ 63) = True from by decide, State.ea, State.setReg32,
       load32_of, Option.map_some,
       Option.bind_some, gpr_setReg, gpr_arithFlags, gpr_setFlags, mem_setReg, mem_arithFlags, mem_setFlags,
       BitVec.ofInt_natCast, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ,
       low_extend, reduceCtorEq, ↓reduceIte]
    rfl
  · constructor
    all_goals first
      | rfl
      | (intro r hr
         simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
         rcases hr with rfl | rfl | rfl <;> rfl)
      | (rw [dig (by decide)]; exact low_extend _)
      | (rw [dig (by decide), dig (by decide), dig (by decide)]
         simp only [word, gpr_setReg, gpr_arithFlags, gpr_setFlags, low_extend, reduceCtorEq, ↓reduceIte]
         rfl)

/-! ## Exit -/

def restore : List Ins :=
  [.vg (.mov .r14 (.mem (m .r11 (-40)))), .vg (.mov .r13 (.mem (m .r11 (-32)))),
   .vg (.mov .r12 (.mem (m .r11 (-24)))), .vg (.mov .rbp (.mem (m .r11 (-16)))),
   .vg (.mov .rbx (.mem (m .r11 (-8)))), .leaRsp (m .r11 0)]

/-- The caller's registers and stack are back. -/
structure Exited (s u w : S) (rest : List Region) : Prop where
  saved : ∀ r ∈ calleeSaved, w.vg.gpr r = s.vg.gpr r
  mem : VG.Frame [claim (s.vg.gpr .rsp)] u.vg.mem w.vg.mem
  other : (w.vg.wr, w.vg.rd, upper w.vg, w.k) = (⟨s.vg.gpr .rsp, 0⟩ :: rest, u.vg.rd, upper u.vg, u.k)

theorem exit_run (sp : u.vg.gpr .rsp = bottom (s.vg.gpr .rsp)) (top : u.vg.gpr .r11 = s.vg.gpr .rsp)
    (r15 : u.vg.gpr .r15 = s.vg.gpr .r15) (wr : u.vg.wr = claim (s.vg.gpr .rsp) :: rest)
    (hs : room ≤ (s.vg.gpr .rsp).toNat) (h : Saved s u.vg.mem) :
    ∃ w, Runs restore u w ∧ Exited s u w rest := by
  have regs (k : Nat) (hk : 8 ≤ k ∧ k ≤ 40) :
      InRegions (u.vg.rd ++ u.vg.wr) (s.vg.gpr .rsp - BitVec.ofNat 64 k) 8 := by
    rw [wr]
    exact ⟨_, List.mem_append_right _ List.mem_cons_self, in_claim hs hk⟩
  have size := (bottom_range hs).1
  unfold Saved at h
  apply runs_of_eq
  · rw [execBlock_acc]
    simp -implicitDefEqProofs (disch := no_recover first | assumption | decide |
      ((try simp only [rd_setReg, wr_setReg]); apply regs; decide)) only
      [restore, execAcc_cons, execAcc_nil, Rind.X86_64.exec, VG.X86_64.exec,
       readSrc, State.ea, m, top, h, gpr_setReg, mem_setReg, load64_of, Option.bind_some,
       Option.map_some, show BitVec.ofInt 64 0 = 0 from rfl, add_zero',
       show ∀ a, a + BitVec.ofInt 64 (-40) = a - BitVec.ofNat 64 40 from fun a => neg_disp a 40,
       show ∀ a, a + BitVec.ofInt 64 (-32) = a - BitVec.ofNat 64 32 from fun a => neg_disp a 32,
       show ∀ a, a + BitVec.ofInt 64 (-24) = a - BitVec.ofNat 64 24 from fun a => neg_disp a 24,
       show ∀ a, a + BitVec.ofInt 64 (-16) = a - BitVec.ofNat 64 16 from fun a => neg_disp a 16,
       show ∀ a, a + BitVec.ofInt 64 (-8) = a - BitVec.ofNat 64 8 from fun a => neg_disp a 8,
       reduceCtorEq, ↓reduceIte]
    rw [moveSp_up _ (s.vg.gpr .rsp) (bottom (s.vg.gpr .rsp)) (k := 0) (rest := rest)]
    · rfl
    · simp only [wr_setReg, wr, claim, Nat.zero_add]
    · exact sp
    · omega
  · refine ⟨?_, lose_frame _ _ _ _, rfl⟩
    intro r hr
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact r15

end rind.x86_64.sha1ssse3
