module
public import Rind.X86_64.Ssse3Ct
import Rind.Asm
@[expose] public section

/-!
# The four vpaes cipher entries

Each call of a round kernel reloads the public round count. The schedule
is read-only. Neither an output store nor the return slot can change the
count. To use the memory-oblivious taint check, insert a redundant MOV
of that value after each load. The simulation below preserves the entire
state and the trace, including the original load's address.
-/

namespace rind.x86_64.ssse3
open VG Rind.X86_64 Rind.X86_64.Vpaes taint
open VG.X86_64 (Reg)

private structure Context where
  key : Addr
  sp : Addr
  wr : List Region
  count : BitVec 32
  space : 8 ≤ sp.toNat
  separate : ∀ r ∈ (⟨sp - 8, 8⟩ : Region) :: wr, Region.Disjoint ⟨key + 240, 4⟩ r

private def stack (v : Context) (inner : Bool) := if inner then v.sp - 8 else v.sp

private def writes (v : Context) (inner : Bool) : List Region :=
  ⟨stack v inner, if inner then 8 else 0⟩ :: v.wr

private structure Holds (v : Context) (inner : Bool) (s : State) : Prop where
  key : s.vg.gpr .rdx = v.key
  sp : s.vg.gpr .rsp = stack v inner
  wr : s.vg.wr = writes v inner
  count : s.vg.mem.readW (v.key + 240) 32 = v.count

private theorem untouched {v : Context} {inner : Bool} {a : Addr} {n : Nat}
    (h : InRegions (writes v inner) a n) (m m' : VG.Mem)
    (hf : ∀ x, n ≤ (x - a).toNat → m' x = m x) :
    m'.readW (v.key + 240) 32 = m.readW (v.key + 240) 32 := by
  obtain ⟨r, hr, h⟩ := h
  unfold VG.Mem.readW
  congr 1
  apply rind.asm.read_congr
  intro k hk
  apply hf
  apply Nat.le_of_not_lt
  intro hlt
  have hh : r.Contains (v.key + 240 + BitVec.ofNat 64 k) 1 := by
    have h' := rind.asm.contains_byte h hlt
    simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm a, BitVec.sub_add_cancel] using h'
  have hm : r ∈ (⟨v.sp - 8, 8⟩ : Region) :: v.wr := by
    cases inner
    · rcases List.mem_cons.mp hr with rfl | hr
      · simp [Region.Contains, stack] at hh
      · exact List.mem_cons_of_mem _ hr
    · exact hr
  exact v.separate _ hm _ (rind.asm.contains_byte (by simp [Region.Contains]) hk) hh

private theorem push_count {v : Context} {s t : State} (h : Holds v false s)
    (e : Rind.X86_64.call s = some t) : Holds v true t := by
  have hs : s.vg.gpr .rsp = v.sp := h.sp
  have h8 : (v.sp - 8).toNat + 8 = v.sp.toNat := by
    have := v.space
    bv_omega
  simp only [Rind.X86_64.call, moveSp, claimed, h.wr, writes, stack, hs, Bool.false_eq_true,
    ite_false, ite_true, Option.bind_some, List.tail_cons] at e
  split at e
  · simp only [Option.bind_some, Option.map_eq_some_iff, VG.X86_64.State.setReg, ite_true] at e
    obtain ⟨g, hg, rfl⟩ := e
    simp only [show 0 + (v.sp.toNat - (v.sp - 8).toNat) = 8 by omega,
      VG.X86_64.State.store64] at hg
    obtain ⟨_, rfl⟩ := ite_some hg
    refine ⟨h.key, rfl, rfl, ?_⟩
    exact (untouched (v := v) (inner := true) (a := v.sp - 8) (n := 8)
      ⟨_, List.mem_cons_self, by simp [stack, Region.Contains]⟩ _ _ (rind.asm.write_other _ _ _ _)).trans h.count
  · simp only [show ¬ v.sp.toNat < (v.sp - 8).toNat by omega, false_and, ite_false, Option.bind_none, reduceCtorEq] at e

private theorem pop_count {v : Context} {u s t : State} (h : Holds v true s)
    (e : Rind.X86_64.ret u s = some t) : Holds v false t := by
  unfold Rind.X86_64.ret at e
  obtain ⟨_, e⟩ := ite_none e
  have hs : s.vg.gpr .rsp = v.sp - 8 := h.sp
  have h8 : (v.sp - 8).toNat + 8 = v.sp.toNat := by
    have := v.space
    bv_omega
  simp only [moveSp, claimed, h.wr, writes, stack, hs, ite_true, Option.bind_some, List.tail_cons,
    BitVec.sub_add_cancel, show ¬ v.sp.toNat ≤ (v.sp - 8).toNat by omega, and_false, ite_false,
    show (v.sp - 8).toNat < v.sp.toNat by omega,
    show v.sp.toNat - (v.sp - 8).toNat = 8 by omega, Nat.le_refl, and_self, Option.some.injEq] at e
  subst t
  refine ⟨h.key, rfl, rfl, ?_⟩
  refine Eq.trans (untouched (v := v) (inner := true) (a := v.sp - 8) (n := 8)
    ⟨_, List.mem_cons_self, by simp [stack, Region.Contains]⟩ _ _ ?_) h.count
  intro x hx
  simp only [VG.X86_64.lose, Nat.not_lt.mpr hx, ite_false]

private def free (r : Reg) : Bool := r != .rdx && r != .rsp

/-- The cipher bodies after argument rearrangement leave RDX and RSP
alone. Their only memory writes apart from calls are 16-byte stores. -/
private def preserves : Instr → Bool
  | .vg (.mov r _) | .vg (.mov32 r _) | .vg (.alu _ r _) | .vg (.alu32 .cmp r _)
  | .vg (.shift .shl r _) | .lea r _ | .leaSym r _ => free r
  | .vg (.xop _) | .vg (.movdquLoad ..) | .vg (.movdquStore ..) | .movdqaLoad ..
  | .xload .. | .align _ | .jmpAlign _ => true
  | _ => false

private theorem instruction {v : Context} {inner : Bool} {s t : State} {i : Instr}
    (h : Holds v inner s) (ok : preserves i) (e : Rind.X86_64.exec i s = some t) :
    Holds v inner t := by
  unfold preserves at ok
  split at ok
  all_goals try contradiction
  all_goals simp only [Rind.X86_64.exec, VG.X86_64.exec, Option.map_eq_some_iff] at e
  case h_1 | h_2 =>
    obtain ⟨_, he, rfl⟩ := e
    obtain ⟨_, _, rfl⟩ := he
    simp [free] at ok
    exact ⟨by simp [VG.X86_64.State.setReg32, VG.X86_64.State.setReg, Ne.symm ok.1, h.key],
      by simp [VG.X86_64.State.setReg32, VG.X86_64.State.setReg, Ne.symm ok.2, h.sp], h.wr, h.count⟩
  case h_3 op r src =>
    obtain ⟨_, he, rfl⟩ := e
    simp only [VG.X86_64.execAlu, Option.bind_eq_some_iff] at he
    obtain ⟨b, _, he⟩ := he
    simp [free] at ok
    cases op <;> simp only [Option.some.injEq, Option.map_eq_some_iff] at he
    all_goals first | subst he | obtain ⟨_, _, rfl⟩ := he
    all_goals exact ⟨by simp [VG.X86_64.State.setReg, VG.X86_64.arithFlags, VG.X86_64.State.setFlags, Ne.symm ok.1, h.key],
      by simp [VG.X86_64.State.setReg, VG.X86_64.arithFlags, VG.X86_64.State.setFlags, Ne.symm ok.2, h.sp], h.wr, h.count⟩
  case h_4 =>
    obtain ⟨_, he, rfl⟩ := e
    simp only [VG.X86_64.execAlu32, Option.bind_eq_some_iff, Option.some.injEq] at he
    obtain ⟨_, _, rfl⟩ := he
    exact ⟨h.key, h.sp, h.wr, h.count⟩
  case h_5 =>
    obtain ⟨_, he, rfl⟩ := e
    simp only [VG.X86_64.execShift] at he
    obtain ⟨_, rfl⟩ := ite_some he
    simp [free] at ok
    exact ⟨by simp [VG.X86_64.State.setReg, VG.X86_64.State.setFlags, Ne.symm ok.1, h.key],
      by simp [VG.X86_64.State.setReg, VG.X86_64.State.setFlags, Ne.symm ok.2, h.sp], h.wr, h.count⟩
  case h_6 | h_7 =>
    split at e
    · contradiction
    simp only [Option.some.injEq] at e
    subst t
    simp [free] at ok
    exact ⟨by simp [VG.X86_64.State.setReg, Ne.symm ok.1, h.key],
      by simp [VG.X86_64.State.setReg, Ne.symm ok.2, h.sp], h.wr, h.count⟩
  case h_8 op =>
    obtain ⟨_, he, rfl⟩ := e
    cases he
    cases op <;> exact ⟨h.key, h.sp, h.wr, h.count⟩
  case h_9 =>
    obtain ⟨_, he, rfl⟩ := e
    obtain ⟨_, _, rfl⟩ := he
    exact ⟨h.key, h.sp, h.wr, h.count⟩
  case h_10 =>
    obtain ⟨_, he, rfl⟩ := e
    simp only [VG.X86_64.State.store128, h.wr] at he
    obtain ⟨hm, rfl⟩ := ite_some he
    exact ⟨h.key, h.sp, rfl, (untouched hm _ _ (rind.asm.write_other _ _ _ _)).trans h.count⟩
  case h_11 | h_12 =>
    obtain ⟨_, he⟩ := ite_none e
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp he
    exact ⟨h.key, h.sp, h.wr, h.count⟩
  all_goals cases e; exact h

private def countLoad : Instr := .vg (.mov32 .rax (.mem (Vpaes.m .rdx 240)))

private def mark (n : BitVec 32) (i : Instr) : List Instr :=
  if i = countLoad then [i, .vg (.mov32 .rax (.imm n))] else [i]

private def marked (n : BitVec 32) : Prog isa → Prog isa
  | .block is => .block (is.flatMap (mark n))
  | .seq a b => .seq (marked n a) (marked n b)
  | .ite c a b => .ite c (marked n a) (marked n b)
  | .loop b c => .loop (marked n b) c
  | .call name b => .call name (marked n b)
  | other => other

private def supported (inner : Bool) : Prog isa → Bool
  | .block is => is.all preserves
  | .seq a b | .ite _ a b => supported inner a && supported inner b
  | .loop b _ => supported inner b
  | .call _ b => !inner && supported true b
  | _ => false

private theorem redundant {v : Context} {inner : Bool} {s t : State} (h : Holds v inner s)
    (e : Rind.X86_64.exec countLoad s = some t) :
    Rind.X86_64.exec (.vg (.mov32 .rax (.imm v.count))) t = some t := by
  simp only [countLoad, Rind.X86_64.exec, VG.X86_64.exec, VG.X86_64.readSrc32,
    VG.X86_64.State.load32, VG.X86_64.State.ea, Vpaes.m, h.key,
    show BitVec.ofInt 64 240 = 240 by rfl, h.count, Option.map_eq_some_iff] at e
  obtain ⟨_, ⟨_, hload, rfl⟩, rfl⟩ := e
  obtain ⟨_, rfl⟩ := ite_some hload
  simp [Rind.X86_64.exec, VG.X86_64.exec, VG.X86_64.readSrc32,
    VG.X86_64.State.setReg32, VG.X86_64.State.setReg, funext_iff]

private theorem block_marked {v : Context} {inner : Bool} {s t : State} {is : List Instr} {tr : List Leak}
    (h : Holds v inner s) (ok : is.all preserves)
    (e : execBlock isa is s = some (t, tr)) :
    execBlock isa (is.flatMap (mark v.count)) s = some (t, tr) ∧ Holds v inner t := by
  induction is generalizing s tr with
  | nil =>
    cases e
    exact ⟨rfl, h⟩
  | cons i is ih =>
    obtain ⟨hi, his⟩ := and_pub (by simpa only [List.all_cons] using ok)
    rw [execBlock] at e
    split at e
    · contradiction
    rename_i u hu
    change Rind.X86_64.exec i s = some u at hu
    obtain ⟨⟨t', tr'⟩, he, eq⟩ := Option.map_eq_some_iff.mp e
    cases eq
    obtain ⟨hx, ht⟩ := ih (instruction h hi hu) his he
    refine ⟨?_, ht⟩
    rw [List.flatMap_cons, mark]
    split
    · subst i
      have hm : Rind.X86_64.exec (.vg (.mov32 .rax (.imm v.count))) u = some u := redundant h hu
      simp only [List.cons_append, List.nil_append, execBlock, hu, hm, hx, Option.map_some]
      rfl
    · simp only [List.cons_append, List.nil_append, execBlock, hu, hx, Option.map_some]

private theorem simulation {v : Context} {inner : Bool} {s t : State} {p : Prog isa} {tr : List Leak}
    (h : Holds v inner s) (ok : supported inner p) (e : Exec isa p s tr t) :
    Exec isa (marked v.count p) s tr t ∧ Holds v inner t := by
  induction e generalizing inner with
  | block he =>
    obtain ⟨hm, ht⟩ := block_marked h ok he
    exact ⟨.block hm, ht⟩
  | seq _ _ iha ihb =>
    obtain ⟨ha, hb⟩ := and_pub ok
    obtain ⟨ea, h'⟩ := iha h ha
    obtain ⟨eb, ht⟩ := ihb h' hb
    exact ⟨.seq ea eb, ht⟩
  | iteT hc _ ih =>
    obtain ⟨ea, ht⟩ := ih h (and_pub ok).1
    exact ⟨.iteT hc ea, ht⟩
  | iteF hc _ ih =>
    obtain ⟨eb, ht⟩ := ih h (and_pub ok).2
    exact ⟨.iteF hc eb, ht⟩
  | loopExit _ hc ih =>
    obtain ⟨ea, ht⟩ := ih h ok
    exact ⟨.loopExit ea hc, ht⟩
  | loopNext _ hc _ ih ih' =>
    obtain ⟨ea, h'⟩ := ih h ok
    obtain ⟨eb, ht⟩ := ih' h' ok
    exact ⟨.loopNext ea hc eb, ht⟩
  | call hc _ hr ih =>
    simp only [supported, Bool.and_eq_true, Bool.not_eq_true'] at ok
    obtain ⟨rfl, hb⟩ := ok
    obtain ⟨ea, h'⟩ := ih (push_count h hc) hb
    exact ⟨.call hc ea hr, pop_count h' hr⟩
  | frame | icall | icallNext => contradiction

/-- The return slot and writable buffers are disjoint from the four bytes
at offset 240. No alignment or key contents are assumed. -/
def ReadOnly (key : Reg) (s : State) : Prop :=
  8 ≤ (s.vg.gpr .rsp).toNat ∧ s.vg.wr = ⟨s.vg.gpr .rsp, 0⟩ :: s.vg.wr.tail ∧
    ∀ r ∈ (⟨s.vg.gpr .rsp - 8, 8⟩ : Region) :: s.vg.wr.tail,
      Region.Disjoint ⟨s.vg.gpr key + 240, 4⟩ r

/-- Pointers, lengths, mode, and the schedule's round count are public. -/
def Public (key : Reg) (regs : List Reg) (s t : State) : Prop :=
  Agree [constsName] (taint.entry regs) s t ∧
    s.vg.mem.readW (s.vg.gpr key + 240) 32 = t.vg.mem.readW (t.vg.gpr key + 240) 32

private theorem simulate {s t : State} {p : Prog isa} {tr : List Leak}
    (h : ReadOnly .rdx s) (ok : supported false p) (e : Exec isa p s tr t) :
    Exec isa (marked (s.vg.mem.readW (s.vg.gpr .rdx + 240) 32) p) s tr t := by
  let v : Context := ⟨s.vg.gpr .rdx, s.vg.gpr .rsp, s.vg.wr.tail, s.vg.mem.readW (s.vg.gpr .rdx + 240) 32, h.1, h.2.2⟩
  exact (simulation (v := v) (inner := false) ⟨rfl, rfl, h.2.1, rfl⟩ ok e).1

-- A MOV immediate makes its destination public for any immediate value.
private theorem mark_independent (n : BitVec 32) (p : Prog isa) :
    check [constsName] (marked n p) = check [constsName] (marked 0 p) := by
  induction p with
  | block is =>
    funext a
    simp only [marked, check]
    induction is generalizing a with
    | nil => rfl
    | cons i is ih =>
      simp only [List.flatMap_cons, List.foldlM_append, ih]
      have hi : (mark n i).foldlM (fun a i => step [constsName] i a) a =
          (mark 0 i).foldlM (fun a i => step [constsName] i a) a := by
        unfold mark
        split <;> rfl
      rw [hi]
  | seq _ _ ha hb | ite _ _ _ ha hb => funext a; simp only [marked, check, ha, hb]
  | loop _ _ hb | call _ _ hb => funext a; simp only [marked, check, hb]
  | frame | icall => rfl

private theorem cipher (p : Prog isa) (rs : List Reg) (ok : supported false p)
    (hc : (check [constsName] (marked 0 p) (taint.entry rs)).isSome) :
    ConstantTime isa (ReadOnly .rdx) (Public .rdx rs) p := by
  intro s t _ _ _ _ hs ht hp e₁ e₂
  have a := simulate hs ok e₁
  rw [hp.2] at a
  rw [← mark_independent (t.vg.mem.readW (t.vg.gpr .rdx + 240) 32)] at hc
  exact constantTime_of_regs hc _ _ _ _ _ _ trivial trivial hp.1 a (simulate ht ok e₂)

/-- The encryption entry loads one block and writes one block. -/
theorem encrypt_ct : ConstantTime isa (ReadOnly .rdx)
    (Public .rdx [.rsp, .rdi, .rsi, .rdx]) encrypt :=
  cipher _ _ (by decide +kernel) (by decide +kernel)

/-- The decryption entry uses the inverse round kernel. -/
theorem decrypt_ct : ConstantTime isa (ReadOnly .rdx)
    (Public .rdx [.rsp, .rdi, .rsi, .rdx]) decrypt :=
  cipher _ _ (by decide +kernel) (by decide +kernel)

-- CTR and CBC enter with the key in RCX. The first XCHG has no leaks.
private def swap (s : State) : State :=
  { s with vg := (s.vg.setReg .rdx (s.vg.gpr .rcx)).setReg .rcx (s.vg.gpr .rdx) }

private theorem after_swap {is : List Instr} {body : Prog isa} {s t : State} {tr : List Leak}
    (e : Exec isa (.seq (.block (.xchg .rdx .rcx :: is)) body) s tr t) :
    Exec isa (.seq (.block is) body) (swap s) tr t := by
  cases e with | seq e₁ e₂ =>
  cases e₁ with | block hb =>
  have hx : isa.exec (.xchg .rdx .rcx) s = some (swap s) := rfl
  rw [execBlock, hx] at hb
  obtain ⟨⟨_, _⟩, hrest, eq⟩ := Option.map_eq_some_iff.mp hb
  cases eq
  exact .seq (.block hrest) e₂

private theorem mode (is : List Instr) (body : Prog isa) (rs : List Reg)
    (hx : step [constsName] (.xchg .rdx .rcx) (taint.entry rs) = some (taint.entry rs))
    (ok : supported false (.seq (.block is) body))
    (hc : (check [constsName] (marked 0 (.seq (.block is) body)) (taint.entry rs)).isSome) :
    ConstantTime isa (ReadOnly .rcx) (Public .rcx rs) (.seq (.block (.xchg .rdx .rcx :: is)) body) := by
  intro s t _ _ _ _ hs ht hp e₁ e₂
  have ex (s : State) : Rind.X86_64.exec (.xchg .rdx .rcx) s = some (swap s) := rfl
  exact cipher _ rs ok hc (swap s) (swap t) _ _ _ _ hs ht ⟨(step_sound hx hp.1 (ex s) (ex t)).2, hp.2⟩
    (after_swap e₁) (after_swap e₂)

/-- CTR's odd block and pair loop depend on the public block count. -/
theorem ctr_ct : ConstantTime isa (ReadOnly .rcx)
    (Public .rcx [.rsp, .rdi, .rsi, .rdx, .rcx, .r8]) ctr32EncryptBlocks :=
  mode _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- CBC additionally selects the direction using R9D. -/
theorem cbc_ct : ConstantTime isa (ReadOnly .rcx)
    (Public .rcx [.rsp, .rdi, .rsi, .rdx, .rcx, .r8, .r9]) cbcEncrypt :=
  mode _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rind.x86_64.ssse3
