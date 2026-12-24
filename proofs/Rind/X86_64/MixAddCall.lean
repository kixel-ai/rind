module
public import Rind.X86_64.MixAddWrap
@[expose] public section

/-! Combine stack allocation, the checked core and nested register saves. -/

namespace rind.x86_64.mixAdd
open VG VG.X86_64 Rind.X86_64.MixAdd

def amount (w : Bool) := BitVec.ofNat 32 (scratchSize w)

def flags (w : Bool) (u : S) (down : Bool) :=
  let a := u.vg.gpr .rsp
  let b := (amount w).signExtend 64
  let g := if down then arithFlags u.vg (a-b) (a.toNat < b.toNat) (subOverflow a b (a-b))
    else arithFlags u.vg (a+b) (2^64 ≤ a.toNat + b.toNat) (addOverflow a b (a+b))
  {u with vg := u.vg.setFlags g.cf g.of g.zf g.sf}

variable {w : Bool} {s u v : S} {f : Field} {d : Nat}

theorem allocate (hs : Pre w s) (hu : Enter w s 48 u) :
    ∃ v, Rind.X86_64.exec (.aluRsp .sub (amount w)) u = some v ∧
      Enter w s (size w) v ∧ v.vg.mem = u.vg.mem := by
  have hd : Level w s 48 (flags w u true) := ⟨hu.sp, hu.wr, hu.rd, hu.rest⟩
  have hsp : u.vg.gpr .rsp - (amount w).signExtend 64 = cursor s (size w) := by
    rw [hu.sp, cursor, cursor, BitVec.sub_sub]
    cases w <;> rfl
  refine ⟨grow w s (flags w u true) (size w), ?_, ⟨⟨rfl, rfl, hu.rd, hu.rest⟩, ?_, hu.mem⟩, rfl⟩
  · change Rind.X86_64.moveSp (flags w u true) (u.vg.gpr .rsp - (amount w).signExtend 64) = _
    rw [hsp]
    exact move_down hs hd (by cases w <;> decide) (Nat.le_refl _)
  · intro r hr
    simp only [grow, State.setReg, hr, ↓reduceIte]
    exact hu.regs r hr

theorem release (hs : Pre w s) (hu : Level w s (size w) u) :
    ∃ v, Rind.X86_64.exec (.aluRsp .add (amount w)) u = some v ∧
      Level w s 48 v ∧ Frame [available w s 48] u.vg.mem v.vg.mem := by
  have hd : Level w s (size w) (flags w u false) := ⟨hu.sp, hu.wr, hu.rd, hu.rest⟩
  have hsp : u.vg.gpr .rsp + (amount w).signExtend 64 = cursor s 48 := by
    rw [hu.sp, cursor, cursor, show BitVec.ofNat 64 (size w) =
      BitVec.ofNat 64 48 + (amount w).signExtend 64 by cases w <;> rfl,
      ← BitVec.sub_sub, BitVec.sub_add_cancel]
  refine ⟨shrink w s (flags w u false) 48 (size w), ?_, ⟨rfl, rfl, hu.rd, hu.rest⟩,
    shrink_frame (u := flags w u false) (by cases w <;> decide) (Nat.le_refl _)⟩
  change Rind.X86_64.moveSp (flags w u false) (u.vg.gpr .rsp + (amount w).signExtend 64) = _
  rw [hsp]
  exact move_up hs hd (by cases w <;> decide) (Nat.le_refl _)

theorem Enter.regions (hu : Enter w s (size w) u) :
    stack w u = available w s 48 ∧ input₁ w u = input₁ w s ∧
    input₂ w u = input₂ w s ∧ output w u = output w s := by
  simp only [stack, available, input₁, input₂, output, hu.sp, hu.regs .rdi (by decide),
    hu.regs .rsi (by decide), hu.regs .rdx (by decide), size, Nat.add_sub_cancel, and_self]

theorem Enter.corePre (hu : Enter w s (size w) u) (hs : Pre w s) : CorePre w u := by
  obtain ⟨hst, hl, hr, ho⟩ := hu.regions
  constructor
  · rw [hst, hu.wr]
    intro a ha
    exact ⟨_, List.mem_cons_self .., Nat.le_trans ha (Nat.sub_le _ _)⟩
  · rw [ho, hu.wr]
    exact fun _ h => ⟨_, by simp, h⟩
  · rw [hl, hu.rd, hs.rd]
    exact fun _ h => ⟨_, by simp, h⟩
  · rw [hr, hu.rd, hs.rd]
    exact fun _ h => ⟨_, by simp, h⟩
  · rw [hst, hl]; exact hs.sep₁.sub_left (narrower (Nat.zero_le _))
  · rw [hst, hr]; exact hs.sep₂.sub_left (narrower (Nat.zero_le _))
  · rw [hst, ho]; exact hs.sep₃.sub_left (narrower (Nat.zero_le _))

theorem Enter.observe (hu : Enter w s d u) (hs : Pre w s) :
    mixAdd.observe u u (left w) = mixAdd.observe s s (left w) ∧
    mixAdd.observe u u (right w) = mixAdd.observe s s (right w) ∧
    mixAdd.observe u v (result w) = mixAdd.observe s v (result w) := by
  have g (p : MemOp) (h : p.base ≠ .rsp) : addr u p = addr s p := by
    simp only [addr, base, hu.regs .rdx (by decide), hu.regs _ h]
  have l : (left w).all (fun p => fits w p && decide (p.base = .rsi)) := by cases w <;> decide +kernel
  have r : (right w).all (fun p => fits w p && decide (p.base = .rbp ∨ p.base = .rcx)) := by
    cases w <;> decide +kernel
  have o : (result w).all (fun p => decide (p.base = .rdi)) := by cases w <;> decide +kernel
  refine ⟨List.map_congr_left ?_, List.map_congr_left ?_, List.map_congr_left ?_⟩
  · intro p hp
    obtain ⟨hf, hr⟩ := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp l _ hp)
    have e := of_decide_eq_true hr
    unfold get
    rw [g p (by rw [e]; decide)]
    have h := (of_decide_eq_true hf).2.2
    simp only [e, reduceCtorEq, true_and, false_and, false_or, or_false] at h
    simp only [addr, base, e, reduceCtorEq, or_self, ↓reduceIte]
    exact hu.mem.readW (r := input₁ w s) (Offset.contains_base _ h (by have := small hf; omega))
      (by simpa using hs.sep₁.symm) (by decide)
  · intro p hp
    obtain ⟨hf, hr⟩ := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp r _ hp)
    have e := of_decide_eq_true hr
    unfold get
    rw [g p (by rcases e with e | e <;> rw [e] <;> decide)]
    have h := (of_decide_eq_true hf).2.2
    have hn : p.disp.toNat + 8 ≤ 2 * width w := by
      rcases e with e | e <;> simp_all only [reduceCtorEq, false_and, or_true,
        true_or, true_and, false_or]
    simp only [addr, base, e, ↓reduceIte]
    exact hu.mem.readW (r := input₂ w s) (Offset.contains_base _ hn (by have := small hf; omega))
      (by simpa using hs.sep₂.symm) (by decide)
  · intro p hp
    unfold get
    rw [g p (by rw [of_decide_eq_true (List.all_eq_true.mp o _ hp)]; decide)]

theorem CoreFrame.level (h : CoreFrame w u v) (hu : Enter w s (size w) u) :
    Level w s (size w) v := by
  refine ⟨(h.regs .rsp (by cases w <;> decide)).trans hu.sp, h.wr.trans hu.wr,
    h.rd.trans hu.rd, Eq.trans ?_ hu.rest⟩
  have he := h.fixed
  simp only [mixAdd.fixed, preserved, Prod.mk.injEq] at he ⊢
  exact ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2.1, he.2.2.2.2.2.2.2⟩

theorem middle (hc : ok w f) (hs : Pre w s) (hu : Enter w s 48 u) :
    ∃ a b z t, Rind.X86_64.exec (.aluRsp .sub (amount w)) u = some a ∧
      Exec I (core w f) a t b ∧ Rind.X86_64.exec (.aluRsp .add (amount w)) b = some z ∧
      Exit w f s 48 [] u z := by
  obtain ⟨a, ha, h, hm⟩ := allocate hs hu
  obtain ⟨b, t, he, hf, hz⟩ := runCore hc (h.corePre hs)
  obtain ⟨z, hb, hv, hn⟩ := release hs (hf.level h)
  obtain ⟨hl, hr, ho⟩ := h.observe (v := b) hs
  rw [hl, hr, ho, ← left_output hs hn] at hz
  refine ⟨a, b, z, t, ha, he, hb, hv, by simp, ?_, hz⟩
  have hmem := hf.mem
  rw [h.regions.1, h.regions.2.2.2, hm] at hmem
  exact hmem.trans (hn.mono (by simp))

def enterCode (w : Bool) (rs : List Reg) : List Ins :=
  rs.map .push ++ [.aluRsp .sub (amount w)]

def leaveCode (w : Bool) (rs : List Reg) : List Ins :=
  .aluRsp .add (amount w) :: rs.reverse.map .pop

theorem around (hc : ok w f) (hs : Pre w s) {rs : List Reg} (hu : Enter w s d u)
    (hd : d + 8 * rs.length = 48) (hr : .rsp ∉ rs) :
    ∃ a b z t₁ t₂ t₃, execBlock I (enterCode w rs) u = some (a, t₁) ∧
      Exec I (core w f) a t₂ b ∧ execBlock I (leaveCode w rs) b = some (z, t₃) ∧
      Exit w f s d rs u z := by
  induction rs generalizing d u with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at hd
    subst d
    obtain ⟨a, b, z, t, ha, he, hz, hv⟩ := middle hc hs hu
    refine ⟨a, b, z, [], t, [], ?_, he, ?_, hv⟩
    · rw [show enterCode w [] = [.aluRsp .sub (amount w)] from rfl, execBlock,
        show I.exec (.aluRsp .sub (amount w)) u = some a from ha]; rfl
    · rw [show leaveCode w [] = [.aluRsp .add (amount w)] from rfl, execBlock,
        show I.exec (.aluRsp .add (amount w)) b = some z from hz]; rfl
  | cons r rs ih =>
    simp only [List.mem_cons, not_or] at hr
    simp only [List.length_cons, Nat.mul_succ] at hd
    have hroom : d+8 ≤ size w := by unfold size; omega
    obtain ⟨hp, hu'⟩ := push hs hu (Ne.symm hr.1) hroom
    obtain ⟨a, b, z, t₁, t₂, t₃, ha, he, hz, hv⟩ := ih hu' (by omega) hr.2
    obtain ⟨hq, hv'⟩ := pop hs (Ne.symm hr.1) hroom hv
    refine ⟨a, b, _, (I.addrs (.push r) u).map Leak.addr ++ t₁, t₂,
      t₃ ++ (I.addrs (.pop r) z).map Leak.addr, ?_, he, ?_, hv'⟩
    · change execBlock I (.push r :: enterCode w rs) u = _
      rw [execBlock, show I.exec _ u = some _ from hp]
      simp only [ha, Option.map_some]
    · rw [show leaveCode w (r :: rs) = leaveCode w rs ++ [.pop r] by
            simp [leaveCode, List.reverse_cons], rind.asm.execBlock_append, hz, Option.bind_some]
      dsimp only
      rw [execBlock, show I.exec _ z = some _ from hq]
      simp only [execBlock, List.append_nil, Option.map_some]

end rind.x86_64.mixAdd
