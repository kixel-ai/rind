module
public import Rind.X86_64.ChaCha20Poly1305Entry
public import Rind.X86_64.ChaCha20Poly1305WideInit
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec
open rind.spec.chacha20stream (bump keyBlock ksOf clampW)
open rind.spec.poly1305 (padBlocks leNum)
open VG.Spec.Poly1305 (bytesAt)
open rind.chacha20poly1305mem
open Rind.X86_64.ChaCha20Poly1305

namespace rind.x86_64.chacha20poly1305asm.Entry

open WideFeed (Block)

variable {s t u : S} {b : Buffer} {st : Block} {n : Nat} {kp r0 r1 : Addr}
  {key aad : List VG.Byte} {rest : List Region}

/-!
# Initial key and counter saves

Each aligned store occupies its own slot. Subsequent stores, the
round spill, and the one-time key all miss those slots.
-/

open OpenXor (data width)

abbrev Slot := Int × XReg

def pos (a : Slot) := (BitVec.ofInt 64 a.1).toNat

def Valid (p : Bool) (a : Slot) :=
  48 ≤ pos a ∧ pos a + width p ≤ 288 ∧ pos a % width p = 0

def put (p : Bool) (a : Slot) : Ins :=
  if p then .vmovdqaStore .l256 (m .rbp a.1) a.2 else .movdqaStore (m .rbp a.1) a.2

def count := [Rind.X86_64.Instr.vg (.mov .r10 (.imm 10))]

def saveCode (p : Bool) (xs : List Slot) := xs.map (put p) ++ count

def Saved (p : Bool) (g : State) (xs : List Slot) :=
  ∀ a ∈ xs, g.mem.readW (spillAt g a.1) (8*width p) = data p g a.2

variable {p : Bool} {a : Slot} {xs : List Slot}

private theorem put_eq (h : Start s b aad rest) (ok : Valid p a) (mem : Mem) :
    execBlock I [put p a] {s with vg := s.vg.withMem mem} =
      some ({s with vg := s.vg.withMem (mem.writeW (spillAt s.vg a.1) (data p s.vg a.2))},
        [.addr (spillAt s.vg a.1)]) := by
  have al := h.layout.align a.1 (width p) (by cases p <;> decide) ok.2.2
  have wr : InRegions s.vg.wr (spillAt s.vg a.1) (width p) := h.slot _ _ ok.2.1
  rw [execBlock_acc]
  cases p
  · change _ % 16 = 0 at al
    change InRegions _ _ 16 at wr
    vec_run [put,data,ea_rbp,gpr_withMem,spillAt_fold,al,store128_withMem,wr,xmm_withMem,Bool.false_eq_true]
    rfl
  · change _ % 32 = 0 at al
    change InRegions _ _ 32 at wr
    vec_run [put,data,ea_rbp,gpr_withMem,spillAt_fold,al,store256_withMem,wr,State.ymm,xmm_withMem,ymmHi_withMem]
    rfl

private theorem save_eq (h : Start s b aad rest) (ok : ∀ a ∈ xs, Valid p a)
    (sep : xs.Pairwise (fun a b => pos a + width p ≤ pos b)) (mem : Mem) :
    ∃ mm w, execBlock I (xs.map (put p)) {s with vg := s.vg.withMem mem} =
      some ({s with vg := s.vg.withMem mm},w) ∧
      (∀ a ∈ xs, mm.readW (spillAt s.vg a.1) (8*width p) = data p s.vg a.2) ∧
      ∀ x, (∀ a ∈ xs, width p ≤ (x-spillAt s.vg a.1).toNat) → mm x = mem x := by
  induction xs generalizing mem with
  | nil => exact ⟨mem,[],rfl,by simp,fun _ _ => rfl⟩
  | cons a xs ih =>
    obtain ⟨earlier,tail⟩ := List.pairwise_cons.mp sep
    have valid := ok a (by simp)
    have restOk := fun x hx => ok x (List.mem_cons_of_mem a hx)
    obtain ⟨mm,_,e,saved,out⟩ := ih restOk tail (mem.writeW (spillAt s.vg a.1) (data p s.vg a.2))
    refine ⟨mm,_,execBlock_append_of (put_eq h valid mem) e,?_,?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | live
      · refine Eq.trans (Mem.readW_congr ?_) (Mem.readW_writeW_self mem _ (width p) _ (by cases p <;> decide))
        intro i hi
        rw [Nat.mul_div_cancel_left _ (by decide : 0 < 8)] at hi
        apply out
        intro y hy
        have bound := (restOk y hy).2.1
        have lt := earlier y hy
        unfold pos at bound lt
        unfold spillAt
        bv_omega
      · exact saved _ live
    · intro x hx
      rw [out x (fun a ha => hx a (List.mem_cons_of_mem _ ha))]
      apply Mem.write_apply
      rw [Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
      exact Nat.not_lt.mpr (hx a (by simp))

theorem save (h : Start s b aad rest) (p : Bool) (xs : List Slot)
    (ok : ∀ a ∈ xs, Valid p a) (sep : xs.Pairwise (fun a b => pos a + width p ≤ pos b)) :
    ∃ t w, execBlock I (saveCode p xs) s = some (t,w) ∧ Setup s t ∧ t.vg.gpr .r10 = 10 ∧
      t.vg.xmm = s.vg.xmm ∧ t.vg.ymmHi = s.vg.ymmHi ∧ Saved p t.vg xs ∧
      ∀ x, (∀ a ∈ xs, width p ≤ (x-spillAt s.vg a.1).toNat) → t.vg.mem x = s.vg.mem x := by
  obtain ⟨mm,_,e,saved,out⟩ := save_eq h ok sep s.vg.mem
  let t : S := {s with vg := (s.vg.withMem mm).setReg .r10 10}
  have start : {s with vg := s.vg.withMem s.vg.mem} = s := rfl
  rw [start] at e
  have last : execBlock I count {s with vg := s.vg.withMem mm} = some (t,[]) := rfl
  refine ⟨t,_,execBlock_append_of e last,Setup.of_scratch ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_⟩ ?_,
    rfl,rfl,rfl,?_,out⟩
  · intro x hx
    apply out
    intro a ha
    exact (WideInit.outside_stack h.layout.base (ok a ha).1 (ok a ha).2.1
      (by cases p <;> decide) hx).1
  · intro r ne
    simp [t,ne,gpr_withMem]
  · intro a ha
    cases p <;> exact saved a ha

end rind.x86_64.chacha20poly1305asm.Entry
