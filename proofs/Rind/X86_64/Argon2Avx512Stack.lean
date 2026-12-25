module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Argon2Avx512Stores
public import Rind.X86_64.Mul4xHeadAsm
@[expose] public section

open VG VG.X86_64 Rind.X86_64.Argon2Avx512 rind.x86_64.asm
open Rind.Argon2.Avx512 rind.argon2.low.generic.argon2
open rind.x86_64.mul4x (moveSp_down moveSp_up setWr)
namespace rind.x86_64.argon2avx512asm

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def stackList (s : S) (a : Addr) :=
  [Region.mk a (8 + ((s.vg.gpr .rsp).toNat - a.toNat)), ⟨s.vg.gpr .rdi,1024⟩]

structure Space (s : S) : Prop where
  top : (fp s).toNat + 8 = (s.vg.gpr .rsp).toNat
  pad : (aligned s).toNat ≤ (fp s).toNat
  size : (base s).toNat + 2048 = (aligned s).toNat
  room : s.lo.toNat ≤ (base s).toNat
  near : (s.vg.gpr .rsp).toNat ≤ (base s).toNat + 2119

variable {s t : S} {x y : Argon2Block} {out : Option Argon2Block}

theorem space (room : s.lo.toNat + 2119 ≤ (s.vg.gpr .rsp).toNat) : Space s := by
  have top : (fp s).toNat + 8 = (s.vg.gpr .rsp).toNat := by unfold fp; bv_omega
  have pad : (aligned s).toNat ≤ (fp s).toNat := by
    change aligned s ≤ fp s
    unfold aligned
    bv_decide
  have small : (fp s - aligned s).toNat ≤ 63 := by
    have aux (a : Addr) : a - (a &&& 0xffffffffffffffc0) ≤ (63#64) := by bv_decide
    exact aux (fp s)
  have low : (2048 : Nat) ≤ (aligned s).toNat := by bv_omega
  have size : (base s).toNat + 2048 = (aligned s).toNat := by unfold base; bv_omega
  exact ⟨top, pad, size, by bv_omega, by bv_omega⟩

theorem space_of (h : Layout s x y out) : Space s := space h.space

def pushed (s : S) : S :=
  {s with vg := setMem (setWr (s.vg.setReg .rsp (fp s)) (stackList s (fp s))) (s.vg.mem.writeW (fp s) (s.vg.gpr .rbp))}

theorem pushed_ok (h : Layout s x y out) : Block [.push .rbp] s (pushed s) := by
  have r := space_of h
  have := r.top
  have := r.pad
  have := r.size
  have := r.room
  have a := moveSp_down s (fp s) (by rw [h.stack]; rfl) (by rw [h.stack]; simp)
    (by omega) (by omega)
  simp only [h.stack, List.headD_cons, List.tail_cons] at a
  apply single
  rw [Rind.X86_64.exec, ite_eq_right (by decide)]
  change ((Rind.X86_64.moveSp s (fp s)).bind _) = _
  rw [a, Option.bind_some]
  have perm : InRegions (stackList s (fp s)) (fp s) 8 :=
    inR (r := ⟨fp s,8 + ((s.vg.gpr .rsp).toNat - (fp s).toNat)⟩)
      List.mem_cons_self (by simp)
  rw [store64_of _ perm]
  rfl

def made (s : S) : S :=
  {(pushed s) with vg := (pushed s).vg.setReg .rbp (fp s)}

def padded (s : S) : S :=
  let g := (arithFlags (made s).vg (aligned s) false false).setReg .rsp (aligned s)
  {s with vg := setWr g (stackList s (aligned s))}

def allocated (s : S) : S :=
  let a := aligned s
  let g := (arithFlags (padded s).vg (base s) (a.toNat < 2048) (subOverflow a 2048 (base s))).setReg
    .rsp (base s)
  {s with vg := setWr g (stackList s (base s))}

theorem pad_ok (h : Space s) : Block [.aluRsp .and 0xffffffc0] (made s) (padded s) := by
  let u : S := {made s with vg := arithFlags (made s).vg (aligned s) false false}
  have a := moveSp_down u (aligned s) rfl (by intro e; cases e)
    (show s.lo.toNat ≤ (aligned s).toNat by have := h.size; have := h.room; omega) h.pad
  have eq : 8 + ((s.vg.gpr .rsp).toNat - (fp s).toNat) +
      ((fp s).toNat - (aligned s).toNat) = 8 + ((s.vg.gpr .rsp).toNat - (aligned s).toNat) := by
    have := h.top; have := h.pad; omega
  apply single
  change Rind.X86_64.moveSp u (aligned s) = _
  rw [a]
  let adjusted (len : Nat) : S :=
    {s with vg := setWr (u.vg.setReg .rsp (aligned s)) [⟨aligned s,len⟩, ⟨s.vg.gpr .rdi,1024⟩]}
  change some (adjusted (8 + ((s.vg.gpr .rsp).toNat - (fp s).toNat) +
      ((fp s).toNat - (aligned s).toNat))) = _
  rw [eq]
  rfl

theorem alloc_ok (h : Space s) : Block [.aluRsp .sub 2048] (padded s) (allocated s) := by
  let u : S := {padded s with vg := arithFlags (padded s).vg (base s)
                                    ((aligned s).toNat < 2048) (subOverflow (aligned s) 2048 (base s))}
  have := h.size
  have a := moveSp_down u (base s) rfl (by intro e; cases e) h.room
    (show (base s).toNat ≤ (aligned s).toNat by omega)
  have eq : 8 + ((s.vg.gpr .rsp).toNat - (aligned s).toNat) +
      ((aligned s).toNat - (base s).toNat) = 8 + depth s := by
    unfold depth; have := h.top; have := h.pad; omega
  apply single
  change Rind.X86_64.moveSp u (base s) = _
  rw [a]
  let adjusted (len : Nat) : S :=
    {s with vg := setWr (u.vg.setReg .rsp (base s)) [⟨base s,len⟩, ⟨s.vg.gpr .rdi,1024⟩]}
  change some (adjusted (8 + ((s.vg.gpr .rsp).toNat - (aligned s).toNat) +
      ((aligned s).toNat - (base s).toNat))) = _
  rw [eq]
  rfl

end rind.x86_64.argon2avx512asm

namespace rind.x86_64.argon2avx512asm
variable {s t : S} {x y : Argon2Block} {out : Option Argon2Block}

def entered (s : S) := allocated s

theorem pushed_mem (s : S) : Away s (entered s) (fp s) 8 :=
  fun y hy => write_other _ _ 8 _ y hy

theorem init_ok (h : Layout s x y out) : Block init s (entered s) := by
  have sp := space_of h
  have mov : Block [.vg (.mov .rbp (.reg .rsp))] (pushed s) (made s) := by
    apply single
    rfl
  exact (pushed_ok h).append (mov.append ((pad_ok sp).append (alloc_ok sp)))

theorem in_frame (sp : Space s) (y : Addr) (hy : (y - fp s).toNat < 8) :
    (y - base s).toNat < depth s := by
  have := sp.top; have := sp.pad; have := sp.size
  unfold depth
  bv_omega

theorem apart (h : Layout s x y out) (r : Reg) (hr : r ∈ [.rdi,.rsi,.rdx]) :
    Region.Disjoint ⟨s.vg.gpr r,1024⟩ ⟨base s,2048⟩ := by
  intro y hy hc
  apply h.apart r hr y hy
  have sp := space_of h
  have := sp.top; have := sp.pad; have := sp.size
  simp only [Region.Contains] at hc ⊢
  unfold depth
  omega

theorem input_unchanged (h : Layout s x y out) (r : Reg) (hr : r ∈ [.rdi,.rsi,.rdx]) :
    blockAt (entered s).vg.mem (s.vg.gpr r) = blockAt s.vg.mem (s.vg.gpr r) := by
  have sep : Region.Disjoint ⟨s.vg.gpr r,1024⟩ ⟨fp s,8⟩ := by
    intro y hy hc
    apply h.apart r hr y hy
    have e := in_frame (space_of h) y (show (y - fp s).toNat < 8 from hc)
    simp only [Region.Contains]
    omega
  funext i
  exact (pushed_mem s).cell_eq sep i.val (by omega)

theorem bounds (h : Layout s x y out) : Bounds (entered s) := by
  have sp := space_of h
  have := sp.top; have := sp.pad; have := sp.size
  refine ⟨?_, ?_, ?_, ?_⟩
  · change InRegions (stackList s (base s)) (base s) 2048
    apply inR (r := ⟨base s, 8 + depth s⟩) List.mem_cons_self
    simp [depth]; omega
  · exact inR (r := ⟨s.vg.gpr .rdi,1024⟩) (List.mem_cons_of_mem _ List.mem_cons_self)
      (show (s.vg.gpr .rdi - s.vg.gpr .rdi).toNat + 1024 ≤ 1024 by simp)
  · intro r hr
    simp at hr
    rcases hr with rfl|rfl
    · exact h.inputs .rsi (by decide)
    · exact h.inputs .rdx (by decide)
  · intro r hr
    simp at hr
    rcases hr with rfl|rfl|rfl
    · exact apart h .rdi (by decide)
    · exact apart h .rsi (by decide)
    · exact apart h .rdx (by decide)

end rind.x86_64.argon2avx512asm

namespace rind.x86_64.argon2avx512asm
variable {s t : S} {x y : Argon2Block} {out : Option Argon2Block}

def gap (s : S) := (fp s).toNat - (base s).toNat

theorem lose_off (m : Mem) (a y : Addr) (n : Nat) (u : Nat → BitVec 64) (h : n ≤ (y-a).toNat) :
    lose m a n u y = m y := by
  simp only [lose]
  split <;> first | rfl | omega

def clear (t : S) : S := {t with vg := VOp.vzeroupper.exec t.vg}

def restored (s t : S) : S :=
  let g := (clear t).vg
  {t with vg := {g.setReg .rsp (fp s) with
    wr := [⟨fp s,16⟩, ⟨s.vg.gpr .rdi,1024⟩]
    mem := lose t.vg.mem (base s) (gap s) t.vg.unknowns
    unknowns := fun i => t.vg.unknowns (i + 2 * ((gap s + 7) / 8))}}

theorem dealloc (sp : Space s) (f : Fixed (entered s) t) :
    Block [.vg (.vop .vzeroupper), .movRsp .rbp] t (restored s t) := by
  have clearRun : Block [.vg (.vop .vzeroupper)] t (clear t) := by apply single; rfl
  apply clearRun.append
  apply single
  have rsp : (clear t).vg.gpr .rsp = base s := f.regs .rsp (by decide)
  have rbp : (clear t).vg.gpr .rbp = fp s := f.regs .rbp (by decide)
  have wr : (clear t).vg.wr = stackList s (base s) := f.wr
  have := sp.top; have := sp.pad; have := sp.size
  have r := moveSp_up (clear t) (fp s) (8 + depth s) [⟨s.vg.gpr .rdi,1024⟩]
    (by rw [wr, rsp]; rfl) (by rw [rsp]; omega) (by rw [rsp]; unfold depth; omega)
  have eq : 8 + depth s - ((fp s).toNat - (base s).toNat) = 16 := by unfold depth; omega
  rw [Rind.X86_64.exec, rbp, r, rsp, eq]
  rfl

def popped (s t : S) : S :=
  let g := (restored s t).vg
  let u := {g.setReg .rsp (s.vg.gpr .rsp) with
    wr := [⟨s.vg.gpr .rsp,8⟩, ⟨s.vg.gpr .rdi,1024⟩]
    mem := lose g.mem (fp s) 8 g.unknowns
    unknowns := fun i => g.unknowns (i + 2)}
  {t with vg := u.setReg .rbp (s.vg.gpr .rbp)}

theorem pop_run (sp : Space s) (save : t.vg.mem.readW (fp s) 64 = s.vg.gpr .rbp) :
    Block [.pop .rbp] (restored s t) (popped s t) := by
  let u := restored s t
  have := sp.top; have := sp.pad; have := sp.size
  have eq : (s.vg.gpr .rsp).toNat - (fp s).toNat = 8 := by omega
  have ptrEq : u.vg.gpr .rsp + 8 = s.vg.gpr .rsp := by
    change s.vg.gpr .rsp - 8 + 8 = _
    rw [BitVec.sub_add_cancel]
  have r := moveSp_up u (s.vg.gpr .rsp) 16 [⟨s.vg.gpr .rdi,1024⟩] rfl
    (show (fp s).toNat < (s.vg.gpr .rsp).toNat by omega)
    (show (s.vg.gpr .rsp).toNat - (fp s).toNat ≤ 16 by omega)
  have perm : InRegions (u.vg.rd ++ u.vg.wr) (u.vg.gpr .rsp) 8 :=
    inR (r := ⟨fp s,16⟩) (List.mem_append_right _ List.mem_cons_self)
      (show (fp s - fp s).toNat + 8 ≤ 16 by simp)
  have saved : u.vg.mem.readW (u.vg.gpr .rsp) 64 = s.vg.gpr .rbp := by
    refine Eq.trans ?_ save
    unfold Mem.readW
    change (u.vg.mem.read (fp s) 8).setWidth 64 = _
    rw [read_congr t.vg.mem u.vg.mem _ _ (by
      intro i hi
      apply lose_off
      unfold gap
      bv_omega)]
  apply single
  change Rind.X86_64.exec (.pop .rbp) u = _
  rw [Rind.X86_64.exec, ite_eq_right (by decide), load64_of _ perm, saved,
    Option.bind_some, ptrEq, r, show u.vg.gpr .rsp = fp s from rfl, eq]
  rfl

theorem popped_mem (sp : Space s) (t : S) : Away t (popped s t) (base s) (depth s) := by
  intro y hy
  have h1 : 8 ≤ (y - fp s).toNat := by
    by_contra! h
    exact (Nat.not_lt.mpr hy) (in_frame sp y h)
  have h2 : gap s ≤ (y - base s).toNat := by
    have := sp.top
    unfold gap
    unfold depth at hy
    omega
  change lose (restored s t).vg.mem (fp s) 8 (restored s t).vg.unknowns y = _
  rw [lose_off _ _ _ _ _ h1]
  exact lose_off _ _ _ _ _ h2

end rind.x86_64.argon2avx512asm
