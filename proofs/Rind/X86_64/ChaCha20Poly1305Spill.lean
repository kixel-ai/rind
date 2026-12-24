module
public import Rind.X86_64.ChaCha20Poly1305Previous
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad
open rind.chacha20poly1305mem
open Rind.X86_64.ChaCha20Poly1305

/-!
# Borrowing one live vector register

The widest XORs need a temporary even though every register holds
keystream. A spill changes the scratch part of the reference memory,
then output writes leave that slot readable for the reload.
-/

namespace rind.x86_64.chacha20poly1305asm.WideStore

open OpenXor (width data)

def disp (p : Bool) : Int := if p then 128 else 80

def save (p : Bool) (r : XReg) : Ins :=
  if p then .vmovdqaStore .l256 (m .rbp 128) r else .movdqaStore (m .rbp 80) r

def reload (p : Bool) (r : XReg) : Ins :=
  if p then .vmovdqaLoad .l256 r (.op (m .rbp 128)) else .movdqaLoad r (m .rbp 80)

def Saved (p : Bool) (s : S) (r : XReg) (t : S) :=
  t.vg.mem.readW (spillAt t.vg (disp p)) (8 * width p) = data p s.vg r

variable {s t u : S} {b : Buffer} {p : Bool} {r : XReg} {i j : Nat} {kp r0 r1 : Addr}
  {key aad : List VG.Byte} {rest : List Region}

theorem aligned (layout : Layout s) (p : Bool) :
    (spillAt s.vg (disp p)).toNat % width p = 0 := by
  apply layout.align
  all_goals cases p <;> decide +kernel

theorem writable (layout : Layout s) (frame : b.Frame s kp r0 r1 key aad rest) (p : Bool) :
    InRegions s.vg.wr (spillAt s.vg (disp p)) (width p) := by
  rw [frame.wr]
  refine inR (List.mem_cons_self ..) ?_
  exact le_trans (layout.stack (o := BitVec.ofInt 64 (disp p)) (n := width p)
    (by cases p <;> decide +kernel)) (by decide : 320 ≤ 376)

theorem spill (layout : Layout s) (frame : b.Frame s kp r0 r1 key aad rest) : Spill s.vg := by
  have wr := writable layout frame false
  have bound := layout.stack (o := BitVec.ofInt 64 80) (n := 16) (by decide)
  exact ⟨aligned layout false, wr, inRegions_rw wr, layout.constant (by decide) bound (by decide),
    layout.constant (by decide) bound (by decide)⟩

theorem spillY (layout : Layout s) (frame : b.Frame s kp r0 r1 key aad rest) (table : Table s b) :
    SpillY s.vg := by
  have wr := writable layout frame true
  have bound := layout.stack (o := BitVec.ofInt 64 128) (n := 32) (by decide)
  exact ⟨aligned layout true, wr, inRegions_rw wr, layout.constant (by decide) bound (by decide),
    layout.constant (by decide) bound (by decide), table.align _ _ (.inr rfl) (by decide),
    table.align _ _ (.inr rfl) (by decide)⟩

def spilled (p : Bool) (s : S) (r : XReg) :=
  {s with vg := s.vg.withMem (s.vg.mem.writeW (spillAt s.vg (disp p)) (data p s.vg r))}

theorem save_eq (layout : Layout s) (frame : b.Frame s kp r0 r1 key aad rest) (p : Bool) (r : XReg) :
    execBlock I [save p r] s = some (spilled p s r, [.addr (spillAt s.vg (disp p))]) := by
  have a := aligned layout p
  have w := writable layout frame p
  rw [execBlock_acc]
  cases p
  · change (spillAt s.vg 80).toNat % 16 = 0 at a
    change InRegions _ (spillAt s.vg 80) 16 at w
    vec_run [save, spilled, disp, data, ea_rbp, spillAt_fold, a, store128_ok s.vg w, Bool.false_eq_true]
    rfl
  · change (spillAt s.vg 128).toNat % 32 = 0 at a
    change InRegions _ (spillAt s.vg 128) 32 at w
    vec_run [save, spilled, disp, data, ea_rbp, spillAt_fold, a, store256_ok s.vg w]
    rfl

theorem saved (p : Bool) (s : S) (r : XReg) : Saved p s r (spilled p s r) := by
  change (s.vg.mem.writeW _ _).readW (spillAt s.vg (disp p)) _ = _
  exact Mem.readW_writeW_self _ _ (width p) _ (by cases p <;> decide)

theorem scratch (layout : Layout s) (p : Bool) (r : XReg) : Buffer.Scratch s (spilled p s r) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, ?_⟩
  intro x hx
  change (s.vg.mem.writeW (spillAt s.vg (disp p)) (data p s.vg r)) x = _
  apply Mem.write_apply
  have base := layout.base
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
  unfold spillAt
  have small : (BitVec.ofInt 64 (disp p)).toNat + width p ≤ 288 := by cases p <;> decide +kernel
  have big : 48 ≤ (BitVec.ofInt 64 (disp p)).toNat := by cases p <;> decide +kernel
  bv_omega

theorem Saved.after (h : Saved p s r t) (layout : Layout t)
    (stack : Mem.Sep (t.vg.gpr .rsp) 376 b.ptr b.len) (ctrl : Buffer.Control t u)
    (before : b.Done t.vg.mem i) (done : b.Done u.vg.mem j) : Saved p s r u := by
  have eq : spillAt u.vg (disp p) = spillAt t.vg (disp p) := by rw [spillAt, ctrl.bp]; rfl
  rw [Saved, eq, layout.preserved stack before done _ _ (by cases p <;> decide +kernel)]
  exact h

theorem restore (h : Saved p s r t) (layout : Layout t) (frame : b.Frame t kp r0 r1 key aad rest) :
    ∃ u w, execBlock I [reload p r] t = some (u,w) ∧ Buffer.Keeps t u ∧
      u.vg.gpr = t.vg.gpr ∧ u.vg.mem = t.vg.mem ∧
      u.vg.xmm r = s.vg.xmm r ∧ (p → u.vg.ymmHi r = s.vg.ymmHi r) ∧
      ∀ x ≠ r, u.vg.xmm x = t.vg.xmm x ∧ u.vg.ymmHi x = t.vg.ymmHi x := by
  have a := aligned layout p
  have rd := inRegions_rw (rd := t.vg.rd) (writable layout frame p)
  rw [execBlock_acc]
  cases p
  · change (spillAt t.vg 80).toNat % 16 = 0 at a
    have load : t.vg.load128 (spillAt t.vg 80) = some (s.vg.xmm r) :=
      (ite_eq_left rd).trans (congrArg some h)
    vec_run [reload, ea_rbp, spillAt_fold, a, load, Bool.false_eq_true]
    exact ⟨_, _, rfl, ⟨fun _ _ => rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,by simp [xmm_setXmm],
      by simp,fun x ne => by simp [xmm_setXmm,ymmHi_setXmm,ne]⟩
  · change (spillAt t.vg 128).toNat % 32 = 0 at a
    have load : t.vg.load256 (spillAt t.vg 128) = some (s.vg.ymm r) :=
      (ite_eq_left rd).trans (congrArg some h)
    vec_run [reload, ea_op_rbp, spillAt_fold, a, load]
    refine ⟨_, _, rfl, ⟨fun _ _ => rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,?_,?_,fun x ne => ?_⟩
    all_goals simp [xmm_setV,ymmHi_setV256,State.ymm, append_lo, append_hi, *]

end rind.x86_64.chacha20poly1305asm.WideStore
