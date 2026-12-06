module
public import Rind.X86_64.Mulx4xiMul
@[expose] public section

/-! # bn_mulx4x_internal's passes' top words, and the final mask, run -/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.mul4x rind.x86_64.mulx4x

set_option linter.unusedSimpArgs false

namespace rind.x86_64.mulx4xi

def firstTailTrace (fp : Addr) (k : Nat) : List Leak := [.addr (wa fp 1), .addr (wa fp 2), .addr (wa fp (k + 8))]

set_option maxHeartbeats 8000000 in
theorem firstTail_ok (s : S) (k : Nat) (ap np tp rp argp fp cA cN X R : BitVec 64) (cf : Bool)
    (ar : MArr s k ap np tp rp argp fp) (hk : 8 ≤ k)
    (hrsp : s.vg.gpr .rsp = fp) (hrbx : s.vg.gpr .rbx = wa fp (k + 9)) (hrbp : s.vg.gpr .rbp = 0)
    (hrsi : s.vg.gpr .rsi = wa ap k) (hX : wa ap k + X * 1#64 = ap)
    (hr14 : s.vg.gpr .r14 = cA) (hr15 : s.vg.gpr .r15 = cN) (hcf : s.vg.cf = some cf)
    (h1 : s.vg.mem.readW (wa fp 1) 64 = X) (h2 : s.vg.mem.readW (wa fp 2) 64 = R) :
    ∃ s', execBlock I Rind.X86_64.Mulx4xInternal.firstTail s = some (s', firstTailTrace fp k) ∧
      s'.vg.gpr .rax = X ∧ s'.vg.gpr .rsi = ap ∧ s'.vg.gpr .rdi = R ∧ s'.vg.gpr .r14 = (topF cA cN cf).1 ∧
      s'.vg.gpr .rbp = (BitVec.ofBool (topF cA cN cf).2).setWidth 64 ∧
      s'.vg.mem = s.vg.mem.writeW (wa fp (k + 8)) (topF cA cN cf).1 ∧
      Frame s s' [.rax, .rsi, .rdi, .rbp, .r14, .r15] := by
  obtain ⟨hfp, -, -, -, -, -, -, -, -, -, -, -, -, -, -, LF, hLF, rF⟩ := ar
  mxi_block [Rind.X86_64.Mulx4xInternal.firstTail, hrsp, hrbx, hrbp, hrsi, hX, hr14, hr15, hcf, h1, h2]

def outerTailTrace (fp : Addr) (k : Nat) : List Leak :=
  [.addr (wa fp 1), .addr (wa fp (k + 9)), .addr (wa fp 2), .addr (wa fp 3), .addr (wa fp (k + 8))]

set_option maxHeartbeats 8000000 in
theorem outerTail_ok (s : S) (k : Nat) (ap np tp rp argp fp cA cN X R E Cw : BitVec 64) (cf : Bool)
    (ar : MArr s k ap np tp rp argp fp) (hk : 8 ≤ k)
    (hrsp : s.vg.gpr .rsp = fp) (hrbx : s.vg.gpr .rbx = wa fp (k + 9)) (hrbp : s.vg.gpr .rbp = 0)
    (hrdi : s.vg.gpr .rdi = 0)
    (hrsi : s.vg.gpr .rsi = wa ap k) (hX : wa ap k + X * 1#64 = ap)
    (hr14 : s.vg.gpr .r14 = cA) (hr15 : s.vg.gpr .r15 = cN) (hcf : s.vg.cf = some cf)
    (h1 : s.vg.mem.readW (wa fp 1) 64 = X) (h2 : s.vg.mem.readW (wa fp 2) 64 = R)
    (h3 : s.vg.mem.readW (wa fp 3) 64 = E) (hC : s.vg.mem.readW (wa fp (k + 9)) 64 = Cw) :
    ∃ s', execBlock I Rind.X86_64.Mulx4xInternal.outerTail s = some (s', outerTailTrace fp k) ∧
      s'.vg.gpr .rax = X ∧ s'.vg.gpr .rsi = ap ∧ s'.vg.gpr .rdi = R ∧ s'.vg.gpr .r10 = E ∧
      s'.vg.gpr .r14 = (topT cA cN Cw cf).1 ∧
      s'.vg.gpr .rbp = (BitVec.ofBool (topT cA cN Cw cf).2).setWidth 64 ∧
      s'.vg.cf = some (decide (R.toNat < E.toNat)) ∧
      s'.vg.mem = s.vg.mem.writeW (wa fp (k + 8)) (topT cA cN Cw cf).1 ∧
      Frame s s' [.rax, .rsi, .rdi, .rbp, .r10, .r14, .r15] := by
  obtain ⟨hfp, -, -, -, -, -, -, -, -, -, -, -, -, -, -, LF, hLF, rF⟩ := ar
  mxi_block [Rind.X86_64.Mulx4xInternal.outerTail, hrsp, hrbx, hrbp, hrdi, hrsi, hX, hr14, hr15, hcf, h1, h2, h3,
    hC]


/-- `n`'s top word's address as the routine forms it, `rcx - 8` with `rcx` past `n`'s end. -/
abbrev nTop (np : Addr) (k : Nat) : Addr := np + (BitVec.ofNat 64 k - 1#64) * 8#64

theorem nTop_eq (np : Addr) (k : Nat) (hk : 0 < k) (hk64 : k < 2 ^ 64) : nTop np k = wa np (k - 1) := by
  simp only [nTop, wa]; congr 1; congr 1
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

def finalTrace (np fp : Addr) (k : Nat) : List Leak :=
  [.addr (nTop np k), .addr np, .addr (wa fp 8), .addr (wa np 1), .addr (wa np 2), .addr (wa np 3)]

set_option maxHeartbeats 8000000 in
/-- The final mask: all ones where `t` carried (`Cb`) or its top word exceeds `n`'s, and the subtraction's setup. The
frame's and `n`'s regions go to the discharger under swapped names, so it tries `n`'s first: tried first, the frame's
fails slowly on `n`'s top word's address. -/
theorem final_ok (s : S) (k : Nat) (ap np tp rp argp fp X Cb top r : BitVec 64) (n : Nat → BitVec 64)
    (ar : MArr s k ap np tp rp argp fp) (hk : 8 ≤ k)
    (hrsp : s.vg.gpr .rsp = fp) (hrbx : s.vg.gpr .rbx = wa fp (k + 9)) (hrbp : s.vg.gpr .rbp = Cb)
    (hrcx : s.vg.gpr .rcx = wa np k) (hrax : s.vg.gpr .rax = X) (hr14 : s.vg.gpr .r14 = top)
    (hXn : True → wa np k + X * 1#64 = np) (hXf : True → wa fp (k + 9) + X * 1#64 = wa fp 9)
    (hNt : s.vg.mem.readW (nTop np k) 64 = n (k - 1))
    (hN0 : s.vg.mem.readW np 64 = n 0) (hN1 : s.vg.mem.readW (wa np 1) 64 = n 1)
    (hN2 : s.vg.mem.readW (wa np 2) 64 = n 2) (hN3 : s.vg.mem.readW (wa np 3) 64 = n 3)
    (h8 : s.vg.mem.readW (wa fp 8) 64 = r) :
    ∃ s', execBlock I Rind.X86_64.Mulx4xInternal.final s = some (s', finalTrace np fp k) ∧
      s'.vg.gpr .rax = 0 - (Cb ||| (BitVec.ofBool (decide ((n (k - 1)).toNat < top.toNat))).setWidth 64) ∧
      s'.vg.gpr .rbp = np ∧ s'.vg.gpr .rdi = wa fp 9 ∧ s'.vg.gpr .rdx = r ∧ s'.vg.gpr .rcx = X.sshiftRight 5 ∧
      s'.vg.gpr .r8 = 0 ∧ s'.vg.gpr .r12 = n 0 - 1 ∧ s'.vg.gpr .r13 = n 1 ∧ s'.vg.gpr .r14 = n 2 ∧
      s'.vg.gpr .r15 = n 3 ∧ s'.vg.mem = s.vg.mem ∧
      Frame s s' [.rax, .rcx, .rdx, .rdi, .rbp, .r8, .r10, .r12, .r13, .r14, .r15] := by
  obtain ⟨hfp, -, -, ⟨oN1, -⟩, -, -, -, -, -, -, rN, -, -, -, -, LF, hLF, rF0⟩ := ar
  have rF := rN
  have rW := List.mem_append_right s.vg.rd rF0
  clear rN rF0
  mxi_block [Rind.X86_64.Mulx4xInternal.final, Nat.reduceLeDiff, Nat.reduceEqDiff, and_self, hrsp, hrbx, hrbp,
    hrcx, hrax, hr14, hXn, hXf, hNt, hN0, hN1, hN2, hN3, h8]

end rind.x86_64.mulx4xi
