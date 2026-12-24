module
public import Rind.X86_64.Mul4xFinal
public import RindIsa.X86_64.MontNohw
@[expose] public section

/-! The scalar final subtraction and selection. The scratch overwrite is
the public width, and covers the low k words only. -/

open VG VG.X86_64 Rind.X86_64.MontNohw rind.x86_64.asm rind.x86_64.mul4x
namespace rind.x86_64.montNohw
set_option linter.unusedSimpArgs false

theorem subtractStart_ok (s : S) (k : Nat) (ap bp np n0p tp x : Addr)
    (ar : Arrays s k ap bp np n0p tp) (hrsp : s.vg.gpr .rsp = tp)
    (hr9 : s.vg.gpr .r9 = BitVec.ofNat 64 k) (hT : s.vg.mem.readW tp 64 = x) :
    ∃ s', execBlock I subtractStart s = some (s', [.addr tp]) ∧
      s'.vg.gpr .rax = x ∧ s'.vg.gpr .r14 = 0 ∧ s'.vg.gpr .r15 = BitVec.ofNat 64 k ∧
      s'.vg.cf = some false ∧ s'.vg.mem = s.vg.mem ∧ Frame s s' [.rax, .r14, .r15] := by
  obtain ⟨hk, hap, hbp, hnp, hn0p, htp, sepA, sepB, sepN, sepN0, rA, rB, rN, rN0, LT, hLT, rT⟩ := ar
  tail_block [subtractStart, hrsp, hr9, hT]

def subtractTrace (np tp rp : Addr) (j : Nat) : List Leak :=
  [.addr (wa np j), .addr (wa rp j), .addr (wa tp (j + 1))]

theorem subtract_ok (s : S) (k j c : Nat) (ap bp np n0p tp rp : Addr) (t n : Nat → Addr)
    (hj : j < k) (ar : Arrays s k ap bp np n0p tp) (out : Out s k np tp rp)
    (hrdi : s.vg.gpr .rdi = rp) (hrcx : s.vg.gpr .rcx = np) (hrsp : s.vg.gpr .rsp = tp)
    (hr14 : s.vg.gpr .r14 = BitVec.ofNat 64 j) (hr15 : s.vg.gpr .r15 = BitVec.ofNat 64 c)
    (hrax : s.vg.gpr .rax = t j) (hcf : s.vg.cf = some (borrow t n j))
    (hN : s.vg.mem.readW (wa np j) 64 = n j) (hT : s.vg.mem.readW (wa tp (j + 1)) 64 = t (j + 1)) :
    ∃ s', execBlock I subtract s = some (s', subtractTrace np tp rp j) ∧
      s'.vg.gpr .rax = t (j + 1) ∧ s'.vg.cf = some (borrow t n (j + 1)) ∧
      s'.vg.gpr .r14 = BitVec.ofNat 64 (j + 1) ∧ s'.vg.gpr .r15 = BitVec.ofNat 64 c - 1 ∧
      s'.vg.zf = some (BitVec.ofNat 64 c - 1 == 0) ∧
      s'.vg.mem = s.vg.mem.writeW (wa rp j) (diff t n j) ∧ Frame s s' [.rax, .r14, .r15] := by
  obtain ⟨hk, hap, hbp, hnp, hn0p, htp, sepA, sepB, sepN, sepN0, rA, rB, rN, rN0, LT, hLT, rT⟩ := ar
  obtain ⟨hrp, sepPT, sepPN, rP⟩ := out
  tail_block [subtract, hrdi, hrcx, hrsp, hr14, hr15, hrax, hcf, hN, hT]

theorem masks_ok (s : S) (k : Nat) (t n : Nat → Addr)
    (hr9 : s.vg.gpr .r9 = BitVec.ofNat 64 k) (hrax : s.vg.gpr .rax = t k)
    (hcf : s.vg.cf = some (borrow t n k)) :
    ∃ s', execBlock I masks s = some (s', []) ∧
      s'.vg.gpr .rax = mask t n k ∧ s'.vg.gpr .rbx = -1 ^^^ mask t n k ∧
      s'.vg.gpr .r14 = 0 ∧ s'.vg.gpr .r15 = BitVec.ofNat 64 k ∧ s'.vg.mem = s.vg.mem ∧
      Frame s s' [.rax, .rbx, .r14, .r15] := by
  tail_block [masks, hr9, hrax, hcf]

def selectTrace (tp rp : Addr) (j : Nat) : List Leak :=
  [.addr (wa rp j), .addr (wa tp j), .addr (wa tp j), .addr (wa rp j)]

theorem selectWord_ok (s : S) (k j c : Nat) (ap bp np n0p tp rp x d mk : Addr)
    (hj : j < k) (ar : Arrays s k ap bp np n0p tp) (out : Out s k np tp rp)
    (hrdi : s.vg.gpr .rdi = rp) (hrsp : s.vg.gpr .rsp = tp) (hr9 : s.vg.gpr .r9 = BitVec.ofNat 64 k)
    (hr14 : s.vg.gpr .r14 = BitVec.ofNat 64 j) (hr15 : s.vg.gpr .r15 = BitVec.ofNat 64 c)
    (hrax : s.vg.gpr .rax = mk) (hrbx : s.vg.gpr .rbx = -1 ^^^ mk)
    (hD : s.vg.mem.readW (wa rp j) 64 = d) (hT : s.vg.mem.readW (wa tp j) 64 = x) :
    ∃ s', execBlock I selectWord s = some (s', selectTrace tp rp j) ∧
      s'.vg.gpr .r14 = BitVec.ofNat 64 (j + 1) ∧ s'.vg.gpr .r15 = BitVec.ofNat 64 c - 1 ∧
      s'.vg.zf = some (BitVec.ofNat 64 c - 1 == 0) ∧
      s'.vg.mem = (s.vg.mem.writeW (wa tp j) (BitVec.ofNat 64 k)).writeW (wa rp j)
        ((x &&& mk) ||| (d &&& (-1 ^^^ mk))) ∧ Frame s s' [.rcx, .rdx, .r14, .r15] := by
  obtain ⟨hk, hap, hbp, hnp, hn0p, htp, sepA, sepB, sepN, sepN0, rA, rB, rN, rN0, LT, hLT, rT⟩ := ar
  obtain ⟨hrp, sepPT, sepPN, rP⟩ := out
  tail_block [selectWord, hrdi, hrsp, hr9, hr14, hr15, hrax, hrbx, hD, hT, signExtend_one]

end rind.x86_64.montNohw
