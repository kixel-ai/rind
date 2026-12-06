module
public import RindIsa.X86_64.Mulx4xInternal
public import Rind.X86_64.Sqrx8xSpec
public import Rind.X86_64.Mul4xTailAsm
@[expose] public section

/-! # bn_mulx4x_internal's contract

`bn_powerx5`'s multiplication `rp = a · table[p] / 2^(64k) mod n`, which gathers entry `p` of a table of 32 entries,
interleaved word by word, by masks rather than by index, so that its accesses do not depend on `p`. It runs on its
caller's frame, at `fp`, its stack pointer: the return address at word 0; slots at words 1 to 4, which it writes, and
5, `n0`, which it reads; `rp` at word 8; from word 9, `t`'s `k` words and a carry word; and the gather's sixteen
16-byte masks from byte `8k + 88`. It reads `p`, a 32-bit integer, at `argp + 8`, where `bn_powerx5`'s stack
argument is, and the masks' increments, `incWords`, at the static `incName`. -/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.mul4x

namespace rind.x86_64.mulx4xi

/-- `len` bytes at `p` apart from the frame's `8k + 344` bytes at `fp`, its return address and what it writes,
without wrapping. -/
abbrev Away (p : Addr) (len : Nat) (fp : Addr) (k : Nat) : Prop :=
  p.toNat + len ≤ 2 ^ 64 ∧ (p.toNat + len ≤ fp.toNat ∨ fp.toNat + (8 * k + 344) ≤ p.toNat)

/-- What the routine reaches: `a`'s, `n`'s, and `rp`'s `k` words, the table's `32k`, `p`'s word, the increments,
and the frame; the frame overlaps none of the others, nor `rp` `n`, and none wraps. `rp` may be `a` or overlap the
table, which the routine reads before it writes `rp`. -/
structure MArr (s : S) (k : Nat) (ap np tp rp argp fp : Addr) : Prop where
  hfp : fp.toNat + (8 * k + 344) ≤ 2 ^ 64
  htp : tp.toNat + 256 * k + 256 ≤ 2 ^ 64
  oA : Away ap (8 * k) fp k
  oN : Away np (8 * k) fp k
  oT : Away tp (256 * k) fp k
  oP : Away rp (8 * k) fp k
  oW : Away (argp + 8) 8 fp k
  oI : Away (s.vg.syms Rind.X86_64.Mulx4xInternal.incName) 32 fp k
  sepPN : rp.toNat + 8 * k ≤ np.toNat ∨ np.toNat + 8 * k ≤ rp.toNat
  rA : ⟨ap, 8 * k⟩ ∈ s.vg.rd ++ s.vg.wr
  rN : ⟨np, 8 * k⟩ ∈ s.vg.rd ++ s.vg.wr
  rT : ⟨tp, 256 * k⟩ ∈ s.vg.rd ++ s.vg.wr
  rW : ⟨argp + 8, 8⟩ ∈ s.vg.rd ++ s.vg.wr
  rI : ⟨s.vg.syms Rind.X86_64.Mulx4xInternal.incName, 32⟩ ∈ s.vg.rd ++ s.vg.wr
  rP : ⟨rp, 8 * k⟩ ∈ s.vg.wr
  rF : ∃ L, (8 * k + 344) ≤ L ∧ ⟨fp, L⟩ ∈ s.vg.wr

/-- The routine's entry, as `bn_powerx5` calls it: `-8k` in `r9`, the pointers in `rsi`, `rdi`, `rcx`, `rdx`, and
`rax`; `k` a multiple of eight from eight, below `2^29`; the frame 16-byte aligned past its return address, and the
table and the increments 16-byte aligned, as `movdqa` needs; `a`'s and `n`'s words, and the table's entry `p`'s, `b`;
`n0 = -n⁻¹ mod 2^64` at slot 5; and `p` below 32. -/
structure InPre (s : S) (k : Nat) (ap np tp rp argp fp : Addr) (a n b : Nat → BitVec 64) (n0 : BitVec 64)
    (p : Nat) : Prop where
  k8 : 8 ≤ k
  k0 : k % 8 = 0
  k29 : k < 2 ^ 29
  ar : MArr s k ap np tp rp argp fp
  rsp : s.vg.gpr .rsp = fp
  r9 : s.vg.gpr .r9 = BitVec.ofNat 64 (2 ^ 64 - 8 * k)
  rsi : s.vg.gpr .rsi = ap
  rdi : s.vg.gpr .rdi = rp
  rcx : s.vg.gpr .rcx = np
  rdx : s.vg.gpr .rdx = tp
  rax : s.vg.gpr .rax = argp
  al : (fp.toNat + 8) % 16 = 0
  alT : tp.toNat % 16 = 0
  alI : (s.vg.syms Rind.X86_64.Mulx4xInternal.incName).toNat % 16 = 0
  hA : ∀ i < k, s.vg.mem.readW (wa ap i) 64 = a i
  hN : ∀ i < k, s.vg.mem.readW (wa np i) 64 = n i
  hB : ∀ i < k, s.vg.mem.readW (wa tp (32 * i + p)) 64 = b i
  hI : ∀ i < 4, s.vg.mem.readW (wa (s.vg.syms Rind.X86_64.Mulx4xInternal.incName) i) 64 =
    Rind.X86_64.Mulx4xInternal.incWords.getD i 0
  s5 : s.vg.mem.readW (wa fp 5) 64 = n0
  n0 : ((n 0).toNat * n0.toNat + 1) % 2 ^ 64 = 0
  pw : (s.vg.mem.readW (argp + 8) 32).toNat = p
  p32 : p < 32

/-- `M'` matches `M` but in slots 1 to 4, from word 8 to the frame's end, and `rp`'s `k` words. -/
def Keeps (M M' : Mem) (fp rp : Addr) (k : Nat) : Prop :=
  ∀ y, 32 ≤ (y - wa fp 1).toNat → 8 * k + 280 ≤ (y - wa fp 8).toNat → 8 * k ≤ (y - rp).toNat → M' y = M y

/-- The routine's result: `rp`'s `k` words times `2^(64k)` are `a·b` modulo `n`; memory is as it was but in the
frame and `rp`; and the stack pointer, the regions, and the rest of the state but the general-purpose and XMM
registers and the flags are as they were. -/
structure InPost (s s' : S) (k : Nat) (np rp fp : Addr) (a n b : Nat → BitVec 64) : Prop where
  mont : val (fun i => s'.vg.mem.readW (wa rp i) 64) k * 2 ^ (64 * k) % val n k = val a k * val b k % val n k
  keeps : Keeps s.vg.mem s'.vg.mem fp rp k
  frame : FrameX s s' [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

/-- The contract, for a trace `mT` of the routine's width, pointers, the increments' address, and frame, none of
which depends on `p`. -/
def Internal (mT : Nat → Addr → Addr → Addr → Addr → Addr → Addr → Addr → List Leak) : Prop :=
  ∀ s k ap np tp rp argp fp a n b n0 p, InPre s k ap np tp rp argp fp a n b n0 p →
    ∃ s', Exec I Rind.X86_64.Mulx4xInternal.prog s
      (mT k ap np tp rp argp (s.vg.syms Rind.X86_64.Mulx4xInternal.incName) fp) s' ∧
      InPost s s' k np rp fp a n b

end rind.x86_64.mulx4xi
