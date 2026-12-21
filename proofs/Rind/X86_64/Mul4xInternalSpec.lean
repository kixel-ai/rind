module
public import RindIsa.X86_64.Mul4xInternal
public import Rind.X86_64.Mulx4xInternalSpec
@[expose] public section

/-! # bn_mul4x_internal's contract

`bn_power5`'s multiplication, `bn_mulx4x_internal`'s (`Mulx4xInternalSpec`) without BMI2 and ADX: `rp = a · table[p]
/ 2^(64k) mod n`, gathering entry `p` by masks, on the same frame, with the same regions (`mulx4xi.MArr`) and result
(`mulx4xi.InPost`). It takes `8k` in `r9` rather than `-8k`, and `n0` through its address, slot 5, in `r8`. -/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.mul4x

namespace rind.x86_64.mul4xi

/-- The routine's entry, as `bn_power5` calls it: `mulx4xi.InPre` but `8k` in `r9` and slot 5's address in `r8`. -/
structure InPre (s : S) (k : Nat) (ap np tp rp argp fp : Addr) (a n b : Nat → BitVec 64) (n0 : BitVec 64)
    (p : Nat) : Prop where
  k8 : 8 ≤ k
  k0 : k % 8 = 0
  k29 : k < 2 ^ 29
  ar : mulx4xi.MArr s k ap np tp rp argp fp
  rsp : s.vg.gpr .rsp = fp
  r9 : s.vg.gpr .r9 = BitVec.ofNat 64 (8 * k)
  r8 : s.vg.gpr .r8 = wa fp 5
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

/-- The contract, for a trace `mT` of the routine's width, pointers, the increments' address, and frame, none of
which depends on `p`. -/
def Internal (mT : Nat → Addr → Addr → Addr → Addr → Addr → Addr → Addr → List Leak) : Prop :=
  ∀ s k ap np tp rp argp fp a n b n0 p, InPre s k ap np tp rp argp fp a n b n0 p →
    ∃ s', Exec I Rind.X86_64.Mul4xInternal.prog s
      (mT k ap np tp rp argp (s.vg.syms Rind.X86_64.Mulx4xInternal.incName) fp) s' ∧
      mulx4xi.InPost s s' k np rp fp a n b

end rind.x86_64.mul4xi
