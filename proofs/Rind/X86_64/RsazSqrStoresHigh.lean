module
public import Rind.X86_64.RsazSqrStores
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.rsaz
open rind.x86_64.rsaz_mul

set_option linter.unusedSimpArgs false

namespace rind.x86_64.rsaz_sqr

namespace storesHigh

def code : List Ins := (Rind.X86_64.RsazSqr.reduceTail.drop 60).take 55

def leaks (R : Addr) : List Leak :=
  [.addr (R + 128#64), .addr (R + 160#64), .addr (R + 192#64), .addr (R + 224#64), .addr (R + 256#64)]

structure Post (s u : S) (R : Addr) (w : Nat → BitVec 64) : Prop where
  mem : u.vg.mem =
    ((((s.vg.mem.writeW (R + 128#64) (pack (twice w) 0)).writeW
      (R + 160#64) (pack (twice w) 1)).writeW
      (R + 192#64) (pack (twice w) 2)).writeW
      (R + 224#64) (pack (twice w) 3)).writeW
      (R + 256#64) (pack (twice w) 4)
  row1 : u.vg.ymm .xmm1 = s.vg.ymm .xmm1
  row2 : u.vg.ymm .xmm2 = s.vg.ymm .xmm2
  row3 : u.vg.ymm .xmm3 = s.vg.ymm .xmm3
  row4 : Holds u .xmm4 (twice w) 0
  row5 : Holds u .xmm5 (twice w) 1
  row6 : Holds u .xmm6 (twice w) 2
  row7 : Holds u .xmm7 (twice w) 3
  row8 : Holds u .xmm8 (twice w) 4
  mask : Masked u
  gpr : u.vg.gpr = s.vg.gpr
  rd : u.vg.rd = s.vg.rd
  wr : u.vg.wr = s.vg.wr
  lo : u.lo = s.lo

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Two parallel carry passes and the stores for this group. -/
theorem run (s : S) (R : Addr) (w : Nat → BitVec 64)
    (hrdi : s.vg.gpr .rdi = R + 128#64)
    (wR : ∀ c, c + 32 ≤ 288 → InRegions s.vg.wr (R + BitVec.ofNat 64 c) 32)
    (hm : Masked s)
    (y4 : Holds s .xmm4 w 0)
    (y5 : Holds s .xmm5 w 1)
    (y6 : Holds s .xmm6 w 2)
    (y7 : Holds s .xmm7 w 3)
    (y8 : Holds s .xmm8 w 4)
    : ∃ u, execBlock I code s = some (u, leaks R) ∧ Post s u R w := by
  obtain ⟨y9, y15⟩ := hm
  simp only [Holds, Nat.reduceMul, Nat.reduceAdd] at y4 y5 y6 y7 y8 y9 y15
  sqr_store_run [code, y4.1, y4.2, y5.1, y5.2, y6.1, y6.2, y7.1, y7.2, y8.1, y8.2, y9.1, y9.2, y15.1, y15.2]

end storesHigh

end rind.x86_64.rsaz_sqr
