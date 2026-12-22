module
public import Rind.Exec.Clmul
@[expose] public section

namespace rind.vale

open rind.simd

def lo (x : BitVec 128) : BitVec 64 := x.extractLsb' 0 64

def hi (x : BitVec 128) : BitVec 64 := x.extractLsb' 64 64

def swap (x : BitVec 128) : BitVec 128 := lo x ++ hi x

def c64 : BitVec 64 := 0xc200000000000000#64

def mulModel (a b : BitVec 128) : BitVec 128 :=
  let lo1 := clmul (lo a) (lo b)
  let hi1 := clmul (hi a) (hi b)
  let mi := clmul (lo (swap a ^^^ a)) (lo (swap b ^^^ b))
  let mi2 := mi ^^^ lo1 ^^^ hi1
  let mi5 := mi2 ^^^ swap lo1 ^^^ clmul c64 (lo lo1)
  hi1 ^^^ swap mi5 ^^^ clmul c64 (lo mi5)

/-- `shift_key_1` on a 128-bit value: shifted left once, with the reflected
modulus added back if the top bit fell out. -/
def skBV (h : BitVec 128) : BitVec 128 :=
  (h <<< 1) ^^^ if h.getLsbD 127 then 0xc2000000000000000000000000000001#128 else 0

end rind.vale
