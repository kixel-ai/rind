module

public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.Sum

/-! # `vg_<curve>_mul` by calls of the verification's complete addition

For the curves whose field has a shared product: the ladder's doubling and
addition are both `GeneralSum.sum`, `R = R + T`. A bit doubles `R` (`T = R`),
then adds the point if it is set, else the point at infinity: `T` is chosen
by the bit's mask, and nothing else depends on it. -/

@[expose] public section
namespace VG.Impl.Ecdsa.Verify.AArch64.GeneralMul
open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64

variable (c : Ecdsa.AArch64.Cfg)

/-- `[o] = [a]`, `2 m` words by pairs, through `v31` (which no sum keeps). -/
def copyQ : Nat → Nat → Nat → List Instr
  | 0, _, _ => []
  | m + 1, o, a => [.ldrq .v31 .x0 a, .strq .v31 .x0 o] ++ copyQ m (o + 16) (a + 16)

/-- `T = R`, whose coordinates are consecutive. -/
def copyR : List Instr :=
  copyQ (3 * c.n / 2) (c.sl TX) (c.sl RX) ++
    copy (3 * c.n % 2) (c.sl TX + 16 * (3 * c.n / 2)) (c.sl RX + 16 * (3 * c.n / 2))

/-- `[o] = [b]` masked with `x3`, `n` words, through `x1`. -/
def andWords : Nat → Nat → Nat → List Instr
  | 0, _, _ => []
  | k + 1, o, b => [ld .x1 b, .logic .and .x .x1 .x1 .x3, st .x1 o] ++ andWords k (o + 8) (b + 8)

/-- `T` = the point if the mask `x3` is all ones, else the point at infinity. -/
def choose : List Instr :=
  andWords c.n (c.sl TX) (c.sl ACC) ++ (sel c.n (c.sl TY) (c.sl ONEP) (c.sl PT) ++
    andWords c.n (c.sl TZ) (c.sl ONEP))

/-- An iteration, for the bit `x19 - 1`: `R = 2 R`, then `R = R + T` for `T`
the point (at `ACC`, `PT` and `ONEP`) or the point at infinity. -/
def step : Prog isa :=
  .seq (.block (decCounter :: copyR c)) <|
  .seq (GeneralSum.sum c) <|
  .seq (.block (bitMask (bitsAt c.n 0) ++ choose c))
    (GeneralSum.sum c)

/-- The function's body: `Cfg.mulBody` with this ladder, and `3 b R mod p` at
`EXPP`'s slot. -/
def mulBody : Prog isa :=
  .seq (bits (c.sl K) (bitsAt c.n 0) (8 * c.n)) <|
  .seq (.block (copy c.n (c.sl ACC) (c.sl RX) ++ copy c.n (c.sl PT) (c.sl RY) ++
    copy c.n (c.sl RX) (c.sl ZERO) ++ copy c.n (c.sl RY) (c.sl ONEP) ++ copy c.n (c.sl RZ) (c.sl ZERO))) <|
  .seq (.block [.movz .x .x19 (BitVec.ofNat 16 (64 * c.n)) 0]) (.loop (step c) (.nonzero .x .x19))

/-- The registers the function keeps past the table of bits: `Cfg.invKept`,
and the link, which its calls change. -/
def kept : List Reg := .x30 :: c.invKept

def mulFn : Prog isa :=
  .seq (.block (stAll (kept c) c.mulSave)) (.seq (mulBody c) (.block (ldAll (kept c) c.mulSave)))

/-- `R = [k]P` for the `k` in `K`'s slot and the point at `px`, `py` (affine,
Montgomery's form), by a call of the function `name`, with `3 b R mod p` at
`EXPP`'s slot. -/
def mulAt (name : String) (px py : Nat) : Prog isa :=
  .seq (.block (copy c.n (c.sl RX) (c.sl px) ++ copy c.n (c.sl RY) (c.sl py) ++
    setConst c.n (c.sl EXPP) (c.mont (3 * c.C.b))))
    (Cfg.invCall name (mulFn c))

end VG.Impl.Ecdsa.Verify.AArch64.GeneralMul
