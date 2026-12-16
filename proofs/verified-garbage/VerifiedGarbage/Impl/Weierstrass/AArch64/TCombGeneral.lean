module

public import VerifiedGarbage.Impl.Weierstrass.AArch64.TComb

/-! # Fixed-base table comb with general-curve complete addition

After selecting and conditionally negating the entry, the negation scratch
is available for the Montgomery representation of 3b. The entry is selected
by a loop over the table (`selectL`): the accumulators, all `n` pairs of
words of an entry, start as `(0, R)`, the entry of a zero digit, and the
entry whose index is the magnitude replaces them.
-/

@[expose] public section

namespace VG.Impl.Weierstrass.AArch64.TCombCfg

open VG VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass

/-- The vector registers of `selectL` for `c ≤ 8` pairs of words. -/
def selL (c : Nat) : SelGroup :=
  ⟨[.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7].take c,
    [.v20, .v21, .v22, .v23, .v24, .v25, .v26, .v27].take c, .v17, .v16⟩

/-- Accumulator `i` set to pair `i` of the words of `v`, through `x6`. -/
def selInit (v c i : Nat) : List Instr :=
  if wordOf v (2 * i) = 0 ∧ wordOf v (2 * i + 1) = 0 then [.vop (.movi0 ((selL c).acc.getD i .v0))]
  else const64 .x6 (wordOf v (2 * i)) ++ ([.vop (.ins .d2 ((selL c).acc.getD i .v0) 0 .x6)] : List Instr) ++
    const64 .x6 (wordOf v (2 * i + 1)) ++ ([.vop (.ins .d2 ((selL c).acc.getD i .v0) 1 .x6)] : List Instr)

/-- What the loop of `selectL` starts from: the index at zero, the
accumulators, and `x17` the pairs of entries to go through. -/
def selHeadL (K : TCombCfg) : List Instr :=
  .vop (.movi0 (selL K.M.n).idx) :: (List.range K.M.n).flatMap (selInit (K.one <<< (64 * K.M.n)) K.M.n) ++
    ([.movz .x .x17 (BitVec.ofNat 16 (K.H / 2)) 0] : List Instr)

/-- The entry at `x16 + o` in the accumulators if its index is the magnitude
(`v19`). -/
def selEntryL (K : TCombCfg) (o : Nat) : List Instr :=
  let G := selL K.M.n
  ([.vop (.add .d2 G.idx G.idx .v28), .vop (.cmeq .d2 G.mask G.idx .v19)] : List Instr) ++
    (List.range K.M.n).map (fun i => .ldrq (G.ld.getD i .v20) .x16 (o + 16 * i)) ++
    (List.range K.M.n).map (fun i => .vop (.bsel .bit (G.acc.getD i .v0) (G.ld.getD i .v20) G.mask))

/-- Two entries, and `x16` at the next. -/
def selBodyL (K : TCombCfg) : List Instr :=
  K.selEntryL 0 ++ (K.selEntryL (16 * K.M.n) ++
    ([.addImm .x .x16 .x16 (32 * K.M.n), .subImm .x .x17 .x17 1] : List Instr))

/-- `select` by a loop over the table's entries, for `E.y = E.x + 8 n` and
`n ≤ 8`. -/
def selectL (K : TCombCfg) : Prog isa :=
  .seq (.block (K.selSetup ++ selBcast ++ K.selHeadL)) <|
  .seq (.loop (.block K.selBodyL) (.nonzero .x .x17)) <|
  .block ((List.range K.M.n).map (fun i => .strq ((selL K.M.n).acc.getD i .v0) .x0 (K.E.x + 16 * i)) ++ K.selZ)

/-- `A = A + E`: `3b` at `neg`, then `sum`, a complete addition that reads it there. -/
def generalSum (K : TCombCfg) (b3 : Nat) (sum : Prog isa) : Prog isa :=
  .seq (.block (setConst K.M.n K.neg b3)) sum

def generalStep (K : TCombCfg) (b3 : Nat) (sum : Prog isa) : Prog isa :=
  .seq (.block (decCounter :: K.digit)) <| .seq K.selectL <|
    .seq (.block (negYW K.M K.w K.neg K.zero K.E.y K.bits)) (K.generalSum b3 sum)

def generalComb (K : TCombCfg) (b3 : Nat) (sum : Prog isa) : Prog isa :=
  .seq (.block K.init) (.loop (K.generalStep b3 sum) (.nonzero .x .x19))

end VG.Impl.Weierstrass.AArch64.TCombCfg
