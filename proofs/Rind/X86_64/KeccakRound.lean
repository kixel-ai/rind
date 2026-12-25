module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import RindIsa.X86_64.KeccakLanes
public import Rind.Exec.Keccak
@[expose] public section

/-!
# One round of `permute8`, on terms

Its instructions act on every 64-bit element alike, so `runT` follows one state's lanes as terms. The
kernel evaluates the round on them once and compares each register with what θ, ρ, π, χ and ι leave
there (`outT`), which is FIPS 202's round (`outT_eval`).
-/

open Rind.X86_64.KeccakLanes rind.spec

namespace rind.x86_64.keccakLanes

/-- A 64-bit value the round computes from one state's lanes and the round constant. -/
inductive T where
  | lane (k : Nat)
  | rc
  | xor (a b : T)
  | andn (a b : T)
  | rotl (a : T) (n : Nat)
  deriving DecidableEq

/-- Its value given lanes `L` and round constant `c`. -/
def T.eval (L : Nat → BitVec 64) (c : BitVec 64) : T → BitVec 64
  | .lane k => L k
  | .rc => c
  | .xor a b => a.eval L c ^^^ b.eval L c
  | .andn a b => ~~~a.eval L c &&& b.eval L c
  | .rotl a n => (a.eval L c).rotateLeft n

/-! ## FIPS 202's round -/

/-- ρ's offsets, lane `x + 5y` at index `x + 5y`. -/
def rho : List Nat :=
  [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]

/-- The lane π moves to column `x` of row `y`, which is in column `(x + 3y) % 5`. -/
def src (x y : Nat) : Nat := (x + 3 * y) % 5 + 5 * x

/-- θ's parity of column `x`, summed row by row. -/
def parT (x : Nat) : T :=
  .xor (.xor (.xor (.xor (.lane x) (.lane (x + 5))) (.lane (x + 10))) (.lane (x + 15))) (.lane (x + 20))

/-- Lane `x` of row `y` after θ, ρ and π. -/
def rowT (x y : Nat) : T :=
  let t := T.xor (.xor (.lane (src x y)) (parT (((x + 3 * y) % 5 + 4) % 5)))
    (.rotl (parT (((x + 3 * y) % 5 + 1) % 5)) 1)
  if rho[src x y]! = 0 then t else .rotl t rho[src x y]!

/-- χ of lane `x` of row `y`. -/
def chiT (x y : Nat) : T := .xor (rowT x y) (.andn (rowT ((x + 1) % 5) y) (rowT ((x + 2) % 5) y))

/-- Lane `k` of the round's output, ι on lane 0. -/
def outT (k : Nat) : T := if k = 0 then .xor (chiT 0 0) .rc else chiT (k % 5) (k / 5)

theorem rotateLeft_zero (x : BitVec 64) : x.rotateLeft 0 = x := by
  rw [BitVec.rotateLeft_def]
  simp [BitVec.ushiftRight_eq_zero (show 64 ≤ 64 by omega)]

/-! The round's intermediate values, grouped as `keccakRound` groups them. -/

def colC (L : Nat → BitVec 64) (x : Nat) : BitVec 64 :=
  L x ^^^ (L (x + 5) ^^^ (L (x + 10) ^^^ (L (x + 15) ^^^ L (x + 20))))

def colD (L : Nat → BitVec 64) (x : Nat) : BitVec 64 :=
  colC L ((x + 4) % 5) ^^^ (colC L ((x + 1) % 5)).rotateLeft 1

def laneB (L : Nat → BitVec 64) (x y : Nat) : BitVec 64 :=
  (L (src x y) ^^^ colD L ((x + 3 * y) % 5)).rotateLeft rho[src x y]!

theorem parT_eval (L : Nat → BitVec 64) (c : BitVec 64) (x : Nat) : (parT x).eval L c = colC L x := by
  simp only [parT, T.eval, colC, BitVec.xor_assoc]

theorem rowT_eval (L : Nat → BitVec 64) (c : BitVec 64) (x y : Nat) : (rowT x y).eval L c = laneB L x y := by
  have e : (T.xor (.xor (.lane (src x y)) (parT (((x + 3 * y) % 5 + 4) % 5)))
      (.rotl (parT (((x + 3 * y) % 5 + 1) % 5)) 1)).eval L c = L (src x y) ^^^ colD L ((x + 3 * y) % 5) := by
    simp only [T.eval, parT_eval, colD, BitVec.xor_assoc]
  unfold rowT laneB
  split
  · rename_i h; rw [e, h, rotateLeft_zero]
  · rw [T.eval, e]

theorem chiT_eval (L : Nat → BitVec 64) (c : BitVec 64) (x y : Nat) :
    (chiT x y).eval L c = laneB L x y ^^^ (~~~laneB L ((x + 1) % 5) y &&& laneB L ((x + 2) % 5) y) := by
  simp only [chiT, T.eval, rowT_eval]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem round_eval (L : Nat → BitVec 64) (c : BitVec 64) :
    (List.range 25).map (fun k => (outT k).eval L c) = keccakRound c ((List.range 25).map L) := by
  rw [show List.range 25 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21, 22, 23, 24] from rfl]
  simp only [List.map_cons, List.map_nil, outT, T.eval, chiT_eval, laneB, colD, colC, src, rho,
    keccakRound, keccakRoundWith, List.getElem!_cons_succ, List.getElem!_cons_zero, rotateLeft_zero, Nat.reduceAdd,
    Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv, ↓reduceIte, Nat.succ_ne_zero]

/-- The terms are FIPS 202's round. -/
theorem outT_eval (L : Nat → BitVec 64) (c : BitVec 64) {k : Nat} (hk : k < 25) :
    (outT k).eval L c = (keccakRound c ((List.range 25).map L))[k]! := by
  have e := congrArg (·[k]!) (round_eval L c)
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk] at e
  simpa only [Option.map_some, Option.getD_some] using e

/-! ## The code -/

def set (e : Nat → T) (d : Nat) (t : T) (r : Nat) : T := bif Nat.beq r d then t else e r

/-- The register an instruction writes, and what it writes there. -/
def Op.dst : Op → Nat
  | .mov d _ | .xor d _ _ | .xor3 d _ _ | .chi d _ _ | .ror d _ _ | .rc d => d

def Op.term (e : Nat → T) : Op → T
  | .mov _ a => e a
  | .xor _ a b => .xor (e a) (e b)
  | .xor3 d a b => .xor (.xor (e d) (e a)) (e b)
  | .chi d a b => .xor (e d) (.andn (e a) (e b))
  | .ror _ a n => .rotl (e a) (64 - n)
  | .rc _ => .rc

def runT (e : Nat → T) (ops : List Op) : Nat → T := ops.foldl (fun e op => set e (Op.dst op) (Op.term e op)) e

/-- Whether an instruction names registers there are, and rotates by a count there is. -/
def Op.ok : Op → Bool
  | .mov d a => d < 32 && a < 32
  | .xor d a b | .xor3 d a b | .chi d a b => d < 32 && a < 32 && b < 32
  | .ror d a n => d < 32 && a < 32 && 0 < n && n < 64
  | .rc d => d < 32

set_option maxRecDepth 100000 in
theorem round_ok : round.all Op.ok = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem round_run : ((List.range 25).all fun k => runT .lane round k == outT k) = true := by decide +kernel

end rind.x86_64.keccakLanes
