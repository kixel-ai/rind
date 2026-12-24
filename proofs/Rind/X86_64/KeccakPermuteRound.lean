module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.KeccakPermuteSim
public import Rind.Exec.Keccak
@[expose] public section

/-!
# One round of `sha3_keccak4x_avx2::permute`, checked by evaluation

The terms each lane of a round's output takes, in the order and grouping the
rounds compute them, and the proof that they are `keccakRound`'s. The kernel
then runs the round's code on terms (`arun`) and compares.
-/

open VG VG.X86_64 Rind.X86_64.KeccakPermute rind.spec

namespace rind.x86_64.keccakPermute

/-- θ's parity of column `x` of the lanes `f`, summed row by row. -/
def parT (f : Nat → T) (x : Nat) : T :=
  .xor (.xor (.xor (.xor (f x) (f (x + 5))) (f (x + 10))) (f (x + 15))) (f (x + 20))

/-- θ's mix for column `x`. -/
def thetaT (x : Nat) : T := .xor (.rotl (parT .lane ((x + 1) % 5)) 1) (parT .lane ((x + 4) % 5))

def rotT (t : T) (n : Nat) : T := if n = 0 then t else .rotl t n

/-- Lane `x` of row `y` after θ, ρ and π. -/
def rowT (x y : Nat) : T := rotT (.xor (thetaT ((x + 3 * y) % 5)) (.lane (src x y))) rho[src x y]!

/-- χ of lane `x` of row `y`. -/
def chiT (x y : Nat) : T := .xor (.andn (rowT ((x + 1) % 5) y) (rowT ((x + 2) % 5) y)) (rowT x y)

/-- Lane `k` of the round's output, ι on lane 0. -/
def nextT (k : Nat) : T := if k = 0 then .xor (chiT 0 0) .rc else chiT (k % 5) (k / 5)

theorem rotateLeft_zero (x : BitVec 64) : x.rotateLeft 0 = x := by
  rw [BitVec.rotateLeft_def]
  simp [BitVec.ushiftRight_eq_zero (show 64 ≤ 64 by omega)]

/-! FIPS 202's round's intermediate values, grouped as `keccakRound` groups them. -/

def colC (L : Nat → BitVec 64) (x : Nat) : BitVec 64 :=
  L x ^^^ (L (x + 5) ^^^ (L (x + 10) ^^^ (L (x + 15) ^^^ L (x + 20))))

def colD (L : Nat → BitVec 64) (x : Nat) : BitVec 64 :=
  colC L ((x + 4) % 5) ^^^ (colC L ((x + 1) % 5)).rotateLeft 1

def laneB (L : Nat → BitVec 64) (x y : Nat) : BitVec 64 :=
  (L (src x y) ^^^ colD L ((x + 3 * y) % 5)).rotateLeft rho[src x y]!

theorem parT_eval (L : Nat → BitVec 64) (c : BitVec 64) (x : Nat) :
    (parT .lane x).eval L c = colC L x := by
  simp only [parT, T.eval, colC, BitVec.xor_assoc]

theorem thetaT_eval (L : Nat → BitVec 64) (c : BitVec 64) (x : Nat) :
    (thetaT x).eval L c = colD L x := by
  simp only [thetaT, T.eval, parT_eval, colD]
  exact BitVec.xor_comm ..

theorem rowT_eval (L : Nat → BitVec 64) (c : BitVec 64) (x y : Nat) :
    (rowT x y).eval L c = laneB L x y := by
  unfold rowT rotT laneB
  split
  · rename_i h
    rw [h, rotateLeft_zero]
    simp only [T.eval, thetaT_eval]
    exact BitVec.xor_comm ..
  · simp only [T.eval, thetaT_eval]
    rw [BitVec.xor_comm]

theorem chiT_eval (L : Nat → BitVec 64) (c : BitVec 64) (x y : Nat) :
    (chiT x y).eval L c =
      laneB L x y ^^^ (~~~laneB L ((x + 1) % 5) y &&& laneB L ((x + 2) % 5) y) := by
  simp only [chiT, T.eval, rowT_eval]
  exact BitVec.xor_comm ..

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- The terms are FIPS 202's round. -/
theorem nextT_eval (L : Nat → BitVec 64) (c : BitVec 64) :
    (List.range 25).map (fun k => (nextT k).eval L c) = keccakRound c ((List.range 25).map L) := by
  rw [show List.range 25 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21, 22, 23, 24] from rfl]
  simp only [List.map_cons, List.map_nil, nextT, T.eval, chiT_eval, laneB, colD, colC, src, rho,
    keccakRound, keccakRoundWith, List.getElem!_cons_succ, List.getElem!_cons_zero, rotateLeft_zero, Nat.reduceAdd,
    Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv, ↓reduceIte, Nat.succ_ne_zero, OfNat.ofNat_ne_zero]

/-! ## The round's code, run on terms -/

/-- What a round knows when it starts: θ's parities in YMM0–YMM4. -/
def start : Abs where
  regs r := if r = .xmm0 then some (parT .lane 0) else if r = .xmm1 then some (parT .lane 1)
    else if r = .xmm2 then some (parT .lane 2) else if r = .xmm3 then some (parT .lane 3)
    else if r = .xmm4 then some (parT .lane 4) else none
  out _ := none

/-- `enter` before it counts the round: θ, and the first row with ι. -/
def enterVec : List Rind.X86_64.Instr := theta ++ lanes 0 ++ chi0

/-- `head` before it swaps the buffers: the other four rows. -/
def headVec : List Rind.X86_64.Instr := (List.range' 1 4).flatMap fun y => lanes y ++ chi y

theorem enter_eq : enter = enterVec ++ [.vg (.alu32 .sub .rax (.imm 1))] := by
  simp [enter, enterVec]

theorem head_eq : head = headVec ++ [.xchg .rdi .rsi, .vg (.alu .add .rdx (.imm 32))] := rfl

/-- Whether `a` knows lanes `ks` of the output and that YMM0–YMM4 hold its parities. -/
def done (a : Abs) (ks : List Nat) (pars : Bool) : Bool :=
  ks.all (fun k => a.out k == some (nextT k)) &&
    (!pars || (List.range 5).all fun x => a.regs (c x) == some (parT nextT x))

theorem enter_some : (arun start enterVec).isSome = true := by decide +kernel

/-- What a round knows after `enter`. -/
def entered : Abs := (arun start enterVec).get enter_some

theorem arun_enter : arun start enterVec = some entered := (Option.some_get _).symm

theorem head_some : (arun entered headVec).isSome = true := by decide +kernel

/-- What a round knows after the rest of `head`. -/
def headed : Abs := (arun entered headVec).get head_some

theorem arun_head : arun entered headVec = some headed := (Option.some_get _).symm

/-- `enter` writes the first row. -/
theorem entered_done : done entered (List.range 5) false = true := by decide +kernel

/-- `head` writes the other four, and the next round's parities. -/
theorem headed_done : done headed (List.range 25) true = true := by decide +kernel

end rind.x86_64.keccakPermute
