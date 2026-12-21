module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2Avx512.Mixing
@[expose] public section
open VG VG.X86_64
open Rind.X86_64.Argon2Avx512 (z gb)
namespace Rind.Argon2.Avx512
local notation "V" => BitVec 512
local notation "G" => VG.X86_64.State

/-- Lane `i` of a register as `ZOp.exec` reads it is lane `i` of its 512 bits. -/
theorem zlane_eq (s : G) (r : XReg) (i : Nat) : s.zlane r i = lane (s.zmm r) i := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [State.zlane, State.lane, lane, State.zmm, State.ymm, BitVec.getLsbD_extractLsb', hk,
    decide_true, Bool.true_and, BitVec.getLsbD_append]
  rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with h | h | h
  · subst h; simp [hk, show k < 256 by omega]
  · subst h; simp [show ¬ 128 + k < 128 by omega, show 128 + k < 256 by omega]
  · simp only [show ¬ i < 2 by omega, ↓reduceIte, show ¬ 128 * i + k < 256 by omega,
      BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and]
    rw [show 128 * (i - 2) + k = 128 * i + k - 256 by omega]

private theorem join (x : V) : (lane x 3 ++ lane x 2) ++ (lane x 1 ++ lane x 0) = x := by
  simp only [lane]
  bv_decide

private theorem read_set (s : G) (d r : XReg) (l0 l1 l2 l3 : BitVec 128) :
    (s.setZ d l0 l1 l2 l3).zmm r = if r = d then (l3 ++ l2) ++ (l1 ++ l0) else s.zmm r := by
  by_cases h : r = d <;> simp [State.setZ, State.zmm, State.ymm, h]

private theorem mov (s : G) (d a r : XReg) :
    ((ZOp.vmovdqa64 d a).exec s).zmm r = if r = d then s.zmm a else s.zmm r := by
  simp only [ZOp.exec, read_set, zlane_eq, join]

private theorem binary (s : G) (op : ZBinOp) (d a b r : XReg) :
    ((ZOp.zbin op d a b).exec s).zmm r =
      if r = d then bin op (s.zmm a) (s.zmm b) else s.zmm r := by
  simp only [ZOp.exec, read_set, zlane_eq, bin, ofLanes]

private theorem rotate (s : G) (d a r : XReg) (n : BitVec 8) :
    ((ZOp.vprorq d a n).exec s).zmm r = if r = d then ror (s.zmm a) n else s.zmm r := by
  simp only [ZOp.exec, read_set, zlane_eq, ror, ofLanes]

private theorem permute (s : G) (d a r : XReg) (n : BitVec 8) :
    ((ZOp.vpermq d a n).exec s).zmm r = if r = d then perm (s.zmm a) n else s.zmm r := by
  have join (x : BitVec 256) : x.extractLsb' 128 128 ++ x.extractLsb' 0 128 = x := by bv_decide
  simp only [ZOp.exec, read_set, zlane_eq, perm, join]

private theorem shuffle (s : G) (d a b r : XReg) (n : BitVec 8) :
    ((ZOp.vshufi32x4 d a b n).exec s).zmm r =
      if r = d then shuf (s.zmm a) (s.zmm b) n else s.zmm r := by
  have h : ∀ x, s.zlane x = lane (s.zmm x) := fun x => funext (zlane_eq s x)
  simp only [ZOp.exec, read_set, h, shuf, ofLanes]

private theorem ror32 (x : V) : ror x 32 = rot x 32 := ror_eq x 32 (by decide)
private theorem ror24 (x : V) : ror x 24 = rot x 24 := ror_eq x 24 (by decide)
private theorem ror16 (x : V) : ror x 16 = rot x 16 := ror_eq x 16 (by decide)
private theorem ror63 (x : V) : ror x 63 = rot x 63 := ror_eq x 63 (by decide)

def run (ops : List ZOp) (g : G) := ops.foldl (fun s op => op.exec s) g

/-- This fold executes exactly the vector instructions in the assembled block. -/
theorem run_exec (ops : List ZOp) (s : Rind.X86_64.State) :
    execBlock Rind.X86_64.isa (ops.map z) s = some ({s with vg := run ops s.vg}, []) := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    rw [List.map_cons, execBlock]
    change (execBlock Rind.X86_64.isa (ops.map z) {s with vg := op.exec s.vg}).map _ = _
    rw [ih]
    rfl

abbrev Registers := V × V × V × V × V × V × V × V

def readRegs (g : G) : Registers :=
  (g.zmm .xmm0, g.zmm .xmm1, g.zmm .xmm2, g.zmm .xmm3,
   g.zmm .xmm4, g.zmm .xmm5, g.zmm .xmm6, g.zmm .xmm7)

/-- Both halves of each register run the two diagonal steps of a round. -/
def round (a b c d e f g h : V) : Registers :=
  let x := mix8 a b c d
  let y := mix8 e f g h
  let p := mix8 x.1 (perm x.2.1 57) (perm x.2.2.1 78) (perm x.2.2.2 147)
  let q := mix8 y.1 (perm y.2.1 57) (perm y.2.2.1 78) (perm y.2.2.2 147)
  (p.1, perm p.2.1 147, perm p.2.2.1 78, perm p.2.2.2 57,
    q.1, perm q.2.1 147, perm q.2.2.1 78, perm q.2.2.2 57)

/-- Swap the 256-bit halves of a register pair. -/
def halves (x y : V) : V × V := (shuf x y 68, shuf x y 238)

def quarters (x y : V) : V × V :=
  (shuf (shuf x y 68) (shuf x y 68) 216, shuf (shuf x y 238) (shuf x y 238) 216)

def unquarters (x y : V) : V × V :=
  (shuf (shuf x x 216) (shuf y y 216) 68, shuf (shuf x x 216) (shuf y y 216) 238)

def runRows (t : Registers) : Registers :=
  let (a, e, b, f, c, g, d, h) := t
  let (a, b) := halves a b
  let (e, f) := halves e f
  let (c, d) := halves c d
  let (g, h) := halves g h
  let (a, b, e, f, c, d, g, h) := round a b e f c d g h
  let (a, b) := halves a b
  let (e, f) := halves e f
  let (c, d) := halves c d
  let (g, h) := halves g h
  (a, e, b, f, c, g, d, h)

def runColumns (t : Registers) : Registers :=
  let (a, e, b, f, c, g, d, h) := t
  let (a, e) := quarters a e
  let (b, f) := quarters b f
  let (c, g) := quarters c g
  let (d, h) := quarters d h
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h
  let (a, e) := unquarters a e
  let (b, f) := unquarters b f
  let (c, g) := unquarters c g
  let (d, h) := unquarters d h
  (a, e, b, f, c, g, d, h)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem rows_spec (s : G) :
    readRegs (run Rind.X86_64.Argon2Avx512.rows s) = runRows (readRegs s) := by
  simp only [readRegs, run, Rind.X86_64.Argon2Avx512.rows, Rind.X86_64.Argon2Avx512.round,
    Rind.X86_64.Argon2Avx512.halves, gb,
    Rind.X86_64.Argon2Avx512.perm, List.foldl_append, List.foldl_cons, List.foldl_nil, binary,
    mov, rotate, permute, shuffle, reduceCtorEq, ↓reduceIte, blamka, xor_eq, ror32, ror24, ror16,
    ror63]
  rfl

theorem columns_spec (s : G) :
    readRegs (run Rind.X86_64.Argon2Avx512.columns s) = runColumns (readRegs s) := by
  simp only [readRegs, run, Rind.X86_64.Argon2Avx512.columns, Rind.X86_64.Argon2Avx512.round,
    Rind.X86_64.Argon2Avx512.quarters,
    Rind.X86_64.Argon2Avx512.unquarters, gb, Rind.X86_64.Argon2Avx512.perm, List.foldl_append,
    List.foldl_cons, List.foldl_nil, binary, rotate, permute, shuffle, reduceCtorEq, ↓reduceIte,
    blamka, xor_eq, ror32, ror24, ror16, ror63]
  rfl

end Rind.Argon2.Avx512
