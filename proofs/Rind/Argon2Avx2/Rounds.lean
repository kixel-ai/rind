module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2Avx2.Mixing
@[expose] public section
open rind.simd VG VG.X86_64 Rind.X86_64.Argon2Avx2
namespace Rind.Argon2.Avx2
local notation "V" => BitVec 256
local notation "G" => VG.X86_64.State

/-- For two contiguous rows, each register holds four successive words. -/
def shift (n : Nat) (x : V) : V := ofLanes64x4 fun i => lane64x4 x ((i + n) % 4)

/-- A column register holds two words from each of two columns. -/
def across (x y : V) : V :=
  lane64x4 y 2 ++ lane64x4 x 3 ++ lane64x4 y 0 ++ lane64x4 x 1

def select (x y : V) (n : BitVec 8) : V :=
  blendDwords (half x 1) (half y 1) (n.extractLsb' 4 4) ++
  blendDwords (half x 0) (half y 0) (n.extractLsb' 0 4)

private theorem left (x y : V) : permQwords (select x y 51) 177 = across x y := by
  simp only [permQwords, qword256, select, half, blendDwords, ofDwords, dword, across, lane64x4]
  bv_decide

private theorem right (x y : V) : permQwords (select x y 204) 177 = across y x := by
  simp only [permQwords, qword256, select, half, blendDwords, ofDwords, dword, across, lane64x4]
  bv_decide

private theorem one (x : V) : permQwords x 57 = shift 1 x := rfl
private theorem two (x : V) : permQwords x 78 = shift 2 x := rfl
private theorem three (x : V) : permQwords x 147 = shift 3 x := rfl

private theorem high (s : G) (r : XReg) : half (s.ymm r) 1 = s.lane r 1 := by
  simp [half, VG.X86_64.State.ymm, VG.X86_64.State.lane]
  bv_decide
private theorem low (s : G) (r : XReg) : half (s.ymm r) 0 = s.lane r 0 := by
  simp [half, VG.X86_64.State.ymm, VG.X86_64.State.lane]
  bv_decide

private theorem read_set (s : G) (d r : XReg) (x y : BitVec 128) :
    (s.setV .l256 d x y).ymm r = if r = d then y ++ x else s.ymm r := by
  by_cases h : r = d <;> simp [VG.X86_64.State.setV, VG.X86_64.State.ymm, h]

private theorem mov (s : G) (d a r : XReg) :
    ((VOp.vmovdqa .l256 d a).exec s).ymm r = if r = d then s.ymm a else s.ymm r := by
  rw [VOp.exec, read_set]; rfl

private theorem binary (s : G) (op : VBinOp) (d a b r : XReg) :
    ((VOp.vbin op .l256 d a b).exec s).ymm r =
      if r = d then bin op (s.ymm a) (s.ymm b) else s.ymm r := by
  simp only [VOp.exec, read_set, bin, high, low]

private theorem shuffle (s : G) (d a r : XReg) :
    ((VOp.vpshufd .l256 d a 177).exec s).ymm r =
      if r = d then shuf (s.ymm a) else s.ymm r := by
  simp only [VOp.exec, read_set, shuf, high, low]

private theorem shiftR (s : G) (d a r : XReg) :
    ((VOp.vshift .psrlq .l256 d a 63).exec s).ymm r =
      if r = d then shr (s.ymm a) else s.ymm r := by
  simp only [VOp.exec, read_set, shr, high, low]

private theorem permuteQ (s : G) (d a r : XReg) (n : BitVec 8) :
    ((VOp.vpermq d a n).exec s).ymm r =
      if r = d then permQwords (s.ymm a) n else s.ymm r := by
  rw [VOp.exec, read_set]
  have join (x : V) : x.extractLsb' 128 128 ++ x.extractLsb' 0 128 = x := by bv_decide
  simp only [join]

private theorem blendD (s : G) (d a b r : XReg) (n : BitVec 8) :
    ((VOp.vpblendd .l256 d a b n).exec s).ymm r =
      if r = d then select (s.ymm a) (s.ymm b) n else s.ymm r := by
  simp only [VOp.exec, read_set, select, high, low]

def run (ops : List VOp) (g : G) := ops.foldl (fun s op => op.exec s) g

/-- This fold executes exactly the vector instructions in the assembled block. -/
theorem run_exec (ops : List VOp) (s : Rind.X86_64.State) :
    execBlock Rind.X86_64.isa (ops.map v) s = some ({s with vg := run ops s.vg}, []) := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    rw [List.map_cons, execBlock]
    change (execBlock Rind.X86_64.isa (ops.map v) {s with vg := op.exec s.vg}).map _ = _
    rw [ih]
    rfl

abbrev Registers := V × V × V × V × V × V × V × V

def readRegs (g : G) : Registers :=
  (g.ymm .xmm0, g.ymm .xmm1, g.ymm .xmm2, g.ymm .xmm3,
   g.ymm .xmm4, g.ymm .xmm5, g.ymm .xmm6, g.ymm .xmm7)

def rowOrder (t : Registers) : Registers :=
  let (a, b, c, d, e, f, g, h) := t
  (a, e, b, f, c, g, d, h)

def runRows (t : Registers) : Registers :=
  let (a, e, b, f, c, g, d, h) := t
  let x := mix4 a b c d
  let y := mix4 e f g h
  let p := mix4 x.1 (shift 1 x.2.1) (shift 2 x.2.2.1) (shift 3 x.2.2.2)
  let q := mix4 y.1 (shift 1 y.2.1) (shift 2 y.2.2.1) (shift 3 y.2.2.2)
  (p.1, q.1, shift 3 p.2.1, shift 3 q.2.1, shift 2 p.2.2.1, shift 2 q.2.2.1,
    shift 1 p.2.2.2, shift 1 q.2.2.2)

def runColumns (t : Registers) : Registers :=
  let (a, e, b, f, c, g, d, h) := t
  let x := mix4 a b c d
  let y := mix4 e f g h
  let p := mix4 x.1 (across x.2.1 y.2.1) y.2.2.1 (across y.2.2.2 x.2.2.2)
  let q := mix4 y.1 (across y.2.1 x.2.1) x.2.2.1 (across x.2.2.2 y.2.2.2)
  (p.1, q.1, across q.2.1 p.2.1, across p.2.1 q.2.1, q.2.2.1, p.2.2.1,
    across p.2.2.2 q.2.2.2, across q.2.2.2 p.2.2.2)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem rows_spec (s : G) (h24 : s.ymm .xmm10 = mask24) (h16 : s.ymm .xmm11 = mask16) :
    rowOrder (readRegs (run rows s)) = runRows (rowOrder (readRegs s)) := by
  simp only [rowOrder, readRegs, run, rows, gb, vb, perm, List.foldl_append,
    List.foldl_cons, List.foldl_nil, binary, shuffle, shiftR, permuteQ, reduceCtorEq, ↓reduceIte,
    h24, h16, blamka, xor_eq, shuf_eq, shuf24, shuf16, shr_eq, one, two, three]
  rfl

theorem columns_spec (s : G) (h24 : s.ymm .xmm10 = mask24) (h16 : s.ymm .xmm11 = mask16) :
    readRegs (run columns s) = runColumns (readRegs s) := by
  simp only [readRegs, run, columns, gb, vb, perm, blend, List.foldl_append,
    List.foldl_cons, List.foldl_nil, binary, mov, shuffle, shiftR, permuteQ, blendD, reduceCtorEq, ↓reduceIte,
    h24, h16, blamka, xor_eq, shuf_eq, shuf24, shuf16, shr_eq, left, right]
  rfl

end Rind.Argon2.Avx2
