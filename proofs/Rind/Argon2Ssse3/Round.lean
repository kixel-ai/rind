module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2Ssse3.Mixing
@[expose] public section
open VG VG.X86_64 Rind.X86_64.Argon2Ssse3
namespace Rind.Argon2.Ssse3
local notation "V" => BitVec 128
local notation "G" => VG.X86_64.State

abbrev Registers := V × V × V × V × V × V × V × V

def readRegs (g : G) : Registers :=
  (g.xmm .xmm0, g.xmm .xmm1, g.xmm .xmm2, g.xmm .xmm3,
   g.xmm .xmm4, g.xmm .xmm5, g.xmm .xmm6, g.xmm .xmm7)

def run (ops : List XOp) (g : G) := ops.foldl (fun s op => op.exec s) g

theorem run_exec (ops : List XOp) (s : Rind.X86_64.State) :
    execBlock Rind.X86_64.isa (ops.map x) s = some ({s with vg := run ops s.vg}, []) := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    rw [List.map_cons, execBlock]
    change (execBlock Rind.X86_64.isa (ops.map x) {s with vg := op.exec s.vg}).map _ = _
    rw [ih]
    rfl

private theorem read_set (s : G) (d r : XReg) (z : V) :
    (s.setXmm d z).xmm r = if r = d then z else s.xmm r := rfl
private theorem mov (a b : V) : XBinOp.movdqa.eval a b = b := rfl
private theorem xor (a b : V) : XBinOp.pxor.eval a b = a ^^^ b := rfl

def across (a b : V) := alignRight b a 8

def runLine (t : Registers) : Registers :=
  let (a, e, b, f, c, g, d, h) := t
  let x := mix2 a b c d
  let y := mix2 e f g h
  let p := mix2 x.1 (across x.2.1 y.2.1) y.2.2.1 (across y.2.2.2 x.2.2.2)
  let q := mix2 y.1 (across y.2.1 x.2.1) x.2.2.1 (across x.2.2.2 y.2.2.2)
  (p.1, q.1, across q.2.1 p.2.1, across p.2.1 q.2.1, q.2.2.1, p.2.2.1,
    across p.2.2.2 q.2.2.2, across q.2.2.2 p.2.2.2)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem round_spec (s : G) (h24 : s.xmm .xmm10 = mask24) (h16 : s.xmm .xmm11 = mask16) :
    readRegs (run roundOps s) = runLine (readRegs s) := by
  simp only [readRegs, run, roundOps, gb, plus, align, unalign, List.foldl_append,
    List.foldl_cons, List.foldl_nil, XOp.exec, read_set, mov, xor, reduceCtorEq, ↓reduceIte,
    h24, h16, blamka, shuf32, shuf24, shuf16, shuf63]
  rfl

open Aeneas.Std

private theorem plus_pack (a b c d : U64) :
    plus2 (pack a b) (pack c d) = pack (modifiedAdd a c) (modifiedAdd b d) := by
  have pair (x y : U64) : qword (pack x y) 0 = x.bv ∧ qword (pack x y) 1 = y.bv := by
    unfold pack qword
    bv_decide
  simp only [plus2, pair]
  rfl

private def turn (x y : U64) (n : Nat) : U64 := ⟨(x.bv ^^^ y.bv).rotateRight n⟩
private theorem rot_pack (a b c d : U64) (n : Nat) :
    rot (pack a b ^^^ pack c d) n = pack (turn a c n) (turn b d n) := by
  have pair : pack a b ^^^ pack c d = (b.bv ^^^ d.bv) ++ (a.bv ^^^ c.bv) := by
    unfold pack
    bv_decide
  have lanes (x y : BitVec 64) : qword (y ++ x) 0 = x ∧ qword (y ++ x) 1 = y := by
    unfold qword
    bv_decide
  simp only [rot, pair, lanes]
  rfl

private theorem gb_pack (a b c d e f g h : U64) :
    mix2 (pack a b) (pack c d) (pack e f) (pack g h) =
      (let x := quartet a c e g
       let y := quartet b d f h
       (pack x.1 y.1, pack x.2.1 y.2.1, pack x.2.2.1 y.2.2.1, pack x.2.2.2 y.2.2.2)) := by
  simp only [mix2, plus_pack, rot_pack]
  rfl

private theorem across_pack (a b c d : U64) :
    across (pack a b) (pack c d) = pack b c := by
  unfold across pack alignRight
  bv_decide

def line (s : Rind.Argon2.State) : Registers :=
  let pair := fun (i : Nat) => pack s.val[i]! s.val[i + 1]!
  (pair 0, pair 2, pair 4, pair 6, pair 8, pair 10, pair 12, pair 14)

theorem line_spec (s : Rind.Argon2.State) :
    runLine (line s) = line (permute s) := by
  simp only [runLine, line, gb_pack, across_pack, permute_eq]
  rfl

end Rind.Argon2.Ssse3
