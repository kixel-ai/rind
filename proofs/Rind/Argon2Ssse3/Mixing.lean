module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.Permutation
public import Rind.X86_64.Argon2Ssse3Binding
@[expose] public section
open Aeneas Aeneas.Std VG.X86_64
namespace Rind.Argon2.Ssse3

local notation "V" => BitVec 128

def plus2 (x y : V) : V := blaMka (qword x 1) (qword y 1) ++ blaMka (qword x 0) (qword y 0)
def rot (x : V) (n : Nat) : V := (qword x 1).rotateRight n ++ (qword x 0).rotateRight n

def mix2 (a b c d : V) :=
  let a := plus2 a b
  let d := rot (d ^^^ a) 32
  let c := plus2 c d
  let b := rot (b ^^^ c) 24
  let a := plus2 a b
  let d := rot (d ^^^ a) 16
  let c := plus2 c d
  (a, rot (b ^^^ c) 63, c, d)

theorem blamka (x y : V) :
    XBinOp.paddq.eval (XBinOp.paddq.eval x y)
      (XBinOp.paddq.eval (XBinOp.pmuludq.eval x y) (XBinOp.pmuludq.eval x y)) = plus2 x y := by
  have lo (u v : BitVec 64) : qword (u ++ v) 0 = v := by unfold qword; bv_decide
  have hi (u v : BitVec 64) : qword (u ++ v) 1 = u := by unfold qword; bv_decide
  have a (z : V) : dword z 0 = (qword z 0).setWidth 32 := by unfold dword qword; bv_decide
  have b (z : V) : dword z 2 = (qword z 1).setWidth 32 := by unfold dword qword; bv_decide
  simp only [XBinOp.eval, lo, hi, a, b, plus2, blaMka]
  rw [← BitVec.mul_two, ← BitVec.mul_two]
  rfl

theorem shuf32 (x : V) : shufDwords x 177 = rot x 32 := by
  simp only [shufDwords, dword, ofDwords, rot, qword]
  bv_decide

theorem shuf24 (x : V) : XBinOp.pshufb.eval x mask24 = rot x 24 := by
  change XBinOp.pshufb.eval x 0x0a09080f0e0d0c0b0201000706050403 = _
  simp only [XBinOp.eval, VG.X86_64.ofBytes, VG.X86_64.byte, rot, qword]
  bv_decide

theorem shuf16 (x : V) : XBinOp.pshufb.eval x mask16 = rot x 16 := by
  change XBinOp.pshufb.eval x 0x09080f0e0d0c0b0a0100070605040302 = _
  simp only [XBinOp.eval, VG.X86_64.ofBytes, VG.X86_64.byte, rot, qword]
  bv_decide

theorem shuf63 (x : V) :
    XBinOp.paddq.eval x x ^^^ XShiftOp.psrlq.eval x 63 = rot x 63 := by
  have h : XShiftOp.psrlq.eval x 63 = (qword x 1 >>> 63) ++ (qword x 0 >>> 63) := rfl
  simp only [h, XBinOp.eval, rot, qword]
  bv_decide

end Rind.Argon2.Ssse3
