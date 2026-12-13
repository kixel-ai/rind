module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result
namespace Rind.Argon2

/-- RFC 9106 §3.6, truncating before the product and wrapping at 64 bits. -/
def blaMka (x y : BitVec 64) : BitVec 64 :=
  let lo (z : BitVec 64) := (z.setWidth 32).setWidth 64
  x + y + lo x * lo y * 2

abbrev State := Std.Array U64 16#usize

def word (v : State) (i : Usize) : U64 := v.val[i.val]!

def rotateXor (x y : U64) (n : U32) : U64 := ⟨(x.bv ^^^ y.bv).rotateRight n.val⟩

/-- RFC 7693 §3.1 and RFC 9106 §3.6 share the rotations and the order of
updates. GB substitutes BlaMka for addition and omits the message words. -/
def mix (first middle second : U64 → U64 → U64)
    (v : State) (a b c d : Usize) : State :=
  let v := v.set a (first (word v a) (word v b))
  let v := v.set d (rotateXor (word v d) (word v a) 32#u32)
  let v := v.set c (middle (word v c) (word v d))
  let v := v.set b (rotateXor (word v b) (word v c) 24#u32)
  let v := v.set a (second (word v a) (word v b))
  let v := v.set d (rotateXor (word v d) (word v a) 16#u32)
  let v := v.set c (middle (word v c) (word v d))
  v.set b (rotateXor (word v b) (word v c) 63#u32)

def modifiedAdd (x y : U64) : U64 := ⟨blaMka x.bv y.bv⟩

def add (x y : U64) : U64 := ⟨x.bv + y.bv⟩

end Rind.Argon2
