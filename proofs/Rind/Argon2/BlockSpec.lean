module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.MixingSpec
public import Rind.Argon2.FunsExternal
@[expose] public section
open Aeneas Aeneas.Std

namespace Rind.Argon2
open rind.argon2 rind.argon2.low.generic.argon2

/-- RFC 9106 §3.5 arranges the 128 words as eight rows of eight pairs. -/
def row (b : Argon2Block) (r : Nat) : State :=
  Std.Array.make 16#usize (List.ofFn fun i : Fin 16 => b.val[16 * r + i.val]!)

def column (b : Argon2Block) (c : Nat) : State :=
  Std.Array.make 16#usize (List.ofFn fun i : Fin 16 =>
    b.val[16 * (i.val / 2) + 2 * c + i.val % 2]!)

def rowStep (b : Argon2Block) (r : Nat) : Argon2Block :=
  b.setSlice! (16 * r) (permute (row b r)).val

/-- Each permuted pair goes back to its original row in this column. -/
def putColumn (b : Argon2Block) (c : Nat) (v : State) : Argon2Block :=
  Std.Array.make 128#usize (List.ofFn fun j : Fin 128 =>
    if j.val % 16 / 2 = c then v.val[2 * (j.val / 16) + j.val % 2]! else b.val[j.val]!) (by rw [List.length_ofFn]; rfl)

def columnStep (b : Argon2Block) (c : Nat) : Argon2Block :=
  putColumn b c (permute (column b c))

def permuteBlock (b : Argon2Block) :=
  (List.range 8).foldl columnStep ((List.range 8).foldl rowStep b)

/-- G(X,Y) = P(X xor Y) xor (X xor Y). -/
def blockG (x y : Argon2Block) :=
  let r := low.argon2Xor x y
  low.argon2Xor (permuteBlock r) r

end Rind.Argon2
