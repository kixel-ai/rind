module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.BlakeSpec
@[expose] public section
open Aeneas Aeneas.Std

namespace Rind.Argon2

/-- LE32 in RFC 9106. -/
def le32 (n : Nat) := (BitVec.ofNat 32 n).toLEBytes.map (@UScalar.mk .U8)

def prefixed (s : List U8) := le32 s.length ++ s

/-- H₀ in RFC 9106 §3.2 includes the requested memory, before rounding
down to a multiple of four times the number of lanes. -/
def initialHash (lanes size memory passes : Nat) (password salt secret data : List U8) :=
  Blake.hash 64 (le32 lanes ++ le32 size ++ le32 memory ++ le32 passes ++
    le32 0x13 ++ le32 2 ++ prefixed password ++ prefixed salt ++ prefixed secret ++ prefixed data)

/-- For more than 64 output bytes, take the first 32 bytes of each Vᵢ.
Hash the last Vᵢ at the remaining length, between 33 and 64 bytes. -/
def prefixes (n : Nat) (v : List U8) : List U8 :=
  v.take 32 ++
    if n - 32 ≤ 64 then Blake.hash (n - 32) v
    else prefixes (n - 32) (Blake.hash 64 v)
termination_by n
decreasing_by omega

/-- H′ in RFC 9106 §3.3 always includes the four-byte output length. -/
def longHash (n : Nat) (input : List U8) :=
  let msg := le32 n ++ input
  if n ≤ 64 then Blake.hash n msg else prefixes n (Blake.hash 64 msg)

/-- The first two columns of each lane, in little-endian words. -/
def seed (h0 : List U8) (column lane : Nat) :=
  leWords 128#usize (longHash 1024 (h0 ++ le32 column ++ le32 lane))

end Rind.Argon2
