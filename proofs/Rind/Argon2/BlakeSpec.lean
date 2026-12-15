module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.MixingSpec
public import Rind.Argon2.Types
public import Rind.Spec
@[expose] public section
open Aeneas Aeneas.Std

namespace Rind.Argon2

/-- Successive little-endian 64-bit words of a BLAKE2b or Argon2 block. -/
def leWords (n : Usize) (bytes : List U8) : Std.Array U64 n :=
  Std.Array.make n (List.ofFn fun i : Fin n.val =>
    ⟨BitVec.ofNat 64 (rind.spec.leNat ((bytes.drop (8 * i.val)).take 8))⟩)

namespace Blake

abbrev Chain := Std.Array U64 8#usize

/-- RFC 7693 §2.6. -/
def iv : Chain := Std.Array.make 8#usize [
  0x6a09e667f3bcc908#u64, 0xbb67ae8584caa73b#u64, 0x3c6ef372fe94f82b#u64, 0xa54ff53a5f1d36f1#u64,
  0x510e527fade682d1#u64, 0x9b05688c2b3e6c1f#u64, 0x1f83d9abfb41bd6b#u64, 0x5be0cd19137e2179#u64]

def row (s : List (Fin 16)) (h : s.length = 16 := by decide) : Sigma :=
  Std.Array.make 16#usize
    (s.map fun i => Usize.ofNat i.val (Nat.le_trans (Nat.le_of_lt i.isLt) (by decide))) (by simp [h])

/-- RFC 7693 §§2.7, 3.2. BLAKE2b repeats the first two schedules. -/
def sigmas : List Sigma :=
  let table := [
    row [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    row [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    row [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
    row [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    row [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
    row [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    row [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
    row [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    row [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
    row [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0]]
  table ++ table.take 2

/-- The lower and upper counter words enter v[12] and v[13]. Only a final
block complements v[14]. -/
def working (h : Chain) (t : U128) (last : Bool) : State :=
  let v := Std.Array.make 16#usize (h.val ++ iv.val)
  let v := v.set 12#usize (word v 12#usize ^^^ ⟨t.bv.setWidth 64⟩)
  let v := v.set 13#usize (word v 13#usize ^^^ ⟨(t.bv >>> 64).setWidth 64⟩)
  v.set 14#usize (word v 14#usize ^^^ (if last then 0xffffffffffffffff#u64 else 0#u64))

def feedForward (h : Chain) (v : State) : Chain :=
  Std.Array.make 8#usize (List.ofFn fun i : Fin 8 =>
    h.val[i.val]! ^^^ (v.val[i.val]! ^^^ v.val[i.val + 8]!))

/-- F in RFC 7693 §3.2, on one padded block. -/
def compress (h : Chain) (block : List U8) (t : U128) (last : Bool) : Chain :=
  let m := leWords 16#usize block
  let v := sigmas.foldl (fun v s => blakeRound v m s) (working h t last)
  feedForward h v

/-- The parameter word for an unkeyed, sequential hash. -/
def initial (n : Nat) : Chain :=
  iv.set 0#usize (iv.val[0]! ^^^ (0x01010000#u64 ^^^ (⟨BitVec.ofNat 64 n⟩ : U64)))

def advance (t : U128) (n : Nat) : U128 := ⟨t.bv + BitVec.ofNat 128 n⟩

/-- RFC 7693 §3.3. Even an empty message has one final block. Count the
message bytes only, and never append a block after an exact fill. -/
def blocks (h : Chain) (t : U128) (msg : List U8) : Chain :=
  if msg.length ≤ 128 then
    compress h (msg ++ List.replicate (128 - msg.length) 0#u8) (advance t msg.length) true
  else
    let t' := advance t 128
    blocks (compress h (msg.take 128) t' false) t' (msg.drop 128)
termination_by msg.length
decreasing_by simp; omega

def bytes (h : Chain) : List U8 :=
  h.val.flatMap fun w => w.bv.toLEBytes.map (@UScalar.mk .U8)

/-- Unkeyed BLAKE2b with digest length n in bytes. -/
def hash (n : Nat) (msg : List U8) :=
  (bytes (blocks (initial n) 0#u128 msg)).take n

end Blake

/-- A streaming state hashes the prefix `msg` if every possible continuation
gives the same chain as hashing the concatenation in one shot. -/
def Hashes (ctx : rind.argon2.mid.blake2b.Blake2b) (n : Nat) (msg : List U8) : Prop :=
  ctx.out_len.val = n ∧ ctx.used.val ≤ 128 ∧
    ∀ tail, Blake.blocks ctx.h ctx.t (ctx.buf.val.take ctx.used.val ++ tail) =
      Blake.blocks (Blake.initial n) 0#u128 (msg ++ tail)

end Rind.Argon2
