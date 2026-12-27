module
public import Rind.Ed25519
@[expose] public section
open Aeneas Aeneas.Std rind.spec

/-!
# Numbers in fiat-crypto's unsaturated radix for 2²⁵⁵ - 19

`n` limbs, limb `i` of weight `2 ^ ⌈255 i / n⌉`: radix 2⁵¹ for the five 64-bit
limbs, and radices 2²⁶ and 2²⁵ in turn for the ten 32-bit ones. fiat-crypto's
Rust writes the weights out as its `eval z`, which `rind.spec.radix25519_64`
and `rind.spec.radix25519_32` repeat.
-/

namespace rind.spec

/-- The bit position of limb `i` of `n`. -/
def offset25519 (n i : Nat) : Nat := (255 * i + (n - 1)) / n

/-- The number that limbs `i`, `i + 1`, … of `n` hold, carries included. -/
def evalRadix (n : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | i, x :: xs => x * 2 ^ offset25519 n i + evalRadix n (i + 1) xs

theorem radix25519_64 (z : List Nat) (h : z.length = 5) :
    evalRadix 5 0 z = z[0]! + (z[1]! <<< 51) + (z[2]! <<< 102) + (z[3]! <<< 153) + (z[4]! <<< 204) := by
  match z, h with
  | [a, b, c, d, e], _ => simp [evalRadix, offset25519, Nat.shiftLeft_eq]; ring

theorem radix25519_32 (z : List Nat) (h : z.length = 10) :
    evalRadix 10 0 z = z[0]! + (z[1]! <<< 26) + (z[2]! <<< 51) + (z[3]! <<< 77) + (z[4]! <<< 102) +
      (z[5]! <<< 128) + (z[6]! <<< 153) + (z[7]! <<< 179) + (z[8]! <<< 204) + (z[9]! <<< 230) := by
  match z, h with
  | [a, b, c, d, e, f, g, h, i, j], _ => simp [evalRadix, offset25519, Nat.shiftLeft_eq]; ring

/-- Limb `i`'s tight bound, `2 ^ ` its width. A loose limb is at most thrice it. -/
def tight25519 (n i : Nat) : Nat := 2 ^ (offset25519 n (i + 1) - offset25519 n i)

end rind.spec
