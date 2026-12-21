module
public import Rind.Exec.Curve448
@[expose] public section

namespace rind.curve448_group

open rind.spec

/-- Projective doubling on untwisted Edwards (`a = +1`). -/
def projDoubleNat (P : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let (X, Y, Z) := P
  let B := (X + Y) ^ 2 % p448
  let C := X ^ 2 % p448
  let D := Y ^ 2 % p448
  let E := (C + D) % p448
  let H := Z ^ 2 % p448
  let J := (E + 2 * p448 - 2 * H % p448) % p448
  let X3 := (B + p448 - E) % p448 * J % p448
  let Y3 := E * ((C + p448 - D) % p448) % p448
  let Z3 := E * J % p448
  (X3, Y3, Z3)

/-- Projective addition on untwisted Edwards (`a = +1`, `-d = 39081`). -/
def projAddNat (P Q : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let (X1, Y1, Z1) := P
  let (X2, Y2, Z2) := Q
  let A := Z1 * Z2 % p448
  let B := A ^ 2 % p448
  let C := X1 * X2 % p448
  let D := Y1 * Y2 % p448
  let Eneg := 39081 * C % p448 * D % p448
  let F := (B + Eneg) % p448
  let G := (B + p448 - Eneg) % p448
  let H := ((X1 + Y1) * (X2 + Y2) % p448 + 2 * p448 - C - D) % p448
  let X3 := A * F % p448 * H % p448
  let Y3 := A * G % p448 * ((D + p448 - C) % p448) % p448
  let Z3 := F * G % p448
  (X3, Y3, Z3)

/-- Evaluate `x` before calling `f x`, preventing exponential call-by-name re-evaluation in the kernel. -/
def force448 {α : Type} (x : Nat) (f : Nat → α) : α :=
  match x with
  | 0 => f 0
  | n + 1 => f (n + 1)

/-- Projective binary scalar multiplication in `Nat` mod `p448`, strict at each step. -/
def projMulNat (P : Nat × Nat × Nat) : Nat → Nat → Nat × Nat × Nat
  | 0, _ => (0, 1, 1)
  | fuel + 1, k =>
    if k = 0 then (0, 1, 1)
    else
      let Q := projMulNat P fuel (k / 2)
      force448 Q.1 fun qx => force448 Q.2.1 fun qy => force448 Q.2.2 fun qz =>
        let D := projDoubleNat (qx, qy, qz)
        force448 D.1 fun dx => force448 D.2.1 fun dy => force448 D.2.2 fun dz =>
          if k % 2 = 0 then (dx, dy, dz)
          else
            let S := projAddNat (dx, dy, dz) P
            force448 S.1 fun sx => force448 S.2.1 fun sy => force448 S.2.2 fun sz =>
              (sx, sy, sz)

end rind.curve448_group
