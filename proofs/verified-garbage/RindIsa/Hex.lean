module
@[expose] public section

/-- A fixed-width hexadecimal field for the release listings. -/
def hex (n w : Nat) : String :=
  let ds := Nat.toDigits 16 (w % 2 ^ (4 * n))
  String.ofList (List.replicate (n - ds.length) '0' ++ ds)

/-- The little-endian bytes of `ws`, `n` bytes each, in hex. -/
def leHex {w : Nat} (n : Nat) (ws : List (BitVec w)) : String :=
  String.join (ws.map fun x => String.join ((List.range n).map fun i => hex 2 (x.toNat >>> (8 * i))))
