module

public import VerifiedGarbage.Spec.P256
public import VerifiedGarbage.Spec.P384
public import VerifiedGarbage.Spec.P521

/-!
# Montgomery arithmetic modulo a curve's `p` or `n`: its moduli and working space

Not trusted: what the code of the curves' internal functions (`Rust.Internal`),
which only verified code calls, is generated from, and where it keeps its
numbers. The definitions their proofs share are in
`Proof/Weierstrass/MontContract.lean`, in these namespaces.
-/

@[expose] public section

namespace VG.Impl.Weierstrass.Mont

/-- The bytes of the working space. -/
def wsBytes : Nat := 8192

/-- The bytes of the working space that a function uses for itself, for
numbers of `k` 64-bit words. -/
def ownBytes (k : Nat) : Nat := 64 * k

/-- Where they start: they end at byte 4096. -/
def ownAt (k : Nat) : Nat := 4096 - ownBytes k

/-- A modulus: its curve's name (the functions are `vg_<curve>_*`, in the
Rust module `<curve>_mont`), which of the curve's numbers it is (`p` or
`n`), its value `m`, odd, and the count `k` of 64-bit words of the numbers,
with `m < 2^(64 k)`. -/
structure Modulus where
  curve : String
  which : String
  m : Nat
  k : Nat
  /-- How the documentation names the modulus. -/
  desc : String

namespace Modulus

variable (M : Modulus)

/-- The name of the function `op` modulo `m`. -/
def fn (op : String) : String := s!"vg_{M.curve}_{op}_mod_{M.which}"

end Modulus

/-! ## The moduli -/

def p256p : Modulus := ⟨"p256", "p", Spec.P256.p, 4, "P-256's prime `p`"⟩

def p256n : Modulus := ⟨"p256", "n", Spec.P256.n, 4, "P-256's order `n`"⟩

def p384p : Modulus := ⟨"p384", "p", Spec.P384.p, 6, "P-384's prime `p`"⟩

def p384n : Modulus := ⟨"p384", "n", Spec.P384.n, 6, "P-384's order `n`"⟩

def p521p : Modulus := ⟨"p521", "p", Spec.P521.p, 9, "P-521's prime `p`"⟩

def p521n : Modulus := ⟨"p521", "n", Spec.P521.n, 9, "P-521's order `n`"⟩

end VG.Impl.Weierstrass.Mont
