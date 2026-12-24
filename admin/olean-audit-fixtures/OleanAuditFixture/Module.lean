module
public import Lean
@[expose] public section

def fast (n : Nat) := n
@[implemented_by fast] def slow (n : Nat) := n
def identityFast (α : Sort u) (x : α) := x
@[implemented_by identityFast] def identitySlow (α : Sort u) (x : α) := x
theorem specialized : @identitySlow.{0} = @identityFast.{0} := rfl
def orig (n : Nat) := n
@[csimp] theorem useFast : @orig = @fast := rfl
@[extern "audit_external"] opaque external : Nat → Nat
@[export audit_exported] def exported (n : Nat) := n
initialize state : IO.Ref Nat ← IO.mkRef 0

private partial def loop (x : Nat) : Nat := loop (x + 1)
def helper._unsafe_rec : Nat := 0
unsafe def impostor._unsafe_rec : Nat := 42
unsafe def Fake.ctorIdx._impl : Nat := 42
theorem nativeOne : 1 = 1 := by native_decide
theorem nativeTwo : 2 = 2 := by decide +native
