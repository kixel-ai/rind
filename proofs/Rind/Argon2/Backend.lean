module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.Derive
public import Rind.Argon2.BlockSpec
public import Rind.Argon2.CtEqual
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Rind.Argon2
open rind.argon2

variable {target : Target} [Backend target]

/-- The extracted constructor always selects a driver implementing RFC 9106 §3.5. -/
def Dispatch : Prop :=
  ∃ g, low.Argon2Kernel.new = ok g ∧ low.argon2G g = blockG

/-- Public derivation, including unchanged output on either failure. -/
def Derives (params : high.argon2.Params) (password salt out : Slice U8) : Prop :=
    high.argon2.Secret.derive (some password) params salt out ⦃ status result =>
      if ValidLengths password salt out.length then
        if Allocates params then
          status = .Ok () ∧ result.length = out.length ∧
          result.val = tag blockG params password.val salt.val [] [] out.length
        else status = .Err .OutOfMemory ∧ result = out
      else status = .Err .WrongLength ∧ result = out ⦄

/-- Public verification compares the complete RFC tag. -/
def Verifies (params : high.argon2.Params) (password salt expected : Slice U8) : Prop :=
    high.argon2.Secret.verify (some password) params salt expected ⦃ status =>
      status = if ¬ ValidLengths password salt expected.length then .Err .WrongLength
        else if reserveSucceeds 0 expected.length = false ∨ ¬ Allocates params then .Err .OutOfMemory
        else if tag blockG params password.val salt.val [] [] expected.length = expected.val
          then .Ok () else .Err .BadSignature ⦄

theorem derives (hd : Dispatch) {params : high.argon2.Params} (hp : Legal params)
    (h64 : System.Platform.numBits = 64) (password salt out : Slice U8) :
    Derives params password salt out := by
  obtain ⟨g, hk, hg⟩ := hd
  have h := derive_spec hp h64 hk password salt out
  rw [hg] at h
  exact h

theorem verifies [Comparisons target] (hd : Dispatch) {params : high.argon2.Params} (hp : Legal params)
    (h64 : System.Platform.numBits = 64) (password salt expected : Slice U8) :
    Verifies params password salt expected := by
  obtain ⟨g, hk, hg⟩ := hd
  have h := verify_spec hp h64 hk password salt expected (ct_equal_spec rfl)
  rw [hg] at h
  exact h

end Rind.Argon2
