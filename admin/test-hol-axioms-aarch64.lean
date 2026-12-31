import Rind.Aarch64.Generated.MlDsaLinked
import Rind.Aarch64.Generated.PointSelectLinked
import Rind.Aarch64.Generated.S2nSha3
open Aeneas Aeneas.Std rind.spec

namespace rind.aarch64

-- The permutation applies only with the specified round constants.
example (a : Std.Array U64 25#usize) (rc : Std.Array U64 24#usize)
    (hrc : rc.val.map (·.bv) = keccakRoundConstants) :
    low.aarch64.sha3_keccak_f1600.sha3_keccak_f1600 a rc ⦃ r =>
      r.val.map (·.bv) = keccak 24 (a.val.map (·.bv)) ⦄ :=
  sha3_keccak_f1600_spec_generated a rc hrc

set_option linter.unusedVariables false in
example (a : Std.Array U64 25#usize) (rc : Std.Array U64 24#usize) : True := by
  fail_if_success
    have : low.aarch64.sha3_keccak_f1600.sha3_keccak_f1600 a rc ⦃ r =>
        r.val.map (·.bv) = keccak 24 (a.val.map (·.bv)) ⦄ := by
      apply sha3_keccak_f1600_spec_generated
      assumption
  trivial

/-! No `CallDesc` describes a call that cannot happen, or whose ArmPilot runs would
hold vacuously because no machine can hold its code (kixel-ai/rind#2552).
`test-hol-axioms.lean` checks that both targets refuse arguments memory has no
room for. -/

section
open abi aapcs64

-- AAPCS64 aligns the stack pointer to 16 bytes, so a frame must be too.
example {α} [Layout α] (d : CallDesc α) : d.stack ≠ 8 := fun h => by simpa [h] using d.aligned

-- Two of a routine's statics are two symbols, so no address reads as both.
example {α} [Layout α] (d : CallDesc α) (a b : List (BitVec 8)) : d.statics ≠ [⟨"K", a, 1⟩, ⟨"K", b, 1⟩] := fun h => by
  simpa [h] using d.symbols

-- The stack and buffers must fit below the end of memory, which no Rust object reaches.
example {α} [Layout α] (d : CallDesc α) : d.stack ≠ 2 ^ 64 - 2 ^ 31 := fun h => by
  have := d.room
  omega

def table : Static := { symbol := "TABLE", bytes := [] }

-- The linker must resolve every address, to a static the description names or a callee.
example : ¬ Linkable { body := [.address 0 "TABLE" 0] } [] := by decide +kernel
example : ¬ Linkable { body := [.address 0 "OTHER" 0] } [table] := by decide +kernel
example : Linkable { body := [.address 0 "TABLE" 0] } [table] := by decide +kernel

-- It must resolve every call, to a callee, from the routine or from another callee.
example : ¬ Linkable { body := [.call "helper"] } [] := by decide +kernel
example : ¬ Linkable { body := [.call "TABLE"] } [table] := by decide +kernel
example : ¬ Linkable { body := [.call "helper"], callees := [("helper", [.call "other"])] } [] := by decide +kernel
example : Linkable { body := [.call "helper"], callees := [("helper", [.words [0xd65f03c0]])] } [] := by decide +kernel

-- A callee has one body, and no static has its address.
example : ¬ Linkable { body := [], callees := [("helper", []), ("helper", [])] } [] := by decide +kernel
example : ¬ Linkable { body := [], callees := [("TABLE", [])] } [table] := by decide +kernel

end

end rind.aarch64
