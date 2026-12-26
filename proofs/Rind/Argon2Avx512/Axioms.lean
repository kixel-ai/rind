module
import Rind.Argon2.WitnessMarks
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Argon2
import Rind.BvAxioms
import all Rind.Argon2Avx512.Mixing
import all Rind.Argon2Avx512.Rounds
import all Rind.Argon2Avx512.Permutation
import all Rind.X86_64.Argon2Avx512Stack
@[expose] public section
set_option rind.requireWitness true

open Aeneas Aeneas.Std
namespace Rind.Argon2.Avx512.witness

private abbrev block := Array.repeat 128#usize 0#u64
private abbrev state := Array.repeat 16#usize 0#u64

theorem blamka : hypotheses_of% Rind.Argon2.Avx512.blamka :=
  ⟨0, 0, trivial⟩

private def registers : VG.X86_64.State where
  gpr := fun _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := fun _ => 0
  rd := []
  wr := []

theorem rows : hypotheses_of% Rind.Argon2.Avx512.rows_spec :=
  ⟨registers, trivial⟩

theorem runRows : hypotheses_of% Rind.Argon2.Avx512.runRows_spec :=
  ⟨state, state, state, state, trivial⟩

theorem compress : hypotheses_of% Rind.Argon2.Avx512.compress_spec :=
  ⟨block, block, none, trivial⟩

open rind.x86_64.argon2avx512asm Rind.X86_64.Argon2Avx512

private def entry : Rind.X86_64.State where
  lo := 8192
  vg := { registers with
    gpr := fun
      | .rsi => 1024 | .rdx => 2048 | .rdi => 3072 | .rsp => 12296
      | _ => 0
    rd := [⟨1024,2048⟩], wr := [⟨12296,8⟩, ⟨3072,1024⟩] }

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem machine : hypotheses_of% rind.x86_64.argon2avx512asm.correct := by
  refine ⟨entry, block, block, none, ?_, trivial⟩
  refine ⟨rfl, by decide +kernel, ?_, ?_, funext (by decide +kernel), funext (by decide +kernel),
    by simp, rfl⟩
  · intro r hr
    simp at hr
    rcases hr with rfl|rfl <;> decide +kernel
  · intro r hr
    have sep (p : VG.Addr) (hp : p.toNat ≤ 3072) :
        VG.Region.Disjoint ⟨p,1024⟩ ⟨10240,2064⟩ := by
      intro a ha hb
      simp only [VG.Region.Contains] at ha hb
      bv_omega
    simp at hr
    rcases hr with rfl|rfl|rfl <;> apply sep <;> decide +kernel

end Rind.Argon2.Avx512.witness

/-- info: Rind.Argon2.Avx512.witness.blamka witnesses Rind.Argon2.Avx512.blamka; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.Avx512.blamka using Rind.Argon2.Avx512.witness.blamka

/-- info: 'Rind.Argon2.Avx512.blamka' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.Avx512.blamka

/-- info: Rind.Argon2.Avx512.witness.rows witnesses Rind.Argon2.Avx512.rows_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.Avx512.rows_spec using Rind.Argon2.Avx512.witness.rows

#bv_axioms Rind.Argon2.Avx512.rows_spec

/-- info: Rind.Argon2.Avx512.witness.rows witnesses Rind.Argon2.Avx512.columns_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.Avx512.columns_spec using Rind.Argon2.Avx512.witness.rows

#bv_axioms Rind.Argon2.Avx512.columns_spec

/-- info: Rind.Argon2.Avx512.witness.runRows witnesses Rind.Argon2.Avx512.runRows_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.Avx512.runRows_spec using Rind.Argon2.Avx512.witness.runRows

#bv_axioms Rind.Argon2.Avx512.runRows_spec

/-- info: Rind.Argon2.Avx512.witness.runRows witnesses Rind.Argon2.Avx512.runColumns_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.Avx512.runColumns_spec using Rind.Argon2.Avx512.witness.runRows

#bv_axioms Rind.Argon2.Avx512.runColumns_spec

/-- info: Rind.Argon2.Avx512.witness.compress witnesses Rind.Argon2.Avx512.compress_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.Avx512.compress_spec using Rind.Argon2.Avx512.witness.compress

#bv_axioms Rind.Argon2.Avx512.compress_spec rind.x86_64.sysv_x86_64_call.argon2avx512

/-- info: Rind.Argon2.Avx512.witness.machine witnesses rind.x86_64.argon2avx512asm.correct; outside facts: [] -/
#guard_msgs in
#check_witness rind.x86_64.argon2avx512asm.correct using Rind.Argon2.Avx512.witness.machine
#bv_axioms rind.x86_64.argon2avx512asm.correct
