module
import Rind.Argon2.WitnessMarks
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Argon2
import Rind.BvAxioms
import all Rind.Argon2Avx2.Mixing
import all Rind.Argon2Avx2.Rounds
import all Rind.X86_64.Argon2Avx2Stack
@[expose] public section
set_option rind.requireWitness true

open Aeneas Aeneas.Std
namespace Rind.Argon2.Avx2.witness

private abbrev block := Array.repeat 128#usize 0#u64

theorem blamka : hypotheses_of% Rind.Argon2.Avx2.blamka :=
  ⟨0, 0, trivial⟩

private def masks (r : VG.X86_64.XReg) :=
  (if r = .xmm10 then mask24 else mask16).extractLsb' 0 128

private def registers : VG.X86_64.State where
  gpr := fun _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  xmm := masks
  ymmHi := masks
  mem := fun _ => 0
  rd := []
  wr := []

theorem rows : hypotheses_of% Rind.Argon2.Avx2.rows_spec :=
  ⟨registers, rfl, rfl, trivial⟩

theorem runRows : hypotheses_of% Rind.Argon2.Avx2.runRows_spec :=
  ⟨Array.repeat 16#usize 0#u64, Array.repeat 16#usize 0#u64, trivial⟩

theorem compress : hypotheses_of% Rind.Argon2.Avx2.compress_spec :=
  ⟨block, block, none, trivial⟩

open rind.x86_64.argon2avx2asm Rind.X86_64.Argon2Avx2

private def entry : Rind.X86_64.State where
  lo := 8192
  vg := { registers with
    gpr := fun
      | .rsi => 1024 | .rdx => 2048 | .rdi => 3072 | .rsp => 12296
      | _ => 0
    mem := (registers.mem.writeW 4096 mask24).writeW 4128 mask16
    syms := fun n => if n = rot24Name then 4096 else if n = rot16Name then 4128 else 0
    rd := [⟨1024,2048⟩, ⟨4096,64⟩], wr := [⟨12296,8⟩, ⟨3072,1024⟩] }

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem machine : hypotheses_of% rind.x86_64.argon2avx2asm.correct := by
  refine ⟨entry, block, block, none, ?_, trivial⟩
  refine ⟨rfl, by decide +kernel, ?_, ?_, ?_, ?_, by decide +kernel, by decide +kernel,
    funext (by decide +kernel), funext (by decide +kernel), by simp, rfl⟩
  · intro r hr
    simp at hr
    rcases hr with rfl|rfl <;> decide +kernel
  · intro r hr
    simp at hr
    rcases hr with rfl|rfl|rfl <;> decide +kernel
  · intro r hr
    have sep (p : VG.Addr) (hp : p.toNat ≤ 3072) :
        VG.Region.Disjoint ⟨p,1024⟩ ⟨10240,2064⟩ := by
      intro a ha hb
      simp only [VG.Region.Contains] at ha hb
      bv_omega
    simp at hr
    rcases hr with rfl|rfl|rfl <;> apply sep <;> decide +kernel
  · intro n hn
    have sep (p : VG.Addr) (hp : p.toNat ≤ 4128) :
        VG.Region.Disjoint ⟨p,32⟩ ⟨12288,8⟩ := by
      intro a ha hb
      simp only [VG.Region.Contains] at ha hb
      bv_omega
    simp at hn
    rcases hn with rfl|rfl <;> exact ⟨by decide +kernel, by decide +kernel, sep _ (by decide +kernel)⟩

end Rind.Argon2.Avx2.witness

/-- info: Rind.Argon2.Avx2.witness.blamka witnesses Rind.Argon2.Avx2.blamka; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.Avx2.blamka using Rind.Argon2.Avx2.witness.blamka

#bv_axioms Rind.Argon2.Avx2.blamka

/-- info: Rind.Argon2.Avx2.witness.rows witnesses Rind.Argon2.Avx2.rows_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.Avx2.rows_spec using Rind.Argon2.Avx2.witness.rows

#bv_axioms Rind.Argon2.Avx2.rows_spec

/-- info: Rind.Argon2.Avx2.witness.rows witnesses Rind.Argon2.Avx2.columns_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.Avx2.columns_spec using Rind.Argon2.Avx2.witness.rows

#bv_axioms Rind.Argon2.Avx2.columns_spec

/-- info: Rind.Argon2.Avx2.witness.runRows witnesses Rind.Argon2.Avx2.runRows_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.Avx2.runRows_spec using Rind.Argon2.Avx2.witness.runRows

/-- info: 'Rind.Argon2.Avx2.runRows_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.Avx2.runRows_spec

/-- info: Rind.Argon2.Avx2.witness.runRows witnesses Rind.Argon2.Avx2.runColumns_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.Avx2.runColumns_spec using Rind.Argon2.Avx2.witness.runRows

/-- info: 'Rind.Argon2.Avx2.runColumns_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.Avx2.runColumns_spec

/-- info: Rind.Argon2.Avx2.witness.compress witnesses Rind.Argon2.Avx2.compress_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.Avx2.compress_spec using Rind.Argon2.Avx2.witness.compress

#bv_axioms Rind.Argon2.Avx2.compress_spec rind.x86_64.sysv_x86_64_call.argon2

/-- info: Rind.Argon2.Avx2.witness.machine witnesses rind.x86_64.argon2avx2asm.correct; outside facts: [] -/
#guard_msgs in
#check_witness rind.x86_64.argon2avx2asm.correct using Rind.Argon2.Avx2.witness.machine
#bv_axioms rind.x86_64.argon2avx2asm.correct
