module
import Rind.SpecBoundary
public import Rind.Rust.Arm
public import Rind.Rust.X86
public import Rind.MlKemCoding
public import Mathlib.Algebra.BigOperators.Fin
@[expose] public section

namespace Rind.Rust
open Spec Spec.MLKEM rind.spec.mlkem VG

theorem lane (b : VG.Byte) (i : Nat) (hi : i < 8) :
    (packed b).extractLsb' (16*i) 16 = if b.getLsbD i then 1665 else 0 := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with (_|_|_|_|_|_|_|_) <;> subst i <;>
    simp only [packed, VG.AArch64.ofVHalves, Nat.reduceMul] <;> bv_decide

def Decode (src dst : Addr) (m u : VG.Mem) :=
  ∀ B : 𝔹 (32 * 1), (∀ i < 32, m (src + off i) = B[i]!) → ∀ p : ℕ, p < 256 →
    ((u.read (row dst (p/8)) 16).extractLsb' (16*(p%8)) 16).toNat =
      (Polynomial.Decompress 1 (ByteDecode B (by decide)) (by decide))[p]!.val

theorem Correct.decode {src dst : Addr} {m u : VG.Mem} (h : Correct src dst m u 32) :
    Decode src dst m u := by
  intro B hs p hp
  rw [h _ (by omega), hs _ (by omega), lane _ _ (by omega)]
  rw [show ∀ b : VG.Byte, ∀ i, (if b.getLsbD i then 1665 else 0 : BitVec 16) =
    BitVec.ofNat 16 (1665 * (b.toNat.testBit i).toNat) by
      intro b i; change (if b.toNat.testBit i then _ else _) = _; cases b.toNat.testBit i <;> rfl]
  unfold Polynomial.Decompress
  rw [Vector.getElem!_map_eq _ _ _ hp, Decompress_val, ByteDecode_get _ _ _ hp]
  simp only [Fin.sum_univ_one, Fin.val_zero, Nat.mul_one, Nat.add_zero, pow_zero, bit,
    BitVec.toNat_ofNat, ZMod.val_natCast]
  rw [Nat.toNat_testBit]
  change _ = (3329 * (_ % 2 % 2) + 1) / 2 % 3329
  rw [Nat.mod_mod]
  have hb : B[p / 8]!.toNat / 2 ^ (p % 8) % 2 = 0 ∨ B[p / 8]!.toNat / 2 ^ (p % 8) % 2 = 1 := by omega
  rcases hb with hb | hb <;> rw [hb]

theorem Arm.copy_refines {s u : Arm.S} {t : List Leak} (h : Arm.CopyPre s) (e : Exec Arm.I armCopy s t u) :
    Arm.Preserved s u ∧ Copy (s.vg.gpr .x0) (s.vg.gpr .x2) (s.vg.gpr .x1) s.vg.mem u.vg.mem := by
  obtain ⟨_, f, post⟩ := Arm.copy_run s h
  rw [(e.det f).2]
  exact post

theorem X86.copy_refines {s u : X86.S} {t : List Leak} (h : X86.CopyPre s) (e : Exec X86.I x86Copy s t u) :
    X86.Preserved s u ∧ Copy (X86.dst s) (s.vg.gpr .rdx) (X86.src s) s.vg.mem u.vg.mem := by
  obtain ⟨_, f, post⟩ := X86.copy_run s h
  rw [(e.det f).2]
  exact post

theorem Arm.message_refines {s u : Arm.S} {t : List Leak} (h : Arm.MessagePre s)
    (e : Exec Arm.I armMessage s t u) :
    Arm.Preserved s u ∧ Decode (Arm.src s) (Arm.dst s) s.vg.mem u.vg.mem := by
  obtain ⟨_, f, saved, out⟩ := Arm.message_run s h
  rw [(e.det f).2]
  exact ⟨saved, out.decode⟩

theorem X86.message_refines {s u : X86.S} {t : List Leak} (h : X86.MessagePre s)
    (e : Exec X86.I x86Message s t u) :
    X86.Preserved s u ∧ Decode (X86.src s) (X86.dst s) s.vg.mem u.vg.mem := by
  obtain ⟨_, f, saved, out⟩ := X86.message_run s h
  rw [(e.det f).2]
  exact ⟨saved, out.decode⟩

/--
info: 'Rind.Rust.Arm.copy_refines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.Rust.Arm.0.Rind.Rust.Arm.copy_run._native.bv_decide.ax_1_416,
 _private.Rind.Rust.Arm.0.Rind.Rust.Arm.copy_run._native.bv_decide.ax_1_421,
 _private.Rind.Rust.Arm.0.Rind.Rust.Arm.spillByte._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms Arm.copy_refines

/--
info: 'Rind.Rust.Arm.message_refines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.Rust.Arm.0.Rind.Rust.Arm.row_run._native.bv_decide.ax_1_421]
-/
#guard_msgs in
#print axioms Arm.message_refines

/--
info: 'Rind.Rust.X86.copy_refines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.Rust.X86.0.Rind.Rust.X86.low._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms X86.copy_refines

/--
info: 'Rind.Rust.X86.message_refines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.Rust.X86.0.Rind.Rust.X86.compute_run._native.bv_decide.ax_1_426,
 _private.Rind.Rust.X86.0.Rind.Rust.X86.compute_run._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms X86.message_refines

/--
info: 'Rind.Rust.Arm.copy_ct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.Rust.Arm.0.Rind.Rust.Arm.copy_run._native.bv_decide.ax_1_416,
 _private.Rind.Rust.Arm.0.Rind.Rust.Arm.copy_run._native.bv_decide.ax_1_421,
 _private.Rind.Rust.Arm.0.Rind.Rust.Arm.spillByte._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms Arm.copy_ct

/--
info: 'Rind.Rust.Arm.message_ct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.Rust.Arm.0.Rind.Rust.Arm.row_run._native.bv_decide.ax_1_421]
-/
#guard_msgs in
#print axioms Arm.message_ct

/--
info: 'Rind.Rust.X86.copy_ct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.Rust.X86.0.Rind.Rust.X86.low._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms X86.copy_ct

/--
info: 'Rind.Rust.X86.message_ct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.Rust.X86.0.Rind.Rust.X86.compute_run._native.bv_decide.ax_1_426,
 _private.Rind.Rust.X86.0.Rind.Rust.X86.compute_run._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms X86.message_ct

end Rind.Rust

#check_spec_boundary Rind.Rust.Arm.copy_refines
#check_spec_boundary Rind.Rust.Arm.message_refines
#check_spec_boundary Rind.Rust.X86.copy_refines
#check_spec_boundary Rind.Rust.X86.message_refines
#check_spec_boundary Rind.Rust.Arm.copy_ct
#check_spec_boundary Rind.Rust.Arm.message_ct
#check_spec_boundary Rind.Rust.X86.copy_ct
#check_spec_boundary Rind.Rust.X86.message_ct
