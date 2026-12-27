module
public import Rind.Aarch64.AesBlockLayout
public import Rind.Aarch64.Asm
public import VerifiedGarbage.Proof.Framework.Mem
@[expose] public section

open Aeneas Aeneas.Std Result rind.vale rind.simd rind.spec
open VG rind.aarch64.asm

namespace rind.aarch64.vpaes

theorem frame_abi {s u : S} {vs gs} (f : Frame s u vs gs)
    (hv : ∀ r ∈ VG.AArch64.preservedV, r ∉ vs) (hg : ∀ r ∈ VG.AArch64.preserved, r ∉ gs) :
    VG.AArch64.abiPreserved s.vg u.vg :=
  ⟨fun r hr => f.gpr r (hg r hr), f.sp, fun r hr => by rw [f.v r (hv r hr)]⟩

theorem ok_of_spec {α : Type} {x : Result α} {p : α → Prop} (h : x ⦃ p ⦄) : ∃ y, x = ok y ∧ p y := by
  cases x with
  | ret y => exact ⟨y, rfl, (WP.spec_ok y).1 h⟩
  | vis e k => exact absurd h (by simp [WP.spec_vis])
  | div => exact absurd h (by simp [WP.spec_div])

end rind.aarch64.vpaes

namespace rind.aarch64.ghashNeon

theorem read_write_self (m : Mem) (a : Addr) (v : BitVec (8 * 16)) : (m.write a 16 v).read a 16 = v :=
  Mem.read_eq_of_bytes fun i hi => by
    simp only [Mem.write, Mem.sub_ofNat_toNat a (show i < 2^64 by omega), hi, ite_true]

end rind.aarch64.ghashNeon
