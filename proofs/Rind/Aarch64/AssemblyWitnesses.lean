module
public import Rind.ExecWitness
public import Rind.WitnessAttributes
public import Rind.Aarch64.BignumCmpLtCt
public import Rind.Aarch64.BignumDemontCt
public import Rind.Aarch64.BignumEqCt
public import Rind.Aarch64.BignumModAddCt
public import Rind.Aarch64.BignumModSubCt
public import Rind.Aarch64.BignumMontmulCt
public import Rind.Aarch64.BignumModinvCt
public import Rind.Aarch64.BignumMuxCt
public import Rind.Aarch64.MlDsaCt
public import Rind.Aarch64.MlKemCompressCt
public section

open rind.witness
namespace rind.aarch64.witness.assembly

-- The input pointers address writable zero memory, separate from the stack.
private def start : Rind.AArch64.State where
  x29 := 0
  vg := { gpr := fun _ => 16384, sp := 131072, mem := fun _ => 0,
          rd := [], wr := [⟨0, 65536⟩] }

private theorem agree {names a} : taint.Agree names a start start := by
  simp [taint.Agree, taint.AgreeV]

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem d4_constant_time : hypotheses_of% MlKemCompress.d4_constant_time :=
  pairedRun (M := Rind.AArch64.isa) start 40 trivial agree (by decide +kernel)

theorem d5_constant_time : hypotheses_of% MlKemCompress.d5_constant_time :=
  pairedRun (M := Rind.AArch64.isa) start 40 trivial agree (by decide +kernel)

theorem d10_constant_time : hypotheses_of% MlKemCompress.d10_constant_time :=
  pairedRun (M := Rind.AArch64.isa) start 40 trivial agree (by decide +kernel)

theorem d11_constant_time : hypotheses_of% MlKemCompress.d11_constant_time :=
  pairedRun (M := Rind.AArch64.isa) start 40 trivial agree (by decide +kernel)

-- One limb against two at the same address: the n > m loop, then the common loop.
private def eqStart : Rind.AArch64.State where
  x29 := 0
  vg := { gpr := fun r => if r = .x0 then 1 else if r = .x2 then 2 else 16, sp := 131072,
          mem := fun _ => 0, rd := [], wr := [⟨0, 65536⟩] }

private theorem eqAgree {names a} : taint.Agree names a eqStart eqStart := by
  simp [taint.Agree, taint.AgreeV]

theorem bignum_eq_constant_time : hypotheses_of% bignumEq.constant_time :=
  pairedRun (M := Rind.AArch64.isa) eqStart 40 trivial eqAgree (by decide +kernel)

-- The same lengths: y longer, so the common limb, then y's top limb.
theorem bignum_cmp_lt_constant_time : hypotheses_of% bignumCmpLt.constant_time :=
  pairedRun (M := Rind.AArch64.isa) eqStart 40 trivial eqAgree (by decide +kernel)

-- Two limbs, z, x and y at the same address.
private def muxStart : Rind.AArch64.State where
  x29 := 0
  vg := { gpr := fun r => if r = .x1 then 2 else 16, sp := 131072,
          mem := fun _ => 0, rd := [], wr := [⟨0, 65536⟩] }

private theorem muxAgree {names a} : taint.Agree names a muxStart muxStart := by
  simp [taint.Agree, taint.AgreeV]

theorem bignum_mux_constant_time : hypotheses_of% bignumMux.constant_time :=
  pairedRun (M := Rind.AArch64.isa) muxStart 40 trivial muxAgree (by decide +kernel)

-- Two limbs, z, x, y and m at the same address.
private def modStart : Rind.AArch64.State where
  x29 := 0
  vg := { gpr := fun r => if r = .x0 then 2 else 16, sp := 131072,
          mem := fun _ => 0, rd := [], wr := [⟨0, 200000⟩] }

private theorem modAgree {names a} : taint.Agree names a modStart modStart := by
  simp [taint.Agree, taint.AgreeV]

theorem bignum_modadd_constant_time : hypotheses_of% bignumModAdd.constant_time :=
  pairedRun (M := Rind.AArch64.isa) modStart 40 trivial modAgree (by decide +kernel)

theorem bignum_modsub_constant_time : hypotheses_of% bignumModSub.constant_time :=
  pairedRun (M := Rind.AArch64.isa) modStart 40 trivial modAgree (by decide +kernel)

theorem bignum_demont_constant_time : hypotheses_of% bignumDemont.constant_time :=
  pairedRun (M := Rind.AArch64.isa) modStart 40 trivial modAgree (by decide +kernel)

theorem bignum_montmul_constant_time : hypotheses_of% bignumMontmul.constant_time :=
  pairedRun (M := Rind.AArch64.isa) modStart 40 trivial modAgree (by decide +kernel)

theorem bignum_modinv_constant_time : hypotheses_of% bignumModinv.constant_time :=
  pairedRun (M := Rind.AArch64.isa) modStart 2048 trivial modAgree (by decide +kernel)

theorem pointwise_acc_l4_ct : hypotheses_of% MlDsaCt.pointwise_acc_l4_ct :=
  pairedRun (M := Rind.AArch64.isa) start 40 trivial agree (by decide +kernel)

theorem pointwise_acc_l5_ct : hypotheses_of% MlDsaCt.pointwise_acc_l5_ct :=
  pairedRun (M := Rind.AArch64.isa) start 40 trivial agree (by decide +kernel)

theorem pointwise_acc_l7_ct : hypotheses_of% MlDsaCt.pointwise_acc_l7_ct :=
  pairedRun (M := Rind.AArch64.isa) start 40 trivial agree (by decide +kernel)

end rind.aarch64.witness.assembly
