module
import Rind.Program
public import Rind.VgPublicInputs
public import Rind.HypothesisWitness
public import Cosim.ProgsX86_64Roots
public import VerifiedGarbage.Spec.Rsa.Contract
public import VerifiedGarbage.Proof.Bignum.X86_64.CrtContract
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
public import VerifiedGarbage.Proof.Variants.RsaPublicPrecomputed.X86_64.Ifma
public import VerifiedGarbage.TCB.X86_64.Target
import all Rind.VgAudit.Artifacts.Rsa.X86_64
import all Rind.VgAudit.Proof.Variants.RsaPrivateCrt.X86_64.Ifma
import all Rind.VgAudit.Proof.Variants.RsaPublicPrecomputed.X86_64.Ifma
import all VerifiedGarbage.Artifacts.Rsa.X86_64
public section

/-!
VG's checked assembly leakage contracts. `Rind.VgAudit` binds each program
to vg-print and supplies the constant-time proof from its registration.
The modulus, its Montgomery values and the public exponent are public. The
public operation's input, the factors and the CRT values are secret.
These results cover the assembly alone.
-/

namespace rind.x86_64

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open VG rind.leakage VG.X86_64

@[expose] noncomputable def publicPrecomputeAdxProgram :=
  specialize_program% Impl.Rsa.X86_64.Fn.publicPrecomputeAdx

theorem vg_rsa_public_precompute_adx_ct :
    ConstantTime X86_64.isa (rsaPublicPrecomputeInputs X86_64.abi 8).pre
      (rsaPublicPrecomputeInputs X86_64.abi 8).pub
      publicPrecomputeAdxProgram :=
  rind.vg.x86_64.vg_rsa_public_precompute_adx.ct

theorem vg_rsa_public_precompute_adx_ct.witness : hypotheses_of% vg_rsa_public_precompute_adx_ct :=
  rind.vg.paired rind.vg.x86_64.vg_rsa_public_precompute_adx.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

/-- A 512-bit modulus, a one-byte exponent and the stack arguments at `0x6008`. -/
def rsaPublicState : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 64 | .rdx => 0x2000 | .rcx => 16 | .r8 => 0x3000 | .r9 => 1
    | .rsp => 0x6000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem a := match a.toNat with
    | 0x6009 => 0x40 | 0x6010 => 64 | 0x6019 => 0x80 | 0x6020 => 112 | _ => 0
  rd := [⟨0x2000, 128⟩, ⟨0x3000, 1⟩, ⟨0x4000, 64⟩, ⟨0x6008, 32⟩]
  wr := [⟨0x1000, 64⟩, ⟨0x8000, 896⟩]

theorem vg_rsa_public_precomputed_checked_ifma_ct :
    ConstantTime X86_64.isa Proof.Bignum.X86_64.pdContract.clear.pre Proof.Bignum.X86_64.pdContract.pub
      Proof.Variants.RsaPublicPrecomputed.X86_64.Ifma.code :=
  rind.vg.x86_64.vg_rsa_public_precomputed_checked_ifma.ct

theorem vg_rsa_public_precomputed_checked_ifma_ct.witness :
    hypotheses_of% vg_rsa_public_precomputed_checked_ifma_ct :=
  rind.vg.x86_64.vg_rsa_public_precomputed_checked_ifma.paired
    (fun _ => by simp [rind.vg.x86_64.vg_rsa_public_precomputed_checked_ifma,
      Contract.clear, Proof.Bignum.X86_64.pdContract])
    ⟨rsaPublicState, by
      show Proof.Bignum.X86_64.pdContract.clear.pre rsaPublicState
      refine ⟨?_, ?_⟩
      · unfold Proof.Bignum.X86_64.pdContract
        repeat' apply And.intro
        all_goals first
          | exact Region.disjoint_of_sep (by decide +kernel)
          | decide +kernel
      · intro r hr
        exact Region.disjoint_of_sep ((by decide +kernel :
          ∀ r ∈ rsaPublicState.rd ++ rsaPublicState.wr,
            Region.sep r (hole (rsaPublicState.gpr .rsp)) = true) r hr)⟩

/-- The factors `2^504 - 1` and 255 of a 512-bit modulus. -/
def rsaCrtModulus : Nat := (2 ^ 504 - 1) * 255

/-- What `privatePrecompute` writes for `rsaCrtModulus`, least significant byte first. -/
def rsaCrtPrecomputed : Nat :=
  rsaCrtModulus + 2 ^ 512 * (2 ^ 1024 % rsaCrtModulus) +
    2 ^ 1024 * (2 ^ 1024 % (2 ^ 504 - 1)) + 2 ^ 1536 * (2 ^ 256 % 255)

/-- The stack arguments of `rsaCrtState`, the first least significant. -/
def rsaCrtArgs : Nat :=
  [0x4000, 63, 0x4100, 1, 0x4200, 63, 0x4300, 1, 0x4400, 63, 0x8000, 1056, 0x5000, 26].foldr
    (fun w n => w + 2 ^ 64 * n) 0

/-- `rsaCrtModulus`, its factors and its precomputed values, zero for the
input, exponents and `qInv`, and the stack arguments at `0x6008`. -/
def rsaCrtState : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 64 | .rdx => 0x2000 | .rcx => 64 | .r8 => 0x3000 | .r9 => 64
    | .rsp => 0x6000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem a :=
    let a := a.toNat
    if 0x2000 ≤ a ∧ a < 0x2040 then BitVec.ofNat 8 (rsaCrtModulus / 256 ^ (0x203f - a))
    else if (0x4000 ≤ a ∧ a < 0x403f) ∨ a = 0x4100 then 0xff
    else if 0x5000 ≤ a ∧ a < 0x50d0 then BitVec.ofNat 8 (rsaCrtPrecomputed / 256 ^ (a - 0x5000))
    else if 0x6008 ≤ a ∧ a < 0x6078 then BitVec.ofNat 8 (rsaCrtArgs / 256 ^ (a - 0x6008))
    else 0
  rd := [⟨0x2000, 64⟩, ⟨0x3000, 64⟩, ⟨0x4000, 63⟩, ⟨0x4100, 1⟩, ⟨0x4200, 63⟩, ⟨0x4300, 1⟩,
    ⟨0x4400, 63⟩, ⟨0x5000, 208⟩, ⟨0x6008, 112⟩]
  wr := [⟨0x1000, 64⟩, ⟨0x8000, 8448⟩]

theorem rsaCrtState_pre : (Proof.Bignum.X86_64.crtContractP.clearN 2).pre rsaCrtState := by
  refine ⟨?_, ?_⟩
  · unfold Proof.Bignum.X86_64.crtContractP
    repeat' apply And.intro
    all_goals first
      | exact Region.disjoint_of_sep (by decide +kernel)
      | decide +kernel
  · intro r hr
    exact Region.disjoint_of_sep ((by decide +kernel :
      ∀ r ∈ rsaCrtState.rd ++ rsaCrtState.wr,
        Region.sep r (holeN (rsaCrtState.gpr .rsp) 2) = true) r hr)

theorem rsaCrt_pub (s : State) : (Proof.Bignum.X86_64.crtContractP.clearN 2).pub s s := by
  simp [Contract.clearN, Proof.Bignum.X86_64.crtContractP, Proof.Bignum.X86_64.crtContract]

theorem vg_rsa_private_crt_precomputed_ifma_ct :
    ConstantTime X86_64.isa (Proof.Bignum.X86_64.crtContractP.clearN 2).pre
      (Proof.Bignum.X86_64.crtContractP.clearN 2).pub
      (Cosim.ProgsX86_64.crt Impl.Rsa.X86_64.CrtIfma.lay2048) :=
  rind.vg.x86_64.vg_rsa_private_crt_precomputed_ifma.ct

theorem vg_rsa_private_crt_precomputed_ifma_ct.witness :
    hypotheses_of% vg_rsa_private_crt_precomputed_ifma_ct :=
  rind.vg.x86_64.vg_rsa_private_crt_precomputed_ifma.paired rsaCrt_pub ⟨rsaCrtState, rsaCrtState_pre⟩

theorem vg_rsa_private_crt_precomputed_ifma512_ct :
    ConstantTime X86_64.isa (Proof.Bignum.X86_64.crtContractP.clearN 2).pre
      (Proof.Bignum.X86_64.crtContractP.clearN 2).pub
      (Cosim.ProgsX86_64.crt Impl.Rsa.X86_64.CrtIfma.lay2048z) :=
  rind.vg.x86_64.vg_rsa_private_crt_precomputed_ifma512.ct

theorem vg_rsa_private_crt_precomputed_ifma512_ct.witness :
    hypotheses_of% vg_rsa_private_crt_precomputed_ifma512_ct :=
  rind.vg.x86_64.vg_rsa_private_crt_precomputed_ifma512.paired rsaCrt_pub ⟨rsaCrtState, rsaCrtState_pre⟩

end rind.x86_64
