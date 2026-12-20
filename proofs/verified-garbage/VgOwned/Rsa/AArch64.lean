-- Copyright (c) Individual contributors.
-- SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause

module
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Impl.Rsa.AArch64.Fn
public import VerifiedGarbage.Spec.Rsa.Contract
import VerifiedGarbage.Proof.Bignum.AArch64.Mont
import VerifiedGarbage.Proof.Bignum.AArch64.PcVerified
import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Registration

/-!
AArch64 RSA public precomputation is the only registration rind needs from
VG's RSA key functions. Adapted from Proof/{Ffdh,Rsa}/AArch64/Scrub and
Proof/Rsa/AArch64/Fn at the assembly pin.
-/

namespace rind.vg.aarch64.vg_rsa_public_precompute
open VG VG.AArch64 VG.AArch64.Scrub

-- The postcondition reads only the output words. Offsets can wrap, so
-- bound the residue modulo 2^64 by the natural byte offset.
private theorem wordsAt_of {m₁ m₂ : Mem} {o : Addr} {n : Nat}
    (h : ∀ a, Region.Contains ⟨o, n * 8⟩ a 1 → m₁ a = m₂ a) :
    Spec.Rsa.wordsAt m₂ o n = Spec.Rsa.wordsAt m₁ o n :=
  List.map_congr_left fun i hi => Mem.readW_congr fun t ht => by
    have index := List.mem_range.mp hi
    rw [Offset.add_add]
    refine (h _ ?_).symm
    simp only [Region.Contains]
    rw [BitVec.add_comm o, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    have := Nat.mod_le (8 * i + t) (2 ^ 64)
    simp only [Nat.reduceDiv] at ht
    omega

private theorem publicPrecomputeOk (stack : Nat) :
    ScrubAllOk (Spec.Rsa.publicPrecomputeContract abi stack) stack
      (Spec.Rsa.publicPrecomputeSig.retBits abi.ptrBits) :=
  scrubAllOk_any (sig := Spec.Rsa.publicPrecomputeSig) (Nat.le_of_ble_eq_true rfl) fun
    | [pre, preLen, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Rsa.publicPrecomputeSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec (Spec.Rsa.publicPrecomputeSig.retBits abi.ptrBits) → Prop) [_, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec (Spec.Rsa.publicPrecomputeSig.retBits abi.ptrBits) → Prop) [_, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have len : (preLen.setWidth abi.ptrBits).toNat = preLen.toNat :=
        congrArg BitVec.toNat (BitVec.setWidth_eq preLen)
      rw [len, wordsAt_of hb.1]
      exact h

/-- The public precomputation meets its contract after register cleanup. -/
public theorem scrubbed :
    VerifiedScrubbed target Impl.Rsa.AArch64.Fn.publicPrecompute
      (Spec.Rsa.publicPrecomputeContract abi) 32 :=
  verifiedScrubbedAll (api := Spec.Rsa.publicPrecomputeApi)
    { code := Impl.Rsa.AArch64.Precompute.code Impl.Bignum.AArch64.SquareEightCall.mm,
      verified := Proof.Bignum.AArch64.precompute_verified Proof.Bignum.AArch64.Mont.base } _
    (publicPrecomputeOk _) (by dsimp only; lit_decide)

/-- The emitted program and its checked contract, including cleanup. -/
@[expose] public def artifact :=
  Spec.Rsa.publicPrecomputeApi.artifact target {
    code := Impl.Rsa.AArch64.Fn.publicPrecompute
    verified := scrubbed }

end rind.vg.aarch64.vg_rsa_public_precompute
