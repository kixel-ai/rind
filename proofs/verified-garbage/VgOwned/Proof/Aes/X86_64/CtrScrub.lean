-- Copyright (c) Individual contributors.
-- SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause

module

public import VerifiedGarbage.Impl.AesCtr.X86_64.Fn
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall
public import VerifiedGarbage.Proof.Framework.X86_64.Scrub
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubOr
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.AesCtr.X86_64.Verified
import VerifiedGarbage.Proof.Aes.ScrubLocal

@[expose] public section

namespace VG.Proof.Aes.X86_64.CtrScrub

open VG.X86_64 VG.X86_64.Scrub VG.Proof.Aes.ScrubLocal

theorem len_le (x : BitVec 64) (k : Nat) : ((ArgWord.int abi.ptrBits).ofRaw x).toNat * k ≤ x.toNat * k :=
  Nat.le_refl _

theorem ctrOut (stack : Nat) :
    PostOut (Spec.Ctr.aesContract X86_64.abi stack) (Spec.Ctr.aesSig.retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sch, rd, ctr, dt, ln, sc], _ =>
      simp only [Spec.Ctr.aesSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      show ∀ key, Spec.Aes.KeySchedule m sch _ key → Spec.Cbc.blocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ ctr 16 = _
      intro key hk
      rw [blocksAt_of0 hb.2.2.1 (len_le ln 16), bytesAt_of0 (n := 16) hb.2.1 (Nat.le_refl _)]
      exact h key hk

open VG.X86_64.RScrub VG.Proof.Aes.X86_64

/-- `Spec.Ctr.aesApi`'s function as emitted over `v` (`Impl.AesCtr.X86_64.Fn.ctr`) meets its
contract in constant time and returns without secret residue: its code is
its code over a stub, with `v`'s where it calls it (`Fill`). -/
theorem ctr_scrubbed (v : Ctr32Impl) :
    VerifiedScrubbed target (Impl.AesCtr.X86_64.Fn.ctr v.level v.callee)
      (Spec.Ctr.aesApi.contract X86_64.abi 8) 0 :=
  verifiedScrubbedAllFill (api := Spec.Ctr.aesApi) (ks := 0) (n := fun _ => 0) (a := Impl.AesCtr.X86_64.crypt ⟨"", .block [], v.callee.scrOff⟩)
    { suffix := v.suffix
      code := Impl.AesCtr.X86_64.crypt v.callee
      stack := 8
      verified := Proof.AesCtr.keyed (Proof.AesCtr.X86_64.crypt_verified v)
      spSafe := Proof.AesCtr.X86_64.crypt_spSafe v }
    v.level (ctrOut _) (by have := v.side; fill_calls) (Nat.zero_le _) (Nat.le_refl _)
    (ha := by rcases v.scrOk with h | h <;> rw [h] <;> lit_decide)

theorem ctr_spSafeFn (v : Ctr32Impl) :
    (Impl.AesCtr.X86_64.Fn.ctr v.level v.callee).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  scrubKs_spSafe (Proof.AesCtr.X86_64.crypt_spSafe v)

end VG.Proof.Aes.X86_64.CtrScrub
