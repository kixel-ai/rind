import VerifiedGarbage.Impl.Aes.AArch64.Aese
import VerifiedGarbage.Impl.AesGcm.AArch64.Fast
import VerifiedGarbage.Impl.ChaCha20Poly1305.AArch64.Stitched
import VerifiedGarbage.Impl.StackScratch.AArch64
import VerifiedGarbage.TCB.AArch64.Target

/-!
# The code of VG's routines that rind states leakage axioms about

Each is the `Prog` pyca/verified-garbage's (VG's) registration builds the
function from, written as its `Artifacts/<Routine>/<Arch>.lean` writes it, so
that `proofs/Rind/<Arch>/Vg<Routine>Ct.lean`'s axioms are about it, and
`vg-print` prints it, for `admin/vg-bytes` to check against VG's assembly
text and rind's machine code.
-/

namespace Cosim.Progs

open VG VG.Impl

private def aesGcmCallees : AesGcm.AArch64.Callees :=
  ⟨⟨"vg_aes_ctr32_aes", Aes.AArch64.Aese.ctr32⟩,
   ⟨"vg_aes_expand_key_scratch_aes", Aes.AArch64.Aese.expandKey⟩,
   ⟨"vg_ghash_aes", Gcm.AArch64.Pmull.ghash⟩,
   ⟨"vg_aes_ctr32_to_aes", Aes.AArch64.Aese.ctr32To⟩⟩

private def ghashWithPowers : AesGcm.AArch64.Fn :=
  ⟨"vg_ghash_with_powers_aes", Gcm.AArch64.Pmull.ghashW⟩

/-- The non-SHA3 AES variant of VG's `withPowersArtifacts` seal. -/
def aesGcmSealWithPowers : Prog AArch64.isa :=
  StackScratch.AArch64.withStackArgScratch 2592 2 (AesGcm.AArch64.Fast.sealWithPw aesGcmCallees ghashWithPowers)

/-- The non-SHA3 AES variant of VG's `withPowersArtifacts` open. -/
def aesGcmOpenWithPowers : Prog AArch64.isa :=
  StackScratch.AArch64.withStackArgScratch 2592 3 (AesGcm.AArch64.Fast.openWithPw aesGcmCallees ghashWithPowers)

/-- VG registers the PMULL key powers program directly. -/
def aesGcmStorePowers : Prog AArch64.isa := Gcm.AArch64.Pmull.keyPowers

/-- `Artifacts/ChaCha20Poly1305/AArch64.lean`'s `seal`, at the SVE2 variant
`Proof.ChaCha20.AArch64.XorImpl.sve2` (its callee `XorCallee.sve2`, stitched). -/
def chacha20Poly1305SealSve2 : Prog AArch64.isa :=
  StackScratch.AArch64.withStackScratchWiped 1280 .x7 96
    (ChaCha20Poly1305.AArch64.sealCode ChaCha20.AArch64.XorCallee.sve2 true)

/-- The same file's `open_zero`, `vg_chacha20_poly1305_open`, at the same variant. -/
def chacha20Poly1305OpenSve2 : Prog AArch64.isa :=
  StackScratch.AArch64.withStackScratchWiped 1312 .x7 96
    (ChaCha20Poly1305.AArch64.openInPlace ChaCha20.AArch64.XorCallee.sve2 true)

end Cosim.Progs
