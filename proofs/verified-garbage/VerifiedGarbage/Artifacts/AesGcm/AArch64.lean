module

public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.Gcm.Contract
public import VerifiedGarbage.Spec.Gcm.OutOfPlace
public import VerifiedGarbage.Spec.Gcm.Contiguous
public import VerifiedGarbage.Spec.Gcm.Prepared
import VerifiedGarbage.Proof.AesGcm.AArch64.Contiguous.Public
import VerifiedGarbage.Impl.AesGcm.AArch64.Fn
import VerifiedGarbage.Impl.Gcm.AArch64.Fn
import VerifiedGarbage.Impl.AesGcm.AArch64.Prepare
import VerifiedGarbage.Proof.AesGcm.AArch64.Prepare
import VerifiedGarbage.Proof.AesGcm.AArch64.PreparedPw
import VerifiedGarbage.Impl.AesGcm.AArch64.GatherCopy
import VerifiedGarbage.Proof.AesGcm.AArch64.GatherCopy.Scrubbed
import VerifiedGarbage.Proof.AesGcm.AArch64.GhashImpls
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.Variants.AesGcm.AArch64
import VerifiedGarbage.Proof.Framework.SpecApis


/-! # AES-GCM (NIST SP 800-38D) on AArch64 -/

namespace VG.Artifacts.AesGcm.AArch64

open VG.Proof.AesGcm.AArch64

/-- The initialization and stream functions of the variant `g`. -/
def artifactsOf (g : GcmVariant) : List (Artifact AArch64.target) := [
  Spec.Gcm.initApi.artifact AArch64.target {
    suffix := g.impl.suffix
    code := Impl.AesGcm.AArch64.Fn.init g.calls
    verified := Proof.AesGcm.AArch64.init_scrubbed g },
  Spec.Gcm.streamInitApi.artifact AArch64.target {
    suffix := g.impl.suffix
    code := Impl.AesGcm.AArch64.Fn.streamInit g.calls
    verified := Proof.AesGcm.AArch64.streamInit_scrubbed g },
  Spec.Gcm.streamAadApi.artifact AArch64.target {
    suffix := g.impl.suffix
    code := Impl.AesGcm.AArch64.Fn.streamAad g.calls
    verified := Proof.AesGcm.AArch64.streamAad_scrubbed g },
  Spec.Gcm.streamEncryptApi.artifact AArch64.target {
    suffix := g.impl.suffix
    code := Impl.AesGcm.AArch64.Fn.streamEncrypt g.calls
    verified := Proof.AesGcm.AArch64.streamEncrypt_scrubbed g },
  Spec.Gcm.streamDecryptApi.artifact AArch64.target {
    suffix := g.impl.suffix
    code := Impl.AesGcm.AArch64.Fn.streamDecrypt g.calls
    verified := Proof.AesGcm.AArch64.streamDecrypt_scrubbed g },
  Spec.Gcm.streamFinishApi.artifact AArch64.target {
    suffix := g.impl.suffix
    code := Impl.AesGcm.AArch64.Fn.streamFinish g.calls
    verified := Proof.AesGcm.AArch64.streamFinish_scrubbed g },
  Spec.Gcm.streamVerifyApi.artifact AArch64.target {
    suffix := g.impl.suffix
    code := Impl.AesGcm.AArch64.Fn.streamVerify g.calls
    verified := Proof.AesGcm.AArch64.streamVerify_scrubbed g }]

/-- The initialization and stream functions of the variant `g`, which call
its implementations by the addresses in `d8` and `d9`. -/
def artifactsDS (g : GcmVariant) : List (Artifact AArch64.target) := [
  Spec.Gcm.initApi.artifact AArch64.target {
    suffix := g.impl.suffix
    code := Impl.AesGcm.AArch64.Fn.initDS g.calls
    verified := Proof.AesGcm.AArch64.initDS_scrubbed g },
  Spec.Gcm.streamInitApi.artifact AArch64.target {
    suffix := g.impl.suffix
    code := Impl.AesGcm.AArch64.Fn.streamInitDS g.calls
    verified := Proof.AesGcm.AArch64.streamInitDS_scrubbed g },
  Spec.Gcm.streamAadApi.artifact AArch64.target {
    suffix := g.impl.suffix
    code := Impl.AesGcm.AArch64.Fn.streamAadDS g.calls
    verified := Proof.AesGcm.AArch64.streamAadDS_scrubbed g },
  Spec.Gcm.streamEncryptApi.artifact AArch64.target {
    suffix := g.impl.suffix
    code := Impl.AesGcm.AArch64.Fn.streamEncryptDS g.calls
    verified := Proof.AesGcm.AArch64.streamEncryptDS_scrubbed g },
  Spec.Gcm.streamDecryptApi.artifact AArch64.target {
    suffix := g.impl.suffix
    code := Impl.AesGcm.AArch64.Fn.streamDecryptDS g.calls
    verified := Proof.AesGcm.AArch64.streamDecryptDS_scrubbed g },
  Spec.Gcm.streamFinishApi.artifact AArch64.target {
    suffix := g.impl.suffix
    code := Impl.AesGcm.AArch64.Fn.streamFinishDS g.calls
    verified := Proof.AesGcm.AArch64.streamFinishDS_scrubbed g },
  Spec.Gcm.streamVerifyApi.artifact AArch64.target {
    suffix := g.impl.suffix
    code := Impl.AesGcm.AArch64.Fn.streamVerifyDS g.calls
    verified := Proof.AesGcm.AArch64.streamVerifyDS_scrubbed g }]

/-- Contiguous seal over identical or separate buffers, using the same code for each layout. -/
def contiguousArtifact (g : GcmVariant) : Artifact AArch64.target :=
  (Spec.Gcm.sealContiguousPreparedApi .narrow).artifact AArch64.target {
    suffix := g.impl.suffix
    code := Impl.AesGcm.AArch64.Prepare.sealContiguousPrepared g.calls GhashWithImpl.aes.fn
    verified := Proof.AesGcm.AArch64.PreparedPw.sealContiguousPrepared_scrubbed g }

/-- `vg_aes_gcm_seal_gather_prepared` of the variant `g`, calling its
`vg_aes_gcm_seal_contiguous_prepared`. -/
def gatherArtifact (g : GcmVariant) : Artifact AArch64.target :=
  (Spec.Gcm.sealGatherPreparedApi .narrow).artifact AArch64.target {
    suffix := g.impl.suffix
    code := Impl.AesGcm.AArch64.GatherCopy.sealGatherPrepared g.calls GhashWithImpl.aes.fn
    verified := Proof.AesGcm.AArch64.GatherCopy.sealGatherPrepared_scrubbed g }

/-- `vg_aes_gcm_open_prepared` and `vg_aes_gcm_open_to_prepared` of the
variant `g`, calling `w` on the path for TLS records. -/
def withPowersArtifacts (g : GcmVariant) (w : GhashWithImpl) : List (Artifact AArch64.target) := [
  (Spec.Gcm.openPreparedApi .narrow).artifact AArch64.target {
    suffix := g.impl.suffix
    code := Impl.AesGcm.AArch64.Prepare.openPrepared g.calls w.fn
    verified := Proof.AesGcm.AArch64.PreparedPw.openPrepared_scrubbed g w },
  (Spec.Gcm.openToPreparedApi .narrow).artifact AArch64.target {
    suffix := g.impl.suffix
    code := Impl.AesGcm.AArch64.Prepare.openToPrepared g.calls w.fn
    verified := Proof.AesGcm.AArch64.PreparedPw.openToPrepared_scrubbed g w }]

/-- `vg_aes_gcm_open_prepared` and `vg_aes_gcm_open_to_prepared` of a variant
without code that reads the powers: its `open` and `open_to`. -/
def basePwArtifacts (g : GcmVariant) : List (Artifact AArch64.target) := [
  (Spec.Gcm.openPreparedApi .narrow).artifact AArch64.target {
    suffix := g.impl.suffix
    code := Impl.AesGcm.AArch64.Prepare.openPreparedBase g.calls
    verified := Proof.AesGcm.AArch64.PreparedPw.openPreparedBase_scrubbed g },
  (Spec.Gcm.openToPreparedApi .narrow).artifact AArch64.target {
    suffix := g.impl.suffix
    code := Impl.AesGcm.AArch64.Prepare.openToPreparedBase g.calls
    verified := Proof.AesGcm.AArch64.PreparedPw.openToPreparedBase_scrubbed g }]

/-- The artifacts of a variant: the functions it has (`GcmVariant.whole`,
`withPowers`, `basePowers`), calling its implementations directly or by
their addresses (`GcmVariant.direct`, `viaRegs`). -/
def artifactsFor (g : GcmVariant) : List (Artifact AArch64.target) :=
  (g.whole.flatMap GcmVariant.direct).flatMap artifactsOf ++ (g.whole.flatMap GcmVariant.viaRegs).flatMap artifactsDS ++
    [gatherArtifact g, contiguousArtifact g] ++
    g.withPowers.flatMap (withPowersArtifacts g) ++ g.basePowers.flatMap basePwArtifacts

public def artifacts : List (Artifact AArch64.target) :=
  VG.Proof.Variants.AesGcm.AArch64.variants.flatMap artifactsFor ++ [
    (Spec.Gcm.prepareApi .narrow).artifact AArch64.target {
      code := Impl.AesGcm.AArch64.Prepare.prepareBase
      verified := Proof.AesGcm.AArch64.Prepare.prepareBase_scrubbed },
    (Spec.Gcm.prepareApi .narrow).artifact AArch64.target {
      suffix := "_aes"
      code := Impl.AesGcm.AArch64.Prepare.prepareAes
      verified := Proof.AesGcm.AArch64.Prepare.prepareAes_scrubbed }]

spec_apis artifacts

end VG.Artifacts.AesGcm.AArch64
