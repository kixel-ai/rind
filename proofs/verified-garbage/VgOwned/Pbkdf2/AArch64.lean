-- Copyright (c) Individual contributors.
-- SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause

module
public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.Pbkdf2.Generic
public import VerifiedGarbage.Spec.Hmac.Generic
import VerifiedGarbage.Proof.Framework.Registration

public import VerifiedGarbage.Proof.Pbkdf2.Md.AArch64.Variant
public import VerifiedGarbage.Proof.Variants.MdHash.AArch64

namespace rind.vg.aarch64
open VG

/-- Bind PBKDF2 to the hardware hash selected by the Rust wrapper. -/
@[expose] public def pbkdf2 (v : Proof.Pbkdf2.Md.AArch64.MdHash) :=
  v.I.pbkdf2Api.artifact AArch64.target {
    suffix := v.suffix
    code := Impl.Pbkdf2.Md.AArch64.Fn.pbkdf2Shared v.I.rust v.H
    verified := Proof.Pbkdf2.Md.AArch64.MdHash.pbkdf2Shared_scrubbed v.I.rust v }

end rind.vg.aarch64
