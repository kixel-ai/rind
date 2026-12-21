-- Copyright (c) Individual contributors.
-- SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause

module
public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.Hmac.Generic
import VerifiedGarbage.Proof.Framework.Registration

public import VerifiedGarbage.Proof.Variants.MdHash.X86_64.Sha512Avx512

namespace rind.vg.x86_64
open VG

/-- Register only the two-pad AVX-512 initialization, including register cleanup. -/
@[expose] public def hmacInit {I : Spec.Hmac.Instance} (v : Proof.Pbkdf2.Md.X86_64.InitImpl I) :=
  I.initAnyKeyApi.artifact X86_64.target {
    suffix := v.suffix
    extra := v.extra
    code := Impl.Pbkdf2.Md.X86_64.Fn.hmacInit v.level I.S.H.blockSize v.H
    verified := Proof.Pbkdf2.Md.X86_64.InitImpl.scrubbed v
    spSafe := Proof.Pbkdf2.Md.X86_64.InitImpl.spSafe v }

end rind.vg.x86_64
