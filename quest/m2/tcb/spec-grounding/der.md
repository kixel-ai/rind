# [XS] Rule on the DER schemas rind states over EverParse

## Goal

`Rind.Der.{Oid,Keys,EcdsaSig}` leave `SPECS_AWAITING_GROUNDING`, so the DER rows can count on them, and `Rind.Der.FunsExternal` and its 2026-12-23 carve-out are deleted.

Non-goals: relaxing `UNSIGNABLE` on `Rind.Der`, signing Rind-authored DER rules as `tiny-spec`, or changing which encodings rind accepts relative to `aws-lc-rs`.

## Plan

Decided 2026-12-28 (maintainer, `/quest-plan` rewrite-spike audit): ✅ keep `Rind.Der` mechanically grounded (`UNSIGNABLE`) and replace `rind/src/high/asn1.rs`'s macro DSL with a macro-free slice cursor, grounded against a publicly maintained upstream X.690 formalization (rejected: letting a human sign `Rind.Der`'s rules as `tiny-spec`; leaving `Rind.Der` ungrounded behind the `Rind.Der.FunsExternal` carve-out).

[rind#3130](https://github.com/kixel-ai/rind/pull/3130) and [rind#3247](https://github.com/kixel-ai/rind/pull/3247) did that: every reader uses `rind/src/high/asn1/der.rs`, and `Rind/Der/X690.lean` proves each equal to `Rind.EverParseDer`, which transliterates EverParse's ASN1*, up to the cursor's 65539 bytes. EverParse's commits from 2026 on are LLM-assisted, so do not move the pin past `de81a0f33893b61309ee78c583f47bf35b7648e8` without a new review.

Once the maintainer has done the steps below:

1. Take the three modules out of `SPECS_AWAITING_GROUNDING`.
2. Translate `crate::low::ct` in `Rind.Der`, and delete `Rind.Der.FunsExternal` and `DER_EXTERNAL` in `admin/lean_foundations.py`.

## Waiting

- Maintainer (action): sign `Rind.EverParseDer` as a `transliterated-spec`, as [signed foundations](/CONTRIBUTING.md#signed-foundations) says. `just foundations` does not list it, since no ✓ rests on it yet.
- Maintainer (action): rule on how to ground the schemas EverParse lacks, which `X690.lean` states in its syntax and are rind's own: `integerPair` (RFC 8017's `RSAPublicKey` and RFC 3279's `Ecdsa-Sig-Value`), `rsaPrivateKey` (RFC 8017), `ecPrivateKey` (RFC 5915), `oneAsymmetricKey` (RFC 5958) and `mlDsaPrivateKey` (RFC 9881), with the tables `ecAlgorithms` and `rsaAlgorithms`. `UNSIGNABLE` covers `Rind.Der`, so either move them out and sign them, or ground each upstream.
- Maintainer (action): drop the two signatures on `Rind.Der.FunsExternal`, `low.ct.into_public` and `low.ct.is_zero`, which no theorem behind a ✓ rests on any more.

## Related

- [Ground Rind-authored specs in publicly maintained upstream specs](/quest/m2/tcb/spec-grounding/README.md) - parent epic tracking `SPECS_AWAITING_GROUNDING` burn-down
