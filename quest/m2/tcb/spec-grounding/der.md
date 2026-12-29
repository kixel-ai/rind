# [M] Move the remaining DER readers to the slice cursor and prove them equal to EverParse

## Goal

RSA's SPKI and PKCS#1 keys, SEC 1 keys, ML-DSA's PKCS#8 keys, and ECDSA signatures read and write DER through `rind/src/high/asn1/der.rs`, and Lean proves each reader equal to `Rind.EverParseDer`. `Rind.Der.{Oid,Keys,EcdsaSig}` then leave `SPECS_AWAITING_GROUNDING`, `asn1.rs`'s macro DSL is deleted, and so are `Rind.Der.FunsExternal` and its 2026-12-23 carve-out.

Non-goals: relaxing `UNSIGNABLE` on `Rind.Der`, signing Rind-authored DER rules as `tiny-spec`, or changing which encodings rind accepts relative to `aws-lc-rs`.

## Plan

Decided 2026-12-28 (maintainer, `/quest-plan` rewrite-spike audit): ✅ keep `Rind.Der` mechanically grounded (`UNSIGNABLE`) and replace `rind/src/high/asn1.rs`'s macro DSL with a macro-free slice cursor, grounded against a publicly maintained upstream X.690 formalization (rejected: letting a human sign `Rind.Der`'s rules as `tiny-spec`; leaving `Rind.Der` ungrounded behind the `Rind.Der.FunsExternal` carve-out).

The [pilot](https://github.com/kixel-ai/rind/pull/3130) moved `spki.rs` and the X25519 and Ed25519 half of `pkcs8.rs`:

- **Upstream:** EverParse's ASN1* (Ni, Delignat-Lavaud, Fournet, Ramananandro and Swamy, CPP 2023), Apache-2.0, at `de81a0f33893b61309ee78c583f47bf35b7648e8`. Haobin Ni wrote it and Tahina Ramananandro merged it ([everparse#66](https://github.com/project-everest/everparse/pull/66)), and Nikhil Swamy checked and merged Chengyu Li's repair ([everparse#147](https://github.com/project-everest/everparse/pull/147)). Neither PR has a GitHub review approval. HACL* and the Archive of Formal Proofs have no DER. EverParse's commits from 2026 on are LLM-assisted, so do not move the pin past them without a new review.
- **Lean:** `Rind/EverParseDer.lean` transliterates it, and `Rind/Der/X690.lean` proves the ported readers equal to it. EverParse has no PKCS#8, so `oneAsymmetricKey` there states RFC 5958 in EverParse's syntax and is rind's own.
- **Stand-ins:** the ported paths reach none, and 9 of `FunsExternal`'s 65 declarations retired. The rest go with the readers below.
- **Size:** physical lines, without tests. The old DSL and its proofs stay until step 3, so the pilot only adds.

| Files | Before | After |
| --- | ---: | ---: |
| `asn1.rs`, `asn1/{der,pkix}.rs`, `spki.rs`, `pkcs8.rs` | 2011 | 2157 |
| `Der/{EcdsaSig,Oid,Keys,PanicFree,FunsExternal}.lean` | 3660 | 3757 |
| `Der/{Encode,X690}.lean`, new theorems | 0 | 1801 |
| `EverParseDer.lean`, the transliteration | 0 | 402 |

1. Port RSA's SPKI (`spki_components`), then `pkcs1.rs`. That retires the `AlgorithmIdentifier`, `SubjectPublicKeyInfo` and `Any` stand-ins. [rind#3101](https://github.com/kixel-ai/rind/pull/3101) edits the same reader, so land after it.
2. Port `sec1.rs`, ECDSA's DER signatures, and ML-DSA's PKCS#8 private keys. SEC 1's explicit `[0]` and `[1]` tags need EverParse's `ASN1_ILC` at a context-specific tag, which the transliteration already covers.
3. Prove each equal to `Rind.EverParseDer` as `X690.lean` does, for documents up to the cursor's 65539 bytes rather than the pilot's 65535, then delete the DSL, `FunsExternal`, and its exception in `admin/lean_foundations.py`.
4. Before any row counts on it, the maintainer signs `Rind.EverParseDer` as a `transliterated-spec`, and `oneAsymmetricKey` needs a ruling, since `UNSIGNABLE` covers `Rind.Der`: move it out and sign it, or ground RFC 5958 upstream.

## Hosts

- linux - Charon/Aeneas extraction and `admin/prove lean` run on Linux (`azure-x64` or `azure-arm`)

## Related

- [Ground Rind-authored specs in publicly maintained upstream specs](/quest/m2/tcb/spec-grounding/README.md) - parent epic tracking `SPECS_AWAITING_GROUNDING` burn-down
- [Maintainer reviews and hash-pins the foundations of today's live ✓ entries](/quest/m1/foundations/maintainer-review-current-checkmarks.md) - documents the 2026-12-23 `Rind.Der.FunsExternal` carve-out this work aims to retire
