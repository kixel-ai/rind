# [M] rind reads EC public keys in every form aws-lc-rs reads

## Goal

rind's own parsers of a peer's EC public key, `agreement::PublicKey::new` and `from_spki` and the ECDSA public key constructors, accept and refuse the same encodings aws-lc-rs does, so rind-aws-lc-rs's `agreement::ParsedPublicKey` and ECDSA keys match aws-lc-rs with no documented difference and rind-dimpl stops carrying its own share parser.

## Plan

Found while making rind-dimpl's key shares match dimpl's aws-lc-rs provider ([kixel-ai/rind#820](https://github.com/kixel-ai/rind/pull/820)). The maintainer settled there, on 2026-11-29, that rind follows aws-lc-rs on which key shares it accepts. #820 applies that only inside rind-dimpl, which carries its own reader (`Exchange::peer` in `rind-dimpl/src/kx.rs`, and `rind-dimpl/src/spki.rs` for a `SubjectPublicKeyInfo` with named or explicit parameters, as aws-lc reads it), since a core change also moves rind-aws-lc-rs, the ECDSA keys, and every other adapter.

Where rind and aws-lc 0.47 differ today:

- X9.62 hybrid points (prefix `0x06` or `0x07`, then both coordinates), which aws-lc's `EC_POINT_oct2point` takes when the prefix's low bit is `y`'s (`crypto/fipsmodule/ec/oct.c`). rind's `high::sec1::uncompressed` refuses them "as BoringSSL does", and rind-aws-lc-rs's README lists that as a difference.
- A `SubjectPublicKeyInfo` followed by more bytes: aws-lc-rs's `parse_rfc5280_public_key` calls `EVP_parse_public_key` and never checks that the input is used up, so it ignores them. rind's `from_spki` refuses them.
- `id-ecDH`, which rind's `agreement::PublicKey::from_spki` takes (WebCrypto uses it) and aws-lc's `EVP_parse_public_key` refuses, since only `id-ecPublicKey` names its EC method. rind-aws-lc-rs's `ParsedPublicKey::new` inherits it.
- Explicit curve parameters matching a named curve, which aws-lc accepts in a `SubjectPublicKeyInfo` (`EC_KEY_parse_parameters_and_type`). rind-aws-lc-rs's README lists them as refused for private keys; they are refused for public keys too.

Recommended: accept hybrid points in `sec1::uncompressed` (rewritten uncompressed once the parity matches, as rind-dimpl does now), then drop rind-dimpl's rewrite and rind-aws-lc-rs's README line. Settle the other three by the maintainer's answer below, moving `rind-dimpl/src/spki.rs` into whichever crate the answer puts aws-lc's reading in. Test each against aws-lc-rs, Wycheproof's ECDH suites, and RustCrypto's `p256`/`p384`, as rind-dimpl's `tests/provider.rs` does.

## Waiting

- Maintainer: Should rind core accept X9.62 hybrid points, which aws-lc-rs accepts and BoringSSL refuses?
  - Accept them in core (Recommended) - AGENTS.md's "follow aws-lc-rs" and the 2026-11-29 decision on key shares; rind-aws-lc-rs loses a documented difference, and rind-dimpl drops its own rewrite
  - Keep refusing them in core - rind-aws-lc-rs keeps its README line and rind-dimpl keeps its adapter-only rewrite
- Maintainer: Should `agreement::PublicKey::from_spki` follow aws-lc on the rest: ignore bytes after the `SubjectPublicKeyInfo`, refuse `id-ecDH`, and take explicit parameters that match a named curve?
  - Match aws-lc only in rind-aws-lc-rs (Recommended) - its `ParsedPublicKey::new` promises aws-lc-rs's behavior, while rind's own `from_spki` stays strict and keeps WebCrypto's `id-ecDH`
  - Match aws-lc in core too - one parser everywhere, at the cost of accepting trailing bytes in rind's own API
  - Leave both as they are and list the differences in rind-aws-lc-rs's README
