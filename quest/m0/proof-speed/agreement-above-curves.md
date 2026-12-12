# [M] An edit to one curve family rebuilds none of the other's proofs

## Goal

[kixel-ai/rind#1825](https://github.com/kixel-ai/rind/pull/1825) splits the curves into three Aeneas families: Curve25519, NIST, and Curves above both. But the curve families' own base proofs import `Curves.Funs` for their `high::agreement` wrappers:

- On x86_64: `X25519.lean`, `P256Agree.lean`, `P256.lean`, `P384.lean`, `P384Keygen.lean`, `P521.lean`, and `P521Keygen.lean`.
- On aarch64: the copies `admin/prove` writes from those files.

A change to either curve family's translation therefore still re-elaborates both families' proofs: `Ed25519`, the Ristretto and X-Wing proofs, the ECDSA proofs, and key loading. Two more edges cross between the families: `P256Signature.lean` imports `Ed25519`, and `EcdsaPublicKey.lean` imports `OprfP256` and `OprfP384` for SEC 1 decompression.

Move each curve's `high::agreement` theorems into an agreement layer above `Curves.Funs`, such as `<Curve>Agreement.lean`. Move the shared helpers those two cross edges reach into the family they belong to. Then a Curve25519 module imports only the Curve25519 translation, and a NIST module only the NIST one.

Non-goals: changing any theorem statement or axiom, or changing the translation families themselves.

## Plan

- Split the agreement sections out of the seven x86_64 files above. Update `admin/prove`'s aarch64 copy list and the importers of the moved theorems.
- Move the helpers `P256Signature` takes from `Ed25519`, and the SEC 1 decompression `EcdsaPublicKey` takes from the OPRF proofs, below both curve families, as #1825 moved `leNat_inj` into `Rind.Ed25519`.
- Measure a one-line semantic edit in `rind/src/mid/p256.rs` before and after. Report which Curve25519 modules re-elaborate (none, after) and the CPU seconds.

## Related

- [split-armv7-translation](/quest/m0/proof-speed/split-armv7-translation.md) - the same isolation for armv7
