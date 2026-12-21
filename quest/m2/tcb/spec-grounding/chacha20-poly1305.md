# [L] ChaCha20, Poly1305 and ChaCha20-Poly1305 specs are proven equal to HACL*'s

## Goal

`Rind.Spec`'s `rind.spec.chacha20` block function and encryption, `rind.spec.poly1305.mac`, and `rind.spec.chacha20poly1305`'s seal and open are proven equal to transliterations of HACL*'s `specs/Spec.Chacha20.fst`, `Spec.Poly1305.fst` and `Spec.Chacha20Poly1305.fst` at a pinned commit. Their entries leave `SPECS_AWAITING_GROUNDING`, and so do `Rind.S2nChaCha20Poly1305`'s, which `Rind/S2nChaCha20Poly1305.lean` already proves equal to `Rind.Spec`'s.

## Plan

- Vale's `Vale.Poly1305.Spec_s` is an alternative for Poly1305; pick whichever transliterates more directly.
- No audited spec covers draft-irtf-cfrg-xchacha's HChaCha20 or RFC 9001's header-protection mask. Narrow those to their own entries (`rind.spec.chacha20.hchacha20`, `rind.spec.chacha20.headerProtectionMask`, `rind.spec.chacha20poly1305.xKeyNonce` and its users), which stay listed.
