# [M] pyca/verified-garbage's aarch64 AES-GCM: constant time and the spec bridge

## Goal

`Rind/Aarch64/VgAesGcm.lean`'s three axioms rest on no unproven link between VG's spec and rind's, and VG's constant-time theorems of `vg_aes_gcm_{seal,open}_with_powers_aes` and `vg_aes_gcm_store_powers_aes` are restated beside them, as `Rind/Aarch64/VgChaCha20Poly1305Ct.lean` restates ChaCha20-Poly1305's.

## Plan

- Bridge: the axioms state VG's `Spec.Gcm.sealWithPowersContract` and `openWithPowersContract` in `Rind.Vale`'s `gcmEncrypt` and `gcmDecrypt`, trusting that VG's `Spec.Gcm.aesGcmEncrypt` and `decryptWith` are the same NIST SP 800-38D functions for a 96-bit IV and a 128-bit tag. Add `VerifiedGarbage.Spec.Gcm.Powers8` to `admin/import-vg-models`' `ROOTS`, state the axioms over VG's spec as `Rind/Aarch64/VgChaCha20Poly1305.lean`'s do, and prove it equals `gcmEncrypt` and `gcmDecrypt` (`Rind/GcmSpec.lean` and `Rind/S2nGcm.lean` have the vocabulary), as `Rind.VgChaCha20Poly1305` does for RFC 8439.
- Constant time: `Cosim.Progs` holds the `_aes` variants of the three routines as VG registers them at 7768cb5e (`Impl.AesGcm.AArch64.Fn.{sealWithPowers,openWithPowers}` at the `aes` variant, `Impl.Gcm.AArch64.Fn.keyPowers`), and `Rind/Aarch64/VgAesGcmCt.lean` states `VG.ConstantTime` of each under its contract as axioms citing VG's `*_scrubbed` theorems (once [vg-proofs/vendor-and-check](/quest/m4/verified/vg-proofs/vendor-and-check.md) has vendored VG's checked proofs, prove them directly as theorems from VG's checked artifacts rather than axioms; otherwise [vg-proofs/bridge-from-checked](/quest/m4/verified/vg-proofs/bridge-from-checked.md) converts them). `ct_qemu_aes_gcm_vg` traces VG's seal and open on an `eight_way: None` AES-192 table with a right and a wrong tag. `admin/ctgrind`'s `vg-aes-gcm-open-result` suppression stays one frame: VG's naked routine has no unwind information, so a caller frame never matches.
- The cell: `LazyVgKey::get`'s context (rind's round keys, which `HwKeyIs` proves are FIPS 197's, the hash subkey from `encrypt_block`, then `vg_aes_gcm_store_powers_aes`) is an axiom today, as `VgKey::new` is inline assembly and a transmute Aeneas cannot translate: model it by hand, quoting the Rust, so `vgKeyRepr` is proven from the round keys rather than assumed.
- Decided 2026-12-05 (maintainer, [on this quest's PR](https://github.com/kixel-ai/rind/pull/1461#issuecomment-7358404184)): the cell carries an empty-or-same-key invariant (`VgCellFor`) from table construction through cloning and the AEAD proofs, covering cold and warm paths (rejected: modeling the cell as memoization for a fixed owner key).
- Decided 2026-12-01 (maintainer, [on the PR that added the axioms](https://github.com/kixel-ai/rind/pull/1262#issuecomment-7329023548)): the three axioms land as a trusted restatement, like the s2n-bignum axioms, with this quest owning the bridge and the constant-time theorems; they are not proven in that PR and the routines are not marked `UNCOVERED`.

## Waiting

- Maintainer: The plan asked to narrow `admin/ctgrind`'s `vg-aes-gcm-open-result` suppression to calls through rind's `VgKey::open`, but memcheck's stack inside VG's naked `vg_aes_gcm_open_with_powers_aes` holds only that frame (no unwind information), so the narrowed suppression matched nothing and failed both aarch64 Memcheck rows ([run](https://github.com/kixel-ai/rind/actions/runs/46868683964)). How should the suppression stand?
  - Keep the one-frame suppression on VG's open (Recommended) - it already names only VG's routine, whose leakage `VgAesGcmCt.lean` restates and `ct_qemu_aes_gcm_vg` traces for both outcomes.
  - Give VG's open a caller frame memcheck can unwind, such as a rind-side assembly trampoline with CFI - narrows the suppression at the cost of unproven assembly around a proven routine.

## Related

- [aarch64's AES-192-GCM kernels are proven](/quest/m4/verified/aes-gcm-aarch64-192.md) - shares the AES-192-GCM proof files it extends
