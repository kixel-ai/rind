# [L] Move verified-garbage imports past the December entry changes

## Goal

Rind restores the missing AES-GCM and P-384 verify entries and imports a December verified-garbage revision with its generated bindings, Lean models, benchmark comparison pin, and proof citations in agreement.

## Plan

[The December 12 audit](https://github.com/kixel-ai/rind/pull/1882) tried `6de3443f`. The importer stopped at the missing `vg_aes_gcm_open_with_powers_aes` entry. At `de2f8d83` it stops at missing `vg_ecdsa_p384_verify_adx`. Bind the replacement AES-GCM and P-384 routines and reconcile their calling conventions and proof contracts wherever the old entry is used. Regenerate the import in full, review every generated instruction change, and carry the proof revisions together. Run the VG byte and cosimulation checks, the affected Lean proofs and differential tests, and compare every affected dispatch threshold against aws-lc-rs.

## Related

- [Vendor and kernel-check VG proofs](/quest/m1/vg-proofs/vendor-and-check.md) - coordinate the VG re-pin and Lean 4.36 alignment.
