# [S] AArch64's eight-way AES-192-GCM loop proof builds again on main

## Goal

`admin/prove lean` builds `Rind.Aarch64.AesGcm8x192Loop` on `main` again. Releases stay blocked until a workflow checks the Lean proofs again ([prove-lean-time-limit](/quest/m0/nightly-green/prove-lean-time-limit.md)). Since kixel-ai/rind#1804 (d24aa826) changed `proofs/Rind/Aarch64/Taint.lean`, the module fails with unsolved goals at line 226 and two `#guard_msgs` mismatches at lines 353 and 357; neither the module nor anything else it imports changed. Found by a full `admin/prove lean` on kixel-ai/rind#1822 at af82c31c, whose proof modules in that file's import graph are `main`'s at 00c9c82c.

## Plan

Adapt the loop proof's taint steps to #1804's `Taint.lean` lemmas, or restore the lemma forms it used, and update the two `#guard_msgs` axiom lists. Check whether kixel-ai/rind#1811, which rewrites the AES-192-GCM proofs, lands first and already fixes it.

## Related

- [rind's scheduled CI on main passes on every run](/quest/m0/nightly-green/README.md)
