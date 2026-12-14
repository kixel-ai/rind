# VG proof changes

`admin/import-vg-models` copies the Lean modules in `VerifiedGarbage/` from
the revision `admin/import-vg` pins for the assembly. Its `PATCHES` table
checks the SHA-256 of each changed module before and after patching. The
patches change only proofs whose original terms overflow the stack of
`con-ron --verified`. The theorem statements and machine models stay intact.

## x86_64 AES-CTR

In [Body.lean](VerifiedGarbage/Proof/AesCtr/X86_64/Body.lean), the two stores
in `carry_ok` update only memory. Unfolding `State.store64` expands every
field of the state. While comparing the resulting flag projections,
`con-ron --verified` overflows its stack in `reduce_nat_succ`.

The proof imports VG's `State.setMem` helper and proves the equivalent
store by reflexivity. This keeps the other fields folded.

## AArch64 RSA

In [CrtWs.lean](VerifiedGarbage/Proof/Bignum/AArch64/CrtWs.lean), `wsNew_ok`
uses a carry to select the workspace size. Expanding that flag again in the
state projections of the two stores overflows the checker. The proof splits
the block immediately before those stores with `WP.block_append_iff` and
passes only the three registers, write regions and memory they use.

## x86_64 Ed25519

In [DecodePowers.lean](VerifiedGarbage/Proof/Ed25519/X86_64/DecodePowers.lean),
`recoverPrep_eval`, `rootInput2_eval` and `rootInput3_eval` relate the field
program to the third and seventh powers of the decoder's input. The proofs
rewrite the goal with VG's `pow_three` or `pow_seven` before reducing the
program. This avoids the checker's costly implicit conversion of the operands.

## Checking a new pin

When updating VG or con-ron, try removing each patch from the importer.
Regenerate the tree, rebuild the affected modules and check the isolated
proofs from `proofs/` in the prove shell before running the full replay.

```sh
lake env leanexport VerifiedGarbage.Proof.AesCtr.X86_64.Body -- VG.Proof.AesCtr.X86_64.carry_ok > ../.tmp/carry.ndjson
"$RIND_CON_RON_BIN" --verified --jobs=1 ../.tmp/carry.ndjson
lake env leanexport VerifiedGarbage.Proof.Bignum.AArch64.CrtWs -- VG.Proof.Bignum.AArch64.wsNew_ok > ../.tmp/ws.ndjson
"$RIND_CON_RON_BIN" --verified --jobs=1 ../.tmp/ws.ndjson
lake env leanexport VerifiedGarbage.Proof.Ed25519.X86_64.DecodePowers -- \
  _private.VerifiedGarbage.Proof.Ed25519.X86_64.DecodePowers.0.VG.Proof.Ed25519.X86_64.recoverPrep_eval \
  VG.Proof.Ed25519.X86_64.rootInput2_eval VG.Proof.Ed25519.X86_64.rootInput3_eval > ../.tmp/decode.ndjson
"$RIND_CON_RON_BIN" --verified --jobs=1 ../.tmp/decode.ndjson
```
