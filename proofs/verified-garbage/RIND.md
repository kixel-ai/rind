# VG proof changes

`admin/import-vg-models` copies the Lean modules in `VerifiedGarbage/` from
the revision `admin/import-vg` pins for the assembly. Its `PATCHES` table
checks the SHA-256 of each changed module before and after patching.

## x86_64 AES-CTR

In [Body.lean](VerifiedGarbage/Proof/AesCtr/X86_64/Body.lean), the two stores
in `carry_ok` update only memory. Unfolding `State.store64` expands every
field of the state. While comparing the resulting flag projections,
`con-ron --verified` overflows its stack in `reduce_nat_succ`.

The proof imports VG's `State.setMem` helper and proves the equivalent
store by reflexivity. This keeps the other fields folded. The statement,
counter arithmetic and machine model are unchanged.

When updating VG or con-ron, try removing the patch. Rebuild
`Rind.VgAudit.Artifacts.AesCtr.X86_64` and check the isolated proof from
`proofs/` in the prove shell before running the full replay.

```sh
lake env leanexport VerifiedGarbage.Proof.AesCtr.X86_64.Body -- VG.Proof.AesCtr.X86_64.carry_ok > ../.tmp/carry.ndjson
"$RIND_CON_RON_BIN" --verified --jobs=1 ../.tmp/carry.ndjson
```
