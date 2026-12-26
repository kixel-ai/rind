# External kernel evaluation

Neither candidate can replace the weekly nanoda check on Lean 4.36.0.
These probes measure compatibility. They confer no proof marks.

## Root groups

On 2026-12-16 on azure-x64, the weekly selector kept 1,923 modules out of
1,965 at [the tested revision](https://github.com/kixel-ai/rind/commit/bbd1b5b470b59f29a4191a0abd4ed855348bfed1).
Of 57 groups, three had no declarations. Each candidate ran on all 54 others,
with the then-default 8 GiB process-group cap per step (now
`RIND_PROVE_EXTERNAL_KERNELS_MEMORY=8G`), the host's 8 MiB shell
stack limit and the Lean runtime's default thread stacks. Six group probes
could overlap. Wall times below sum checker invocations and exclude export,
audit and build time. They measure time to verdict, including early exits.
They cannot establish a successful run within the weekly job's limit, then 360 minutes.

| Checker | Accepted groups | Checker wall time | Peak RSS (KiB) |
| --- | ---: | ---: | ---: |
| con-leche | 19 | 943.5 s | 8,188,776 |
| lean4lean | 42 | 12,286.0 s | 8,388,268 |

con-leche declined 30 groups on reviewed pins and five on `bv_decide`
axioms. Its heaviest batch, AArch64 ML-DSA, took 210.9 seconds before
declining a generated axiom. No con-leche step exceeded the cap.

lean4lean exhausted [default fuel](https://github.com/digama0/lean4lean/blob/d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436/Lean4Lean/FuelConfig.lean#L5-L31)
in nine groups, including `rind.spec.p521_prime` and ML-KEM byte decoding.
The memory monitor stopped the AArch64 ML-KEM polynomial and x86-64
dispatch witness groups. It samples the whole process group, so the
reported child peak can be just below the limit. In `Rind.Aarch64.HkdfAes`,
replay lacked `Char.ofNat`. Prepending `["Char","ofNat"]` and
`["String","ofList"]` to that group's declarations gave a passing
control (9,553 declarations, 32.3 s, 3,079,124 KiB).
The slowest run, AArch64 ML-DSA, passed in 2,749.4 seconds at 6,977,804 KiB.
It ran separately after the combined command reached the local gate's
55-minute deadline. The total counts only the completed attempt.
Neither checker reported a stack overflow.

## Fixture controls

| Input | con-leche | lean4lean |
| --- | --- | --- |
| `unchecked` | Type mismatch, accepts export with theorem removed | Type mismatch |
| private `clean` | Unsupported `Nat.div/mod` environment at `Nat.land` | Accepts |
| `usesPin` | Unsupported `pinnedAssumption` | Accepts |
| `badPin` | Same unsupported axiom even with theorem removed | Type mismatch |
| `usesFake` | Unsupported axiom | Accepts |
| `checkedBV` | Unsupported axiom | Accepts |

con-leche distinguishes invalid input (exit 1) from unsupported input (exit 2).
Its [axiom check](https://github.com/leanprover/con-leche/blob/442df7edad19516790536bd8b7d495c2ad08b884/ConLeche/Cached/ParsedC.lean#L439-L461)
cannot admit Rind's pins or even the real certificate. Dropping those records
would change the proof being checked. Its [consistency result](https://github.com/leanprover/con-leche/blob/442df7edad19516790536bd8b7d495c2ad08b884/ConLeche/MainTheorem.lean#L52-L59)
assumes a set-theoretic model and concerns the specified driver invocation.
The benchmark uses four workers in verified mode.
The clean control depends on [installation order](https://github.com/leanprover/con-leche/blob/442df7edad19516790536bd8b7d495c2ad08b884/ConLeche/PinGen/Prelude.lean#L8-L24).
Prepending `Nat.ble Nat.sub Nat.mul` to the roots passed to `leanexport`
made the same private theorem pass (341 declarations). It cannot resolve
the axiom restriction.

lean4lean admits axioms without consulting Rind's list. Rind's export audit
distinguished the genuine certificate from the forgery. Keep that audit even
if a future replay succeeds. The stock CLI reports both planted mismatches
but panics while formatting the errors (`invalid environment extension`).
With Rind's `LEAN_ABORT_ON_PANIC=1`, this becomes SIGABRT. A crash alone
cannot establish rejection. The [proof of declaration checking](https://github.com/digama0/lean4lean/blob/d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436/Lean4Lean/Verify/Environment.lean#L221-L235)
uses default fuel and still admits the inductive case with `sorry`.

## Reproduce

Use the proof shell and the group files and fixture oleans left by
`admin/prove external-kernels`. Build these sources in separate directories
under `.tmp` with the same Lean toolchain as Rind.

* [con-leche](https://github.com/leanprover/con-leche/tree/442df7edad19516790536bd8b7d495c2ad08b884) — `lake build con-leche`.
* [lean4lean](https://github.com/digama0/lean4lean/tree/d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436) — copy
  [Roots.lean](Roots.lean) into its root, append the following target to
  `lakefile.toml`, then run `lake build roots lean4lean`.

```toml
[[lean_exe]]
name = "roots"
root = "Roots"
supportInterpreter = true
```

From `proofs/`, with `CON` and `L4` naming the absolute source directories:

```bash
dir=$PWD/../.tmp/prove/nanoda
export LEAN_PATH=$dir
measure=../admin/kernel-bench/measure
lake env "$measure" con-leche "$CON/.lake/build/bin/con-leche" --fixtures
lake env "$measure" lean4lean "$L4/.lake/build/bin/roots" --fixtures
lake env "$L4/.lake/build/bin/lean4lean" KernelReplayFixture ExternalKernelFixture
for group in "$dir"/export/*.json; do
    lake env "$measure" con-leche "$CON/.lake/build/bin/con-leche" --group "$group"
    lake env "$measure" lean4lean "$L4/.lake/build/bin/roots" --group "$group"
done
```

The fixture probe prints each verdict and exits nonzero on incompatible controls.
The stock CLI command should fail and identify both invalid declarations.
Each group probe stops at its first failure. con-leche reads audited
`leanexport` batches, including extra roots when needed. lean4lean's CLI
takes modules, so the driver starts with an empty kernel environment and
uses upstream replay on every listed declaration and its dependencies.
It checks postponed constructors and recursors as upstream does. It reads
oleans directly and does no independent axiom audit.
