# Trial: the ArmPilot slice against Sail's own Lean text

Gap 2 of https://github.com/kixel-ai/rind/issues/2689: proving that `ArmPilot`, the slice of Arm's model that `admin/import-sail` rewrites, does what Sail prints for Arm's model as Arm publishes it.
rind's aarch64 calling rules state their runs over it: [Sail's own output](../docs/aarch64-sail.md#sails-own-output) says how.
It changes no classification or verdict until the maintainer has signed what [TRUST.md](TRUST.md) lists.

## Sail's text

`Armv9/` holds what our 175 forms reach of the Lean text Sail prints for Arm's whole model: 514 of its 33,815 functions, with only [the edits below](#edits-to-sails-text).
So nothing `admin/import-sail` does to Arm's files before or after Sail runs needs to be believed. A mistake there makes a proof here fail.

`trial sail` prints the whole model again and compares: 9 minutes and 8.3 GB. `scripts/extract.py` takes our part out of it, and only drops whole things:

- functions the forms do not reach;
- 2,637 of the 2,812 clauses of the decode tables, after checking that no word the slice accepts gets to one;
- types and registers nothing left mentions;
- the text of the 52 functions listed [below](#functions-sails-text-calls-and-sail-leaves-out).

The Sail is rems-project/sail at f7a1fedbc, built from source by `sail.nix`. The last release, 0.20.3, loses assignments to several variables at once (https://github.com/rems-project/sail/pull/1772), and `admin/import-sail` edits Arm's files to avoid that.
Sail's own test suite runs a program for this fix.

`trial controls` plants the same wrong edit in Arm's source and in `Armv9/`. `trial sail` names the changed function both times, and `trial prove` fails. It also plants two decode clauses that `extract.py` must not drop.

The maintainer has allowed running `sail.nix` exactly as it is. An edit to it needs a new answer.

## The support library

Sail's Lean text calls a small runtime. `Sail.lean` is ours: the definitions our 175 forms need, from the last Sail release that held that runtime, 0.20.1, under Sail's BSD-2-Clause licence.
Each departure from that release is marked `CHANGED` or `OURS`, with its reason. lean-sail, where the runtime lives now, has no licence (https://github.com/rems-project/lean-sail/issues/24), so none of it is used or copied.

The largest departure: there are no silent conversions. The original turned any `Int` into a `Nat` wherever Lean wanted one, negative numbers into 0, which made SMULL, SMLAL, SMLSL and SSHR wrong (https://github.com/rems-project/sail/issues/1803).
Here such text does not compile (`Report/Refused.lean`). Where Sail's text does mean a conversion, it carries a visible mark, which `scripts/mark.py` puts there: `.nat!` or `.width!`.
A mark that would lose something gives a value nothing can be proven about, and stops `trial compare` and `trial cpu`.
All 511 marks are on sizes, positions and widths, none on data. Deleting them gives Sail's text back, which `trial sail` checks.

## Edits to Sail's text

`scripts/prep.py` makes them and lists them. `trial sail` undoes them, and compares with what Sail prints:

- `asl_Int`'s `result` has its type, `Int`, which Sail's printer leaves out;
- `Reduce__1` has a proof that Sail's own measure of it goes down;
- one `if` in `CreateAccDescGPR` is on one line, the only way Lean reads it;
- undefined values are any values, instead of always 0;
- the marks.

## Functions Sail's text calls and `Armv9/` leaves out

`Armv9/Hooks.lean` declares them in two classes, with Sail's own headings:

- `Hooks`, 7 functions: memory, and three records of accesses and branches. `El0`, in `Trial/Relation.lean`, says what is assumed of each.
- `Uncalled`, 45 functions no accepted word calls: skip them. The theorems hold whatever they are, so also when each one fails (`Trial/Model.lean`).

## What is proven

`Trial/EndToEnd.lean`, for all 175 forms:

- `agrees`: for every instruction word, whenever the slice's whole step runs from `m` to `m'`, Sail's whole step from any state related to `m` succeeds with a state related to `m'`, whatever the undefined values are.
- `onSail`: the same for a run of any length, each word fetched at the PC. It turns a theorem about `ArmPilot` into one about Sail's text.

Both ask that the code lies below 2^55, that the CPU has the extensions the words need, and that the run loads and stores only where the process may.

Where to look:

- `Trial/Relation.lean` is the statement: the relation, the assumptions (`El0`) about the external functions, and the claim, `OnSail`. Read it with `ArmPilot/EL0.lean`.
- `Trial/Values.lean`, `Settings.lean`, `Checks.lean`, `Length.lean` and `Reads.lean`: Arm's own functions for registers, the vector length and the checks before an instruction do what the slice says. Arm leaves 325 choices to whoever builds a CPU, and `Choices.lean` shows that any answer will do for the two our forms reach.
- `Trial/Decode/`: `dispatch` agrees with `__DecodeA64` for all 175 forms.
- `Trial/Marks.lean`: a mark on a harmless conversion changes nothing, a loop runs over exactly `foreach`'s values, and the rewritten shifts equal the original's.
- `Trial/Model.lean`: the assumptions can be met, and every slice state has a related Sail state, so the theorems are not vacuous. `pinned`: whoever proves an `OnSail` cannot make it empty by the addresses or the end they choose. `stays`: a run that leaves the memory the claim names has no proof. `noneCalled` is `agrees` with every function of `Uncalled` failing.
- `Trial/Access.lean`: how the proof of a load or store gets to assume that its accesses lie where the process may use memory.
- `Trial/Forms/`: the proof for each form.
- `Report/Axioms.lean`: the axioms behind all of it, Lean's three and `bv_decide`'s certificates, which `admin/check-bv-lrat` checks, and every declaration the result's meaning rests on, none of them an instruction of the slice.

Its use in rind is under `proofs/Rind/Aarch64/`: `SailRun.lean` applies `onSail`, and `SailBounds.lean` and `Sha1Bounds.lean` prove that rind's routines stay in their memory. [LANDING.md](LANDING.md) lists what is left.

The theorems go one way. The slice may refuse what Sail accepts, and does (`trial compare` writes how often as `sail-only`), which is safe for proofs that need every step to succeed.

## What is tested

All 175 forms on random words and states:

- `trial compare`: Sail's text against the slice, with random undefined values and system settings;
- `trial cpu`: Sail's text against the CPU it runs on, with `admin/vg-cosim-runner.rs`, for the words the slice accepts whose accesses stay in the runner's data.

See `trial` for how to run everything.
