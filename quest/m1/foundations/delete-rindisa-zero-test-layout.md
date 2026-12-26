# [S] Delete RindIsa's unused shared zero-test loop layout

## Goal

`RindIsa`'s encoders, and the proofs and docs that follow them, no longer have the layout rule for a loop that shares one compare-with-zero between its entry and its tail, and every shipped routine's emitted bytes are unchanged.

Non-goals: changing the encoders' other shared-test rules, or any shipped assembly.

## Plan

`layout` is trusted encoder code, and [PR #2830](https://github.com/kixel-ai/rind/pull/2830) removes this rule's last shipped user, the `ct_compare_bytes` loop. Line numbers below predate that PR.

Delete:

- `proofs/verified-garbage/RindIsa/AArch64.lean:1334`: the `layout` arm for `.block [.cmpImm r 0]` followed by `.ite (.flags .eq) (.block []) (.loop ...)`, and its sentences in the docstring above. Keep the arm at line 1352 (`.ite (.flags .eq) (.block []) (.loop body (.flags .ne))` as a `then` branch) and its docstring bullet: shipped code uses it.
- `proofs/verified-garbage/RindIsa/X86_64.lean:1551`: the `layout` arm for `.vg (.alu .cmp r (.imm 0))` followed by `.ite (.vg .e) ...`, and its docstring clause. Keep the `sharedTest` arms and the `enter; if c then (do head; enter while c)` arm.
- `proofs/Rind/X86_64/Kraken/Emit.lean:55`: the matching `emit` arm and its comment.
- `proofs/verified-garbage/ArmPilot/Layout.lean:162`: `shared_layout`, with its `#guard_msgs` and `#print axioms` block in `ArmPilot/Axioms.lean`.
- `proofs/Rind/Aarch64/SailImage.lean:24,75`: `Layout.exitEq` and its case in `Layout.lifts`. Keep `exitZero` and `enterNe`.
- `proofs/docs/assembly.md:22`: the sentences describing the shared zero test.
- `proofs/Foundations/Isa/X86_64.lean`: the `example` that pins this layout's bytes, and the `Kraken.Sample` import #2830 adds for it.

`proofs/Rind/X86_64/Kraken/Sample.lean` still uses the old loop to show what the text checker refuses. Rewrite it in a shape the encoder keeps, `test; if ne then (do (step; test) while ne)`, and adapt the `survives` mutations so each still breaks what its comment names (exit condition, back edge, a missing or extra step, a step before the return) and the unmodified text still passes.

Editing `RindIsa` rebuilds and replays every assembly proof. If another `RindIsa` edit is already in flight when #2830 lands, batch with it. Otherwise run this alone.

Verify with `just prove lean --changed`, `just prove bytes` (a shipped program that still matched a deleted arm would fail here), `admin/ledger check`, and `just ci`.

## Hosts

- linux - Lean builds and kernel replay run on Linux

## Waiting

- kixel-ai/rind: [Compare byte slices in Rust and retire the ct_compare_bytes axioms](https://github.com/kixel-ai/rind/pull/2830) merges into `main`, removing the last shipped user of the shared zero-test loop layout. Check with `gh pr view 2830 --repo kixel-ai/rind --json state`.

## Closes

- [#2833](https://github.com/kixel-ai/rind/issues/2833)

## Related

- [Retire ct_compare_bytes axioms and collapse per-family ABI axioms](/quest/m1/foundations/retire-ct-compare-and-collapse-abi.md) - #2830 finishes its `ct_compare_bytes` slice; the ABI slices left wait on other quests, so this deletion stays separate
