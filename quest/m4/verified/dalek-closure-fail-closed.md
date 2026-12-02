# [S] admin/prove dalek fails closed on what it cannot follow

## Goal

`admin/prove dalek`, which checks that the curve25519-dalek rind builds on armv7 is the code BAIF's proofs are about, fails rather than passes when it meets a definition it cannot classify: `admin/dalek-closure` follows every name the armv7 configuration reaches, and the functions a BAIF translation patch copies into a caller are found from the patches, not only from the hand-kept `dalek_copied` list.

## Plan

Found by the re-review of [kixel-ai/rind#1087](https://github.com/kixel-ai/rind/pull/1087) (Opus `high`, [the re-review quest](/quest/m0/rereview-v0-27-prs.md)), still true on `main` at `b1777c43d`.

- `follow` in `admin/dalek-closure` skips a name holding any other configuration's suffix. A definition Aeneas suffixes with several configurations, armv7's among them, would be skipped. First check whether Aeneas ever writes such a suffix in BAIF's translation; if it can, skip a name only when it holds another configuration's suffix and not `config`'s.
- A token that resolves to no definition of the first translation is ignored. Most such tokens are Aeneas's and Lean's own library names, so failing on every one is wrong; consider failing on an unresolved name in the `Curve25519Dalek` namespace only.
- `dalek_copied` in `admin/prove` lists by hand the functions BAIF's patches copy into callers, and its comment asks whoever adds a root to extend it. Derive the list instead: for each applied patch on the roots' path, find added lines that are not the release's text and fail unless the function they come from is checked against the fork.
