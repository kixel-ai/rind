# [XS] Promote the nested verified ChaCha20-Poly1305 epics

## Goal

`quest/m4/verified/chacha20-poly1305-x86/` and
`quest/m4/verified/chacha20-poly1305-aarch64/` are their own epics in `m4`,
so no epic in the tree holds another. The verified epic's README names them
as blockers instead of children.

## Plan

Decided 2026-11-09 (user, /quest-plan in
[moq-dev/quest#594](https://github.com/moq-dev/quest/pull/594)): epics no
longer nest, since a nested epic means its parent is too large, and every
epic gets a branch its quests land on. ✅ Promote each nested epic to a
sibling in its milestone (rejected: merge its quests into the parent).
The aws-lc-rs epic this quest first promoted finished in place with
[kixel-ai/rind#497](https://github.com/kixel-ai/rind/pull/497).

`quest mv` refuses to move a quest with an open PR, since the PR's branch is
named after the quest's path, so this waits for them. Start no new quest
under the old paths first. Then run `quest mv` on each directory.

## Waiting

- kixel-ai/rind: the open PRs under the two epics land or close, such as
  [kixel-ai/rind#1306](https://github.com/kixel-ai/rind/pull/1306) on
  `quest/m4/verified/chacha20-poly1305-x86/aead`. Check with
  `gh pr list -R kixel-ai/rind --limit 300 --json number,headRefName --jq '.[] | select(.headRefName | startswith("quest/m4/verified/chacha20-poly1305-"))'`
  printing nothing.
