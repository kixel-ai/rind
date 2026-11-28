# [S] An aarch64 Windows or BSD host with FEAT_DIT is reachable over SSH

## Goal

Agents can reach, over SSH, an aarch64 Windows host with FEAT_DIT, or a FreeBSD or OpenBSD aarch64 host with FEAT_DIT if that is ready first, and can read ID_AA64PFR0_EL1's DIT field on it.

## Plan

Decided 2026-11-28 (maintainer): set up the host another day, as its own quest, and have every quest that needs it require this one. Windows is the planned host; a FreeBSD or OpenBSD aarch64 host with FEAT_DIT also satisfies the goal, which is what [dit-windows](/quest/m2/confidence/dit-windows.md) measures and detects on.

- The host has FEAT_DIT (ID_AA64PFR0_EL1 bits 51:48). A Snapdragon X laptop is one such core; the quest does not require that chip.
- Agents can SSH in and run commands, including the measurement and detection work in dit-windows.
- Record the OS, the chip, and that the DIT field is set, without naming the host beyond the chip.
- This quest does not implement DIT detection or run those measurements; that stays in dit-windows once the host exists.

## Waiting

- Maintainer (PC): set up an aarch64 Windows host with FEAT_DIT that agents can reach over SSH, or a FreeBSD or OpenBSD aarch64 host with FEAT_DIT if that is ready first. Check by SSHing to it and reading ID_AA64PFR0_EL1's DIT field (bits 51:48). An agent cannot buy, image, or place the machine on the network.

## Related

- [rind sets DIT on Windows and the BSDs' aarch64 cores](/quest/m2/confidence/dit-windows.md) - the first quest this unblocks
