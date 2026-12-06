# [S] Mac mini queue VM isolates IPv6 LAN egress and starts without a GUI login

## Goal

`admin/mac-mini-runners`' Linux VM (which runs the required `Build aarch64 Linux` merge-queue job) prevents group code from reaching the Mac mini or its LAN over IPv6, and starts automatically after a Mac mini reboot with no GUI login so reboots never stall the merge queue.

## Plan

Found by the re-review of [kixel-ai/rind#1022](https://github.com/kixel-ai/rind/pull/1022) in [kixel-ai/rind#1309](https://github.com/kixel-ai/rind/pull/1309).

Decided 2026-12-01 (maintainer, `/quest-import`): ✅ if tart's NAT gives the guest IPv6, reject all IPv6 egress except link-local DNS and ICMPv6 (rejected: rejecting only the LAN's delegated prefix and host addresses).

Implemented and deployed on the Mac mini in [kixel-ai/rind#1478](https://github.com/kixel-ai/rind/pull/1478): the guest firewall rejects all IPv6 egress but link-local DNS and ICMPv6, and the VM runs under a `system` LaunchDaemon with `UserName`. What remains is the reboot check below; delete this quest once it passes.

## Waiting

- Maintainer (action): reboot the Mac mini (`sudo fdesetup authrestart` skips the FileVault prompt once; a plain reboot needs the disk unlocked at the login window or over SSH) and do not log in to the GUI; then over SSH `launchctl print system/dev.kixelated.rind-queue-linux | grep state` shows `running` and `gh api orgs/kixel-ai/actions/runners --jq '.runners[] | select(.name=="mini-rind-queue-linux") | .status'` shows `online`

## Hosts

- macos - requires verifying the tart Linux VM and launchd service on the Mac mini

## Closes

- [#1371](https://github.com/kixel-ai/rind/issues/1371)
