# [S] Mac mini queue VM isolates IPv6 LAN egress and starts without a GUI login

## Goal

`admin/mac-mini-runners`' Linux VM (which runs the required `Build aarch64 Linux` merge-queue job) prevents group code from reaching the Mac mini or its LAN over IPv6, and starts automatically after a Mac mini reboot with no GUI login so reboots never stall the merge queue.

## Plan

Found by the re-review of [kixel-ai/rind#1022](https://github.com/kixel-ai/rind/pull/1022) in [kixel-ai/rind#1309](https://github.com/kixel-ai/rind/pull/1309).

Decided 2026-12-01 (maintainer, `/quest-import`): ✅ if tart's NAT gives the guest IPv6, reject all IPv6 egress except link-local DNS and ICMPv6 (rejected: rejecting only the LAN's delegated prefix and host addresses).

Implemented and deployed on the Mac mini in [kixel-ai/rind#1478](https://github.com/kixel-ai/rind/pull/1478): the guest firewall rejects all IPv6 egress but link-local DNS and ICMPv6, and the VM runs under a `system` LaunchDaemon with `UserName`, started through `/bin/wait4path /nix/store` because the 2026-12-06 reboot showed launchd spawning it before the Nix store volume mounted. What remains is the reboot check below; delete this quest once it passes.

## Waiting

- Maintainer (action): reboot the Mac mini with `sudo fdesetup authrestart` (it skips the FileVault prompt once) and do not log in at the console or over Screen Sharing afterwards. After a few minutes, over `ssh mini`: `last -5 | grep console` lists no login since the reboot; `launchctl print system/dev.kixelated.rind-queue-linux | grep -E '^\s+(state|last exit code) ='` shows the top-level `state = running` and `last exit code = (never exited)`; `/usr/bin/log show --last boot --style compact | grep 'rind-queue-linux.*Missing executable'` prints nothing; and `~/work/rind/admin/mac-mini-runners ssh 'sudo journalctl -u rind-queue-runner -b --no-pager | tail -3'` ends with `Listening for Jobs`. Optionally, with an `admin:org` token (this host's `gh` lacks it), `gh api orgs/kixel-ai/actions/runners --jq '.runners[] | select(.name=="mini-rind-queue-linux") | .status'` shows `online`. On success, `/quest-iterate` deletes the quest file and marks this ready. It stays the maintainer's: a reboot stops the host's other runners too, and only a boot with no console login proves the daemon needs none.

## Hosts

- macos - requires verifying the tart Linux VM and launchd service on the Mac mini

## Closes

- [#1371](https://github.com/kixel-ai/rind/issues/1371)
