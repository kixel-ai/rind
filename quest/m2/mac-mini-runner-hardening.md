# [S] The Mac mini's queue VM keeps group code off the LAN over IPv6, and starts without a login

## Goal

`admin/mac-mini-runners`' Linux VM, which runs the required `Build aarch64 Linux` merge-queue job, keeps a group's code off the Mac mini and its LAN over IPv6 as it already does over IPv4, and comes back after the Mac mini reboots with no one logged in to its GUI, so a reboot does not stall the merge queue.

## Plan

Found by the re-review of [kixel-ai/rind#1022](https://github.com/kixel-ai/rind/pull/1022) (Opus `medium`, [the re-review quest](/quest/m0/rereview-v0-27-prs.md)), still present on `main` at `b1777c43d`. The macOS VM that review also flagged is gone ([kixel-ai/rind#1150](https://github.com/kixel-ai/rind/pull/1150)).

- IPv6: the guest's nftables `output` chain rejects only `ip6 daddr != 2000::/3`, so a global address of the Mac mini or of a LAN device is reachable whenever tart's NAT gives the guest IPv6. First check whether it does (`ip -6 addr` and `curl -6` from the guest). If it does, reject IPv6 egress except link-local DNS and ICMPv6, or reject the LAN's delegated prefix and the host's addresses.
- Boot: the VM runs from a LaunchAgent in `gui/$(id -u)`, which exists only after a GUI login, and `launchctl bootstrap gui/...` fails over ssh without one. Check whether the Mac mini auto-logs in (FileVault prevents it). If not, run the VM from a LaunchDaemon with `UserName`, or bootstrap into `user/$(id -u)`, and check it starts after a reboot with no login.
