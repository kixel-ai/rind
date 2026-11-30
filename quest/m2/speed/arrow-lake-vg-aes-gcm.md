# [XS] Record the AES-GCM kernel choice on Intel without AVX-512

## Goal

Keep BoringSSL's VAES-AVX2 AES-GCM kernel on Intel without AVX-512. Record the result under rind's glue alongside the earlier comparison against verified-garbage's public API.

## Plan

Found by `desktop`'s first run on two reserved cores ([kixel-ai/rind#1103](https://github.com/kixel-ai/rind/pull/1103); 0.03 other CPUs busy on them), and repeated by a recheck of the same rows (1.112×) and, at 1.08×, by its quiet run the day before.

- At 16 KB, VG's API took 0.90 of rind's time to seal with AES-256 (842 against 934 ns), 0.94 to seal with AES-128 (727 against 776), and 0.92 and 0.94 to open (744 against 807, 859 against 915). ring was level with rind (798 to 958 ns) and aws-lc-rs far behind. rind won at every shorter size: 0.36 to 0.76 of VG's time at 32 B and 0.89 to 0.92 at 1350 B.
- The follow-up in [PR #1181](https://github.com/kixel-ai/rind/pull/1181) found verified-garbage 0–6% slower from 10 KB on Arrow Lake E-cores. Alder Lake, Raptor Lake, Meteor Lake, and Lunar Lake were not measured. The maintainer chose to retain BoringSSL and revisit the comparison when measurements are available on those CPUs.

## Hosts

- linux - `desktop` is the only Intel host without AVX-512
