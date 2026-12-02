# [S] AES-GCM on Intel without AVX-512 runs verified-garbage's code for long messages where it is faster

## Goal

On Intel CPUs with VAES and VPCLMULQDQ but no AVX-512, such as `desktop`'s Arrow Lake, AES-GCM seal and open of long messages run whichever of pyca/verified-garbage's code and BoringSSL's `aes-gcm-avx2-x86_64`, which rind runs today, is faster at each length, measured under rind's glue at every AEAD size the speed bar sets, without slowing short messages or key setup.

## Plan

Keep BoringSSL on Intel without AVX-512. A thread can run on either core type. On Arrow Lake E-cores at 16 KB, verified-garbage's kernel took 1.00 to 1.05× BoringSSL's time under rind's glue, and verified-garbage's API took 1.03 to 1.05× rind's time in the desktop refresh. [Maintainer decision and kernel comparison](https://github.com/kixel-ai/rind/pull/1181#issuecomment-7255554277)

Found by `desktop`'s first run on two reserved cores ([kixel-ai/rind#1103](https://github.com/kixel-ai/rind/pull/1103); 0.03 other CPUs busy on them), and repeated by a recheck of the same rows (1.112×) and, at 1.08×, by its quiet run the day before.

- On the P-cores at 16 KB, VG's API took 0.90 of rind's time to seal with AES-256 (842 against 934 ns), 0.94 to seal with AES-128 (727 against 776), and 0.92 and 0.94 to open (744 against 807, 859 against 915). ring was level with rind (798 to 958 ns) and aws-lc-rs far behind. rind won at every shorter size: 0.36 to 0.76 of VG's time at 32 B and 0.89 to 0.92 at 1350 B.
- Compare aws-lc-rs's kernel against rind's on both core types, including full TLS records, in the [separate aws-lc-rs investigation](https://github.com/kixel-ai/rind/issues/1469).

## Hosts

- linux - `desktop` is the only Intel host without AVX-512
