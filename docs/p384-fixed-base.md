# P-384 fixed-base tables

Keep verified-garbage's proven generator multiplication on x86_64 and
aarch64. The 45 KiB signed comb had the lowest median times among the
compact candidates. On Neoverse V3 it took 44% longer to generate a key
and 36% longer to sign than the shipping path. The Xeon host was too noisy to establish a winner.
The signed comb beat the shipping path in four of ten key generation
trials and two of ten signing trials there. The small build had higher
medians than the full signed comb for both operations on both hosts.

## Measurements

Microseconds per operation, median (min–max) across ten trials on Linux.
Each trial used one pinned thread, 100 warmups and 3,000 timed operations.
The order reversed each trial. KiB counts the fixed-base table alone,
excluding code, scratch and any other tables retained for verification.

| Implementation | KiB | Neoverse V3 keygen | Neoverse V3 sign | Xeon 6973P-C keygen | Xeon 6973P-C sign |
| --- | ---: | ---: | ---: | ---: | ---: |
| rind, verified-garbage | 330 | 21.11 (21.08–21.30) | 25.77 (25.74–25.79) | 29.02 (23.30–47.41) | 33.28 (30.22–42.31) |
| Graviola layout | 12 | 40.92 (40.90–41.08) | 45.56 (45.55–45.58) | 48.19 (39.69–51.56) | 49.63 (47.26–61.96) |
| BoringSSL signed | 45 | 30.34 (30.33–30.36) | 34.98 (34.96–34.99) | 28.51 (26.03–33.87) | 34.21 (33.25–44.48) |
| BoringSSL small | 3 | 39.40 (39.38–39.41) | 44.05 (44.04–44.08) | 43.07 (38.54–48.82) | 47.58 (45.65–52.33) |
| rind, Rust comb | 30 | 33.76 (33.75–33.81) | 38.42 (38.41–38.46) | 35.98 (32.68–41.84) | 40.42 (39.81–53.24) |
| aws-lc-rs 1.19.0 | 30 | 47.03 (46.83–47.20) | 71.30 (71.12–71.41) | 53.23 (48.50–68.02) | 77.72 (74.84–80.48) |

The [script archived in the PR description](https://github.com/kixel-ai/rind/pull/2131)
runs the existing Swole key generation and ECDSA signing benchmarks
on a disposable copy. The first generates a private key and computes its
public key. The second signs a six-byte message with an existing key.
The script checks each candidate's public keys against the shipping path
before timing. All comparisons passed. No variable-point operation changed.

## What the layouts change

Both architectures normally dispatch directly to verified-garbage for
public key derivation and the signing nonce's public point. The experiment
also forced rind's Rust comb and three alternative layouts through the
same field arithmetic, mixed addition and constant-time row selector.
These rows measure the layouts in rind. Upstream libraries use different
assembly, so their end-to-end times may differ.

Each affine point occupies 96 bytes. Rind's Rust comb stores 20 rows of
16 multiples and needs 15 doublings between columns.
[Graviola 0.4.6](https://github.com/ctz/graviola/pull/263) uses eight
rows of 16 and needs 45 doublings for the same 77 width-five windows.
[BoringSSL's signed comb](https://github.com/google/boringssl/blob/be872851b9e047f7ce775481d96454f66ac22f63/crypto/fipsmodule/ec/p384-nistz.cc.inc#L355)
uses seven rows of 64 and one of 32, with six doublings. Its small build
scans just two rows of 16 at each step but needs 38 doublings. Both
signed variants fold the scalar into the lower half of the group order,
force it odd and correct the result after multiplication.

The [initial BoringSSL implementation](https://github.com/google/boringssl/commit/46d3ca95)
used width-six Booth windows and disabled the assembly path for small
builds. The comparison uses the later revision linked above because it
includes both signed layouts.
