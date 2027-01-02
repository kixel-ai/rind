# What rind-rustls adds to TLS 1.3

Leave the provider's code alone. rustls 0.23's traits require almost every
allocation and copy that `rind-rustls` makes. What they don't require comes to
less than 1% of a handshake.

## Allocations

Counted in one handshake with an ECDSA P-256 certificate and X25519MLKEM768,
both peers and the tickets included, by the innermost frame outside Rust's
standard library, on the Ryzen 5 7535HS. Zen 5 makes one fewer for rind, as
its ML-KEM-768 makes none.

| | rind, full | rind, resumed | aws-lc-rs, full | aws-lc-rs, resumed |
| --- | ---: | ---: | ---: | ---: |
| All | 199 | 213 | 257 | 278 |
| rustls and its types | 157 | 167 | 209 | 223 |
| The provider | 41 | 45 | 48 | 55 |
| ML-KEM-768 in rind | 1 | 1 | | |

rustls's own aws-lc-rs provider is part of rustls, so its boxes count there.
Only aws-lc-rs's Rust allocations show, not those of AWS-LC's C code.

The 41 of a full handshake:

| Count | What | Why it stays |
| ---: | --- | --- |
| 22 | An HKDF key for each step of the key schedule | `Hkdf` returns a `Box<dyn HkdfExpander>` |
| 8 | An AEAD key for each direction, peer and epoch | `Tls13AeadAlgorithm` returns a box |
| 3 | A transcript hash, and its fork | `Hash::start` and `fork` return a box |
| 2 | The client's two private keys | `start` returns a `Box<dyn ActiveKeyExchange>` |
| 3 | The server's share, and each peer's secret | `CompletedKeyExchange` and `SharedSecret` hold a `Vec` |
| 2 | The signer and its signature | `choose_scheme` returns a box, `sign` a `Vec` |
| 1 | The client's hybrid share | Could lie in the box of its private keys |

## Records

Nanoseconds for AES-256-GCM, one thread. "Raw" is `rind::aead` on a buffer that is already there.
"Buffer" allocates the output and copies the plaintext into it.
`MessageEncrypter` borrows its input and returns a `PrefixedPayload`, which
only grows by copying, so 0.23 needs both. rustls 0.24's `seal_copy` is
[a quest of its own](/quest/m4/rind-rustls-0.24.md). The record row is a write
by one peer and a read by the other, all of rustls included.

On a Ryzen 5 7535HS:

| Payload | Raw seal | Buffer | Provider's seal | Raw open | Provider's open | Whole record | With aws-lc-rs |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 64 B | 67.8 | 15.9 | 98.9 | 63.2 | 71.8 | 342 | 463 |
| 256 B | 91.6 | 18.4 | 125.0 | 92.1 | 98.3 | 398 | 549 |
| 1 KiB | 167.9 | 34.9 | 222.7 | 170.5 | 189.0 | 614 | 898 |
| 16 KiB | 1751 | 160 | 1959 | 1811 | 1838 | 4939 | 7834 |

On a Ryzen AI 9 HX 470 (Zen 5):

| Payload | Raw seal | Buffer | Provider's seal | Raw open | Provider's open | Whole record | With aws-lc-rs |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 64 B | 48.4 | 11.9 | 80.9 | 49.0 | 59.5 | 251 | 276 |
| 256 B | 58.7 | 12.4 | 92.0 | 55.3 | 62.8 | 270 | 329 |
| 1 KiB | 104.7 | 36.6 | 161.6 | 98.2 | 116.0 | 395 | 527 |
| 16 KiB | 1021 | 107 | 1143 | 1084 | 1087 | 2946 | 3106 |

Both open columns include restoring the ciphertext, 2 to 133 ns.

What is left of a 64-byte seal is the nonce, the associated data, the type
byte, and the moves of the returned buffer.

## What could go

| | Ryzen 5 7535HS | Ryzen AI 9 HX 470 |
| --- | ---: | ---: |
| A constant early secret, with SHA-384, for both peers | 1.7 µs | 1.2 µs |
| One 1,216-byte `Vec` | 0.03 µs | 0.03 µs |
| A full handshake | 282 µs | 165 µs |
| The two together | 0.6% | 0.7% |

Without a ticket, the early secret is the same for every handshake, so a
static could hold it. A resumed handshake derives its own.

## Method

`overhead.sh` at 34c1a5d2d3, on main at 0d4e32694d, with rustls 0.23.49 and
aws-lc-rs 1.20.0. Each time is the median of five rounds, which alternate
the providers. Allocation counts are the fewest of 32 handshakes in a debug
build. The Zen 5 laptop was also running a browser; its record and handshake
rounds agree within 5%. No server CPU was measured, and no cycle profile was taken.

Don't compare providers with the number `rind-rustls/tests/allocations.rs`
prints under `ALLOCATIONS_PROVIDER=aws-lc-rs`: it subtracts rind's own first
ML-KEM exchange, which then includes one-time setup, and prints 226, not 257.
