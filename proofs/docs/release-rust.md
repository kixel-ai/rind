## Release Rust

Run `just prove lean RindIsa.Rust` for the release
ELF checks, including assembly and drop glue. Use `admin/prove lean Rind.Rust`
for the [SymCrypt bridge](../Rind/Rust.lean). The full Lean run includes both. On Linux x86_64 and
aarch64 the same release rlibs as [drop glue](#release-drop-glue) supply
two complete sections per architecture.

These checks and the [drop glue](#release-drop-glue)'s read Linux ELF objects
only. They say nothing about what rustc emits for macOS or for Windows, whose
PE/COFF objects no check here reads.

- `ct_copy::<32>` keeps each output byte for a one and copies the
  corresponding input byte for a zero. The trace theorem allows any
  condition word.
- `Coeffs::from_message_bits` writes all 256 coefficients in LSB-first
  order. For bit b, FIPS 203 (4.8) rounds 3329b/2 to the nearest integer,
  ties up. The proof covers the inlined `ct_select_i16(b, 1665, 0)` at
  every lane. There is no general standalone select in these objects.

The optional portable-only comparator is outside this calibration. Its
variable-length loop and x86 tail require different loop invariants.
Extending the calibration beyond these two functions requires an automated
ELF-to-RindIsa decoder.

[The programs](../verified-garbage/RindIsa/Rust.lean) use the same
`Rind.AArch64` and `Rind.X86_64` instructions, encoders and semantics as
the assembly proofs. [The ELF reader](../../admin/drop-glue) requires unique
whole-section definitions. It compares both sections with `rind-asm rust`,
including alignment, return bytes and the x86_64 message's one relocation,
which loads its mask. The message calls nothing. The reader resolves the
mask by the relocation's symbol-table index, checks that
`.rodata.cst16` is allocated and read-only, and compares the selected
16 bytes. Local names can repeat.
[The regression test](../../admin/test-rust-mask) redirects that index between
two same-named locals. All other relocations in these sections fail the check.

[Arm](../Rind/Rust/Arm.lean) and [x86](../Rind/Rust/X86.lean) each prove a
terminating execution, restoration of the stack and callee-saved registers,
and VG's `ConstantTime` for both programs. The loop invariant tracks the
input and all completed 16-byte output rows. VG determinism gives the same
result for every execution. [The bridge](../Rind/Rust.lean) extracts each
little-endian halfword and proves equality to SymCrypt's
`Polynomial.Decompress 1 (ByteDecode B)`. The instruction cases run in
`admin/prove vg` on each architecture.

The proofs assume the shared ISA models, correct ELF extraction and
linking, disjoint valid buffers and stack, ABI alignment and a public
return path. Both x86 programs are leaves that can write their 128-byte
System V red zone. The x86 message destination is 16-byte aligned. Rust
fills it with a vector that is not one repeated byte, so the compiler
emits inline stores instead of a call to the C library's `memset`. The
proof covers the standalone release symbols up to the ABI return. Copies inlined
elsewhere in the crate, call-site binding, downstream LTO and timing outside
VG's leakage model remain out of scope.

### Calibration

On desktop (Linux x86_64, rustc 1.98.1, Lean 4.36.0), before the bridge's
witnesses, checking the five files sequentially with warm imports took
9.94 s wall time and 2,133,672 KiB peak RSS. The shared ISA programs occupy 89 lines. The proof files
total 952 lines including comments, hypothesis witnesses and axiom checks
(142 common, 251 AArch64, 349 x86_64 and 210 for the bridge). This excludes the shared
ISA definitions and release builds. To repeat from `proofs/` after both
scoped checks, run the following in the prove shell.

```sh
lake env /usr/bin/time -f '%e %M' bash -ec '
  (cd verified-garbage && lean RindIsa/Rust.lean)
  lean Rind/Rust/Common.lean
  lean Rind/Rust/Arm.lean
  lean Rind/Rust/X86.lean
  lean Rind/Rust.lean
'
```

Adding `-C opt-level=2` to `build_asm` in place of release's level 3
inlined the copy and scalarized both message loops. Neither architecture
matched. Such changes need a new lift before the gate can pass.

Forcing `#[inline(never)]` on the select cost 2835 instructions per
decapsulation (2560 in the 256 calls alone), so it stays inline.
`sh/subshell.sh bench -- swole sim origin/main -- -p rind-bench --bench mlkem`
on x86_64 measured increases of 3.22%, 2.69% and 2.02% at ML-KEM-512,
768 and 1024, with unchanged aws-lc-rs instruction counts.

## Release drop glue

For Linux x86_64 and aarch64, `admin/prove lean` builds
[one downstream instantiation](../../admin/drop-glue.rs) of
`core::ptr::drop_in_place::<T>` per type with optimizations, aborting panics
and no LTO. The helper exports each target's `size_of::<T>()`. The checked-in
[certificates](../verified-garbage/RindIsa/Drop.lean) cover all 68 entries,
the enum `rind::KeyPair` among them. The table gives each value's size in bytes, excluding
heap allocations. For the `boxed_*` entries the proof covers the freed block,
leaving the pointer itself outside the wipe requirement, and for the rest the
whole value. Every entry must wipe the heap blocks it frees before
deallocation, except ML-DSA's public expansion (below).

| Type | Entry | x86_64 | aarch64 |
|---|---|---:|---:|
| `aead::Key` | `aead_key` | 896 | 512 |
| `aead::RandomizedNonceKey` | `aead_randomized_nonce_key` | 32 | 32 |
| `aead::Sealer<'static>` | `aead_sealer` | 200 | 192 |
| `cipher::Aes` | `aes` | 288 | 272 |
| `cipher::AesCbcDecryptingKey` | `aes_cbc_decrypting_key` | 304 | 288 |
| `cipher::AesCbcEncryptingKey` | `aes_cbc_encrypting_key` | 304 | 288 |
| `cipher::AesCtr` | `aes_ctr` | 304 | 288 |
| `key_wrap::AesKek` | `aes_kek` | 40 | 40 |
| `agreement::Scalar` | `agreement_scalar` | 80 | 80 |
| `argon2::Secret` | `argon2_secret` | 16 | 16 |
| `Boxed<rind::ml_dsa::KeyPair<rind::ml_dsa::MlDsa44>>` | `boxed_ml_dsa_44` | 8 | 8 |
| `Boxed<rind::ml_dsa::KeyPair<rind::ml_dsa::MlDsa65>>` | `boxed_ml_dsa_65` | 8 | 8 |
| `Boxed<rind::ml_dsa::KeyPair<rind::ml_dsa::MlDsa87>>` | `boxed_ml_dsa_87` | 8 | 8 |
| `Boxed<rind::rsa::KeyPair>` | `boxed_rsa_key_pair` | 8 | 8 |
| `cipher::ChaCha20` | `chacha20` | 32 | 32 |
| `ecdsa::KeyPair` | `ecdsa_key_pair` | 2872 | 2872 |
| `ecdsa::Scalar` | `ecdsa_scalar` | 80 | 80 |
| `ed25519::KeyPair` | `ed25519` | 304 | 304 |
| `ed25519::Seed` | `ed25519_seed` | 32 | 32 |
| `aead::gcm::Key` | `gcm_key` | 960 | 528 |
| `hkdf::Prk` | `hkdf_prk` | 160 | 160 |
| `hkdf::Salt` | `hkdf_salt` | 160 | 160 |
| `hmac::Key` | `hmac` | 160 | 160 |
| `hmac::Context` | `hmac_context` | 384 | 384 |
| `hpke::Exporter` | `hpke_exporter` | 176 | 176 |
| `hpke::PrivateKey` | `hpke_private_key` | 432 | 432 |
| `hpke::PrivateKeyBytes` | `hpke_private_key_bytes` | 80 | 80 |
| `hpke::Recipient` | `hpke_recipient` | 1152 | 720 |
| `hpke::Sender` | `hpke_sender` | 1152 | 720 |
| `kem::DecapsulationKey<rind::kem::MlKem1024>` | `kem_decapsulation_key_1024` | 4872 | 4872 |
| `kem::DecapsulationKey<rind::kem::MlKem512>` | `kem_decapsulation_key_512` | 2568 | 2568 |
| `kem::DecapsulationKey<rind::kem::MlKem768>` | `kem_decapsulation_key_768` | 3720 | 3720 |
| `kem::DecapsulationKeyBytes<rind::kem::MlKem1024>` | `kem_decapsulation_key_bytes_1024` | 3168 | 3168 |
| `kem::DecapsulationKeyBytes<rind::kem::MlKem512>` | `kem_decapsulation_key_bytes_512` | 1632 | 1632 |
| `kem::DecapsulationKeyBytes<rind::kem::MlKem768>` | `kem_decapsulation_key_bytes_768` | 2400 | 2400 |
| `kem::DecapsulationKey<rind::kem::XWing>` | `kem_decapsulation_key_xwing` | 5000 | 5000 |
| `kem::EncapsulationKey<rind::kem::MlKem1024>` | `kem_encapsulation_key_1024` | 1616 | 1616 |
| `kem::EncapsulationKey<rind::kem::MlKem512>` | `kem_encapsulation_key_512` | 848 | 848 |
| `kem::EncapsulationKey<rind::kem::MlKem768>` | `kem_encapsulation_key_768` | 1232 | 1232 |
| `kem::EncapsulationKey<rind::kem::XWing>` | `kem_encapsulation_key_xwing` | 2480 | 2480 |
| `kem::Message` | `kem_message` | 32 | 32 |
| `kem::Seed<rind::kem::MlKem1024>` | `kem_seed_1024` | 64 | 64 |
| `kem::Seed<rind::kem::MlKem512>` | `kem_seed_512` | 64 | 64 |
| `kem::Seed<rind::kem::MlKem768>` | `kem_seed_768` | 64 | 64 |
| `kem::Seed<rind::kem::XWing>` | `kem_seed_xwing` | 32 | 32 |
| `kem::SharedSecret<rind::kem::MlKem1024>` | `kem_shared_secret_1024` | 32 | 32 |
| `kem::SharedSecret<rind::kem::MlKem512>` | `kem_shared_secret_512` | 32 | 32 |
| `kem::SharedSecret<rind::kem::MlKem768>` | `kem_shared_secret_768` | 32 | 32 |
| `kem::SharedSecret<rind::kem::XWing>` | `kem_shared_secret_xwing` | 32 | 32 |
| `KeyPair` | `key_pair` | 2880 | 2880 |
| `ml_dsa::KeyPair<rind::ml_dsa::MlDsa44>` | `ml_dsa_key_pair_44` | 4016 | 4016 |
| `ml_dsa::KeyPair<rind::ml_dsa::MlDsa65>` | `ml_dsa_key_pair_65` | 6128 | 6128 |
| `ml_dsa::KeyPair<rind::ml_dsa::MlDsa87>` | `ml_dsa_key_pair_87` | 7632 | 7632 |
| `ml_dsa::Seed` | `ml_dsa_seed` | 32 | 32 |
| `pbkdf2::Secret` | `pbkdf2_secret` | 168 | 168 |
| `encoding::Pkcs8` | `pkcs8` | 16 | 16 |
| `agreement::PrivateKey` | `private` | 240 | 240 |
| `aead::quic::HeaderProtectionKey` | `quic_header_protection_key` | 320 | 304 |
| `rsa::DecryptingKey` | `rsa_decrypting_key` | 12528 | 10472 |
| `rsa::KeyPair` | `rsa_key_pair` | 12528 | 10472 |
| `encoding::Sec1` | `sec1` | 336 | 336 |
| `agreement::SharedSecret` | `secret` | 67 | 67 |
| `slh_dsa::KeyPair<rind::slh_dsa::SlhDsaSha2_128f>` | `slh_dsa_sha2_128f` | 96 | 96 |
| `slh_dsa::KeyPair<rind::slh_dsa::SlhDsaSha2_192f>` | `slh_dsa_sha2_192f` | 144 | 144 |
| `slh_dsa::KeyPair<rind::slh_dsa::SlhDsaSha2_256f>` | `slh_dsa_sha2_256f` | 192 | 192 |
| `slh_dsa::KeyPair<rind::slh_dsa::SlhDsaShake128f>` | `slh_dsa_shake128f` | 96 | 96 |
| `slh_dsa::KeyPair<rind::slh_dsa::SlhDsaShake192f>` | `slh_dsa_shake192f` | 144 | 144 |
| `slh_dsa::KeyPair<rind::slh_dsa::SlhDsaShake256f>` | `slh_dsa_shake256f` | 192 | 192 |

Copies inlined into downstream callers and stack scratch are outside the
proof.

The helper is the manifest. [`admin/drop-manifest`](../../admin/drop-manifest),
which `just ci` runs on any change to it, `rind/src/zeroize_on_drop.rs`,
`rind/src/high/signature/any.rs` or `rind-tests/tests/zeroing.rs`, fails
unless it names every type `zeroing.rs` checks. Under rind's `zeroize`
feature, which CI tests `zeroing.rs` with, each checked type must implement
`ZeroizeOnDrop`, which rind implements only in `zeroize_on_drop.rs`; the
script fails if any other file under `rind/src` names the trait, or if that
file names it anywhere it cannot read as an impl. It
requires a line per type listed there and, for a generic type, one
per parameter set `zeroing.rs` instantiates, with a `Boxed` line, named
`drop_boxed_*`, for each variant `any.rs` boxes. `rind::KeyPair` has no drop
of its own, so a caller can move a key out, and keeps its tag. The script
requires a `variant!` line per variant `any.rs` declares, which exports an
accessor that returns the variant's payload or null by rustc's own `match`.

### Certificates

[Drop.lean](../verified-garbage/RindIsa/Drop.lean) lists each entry's paths on
each target, and each path's effects in order: wipes, other writes, and frees.
An offset or length may be a field of the value or of one of its blocks.
`decide` checks that each path leaves every byte of the value wiped, and frees only
blocks it has wiped whole and never touches again. The exceptions:

- A `Boxed` wrapper's pointer is no secret, so its entry is marked `block`: every
  path must instead leave the value unwritten, and wipe and free the block.
- A release (`r`) frees a public block unwiped: ML-DSA's expansion.
- An HPKE key's drop calls the `free` in a static table that the value points to.
  Its paths have one effect for that call, `k.<off>`, which stands for any path of
  a `box_*` entry on the box at `<off>`. Each `ZeroableBox::free` in such a table has
  a `box_*` entry.
- `rind::KeyPair`'s certificate also has the tag's offset and width, and each
  variant's tags and payload. On every tag of a variant, every path must wipe
  exactly that payload, or free a `Boxed` one's block.

### Drops proven on audited ISAs

[Rind.Drop](../Rind/Drop/) proves the certificates of all 68 entries, `rind::KeyPair`
among them, of the 8 `box_*` frees and of `rind::KeyPair`'s 20 accessors, from the
release machine code, on Arm's Sail model (`sail-arm`) and on Kraken.

`drops` says that an entry called at its symbol returns to its caller with every
byte of its value zero, or for a `box_*` the pointer it holds, none of the blocks the
value owned still live, the callee-saved registers and stack pointer kept, and
all other memory unchanged but the allocator's own, the stack below the caller's
(up to 128 bytes on aarch64, none of it for 31 entries) and, on x86_64, the cache
`detect_once` writes. It holds on Sail in any image that links the
functions, and on Kraken in any program and layout that holds them, even where
LLVM merged two into one. The four `boxed_*` entries leave the pointer they take
as it was.

`drops_hpke` says the same of an HPKE private key under each of the 25 pairs of
its halves' tags, whose static tables hold the certified `free`s. `drops_enum` says
it of a `rind::KeyPair` under each valid tag, but that the bytes zeroed are the payload
that the variant's accessor returns.

`finds` says the same of an accessor, but that it returns the address of its
variant's payload if the value's tag is one of the variant's, or null if not, and
leaves the value as it was. The tag's offset and width, the variant's tags and the
payload's offset are the certificate's.

- **Code**. `{Aarch64,X86_64}Listing.lean`, which [a command writes](#after-a-change-to-the-drop-code),
  hold every accessor and every function an entry reaches: on aarch64
  its words, which Sail's own decoder reads, and on x86_64 instructions that
  `Op.directive` gives Kraken's syntax and `Fun.encode` bytes. Both hold their jump tables.
- **ELF**. [`admin/drop-glue`](../../admin/drop-glue) decodes no instruction. It prints
  the entries, which must be exactly the helper's, their sizes, and every function
  they, the boxes and the accessors reach by relocation, with its bytes, relocations and
  jump tables. The boxes are every `ZeroableBox::free` whose address a static table
  of the release rlib takes, and it checks the text of hpke.rs that sets such a table's
  first word, and nothing else, to one.
  [DropCheck.lean](../DropCheck.lean) requires every entry to have a certificate of
  its size, each proven function and jump table to be there once and the same, and
  `FEATURES`'s AVX and AVX2 bits to be the ones proven.
  It then has LLVM disassemble `Fun.encode`'s bytes and Kraken's parser read the
  text back to the same syntax. Kraken's parser takes an indirect jump or call
  without AT&T's `*`, so the check drops LLVM's, and fails unless exactly the
  indirect ones have it. The full Lean run does this,
  and `--changed` when the code or the proofs change; `RindIsa.Rust` alone does not.
- **Paths**. `step` runs one instruction on symbolic registers, flags and stack
  slots, follows a call into the glue's own functions and back, forks on a
  branch or a conditional select, and refuses anything else. `sound` proves
  that Sail's or Kraken's step does what it says, and `explore` follows every
  path within a bound on their steps. `agrees` evaluates it in the
  kernel and finds only the certificate's paths.
  On x86_64 the paths wait for each other where the code loads `FEATURES`, and
  equal ones go on as one: RSA's glue tests that word before each of its 16
  wipes, which would make 4¹⁶ paths.
  The AES, QUIC and PBKDF2 glue reads its enum's tag after a wipe has reached it, so the tag is
  zero and the path takes that branch alone. An AEAD key's is read as it was on
  entry on x86_64, so the path forks and each side records what it found of that
  byte. On aarch64 no AEAD key owns a block, so its drop reads no tag.
  HPKE's and `rind::KeyPair`'s glue is explored once per value of the tags, which
  picks the entry of a jump table and the function a static table holds.
  `variants_agree` explores every variant's accessor on all 256
  values of its one-byte tag.
- **Blocks**. [Blocks.lean](../Rind/Drop/Blocks.lean) lists the blocks each value may
  own: where its pointer is, its size, which ML-DSA's and the byte boxes read from
  the value, its alignment, and the tags of an enum that has it.
  [Tagged.lean](../Rind/Drop/Tagged.lean) lists the box that each of an HPKE key's tags
  has, and gives a `Boxed` variant its box's blocks. Both are
  read by hand from the Rust types and are part of the statement. A block at another
  place, size or alignment than the code frees proves nothing, but one that they
  omit and the drop never touches would go unnoticed.
  A path may free a block only once it has found it there, not null and not
  empty, with its own size and alignment and wiped whole, and must end with
  every block freed or found missing. ML-DSA's public matrix alone is
  marked public, and is freed unwiped.
- **Wipes**. `zero_bytes`, `zero_bytes_sse2` and `zero_bytes_avx2` are not
  contracts but proven on Sail and Kraken, from the same programs as below. A
  path may call the AVX2 one only after finding both feature bits.
- **Premises**. Of the callees only two have contracts. `detect_once` reads CPUID,
  which Kraken lacks: it returns AVX and AVX2, and leaves them in `FEATURES`,
  only on a CPU with AVX2, keeps the ABI, and writes only its stack and cache.
  `__rust_dealloc` (`Frees`) is called with the start, size and alignment of a live
  block, whose bytes are all zero unless it is public. It keeps the ABI, leaves
  that block no longer live and every other one as it was, and writes only
  its stack, the block and the allocator's own memory, all of which must be
  mapped on x86_64. No function an entry or
  box reaches calls `memset`, so it has no contract, and `step` refuses such a call.
  The value's tags must be valid, its blocks live, and they, the value and the
  stack a drop uses apart from each other, and the stack aligned. The static tables
  and jump tables must be as linked, apart from all a drop writes (`Statics`).
  On x86_64 all of these must also be mapped, and apart from
  that cache, and each GOT entry resolved and apart from all a drop writes. The
  stack is 160 bytes and what `detect_once` and `__rust_dealloc` need.
  `{Aarch64,X86_64}Witness.lean` meet every premise, for each entry, box and tag, with a
  linked image or program and a machine that has just called into it with a value
  that owns every block in its table.

What stays trusted is Sail or Kraken, the ELF reader, LLVM's
disassembler on x86_64, the linker and loader, `detect_once`, `__rust_dealloc`,
the tables of blocks, and that a valid HPKE key's tags are the five in `Tagged.lean`
and its table that of the key it holds.

### After a change to the drop code

Any change to rind's Rust, its dependencies or rustc can change this code. `just ci`
and the merge queue then fail in seconds, in the `drop-listings` task. Its message says
which of two things it is:

- **The listing is stale.** It names the entries. `just prove drop-listings` updates the proofs.
- **The model lacks an instruction.** It names the instruction, and the files to add it
  to: `Op` in `X86_64Ops.lean`, `step` in `X86_64.lean` and `ops` in
  [`admin/drop-listings`](../../admin/drop-listings). Only Lean decodes aarch64, so there it names
  the instructions that no proven drop has had, and the command says whether `step` in
  `Aarch64.lean` needs one.

`just prove drop-listings` builds both targets, writes `{Aarch64,X86_64}Listing.lean`,
explores each entry's new code with [DropPaths.lean](../DropPaths.lean), rewrites the
certificates in `Drop.lean` whose paths or size changed, sets the sizes in the table above,
and prints which entries those are. It takes seconds, and a Lean slot only where modules
outside `Rind.Drop` must compile first. None of it is trusted: the kernel checks the
certificates against the listings, and `DropCheck.lean` the listings against the ELF, so run
`just prove lean --changed` after it.

It edits nothing that says what is proven. It stops, changes nothing, and names the
entry and the instruction where its path stops, if one owns other blocks (`Blocks.lean`,
or `shape` in `{Aarch64,X86_64}Entries.lean`), is new or uses more stack
(`{Aarch64,X86_64}Entries.lean`, or `Aarch64Tagged.lean` for `rind::KeyPair`), an HPKE
key's tags mean something else (`Tagged.lean`), or `step` lacks the instruction. Edit
that by hand and run it again.

### Cosimulation

`admin/prove vg` checks the certificates against hardware, with neither ISA model. It links
[a runner](../../admin/drop-cosim.rs) with the glue object and runs every
entry and every `rind::KeyPair` variant on values built through rind's API,
including keys with their lazily made heap state, on the CPU and under Intel
SDE or qemu-aarch64. An allocator hook records each block freed during the
drop with its bytes. [The checker](../../admin/drop-cosim) requires every drop to
match some certified path, reading its bases and lengths from the memory before
the drop: the same blocks freed in order with the same sizes, each wiped
byte zero when freed or after the drop, each other byte unchanged, nothing
allocated, and a box free as some path of some box entry. It requires every
entry, variant and box to run, and reports how many certified paths ran.

### Wipes and inline masks

[Zero.lean](../verified-garbage/RindIsa/Zero.lean) proves the loop invariant
for the AVX2, SSE2 and AArch64 programs. For any pointer and 64-bit length,
VG execution succeeds with only that region writable, zeroes its bytes and
preserves the rest of memory. It also preserves the register in which
two-call glue saves `self` across the first field drop (RBX or X19).
`rind-asm` binds the entire Linux routines through
RET, `admin/prove vg` cosimulates their instructions on the host architecture,
and the theorems are in the replay `admin/prove lean` runs.
