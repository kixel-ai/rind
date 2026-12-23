# HOL Light proofs on x86_64

- `x86_64/sha512_block_data_order_avx2.ml`:
  `SHA512_AVX2_SUBROUTINE_CORRECT`, rind's proof that the naked function
  `low::x86_64::sha512::sha512_block_data_order_avx2`, OpenSSL's routine for
  AVX2, computes s2n-bignum's FIPS 180-4 spec, `sha512_hash_blocks`, and
  stores it to the state, on s2n-bignum's x86 model with
  the instructions rind's fork adds (`thirdparty/s2n-bignum/RIND.md`). A
  naked function's object code is its whole section with its relocations and
  the read-only data they reach, here the round constants, which
  `admin/prove` extracts as an object file; the proof checks the constants
  against FIPS 180-4's. Its stack frame, which the routine aligns
  down to 2048 bytes, lies in the 3440 bytes below the stack pointer.
- `x86_64/sha256_block_data_order_avx2.ml`:
  `SHA256_AVX2_SUBROUTINE_CORRECT`, rind's proof that the naked function
  `low::x86_64::sha256::sha256_block_data_order_avx2`, OpenSSL's routine for
  AVX2, computes s2n-bignum's FIPS 180-4 spec, `sha256_hash_blocks`, and
  stores it to the state, as `sha512`'s above, on the same model; the proof
  checks its round constants against FIPS 180-4's. Its stack frame, which the routine aligns down to 1024
  bytes, lies in the 1648 bytes below the stack pointer.
- `x86_64/aes_hw_ctr32_encrypt_blocks.ml` and `x86_64/aes_hw_cbc_encrypt.ml`:
  `AES_HW_CTR32_ENCRYPT_BLOCKS_SUBROUTINE_CORRECT`,
  `AES_HW_CBC_ENCRYPT_ENCRYPT_SUBROUTINE_CORRECT`, and
  `AES_HW_CBC_ENCRYPT_DECRYPT_SUBROUTINE_CORRECT`, rind's proofs that the
  naked functions `low::x86_64::aes_ctr::aes_hw_ctr32_encrypt_blocks` and
  `low::x86_64::aes_cbc::aes_hw_cbc_encrypt`, aws-lc's AES-NI routines,
  called in place as `hw_ctr32`, `hw_encrypt`, and `hw_decrypt` call them,
  leave each block of the buffer its CTR32 or CBC result in
  `x86_64/aes_hw_spec.ml`, under an `AES_KEY` of 9, 11, or 13 rounds, on the
  same model; `x86_64/aes_hw_lib.ml` holds what the two proofs share. CTR's
  stack frame lies in the 160 bytes below the stack pointer and CBC's in the
  48. The routines start their own Mach-O sections, aligned to 32 bytes for
  CTR and 16 for CBC. `admin/apple-bytes` checks them against the Linux
  objects that `Rind/X86_64/AesModesLow.lean`'s theorems cover.
- `x86_64/sha256_compress_blocks_shaext.ml` and
  `x86_64/sha256_finish_shaext.ml`: `SHA256_COMPRESS_BLOCKS_SHAEXT_CORRECT`
  and `SHA256_FINISH_SHAEXT_CORRECT`, rind's proofs that the blocks in
  `low::x86_64::sha256::sha256_compress_blocks_shaext` and
  `sha256_finish_shaext`, its routines for the SHA extensions, compute
  s2n-bignum's FIPS 180-4 spec, `sha256_hash_blocks`. The first stores it to
  the state over its blocks, any number of them. The second leaves the
  digest's bytes in xmm2 and xmm1, over its blocks and then the padded block,
  or two, that it builds from the tail's whole 16-byte lanes in memory, the
  lane where the message ends as r10 and r11, and the length's word in r8.
  Both run one round body, which `x86_64/sha256_shaext_rounds.ml` proves
  once, `SHA256_SHAEXT_ROUNDS_CORRECT`. They read the round constants and
  the byte-swap mask through rcx from the static `low::x86_64::sha256::K`,
  whose bytes `admin/prove` extracts and the proof checks against FIPS
  180-4's. `Rind/X86_64/Sha256Shaext.lean` derives both wrapper contracts and
  proves that the finish's padding, plain Rust above its block, builds the
  block, or two, that FIPS 180-4 pads.
