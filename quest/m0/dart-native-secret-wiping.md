# [S] Wipe native heap staging buffers for secrets in rind-dart

## Goal

Native C-heap staging allocations used by `rind-dart`'s non-leaf FFI calls for derived keys and private-key material (`Pbkdf2Secret`, `Argon2Secret`, and RSA `KeyPair` / `DecryptingKey`) are reliably zeroed before `malloc.free` on both success and error paths.

## Plan

Planned with the maintainer on 2026-12-11 (`/quest-plan`): ✅ fix PBKDF2 plus sibling Dart native-heap secret staging paths (Argon2id derive/verify and RSA private-key import/decrypt) publicly in `m0` (rejected: private advisory fork; fixing PBKDF2 alone).

Affected paths verified on `main`:

- `rind-dart/lib/src/native.dart`: `nativeCopy` currently frees `malloc`'d buffers with plain `malloc.free`. Its comment applies rind's stack-temporary exception to C-heap allocations that hold newly derived keys or private-key DER.
- `rind-dart/lib/src/pbkdf2.dart`: `Pbkdf2Secret.derive` allocates a redundant zeroed Dart `Uint8List(length)`, passes it to `nativeCopy`, derives the key into the C-heap allocation, copies it to a new `Uint8List`, and frees the native buffer unwiped; `verify` also stages `previouslyDerived` via `nativeCopy`.
- `rind-dart/lib/src/argon2.dart`: `Argon2Secret.derive` and `verify` follow the exact same `nativeCopy` pattern.
- `rind-dart/lib/src/rsa.dart`: `KeyPair._parse` (`fromPkcs8`/`fromPkcs1`), `DecryptingKey._` (`fromPkcs8`/`fromPkcs1`), and `DecryptingKey.decrypt` stage private-key DER and decrypted output in unwiped `nativeCopy` buffers.

Implementation:

- Export a small leaf FFI helper `rind_dart_zeroise(ptr: *mut u8, len: usize)` from `rind-dart/src/lib.rs` that calls `rind`'s volatile wiping routine (or `zeroize` / `rind::low::zeroise` as exposed, avoiding dead-store elimination in Dart AOT) when `len > 0`.
- Add wiping staging helpers in `rind-dart/lib/src/native.dart`:
  - `nativeSecretCopy` (copies secret input bytes to native memory, wipes with `rind_dart_zeroise` in `finally` before `malloc.free`);
  - `nativeSecretOutput` (allocates `length` bytes directly via `malloc` without allocating an extra zeroed Dart `Uint8List`, runs the FFI call, copies out the written bytes, and wipes with `rind_dart_zeroise` in `finally` before `malloc.free`, including when `check(...)` throws).
- Update `pbkdf2.dart` (`derive`, `verify`), `argon2.dart` (`derive`, `verify`), and `rsa.dart` (`KeyPair._parse`, `DecryptingKey._`, `DecryptingKey.decrypt`) to use the wiping helpers. Keep public inputs (`salt`, `message`, `ciphertext`, `label`) on `nativeCopy` (and clarify `nativeCopy`'s doc comment so it applies only to non-secret inputs).
- Add regression tests in `rind-dart` covering `Pbkdf2Secret.derive` (success and error), `Argon2Secret.derive`, and RSA key import/decrypt, plus a direct check verifying `rind_dart_zeroise` and the wiping helper clear native memory before free (including on thrown exceptions).
- Run `just ci` (including the Dart check module).
