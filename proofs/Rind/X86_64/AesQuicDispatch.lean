module
public import Rind.X86_64.QuicDispatch
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
# AES QUIC header-protection and `cipher` statics, modelled by hand

`aead::quic`'s AES header-protection statics reach `mid::aes::Aes` through
function pointers, which Aeneas cannot translate, so this file models them and
the `cipher` AES statics they name above `Rind.X86_64.QuicDispatch`.
`admin/prove` fails unless these quotes are still that Rust, so a change to it
is a change to this model:

```rust
pub static AES_128: Algorithm = Algorithm {
    id: AlgorithmId::Aes128,
    new: |key| Ok(Key::Aes(Masker::new(Aes::new(&cipher::AES_128, key)?))),
};

pub static AES_256: Algorithm = Algorithm {
    id: AlgorithmId::Aes256,
    new: |key| Ok(Key::Aes(Masker::new(Aes::new(&cipher::AES_256, key)?))),
};

pub static AES_128: Algorithm = Algorithm { key_len: 16 };

pub static AES_256: Algorithm = Algorithm { key_len: 32 };

```

`admin/prove` writes the aarch64 and armv7 models from this file by renaming
the target.
-/

namespace rind.x86_64.symmetric

/-- `cipher`'s `AES_128` static. -/
def cipher.AES_128 : cipher.Algorithm := { key_len := 16#usize }

/-- `cipher`'s `AES_256` static. -/
def cipher.AES_256 : cipher.Algorithm := { key_len := 32#usize }

/-- The `AES_128` static. -/
def aead.quic.AES_128 : aead.quic.Algorithm where
  id := .Aes128
  new key := do
    let r ← mid.aes.Aes.new cipher.AES_128 key
    match r with
    | .Ok a =>
      let m ← aead.quic.Masker.new a
      ok (.Ok (.Aes m))
    | .Err e => ok (.Err e)

/-- The `AES_256` static. -/
def aead.quic.AES_256 : aead.quic.Algorithm where
  id := .Aes256
  new key := do
    let r ← mid.aes.Aes.new cipher.AES_256 key
    match r with
    | .Ok a =>
      let m ← aead.quic.Masker.new a
      ok (.Ok (.Aes m))
    | .Err e => ok (.Err e)

end rind.x86_64.symmetric
