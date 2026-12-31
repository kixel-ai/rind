module
public import Rind.X86_64.Aes.Types

-- quote: rind/src/cipher.rs|pub enum Aes128
-- quote: rind/src/cipher.rs|pub enum Aes192
-- quote: rind/src/cipher.rs|pub enum Aes256
-- quote: rind/src/cipher.rs|impl Algorithm for Aes128 {
-- quote: rind/src/cipher.rs|impl Algorithm for Aes192 {
-- quote: rind/src/cipher.rs|impl Algorithm for Aes256 {

@[expose] public section
open Aeneas Aeneas.Std

/-! The AES algorithms in `cipher`, checked against the Rust by `admin/prove`.

```rust
pub enum Aes128 {}

pub enum Aes192 {}

pub enum Aes256 {}

impl Algorithm for Aes128 {
    type KeyBytes = [u8; 16];
    const KEY_LEN: usize = 16;
}

impl Algorithm for Aes192 {
    type KeyBytes = [u8; 24];
    const KEY_LEN: usize = 24;
}

impl Algorithm for Aes256 {
    type KeyBytes = [u8; 32];
    const KEY_LEN: usize = 32;
}

```
-/

namespace rind.x86_64.aes

def algorithm (A KeyBytes : Type) (n : Usize)
    (asRef : core.convert.AsRef KeyBytes (Slice U8)) : cipher.Algorithm A KeyBytes := {
  KEY_LEN := Std.Result.ok n
  sealedSealedInst := {}
  coreconvertAsRefSelf_KeyBytesSliceU8Inst := asRef
}

/-- `cipher`'s `AES_128` static. -/
def cipher.AES_128 : cipher.Algorithm cipher.Aes128 (Std.Array U8 16#usize) :=
  algorithm _ _ 16#usize (Array.Insts.CoreConvertAsRefSlice U8 16#usize)

/-- `cipher`'s `AES_192` static. -/
def cipher.AES_192 : cipher.Algorithm cipher.Aes192 (Std.Array U8 24#usize) :=
  algorithm _ _ 24#usize (Array.Insts.CoreConvertAsRefSlice U8 24#usize)

/-- `cipher`'s `AES_256` static. -/
def cipher.AES_256 : cipher.Algorithm cipher.Aes256 (Std.Array U8 32#usize) :=
  algorithm _ _ 32#usize (Array.Insts.CoreConvertAsRefSlice U8 32#usize)

end rind.x86_64.aes
