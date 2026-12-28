module
public import Rind.X86_64.Aes.Types

-- quote: rind/src/cipher.rs|pub static AES_128:
-- quote: rind/src/cipher.rs|pub static AES_192:
-- quote: rind/src/cipher.rs|pub static AES_256:

@[expose] public section
open Aeneas Aeneas.Std

/-! The AES algorithms in `cipher`, checked against the Rust by `admin/prove`.

```rust
pub static AES_128: Algorithm = Algorithm { key_len: 16 };

pub static AES_192: Algorithm = Algorithm { key_len: 24 };

pub static AES_256: Algorithm = Algorithm { key_len: 32 };

```
-/

namespace rind.x86_64.aes

/-- `cipher`'s `AES_128` static. -/
def cipher.AES_128 : cipher.Algorithm := { key_len := 16#usize }

/-- `cipher`'s `AES_192` static. -/
def cipher.AES_192 : cipher.Algorithm := { key_len := 24#usize }

/-- `cipher`'s `AES_256` static. -/
def cipher.AES_256 : cipher.Algorithm := { key_len := 32#usize }

end rind.x86_64.aes
