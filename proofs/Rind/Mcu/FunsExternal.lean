module
public import Rind.Core.Basic
public import Rind.Core.Num
public import Rind.Core.Random
public import Rind.Hide
public import Rind.Mcu.Types
public import Rind.Mcu.Hash.FunsExternal

-- quote: rind/src/low/ct.rs|        fn opaque_u32(mut v:
-- quote: rind/src/low/ct.rs|        fn opaque_u64(mut v:
-- quote: rind/src/low/ct.rs|        fn opaque_u64(v:
-- quote: rind/src/low/ct.rs|        fn opaque_u32(v:
-- quote: rind/src/low/ct.rs|scope: from:        fn opaque_u32(v:|        fn opaque_u64(v:

-- quote-all: rind/src/low/ct.rs|fn opaque_u(32|64)\(

@[expose] public section
open Aeneas Aeneas.Std Result

set_option linter.dupNamespace false

/-!
The functions the translation for 32-bit microcontrollers leaves opaque. No proof
assumes anything about them beyond what each theorem takes as a hypothesis.

The value barriers below, `low::ct::opaque`'s, are identities written by hand,
not translated. `admin/prove` fails unless these quotes are still their Rust: the
empty assembly on a 32-bit and a 64-bit word, the two halves a 32-bit target
hides, and the `black_box` of each where rind has no assembly.

```rust
        fn opaque_u32(mut v: u32) -> u32 {
            // SAFETY: the assembly is empty, so it reads, writes, and
            // clobbers nothing but returns `v` in the register it took it in.
            unsafe {
                core::arch::asm!("/* {0} */", inout(reg) v, options(pure, nomem, nostack, preserves_flags));
            }
            v
        }

        fn opaque_u64(mut v: u64) -> u64 {
            // SAFETY: as in `opaque_u32`.
            unsafe {
                core::arch::asm!("/* {0} */", inout(reg) v, options(pure, nomem, nostack, preserves_flags));
            }
            v
        }

        fn opaque_u64(v: u64) -> u64 {
            (u64::from(opaque_u32((v >> 32) as u32)) << 32) | u64::from(opaque_u32(v as u32))
        }

        fn opaque_u32(v: u32) -> u32 {
            core::hint::black_box(v)
        }

        fn opaque_u64(v: u64) -> u64 {
            core::hint::black_box(v)
        }

```
-/

namespace rind.mcu

/-- The empty assembly passes its input register through unchanged. -/
abbrev low.generic.hide.hide := rind.hide

/-- `low::ct::opaque_u64`, the value barrier `low::ct::opaque` runs: an empty
inline assembly block, or `core::hint::black_box` where rind has none, that
hides its operand from the compiler and returns it unchanged, so the identity
here. -/
def low.ct.opaque_u64 (x : Std.U64) : Result Std.U64 :=
  ok x

/-- `low::ct::opaque_u32`, `opaque_u64`'s barrier on a 32-bit word, which the
byte compare and the RSA limbs' borrows run: the identity. -/
def low.ct.opaque_u32 (x : Std.U32) : Result Std.U32 :=
  ok x

/-! The entry guard, which reads no input. The values here only let
`Rind.SpecTest.McuCheck` run the models; no proof can see an `opaque`'s. -/

opaque low.entry.Entry.new_secret : Result low.entry.Entry := ok {}
opaque low.entry.Entry.new_public : Result low.entry.Entry := ok {}

/-- Whether an entry guard is held, which a debug build asserts. -/
opaque low.entry.Entry.assert_held : Result Unit := ok ()

/-- The wipe in Poly1305's drop. Aeneas ignores drops. -/
opaque low.generic.zeroise.zeroise_value {T : Type} (ZeroableInst : low.generic.zeroise.Zeroable T) :
  T → Result T

/-- What `zeroise` leaves in `v`, as `Rind.X86_64.FunsExternal` models it: no
proof reads a slice after its wipe. -/
opaque low.generic.zeroise.wiped {T : Type _} (v : Slice T) : Slice T := v

/-- `zeroise`, which returns, as `Rind.X86_64.FunsExternal` models it. -/
def low.generic.zeroise.zeroise {T : Type _} (_ZeroableInst : low.generic.zeroise.Zeroable T)
    (v : Slice T) : Result (Slice T) :=
  ok (low.generic.zeroise.wiped v)

end rind.mcu
