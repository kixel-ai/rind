module
public import Aeneas

-- quote: rind/src/low/generic/hide.rs|pub(crate) fn hide(mut v:
-- quote: rind/src/low/generic/hide.rs|pub(crate) fn hide(v:

-- quote: rind/src/low/ct.rs|fn opaque_u32(mut v:
-- quote: rind/src/low/ct.rs|fn opaque_u64(mut v:
-- quote: rind/src/low/ct.rs|fn opaque_u64(v:
-- quote: rind/src/low/ct.rs|fn opaque_u32(v:
-- quote: rind/src/low/ct.rs|scope: from:fn opaque_u32(v:|fn opaque_u64(v:

-- quote-all: rind/src/low/ct.rs|fn opaque_u(32|64)\(

@[expose] public section
open Aeneas Aeneas.Std Result

/-!
# The optimiser barrier `low::generic::hide`

Aeneas cannot read inline assembly, so the translations leave `hide` opaque
and each target's `FunsExternal` takes this model of it, which quotes its Rust,
as `admin/prove` checks against the source: the assembly is empty, so it
returns its input, as `black_box` does on WebAssembly and under Miri.

```rust
pub(crate) fn hide(mut v: u32) -> u32 {
    // SAFETY: the assembly is empty, so it reads, writes, and clobbers
    // nothing but returns `v` in the register it took it in.
    unsafe {
        core::arch::asm!("/* {0} */", inout(reg) v, options(pure, nomem, nostack, preserves_flags));
    }
    v
}

pub(crate) fn hide(v: u32) -> u32 {
    core::hint::black_box(v)
}

```
-/

namespace rind
set_option linter.dupNamespace false

/-- `low::generic::hide::hide`: its input, unchanged. -/
def low.generic.hide.hide (x : Std.U32) : Result Std.U32 := ok x

/-! The value barriers below, `low::ct::opaque`'s, are identities written by hand,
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

/-- `low::ct::opaque_u64`, the value barrier `low::ct::opaque` runs: an empty
inline assembly block, or `core::hint::black_box` where rind has none, that
hides its operand from the compiler and returns it unchanged, so the identity
here. -/
def low.ct.opaque_u64 (x : Std.U64) : Result Std.U64 :=
  ok x

/-- `low::ct::opaque_u32`, `opaque_u64`'s barrier on a 32-bit word, which the
byte compare runs: the identity. -/
def low.ct.opaque_u32 (x : Std.U32) : Result Std.U32 :=
  ok x

end rind
