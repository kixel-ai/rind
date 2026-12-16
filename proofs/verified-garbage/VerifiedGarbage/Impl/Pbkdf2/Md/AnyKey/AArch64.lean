module

public import VerifiedGarbage.Impl.Pbkdf2.Md.AArch64
public import VerifiedGarbage.Impl.Scrub.AArch64.Writes
public import VerifiedGarbage.Impl.StackScratch.AArch64
public import VerifiedGarbage.Impl.Sha3.AArch64.EntryS

/-!
# HMAC's `init` for a key of any length over any Merkle–Damgård hash function: AArch64 implementation

As on x86-64 (`Impl/Pbkdf2/Md/AnyKey/X86_64.lean`):
`initAny(inner = x0, outer = x1, key = x2, key_len = x3, scratch = x4)`
does FIPS 198-1 §4's steps 1–3 for a key of any length: a key longer than a
block is hashed with the hash function's streaming functions, as `pbkdf2`
hashes a long password (`Hash.key`), and HMAC's `init` (`init_scratch`, which
takes a key of at most a block) is called with the key or its digest.

`scratch` has `pbkdf2`'s working space, `W + S` words, laid out as its: the
working space of the functions we call (`8 W` bytes), our caller's registers
and our return address (at `sv`), and for a long key the working state (at
`stWO`) and its digest (at `hkO`). The registers are `pbkdf2`'s up to the
key, so that `Hash.key` makes it: `x19` = `key`, `x20` = `key_len`, `x21` =
`inner`, `x22` = `outer`, `x23` = `scratch`. The only branches are on
`key_len`, which is public.

The digest stays in `scratch`, whose frame the cleanup of the function that
allocates it zeroes (`scrubOfC`). `vg_hmac_<hash>_init` runs that only for a
key longer than a block (`initEntry`, which compares `key_len` on entry): a
key of at most a block goes to `init` in a smaller frame of its own.
-/

@[expose] public section

namespace VG.Impl.Pbkdf2.Md.AArch64

open VG.AArch64
open VG.Impl.MdStream.AArch64 (mov)

namespace Hash

variable (H : Hash)

/-- Saving our caller's registers and our return address, and setting up
ours. -/
def anyEntry : List Instr :=
  H.hh.save ++ [mov .x23 .x4, mov .x19 .x2, mov .x20 .x3, mov .x21 .x0, mov .x22 .x1]

/-- HMAC's `init`'s states and working space (its key is in `x2`, `x3`). -/
def anyArgs : List Instr := [mov .x0 .x21, mov .x1 .x22, mov .x4 .x23]

def hmacInitAny : Prog isa :=
  .seq (.block H.anyEntry)
  (.seq H.key
  (.seq (.block Hash.anyArgs)
  (.seq (.call H.hmacInitN H.hmacInit)
    (.block H.exit))))

end Hash

/-- `x9 ← (B ≥ key_len) ? 0 : key_len`: zero exactly when the key (`x3`) is
at most `B` bytes (`subs` sets C, no borrow, when `B ≥ key_len`). -/
def entryCmp (B : Nat) : List Instr :=
  [.movz .x .x10 (BitVec.ofNat 16 B) 0, .movz .x .x12 0 0, .subs .x .x11 .x10 .x3, .csel .x .x9 .x12 .x3]

/-- `init` for a key of any length, choosing on entry: `long` (`init` for a
key of any length, cold) if `key_len` is more than `B` bytes, and `short`
(`init` for a key of at most a block) otherwise. -/
def initEntry (B : Nat) (short long : Prog isa) : Prog isa :=
  .seq (.block (entryCmp B)) (Code.iteCold (.nonzero .x .x9) long short)

/-! ## The functions, as emitted

`vg_hmac_<hash>_init`, `vg_hmac_<hash>_finalize` and `vg_pbkdf2_hmac_<hash>`
over hash function `H`: each is its `_scratch` form with its working space in
a frame on the stack, sized to what `H`'s functions need, then its cleanup
(`Impl.Scrub.AArch64.scrubOfC`, `scrubH`), which clears the registers the code may
write, the functions it calls included, and zeroes that stack, so
that it returns without secret residue. -/

namespace Hash

variable (H : Hash)

/-- The words of working space HMAC's `init` for a key of at most a block
uses: those of the streaming functions it calls and our caller's registers
(`Stream.buf`), an even number. -/
def initW : Nat := 2 * ((H.stream.buf + 15) / 16)

/-- The words of working space HMAC's `finalize` uses: `init`'s and the inner
digest, an even number. -/
def finW : Nat := 2 * ((H.stream.buf + H.stream.F + 15) / 16)

/-- The words of working space `pbkdf2` and HMAC's `init` for a key of any
length use: `H`'s and a state. -/
abbrev anyW : Nat := H.W + H.S

end Hash

namespace Fn

open VG.Impl.Scrub.AArch64 (scrubOf scrubOfC)
open VG.Impl.StackScratch.AArch64 (withStackScratch)

/-- The cleanup of HMAC's functions: the registers cleared in place for a hash
whose state is under 32 bytes (MD5, SHA-1), which takes little time and clears
fewer of them, and by a call for the others. -/
def scrubH (H : Hash) (W : Nat) (c : Prog isa) : Prog isa :=
  if H.P.N < 32 then scrubOf W 0 c else scrubOfC W 0 c

/-- `vg_hmac_<hash>_init`: for a key of at most a block (the common case),
`init_scratch` in a frame of the `initW` words it uses; for a longer key
(cold), `Hash.hmacInitAny` in a frame of its larger working space. Each
branch has its own cleanup, so that a short key zeroes only the small frame. -/
def hmacInit (H : Hash) : Prog isa :=
  initEntry H.P.B
    (scrubH H (16 + 8 * H.initW) (withStackScratch (8 * H.initW) .x4 H.hmacInit))
    (scrubOfC (16 + 8 * H.anyW) 0 (withStackScratch (8 * H.anyW) .x4 H.hmacInitAny))

/-- `vg_hmac_<hash>_finalize`, in a frame of the `finW` words it uses. -/
def hmacFin (H : Hash) : Prog isa :=
  scrubH H (16 + 8 * H.finW) (withStackScratch (8 * H.finW) .x4 H.hmacFin)

/-- `vg_pbkdf2_hmac_<hash>`, with its working space in a frame of its own. -/
def pbkdf2 (H : Hash) : Prog isa :=
  scrubOfC (16 + 8 * H.anyW) 0 (withStackScratch (8 * H.anyW) .x7 H.pbkdf2)

/-- `vg_pbkdf2_hmac_<n>`, for a hash function with several implementations:
one function, `vg_pbkdf2_hmac_<n>_core`, with its working space in a frame of
its own, serves them all (and one `iterate`), calling the functions of which each
has its own by the addresses in this function's frame. -/
def pbkdf2Shared (n : String) (H : Hash) : Prog isa :=
  scrubOfC (16 + 8 * H.anyW + Sha3.AArch64.frameDS H.addrs.length 0) 0
    (Sha3.AArch64.entryS H.addrs [] s!"vg_pbkdf2_hmac_{n}_core"
      (withStackScratch (8 * H.anyW) .x7
        (H.pbkdf2 true (8 * H.anyW) s!"vg_pbkdf2_hmac_{n}_iterate_core")))

end Fn

end VG.Impl.Pbkdf2.Md.AArch64
