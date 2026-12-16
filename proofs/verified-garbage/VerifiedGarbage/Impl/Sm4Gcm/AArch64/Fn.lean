module

public import VerifiedGarbage.Impl.Sm4Gcm.AArch64
public import VerifiedGarbage.Impl.AesGcm.AArch64.Fn
public import VerifiedGarbage.Impl.StackScratch.AArch64
public import VerifiedGarbage.Impl.Scrub.AArch64.Scrub
public import VerifiedGarbage.Impl.Sha3.AArch64.EntryS
public import VerifiedGarbage.Impl.Scrub.AArch64.Writes

/-!
# SM4-GCM on AArch64: the functions as emitted

Each function is its code in a frame that holds its working space, then its
cleanup (`Impl.Scrub.AArch64.scrubAll`): the registers it writes that the
calling convention does not preserve are cleared, and the stack it uses is
zeroed, so that it returns without secret residue
(`Proof/AesGcm/AArch64/GhashImpls.lean`).

The functions are generic over the implementations they call (`Calls`): of
`vg_ghash`, of `vg_sm4_ctr32` and of `vg_sm4_expand_key`. The last two keep
their working space in frames of their own, below the functions': the cleanup
zeroes those too (`Calls.stack`). It clears the registers AES-GCM's does
(`Impl.AesGcm.AArch64.Fn.own`).

`seal` and the stream functions are the same code for every implementation of
`vg_ghash` and of `vg_sm4_ctr32`: each calls a function of its own with the
addresses of both in its frame (`Impl.Sha3.AArch64.entryS`), which calls them by those
addresses (`Callees.byAddr`). `open`, which has a stack argument, calls a function of its own,
named for the suffix of the implementation of `vg_sm4_ctr32` (`csfx`), with the address of the
implementation of `vg_ghash` in `d8` (`entryDS`), which calls it by that address (`Code.viaDAt`).

`vg_sm4_gcm_stream_init` and `vg_sm4_gcm_stream_aad` call no cipher: they are
AES-GCM's (`Impl.AesGcm.AArch64.Fn.streamInit`, `streamAad`).
-/

@[expose] public section

namespace VG.Impl.Sm4Gcm.AArch64

open VG.AArch64
open VG.Impl.Scrub.AArch64 (scrubAll scrubAllC Clear.of)
open VG.Impl.StackScratch.AArch64 (withStackScratch withStackArgScratch)
open VG.Impl.AesGcm.AArch64.Fn (own)
open VG.Impl.Sha3.AArch64 (entryS entryDS clearDL)

/-- What the functions of a variant of SM4-GCM call. -/
structure Calls where
  /-- The implementations of `vg_ghash`, `vg_sm4_ctr32` and
  `vg_sm4_expand_key`. -/
  callees : Callees
  /-- The bytes of stack below the functions' frames that the implementations
  of `vg_sm4_ctr32` and `vg_sm4_expand_key` use. -/
  stack : Nat

namespace Fn

/-- The function named `core`, whose code is `F`, which calls the implementations of `vg_ghash` and
`vg_sm4_ctr32` of `v` by their addresses, above the `d` bytes of `F`'s own frame (`Callees.byAddr`),
called by `entryS` with those addresses in its frame, then the cleanup over `W` bytes of stack and
the callees', for a result of `rb` bits. -/
def viaS (v : Calls) (W : Nat) (core : String) (rb d : Nat) (F : Callees → Prog isa) : Prog isa :=
  let e := entryS [v.callees.gh.name, v.callees.ctr.name] [] core (F (v.callees.byAddr d))
  scrubAllC (v.stack + W) rb (Clear.of e) e

/-- The function named `core`, whose code is `F`, which calls the
implementation of `vg_ghash` of `v` by the address in `d8`, and has `k` stack
words: called with that address there (`entryDS`), then the cleanup. -/
def viaD8S (v : Calls) (W : Nat) (core : String) (rb k : Nat) (F : Prog isa) : Prog isa :=
  scrubAll (v.stack + W) rb (clearDL [(v.callees.gh.name, .v8)])
    (entryDS [(v.callees.gh.name, .v8)] core k (Impl.Sha3.AArch64.Code.viaDAt [(v.callees.gh.name, .v8)] F))

/-- `vg_sm4_gcm_init`. -/
def init (v : Calls) : Prog isa :=
  scrubAll (v.stack + 768) 0 own (withStackScratch 768 .x2 (Sm4Gcm.AArch64.init v.callees))

/-- `vg_sm4_gcm_seal`: its working space after a copy of its stack argument. -/
def «seal» (v : Calls) : Prog isa :=
  viaS v 816 "vg_sm4_gcm_seal_core" 0 784 fun c => withStackArgScratch 784 0 (Sm4Gcm.AArch64.«seal» c)

/-- `vg_sm4_gcm_open`, which returns 32 bits: its one stack argument copied
by `entryDS`, then by `withStackArgScratch`. -/
def «open» (v : Calls) (csfx : String) : Prog isa :=
  viaD8S v 816 ("vg_sm4_gcm_open_core" ++ csfx) 32 1 (withStackArgScratch 784 1 (Sm4Gcm.AArch64.«open» v.callees))

/-- `vg_sm4_gcm_stream_encrypt`. -/
def streamEncrypt (v : Calls) : Prog isa :=
  viaS v 800 "vg_sm4_gcm_stream_encrypt_core" 0 768 fun c =>
    withStackScratch 768 .x6 (Sm4Gcm.AArch64.streamEncrypt c)

/-- `vg_sm4_gcm_stream_decrypt`. -/
def streamDecrypt (v : Calls) : Prog isa :=
  viaS v 800 "vg_sm4_gcm_stream_decrypt_core" 0 768 fun c =>
    withStackScratch 768 .x6 (Sm4Gcm.AArch64.streamDecrypt c)

/-- `vg_sm4_gcm_stream_finish`. -/
def streamFinish (v : Calls) : Prog isa :=
  viaS v 800 "vg_sm4_gcm_stream_finish_core" 0 768 fun c =>
    withStackScratch 768 .x5 (Sm4Gcm.AArch64.streamFinish c)

/-- `vg_sm4_gcm_stream_verify`, which returns 32 bits. -/
def streamVerify (v : Calls) : Prog isa :=
  viaS v 800 "vg_sm4_gcm_stream_verify_core" 32 768 fun c =>
    withStackScratch 768 .x6 (Sm4Gcm.AArch64.streamVerify c)

end Fn

end VG.Impl.Sm4Gcm.AArch64
