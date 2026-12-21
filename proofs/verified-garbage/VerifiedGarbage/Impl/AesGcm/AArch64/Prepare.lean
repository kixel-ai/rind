module

public import VerifiedGarbage.Impl.AesGcm.AArch64.Fn
public import VerifiedGarbage.Impl.Gcm.AArch64.Fn
public import VerifiedGarbage.Impl.AesGcm.AArch64.Contiguous.Prepared
public import VerifiedGarbage.Impl.StackScratch.AArch64Ptr

/-!
# AES-GCM on AArch64: `vg_aes_gcm_prepare`

The prepared key context (`Spec.Gcm.Prepared`, AArch64's layout
`Layout.narrow`, 392 bytes) of a key context of `vg_aes_gcm_init`: its count,
8, at byte 384, and the first 8 prepared powers of its hash subkey at byte
256, all that the AArch64 functions on it read (their loops hash 8 blocks at
a time). `head` stores the count and
points `x1` at byte 256; the code that writes the powers of
`vg_aes_gcm_store_powers` (`storePowers`, or `keyPowers` with PMULL) then
runs as that function, on the context in `x0` and the powers' place in `x1`.
The count is stored first, since that code may overwrite `x0`.
-/

@[expose] public section

namespace VG.Impl.AesGcm.AArch64.Prepare

open VG.AArch64

/-- `mov x9, #8; str x9, [x0, #384]; add x1, x0, #256`. -/
def head : List Instr := [.movz .x .x9 8 0, .str .x .x9 .x0 384, .addImm .x .x1 .x0 256]

/-- `vg_aes_gcm_prepare`, writing the powers with `keyPowers`, code of
`vg_aes_gcm_store_powers`. -/
def prepare (keyPowers : Prog isa) : Prog isa := .seq (.block head) keyPowers

/-- `vg_aes_gcm_prepare` in the baseline ISA. -/
def prepareBase : Prog isa := prepare Fn.storePowers

/-- `vg_aes_gcm_prepare` with PMULL. -/
def prepareAes : Prog isa := prepare Impl.Gcm.AArch64.Fn.keyPowers

/-! ## The functions on the prepared key context

Each is the function with the powers, passed the powers at byte 256 of the
context (`withPtrArg`), after its other stack arguments: two for `open`
(the tag and its length), four for `open_to` (the destination, its length,
the tag and its length) and two for `seal_contiguous` (the length and the
tag). -/

/-- `vg_aes_gcm_open_prepared`, calling `w`. -/
def openPrepared (v : Calls) (w : AesGcm.AArch64.Fn) : Prog isa :=
  Impl.StackScratch.AArch64.withPtrArg 32 2 .x0 256 (Fn.openWithPowers v w)

/-- `vg_aes_gcm_open_to_prepared`, calling `w`. -/
def openToPrepared (v : Calls) (w : AesGcm.AArch64.Fn) : Prog isa :=
  Impl.StackScratch.AArch64.withPtrArg 48 4 .x0 256 (Fn.openToWithPowers v w)

/-- `vg_aes_gcm_open_prepared` of implementations without code that reads
the powers. -/
def openPreparedBase (v : Calls) : Prog isa :=
  Impl.StackScratch.AArch64.withPtrArg 32 2 .x0 256 (Fn.openWithPowersBase v)

/-- `vg_aes_gcm_open_to_prepared` of those implementations. -/
def openToPreparedBase (v : Calls) : Prog isa :=
  Impl.StackScratch.AArch64.withPtrArg 48 4 .x0 256 (Fn.openToWithPowersBase v)

/-- `vg_aes_gcm_seal_contiguous_prepared`, calling `gh`. -/
def sealContiguousPrepared (v : Calls) (gh : AesGcm.AArch64.Fn) : Prog isa :=
  Impl.StackScratch.AArch64.withPtrArg 32 2 .x0 256 (Contiguous.select v gh)

end VG.Impl.AesGcm.AArch64.Prepare
