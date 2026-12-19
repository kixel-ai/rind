module

public import VerifiedGarbage.Impl.AesGcm.AArch64.SealGather
public import VerifiedGarbage.Impl.AesGcm.AArch64.Prepare
public import VerifiedGarbage.Impl.AesGcm.AArch64.DirectGather

/-!
# AES-GCM on AArch64: `vg_aes_gcm_seal_gather_prepared`

`vg_aes_gcm_seal_gather_prepared(ctx = x0, rounds = x1, nonce = x2,
nonce_len = x3, aad = x4, aad_len = x5, src = x6, src_count = x7,
dst = [sp], len = [sp + 8], tag = [sp + 16])`, on the prepared key context
(`Layout.narrow`). A record of fewer than 1024 bytes is copied, slice by
slice, to `dst` (`SealGather.gather`), and sealed there in place by a call of
`vg_aes_gcm_seal_contiguous_prepared(ctx, rounds, nonce, nonce_len, aad,
aad_len, dst, dst, len, tag)`, which reads the powers the context holds. A
longer one is sealed from the slices directly (`DirectGather.longSeal`),
which reads only the first 256 bytes of the context: there the copy would
cost more than the powers save.

The copy's frame of 32 bytes holds the call's stack arguments, `len` at
`sp` and `tag` at `sp + 8`, and our return address, which the call (`bl`)
overwrites in `x30`, at `sp + 16`; our stack arguments are then at
`sp + 32` … `sp + 48`. The copy leaves bytes of the plaintext in `v0` and
`x14`; those and the other registers the entry and the copy write are cleared
before the call (`wipe`).
-/

@[expose] public section

namespace VG.Impl.AesGcm.AArch64.GatherCopy

open VG.AArch64

/-- The frame's stack arguments `len` and `tag` and our return address, and
`dst` in `x11`. -/
def entry : List Instr :=
  [.addSp .x16 0, .str .x .x30 .x16 16, .ldrSp .x17 40, .str .x .x17 .x16 0,
    .ldrSp .x17 48, .str .x .x17 .x16 8, .ldrSp .x11 32]

/-- The registers the entry and the copy write, cleared: `v0` and `x14` may
hold bytes of the plaintext, and the others are cleared too, so that the call
finds every register but its arguments as the caller left it or zero. -/
def wipe : List Instr :=
  [.vop (.movi0 .v0), .movz .x .x11 0 0, .movz .x .x12 0 0, .movz .x .x13 0 0, .movz .x .x14 0 0,
    .movz .x .x15 0 0, .movz .x .x16 0 0, .movz .x .x17 0 0]

/-- `dst` as the call's `src` and `dst`. -/
def callArgs : List Instr := [.ldrSp .x6 32, .addImm .x .x7 .x6 0]

/-- The copy, then the call of `f`, an implementation of
`vg_aes_gcm_seal_contiguous_prepared`, in place. -/
def copySeal (f : Fn) : Prog isa :=
  .frame (.alloc 32)
    (.seq (.block entry)
    (.seq SealGather.gather
    (.seq (.block (wipe ++ callArgs))
    (.seq (.call f.name f.code)
      (.block [.ldrSp .x30 16])))))
    (.free 32)

/-- `vg_aes_gcm_seal_contiguous_prepared` of the implementations `v`, calling
`gh`, as emitted. -/
def contiguous (v : Calls) (gh : Fn) : Fn :=
  ⟨"vg_aes_gcm_seal_contiguous_prepared" ++ v.suffix, Prepare.sealContiguousPrepared v gh⟩

/-- `x9 = len / 1024`: zero for the records the copy takes. -/
def guard : List Instr := [.ldrSp .x9 8, .lsr .x .x9 .x9 10]

/-- `vg_aes_gcm_seal_gather_prepared`. -/
def sealGatherPrepared (v : Calls) (gh : Fn) : Prog isa :=
  .seq (.block guard) (Code.iteCold (.nonzero .x .x9) (DirectGather.longSeal v) (copySeal (contiguous v gh)))

end VG.Impl.AesGcm.AArch64.GatherCopy
