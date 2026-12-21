module

public import VerifiedGarbage.Impl.Ecdh.AArch64.WithMul
public import VerifiedGarbage.Impl.Ecdsa.P384.AArch64.Cfg
public import VerifiedGarbage.Impl.P384.AArch64.Window
public import VerifiedGarbage.Impl.Scrub.AArch64.Scrub

/-! # ECDH over P-384 on AArch64

`[k]P` by `Impl/P384/AArch64/Window.lean`, whose area is the second half of the
working space: the table's sixteen sums, one inversion for their affine coordinates,
and the main loop, which takes the scalar's odd digits. An invalid scalar
executes as any other, and the final range check rejects it.
-/

@[expose] public section

namespace VG.Impl.Ecdh.AArch64.P384Window

open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Weierstrass.AArch64 VG.Impl.Ecdh.AArch64
open VG.Impl.Fe58.AArch64.Area (near)

/-- Slot `n` of the area. -/
def at_ (n : Nat) : Nat := 4096 + 48 * n

/-- The table's sums, of entries 0 to `w`, and the inverse of the last one's `Z` in slot 12. -/
def tableW (w : Nat) (c : Cfg) : Prog isa :=
  .seq (.block (copy 6 (at_ 13) (c.sl ONEP) ++ copy 6 (at_ 14) (c.sl PX) ++ copy 6 (at_ 15) (c.sl PY))) <|
  .seq (near (P384.AArch64.tfwdW w)) <|
  .seq (.block (copy 6 (c.sl RZ) (at_ 12))) <|
  .seq c.pPow (.block (copy 6 (at_ 12) (c.sl ACC)))

/-- The table of eight entries. -/
def table (c : Cfg) : Prog isa := tableW 7 c

/-- `[k]P` up to its sign: its affine `x` is `RX / RZ`. -/
def multiply (c : Cfg) : Prog isa :=
  .seq (tableW 15 c) <|
  .seq (.block (copy 6 (at_ 10) (c.sl K) ++ copy 6 (at_ 11) (c.sl MN))) <|
  .seq (near (.seq (P384.AArch64.tbackW 15) P384.AArch64.mult)) <|
  .block (copy 6 (c.sl RX) (at_ 0) ++ copy 6 (c.sl RZ) (at_ 1))

end VG.Impl.Ecdh.AArch64.P384Window

namespace VG.Impl.Ecdh.AArch64

open VG.AArch64

/-- `vg_ecdh_p384`. -/
def exchangeP384 : Prog isa := Cfg.exchangeWith Impl.Ecdsa.AArch64.p384 (P384Window.multiply Impl.Ecdsa.AArch64.p384)

end VG.Impl.Ecdh.AArch64

namespace VG.Impl.Ecdh.AArch64.Fn

/-- ECDH over P-384 as emitted: its code, then the registers it writes
that the calling convention does not preserve cleared, but the 32 bits of its
result (`Impl.Scrub.AArch64.scrubAll`; it uses no stack), so that it returns
without secret residue. -/
def exchangeP384 : Prog VG.AArch64.isa :=
  VG.Impl.Scrub.AArch64.scrubAll 0 32
    ⟨[.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17],
     [.v0, .v1, .v2, .v3, .v4, .v5, .v16, .v17, .v18, .v19, .v20, .v24, .v28, .v29, .v30, .v31],
     []⟩
    VG.Impl.Ecdh.AArch64.exchangeP384

end VG.Impl.Ecdh.AArch64.Fn
