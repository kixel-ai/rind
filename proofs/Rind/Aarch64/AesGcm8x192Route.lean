module
public import Rind.Aarch64.AesGcm8x192TailOps
public import Rind.Aarch64.ChaCha20Poly1305Hash
@[expose] public section

open VG VG.AArch64 Rind.AArch64 rind.aarch64.asm
open rind.aarch64.chacha20poly1305asm (Small sflags_flagsAdd toInt_ofNat_small)

namespace rind.aarch64.gcm8x192

/-!
# The tail's length tests

Each comparison is of byte counts below 2^62, so `gt` is the unsigned order.
-/

theorem gt_cmp (s : VG.AArch64.State) (n k : Nat) (hn : n < 2 ^ 62) (hk : k < 2 ^ 62) :
    CondCode.gt.holds (s.flagsAdd (BitVec.ofNat 64 n) (~~~(BitVec.ofNat 64 k)) true) = decide (k < n) := by
  have small (i : Nat) (hi : i < 2 ^ 62) : Small (BitVec.ofNat 64 i).toInt := by
    rw [toInt_ofNat_small _ hi]; constructor <;> omega
  rw [(sflags_flagsAdd _ _ _ (small n hn) (small k hk)).gt, toInt_ofNat_small _ hn, toInt_ofNat_small _ hk,
      decide_eq_decide]
  omega

/-- LDR widens the post-index immediate and ST1 uses the explicit offset. -/
theorem post_16 : (16 : BitVec 8).setWidth 64 = BitVec.ofNat 64 16 := rfl

end rind.aarch64.gcm8x192
