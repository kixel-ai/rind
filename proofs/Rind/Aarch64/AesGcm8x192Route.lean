module
public import Rind.Aarch64.AesGcm8x192TailOps
public import Rind.Aarch64.ChaCha20Poly1305Hash
@[expose] public section

open VG VG.AArch64 Rind.AArch64 rind.aarch64.asm
open rind.aarch64.chacha20poly1305asm (Small sflags_flagsAdd toInt_ofNat_small)

namespace rind.aarch64.gcm8x192

/-!
# Selecting one of the eight tail paths

Each comparison is of byte counts up to 128. Simplify the test before
executing either branch, and the first block of each sequence before
symbolically running the rest with the state it leaves.
-/

def chain (enc : Bool) : Prog I :=
  .seq (.block (if enc then AesGcm8x192.encTail else AesGcm8x192.decTail))
    (if enc then AesGcm8x192.encChain else AesGcm8x192.decChain)

def nextPath (o : Option (S × List Leak)) (p : Prog I) : Option (S × List Leak) :=
  o.bind fun a => (path p a.1).map fun b => (b.1, a.2 ++ b.2)

@[congr] theorem nextPath_congr {o o' : Option (S × List Leak)} (h : o = o') (p : Prog I) :
    nextPath o p = nextPath o' p := h ▸ rfl

theorem nextPath_some (s : S) (t : List Leak) (p : Prog I) :
    nextPath (some (s, t)) p = (path p s).map fun b => (b.1, t ++ b.2) := rfl

theorem path_seq (p q : Prog I) (s : S) : path (.seq p q) s = nextPath (path p s) q := by
  rw [path]; rfl

theorem path_block (is : List Ins) (s : S) : path (.block is) s = execAcc (some s) [] is := by
  rw [path, execBlock_acc]

theorem path_gt (p q : Prog I) (s : S) :
    path (.ite (.flags .gt) p q) s =
      (path (if CondCode.gt.holds s.vg then p else q) s).map
        fun a => (a.1, .branch (CondCode.gt.holds s.vg) :: a.2) := by
  rw [path]
  change (if CondCode.gt.holds s.vg then path p s else path q s).map _ = _
  split <;> rfl

theorem gt_setV (s : VG.AArch64.State) (r : VReg) (v : BitVec 128) :
    CondCode.gt.holds (s.setV r v) = CondCode.gt.holds s := rfl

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
