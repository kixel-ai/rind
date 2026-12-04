import Rind.S2nChaCha20Poly1305
import Mathlib.Tactic.Ring

namespace rind.armv7.poly1305
open rind.spec

/-- The two accumulators just after consuming a pair of message blocks.
The powers of the clamped key belonging to the pair are still outstanding. -/
def represents (r : Nat) (msg : List (BitVec 8)) (i h₀ h₁ : Nat) : Prop :=
  h₀ * r^2 + h₁ * r ≡ s2n.poly1305Acc r msg (2*i) [MOD poly1305.p]

/-- The little-endian message block with its high one bit, including a short final block. -/
def block (msg : List (BitVec 8)) (j : Nat) : Nat :=
  let b := (msg.drop (16*j)).take 16
  poly1305.leNum b + 2^(8*b.length)

private theorem acc_succ (r : Nat) (msg : List (BitVec 8)) (j : Nat) :
    s2n.poly1305Acc r msg (j+1) =
    (s2n.poly1305Acc r msg j + block msg j) * r % poly1305.p := by
  simp only [s2n.poly1305Acc, block, s2n.numOfBytelist_eq, s2n.p1305, poly1305.p, Nat.add_assoc]

theorem represents_zero (r : Nat) (msg : List (BitVec 8)) : represents r msg 0 0 0 := by
  simp [represents, s2n.poly1305Acc, Nat.ModEq]

/-- Extending the message leaves already absorbed, complete blocks unchanged. -/
private theorem acc_append (r : Nat) (msg extra : List (BitVec 8)) (n : Nat)
    (hn : 16*n ≤ msg.length) :
    s2n.poly1305Acc r (msg ++ extra) n = s2n.poly1305Acc r msg n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [acc_succ, acc_succ, ih (by omega)]
    simp only [block, List.drop_append_of_le_length (show 16*n ≤ msg.length by omega),
      List.take_append_of_le_length (show 16 ≤ (msg.drop (16*n)).length by simp; omega)]

theorem represents_append {r i h₀ h₁ : Nat} {msg : List (BitVec 8)}
    (h : represents r msg i h₀ h₁) (hn : 32*i ≤ msg.length) (extra : List (BitVec 8)) :
    represents r (msg ++ extra) i h₀ h₁ := by
  simpa only [represents, acc_append _ _ _ _ (by omega : 16*(2*i) ≤ msg.length)] using h

/-- Consuming a pair multiplies each old lane by r² before adding that lane's block. -/
theorem represents_pair {r i h₀ h₁ k₀ k₁ : Nat} {msg : List (BitVec 8)}
    (h : represents r msg i h₀ h₁)
    (hk₀ : k₀ ≡ h₀ * r^2 + block msg (2*i) [MOD poly1305.p])
    (hk₁ : k₁ ≡ h₁ * r^2 + block msg (2*i+1) [MOD poly1305.p]) :
    represents r msg (i+1) k₀ k₁ := by
  unfold represents at *
  rw [show 2*(i+1) = (2*i+1)+1 by omega, acc_succ, acc_succ]
  calc
    _ ≡ _ [MOD poly1305.p] := (hk₀.mul_right (r^2)).add (hk₁.mul_right r)
    _ = (((h₀ * r^2 + h₁ * r + block msg (2*i)) * r) + block msg (2*i+1)) * r := by ring
    _ ≡ _ [MOD poly1305.p] := (((h.add_right _).mul_right r).trans
      (Nat.mod_modEq _ _).symm |>.add_right _ |>.mul_right r).trans (Nat.mod_modEq _ _).symm

/-- The 64-byte loop fuses two pair updates with precomputed r⁴ and r². -/
theorem represents_two_pairs {r i h₀ h₁ k₀ k₁ : Nat} {msg : List (BitVec 8)}
    (h : represents r msg i h₀ h₁)
    (hk₀ : k₀ ≡ h₀*r^4 + block msg (2*i)*r^2 + block msg (2*i+2) [MOD poly1305.p])
    (hk₁ : k₁ ≡ h₁*r^4 + block msg (2*i+1)*r^2 + block msg (2*i+3) [MOD poly1305.p]) :
    represents r msg (i+2) k₀ k₁ := by
  have h' := represents_pair h (Nat.ModEq.refl _) (Nat.ModEq.refl _)
  apply represents_pair h'
  · convert hk₀ using 1; ring_nf
  · convert hk₁ using 1; ring_nf

/-- With at most 16 buffered bytes, the final multipliers are r and 1. -/
theorem finish_one {r i h₀ h₁ k₀ k₁ : Nat} {msg : List (BitVec 8)}
    (h : represents r msg i h₀ h₁)
    (hk₀ : k₀ ≡ (h₀*r^2 + block msg (2*i))*r [MOD poly1305.p])
    (hk₁ : k₁ ≡ h₁*r^2 [MOD poly1305.p]) :
    k₀ + k₁ ≡ s2n.poly1305Acc r msg (2*i+1) [MOD poly1305.p] := by
  unfold represents at h
  rw [acc_succ]
  calc
    _ ≡ _ [MOD poly1305.p] := hk₀.add hk₁
    _ = (h₀*r^2 + h₁*r + block msg (2*i))*r := by ring
    _ ≡ _ [MOD poly1305.p] := ((h.add_right _).mul_right r).trans (Nat.mod_modEq _ _).symm

/-- With two buffered blocks, the final multipliers are r² and r. -/
theorem finish_two {r i h₀ h₁ k₀ k₁ : Nat} {msg : List (BitVec 8)}
    (h : represents r msg i h₀ h₁)
    (hk₀ : k₀ ≡ (h₀*r^2 + block msg (2*i))*r^2 [MOD poly1305.p])
    (hk₁ : k₁ ≡ (h₁*r^2 + block msg (2*i+1))*r [MOD poly1305.p]) :
    k₀ + k₁ ≡ s2n.poly1305Acc r msg (2*i+2) [MOD poly1305.p] := by
  have h' := represents_pair h (Nat.ModEq.refl _) (Nat.ModEq.refl _)
  unfold represents at h'
  rw [show 2 * (i + 1) = 2 * i + 2 by omega] at h'
  exact (hk₀.add hk₁).trans h'

/-- Freezing the sum of the lanes and adding the little-endian pad gives the RFC tag. -/
theorem encode_tag (key msg : List (BitVec 8)) (a : Nat)
    (h : a ≡ s2n.poly1305Acc (poly1305.clamp (poly1305.leNum (key.take 16))) msg
      ((msg.length + 15) / 16) [MOD poly1305.p]) :
    (BitVec.ofNat 128 (a % poly1305.p + poly1305.leNum (key.drop 16))).toLEBytes =
    poly1305.mac key msg := by
  have hlt (r n : Nat) : s2n.poly1305Acc r msg n < poly1305.p := by
    cases n with
    | zero => exact (by decide : 0 < poly1305.p)
    | succ n => rw [acc_succ]; exact Nat.mod_lt _ (by decide)
  unfold Nat.ModEq at h
  rw [poly1305.mac, ← s2n.poly1305Acc_eq, h, Nat.mod_eq_of_lt (hlt _ _)]

end rind.armv7.poly1305
