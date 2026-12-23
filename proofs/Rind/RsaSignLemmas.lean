module
public import Rind.RsaLemmas
@[expose] public section
open Aeneas Aeneas.Std rind.spec

namespace rind.spec.rsa

theorem os2ip_append (A B : List Byte) : os2ip (A ++ B) = os2ip A * 256 ^ B.length + os2ip B := by
  unfold os2ip
  rw [List.foldl_append]
  generalize hA : A.foldl (fun x b => 256 * x + b.toNat) 0 = a
  clear hA
  induction B generalizing a with
  | nil => simp
  | cons b B ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, ih (256 * 0 + b.toNat)]
    ring

theorem os2ip_lt (A : List Byte) : os2ip A < 256 ^ A.length := by
  induction A using List.reverseRecOn with
  | nil => simp [os2ip]
  | append_singleton A b ih =>
    rw [os2ip_append, List.length_append, List.length_singleton, pow_one, pow_succ]
    have hb : os2ip [b] = b.toNat := by simp [os2ip]
    have := b.isLt
    rw [hb]
    have h8 : (2 : Nat) ^ 8 = 256 := by norm_num
    rw [h8] at this
    nlinarith

/-- A number is at least `2^(size - 1)`, its top bit. -/
theorem two_pow_size_le (n : Nat) (h : 0 < n) : 2 ^ (n.size - 1) ≤ n := by
  by_contra hc
  have := (Nat.size_le).mpr (show n < 2 ^ (n.size - 1) by omega)
  have : 0 < n.size := Nat.size_pos.mpr h
  omega

/-- EMSA-PKCS1-v1_5's encoding, which starts with a zero octet, has a
representative below `n`. -/
theorem emsaPkcs1v15Encode_lt (H : List Byte → List Byte) (di M : List Byte) (n : Nat) (hn : 0 < n)
    (EM : List Byte) (h : emsaPkcs1v15Encode H di M (octetLen n) = some EM) : os2ip EM < n := by
  unfold emsaPkcs1v15Encode at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hk
    cases h
    set T := di ++ H M
    rw [show ([0x00, 0x01] : List Byte) = [0x00] ++ [0x01] from rfl, List.append_assoc, List.append_assoc,
      List.append_assoc, os2ip_append]
    simp only [show os2ip [0x00] = 0 by rfl, zero_mul, zero_add]
    have hl : ([0x01] ++ (List.replicate (octetLen n - T.length - 3) 0xff ++ ([0x00] ++ T))).length =
        octetLen n - 1 := by
      simp only [List.length_append, List.length_singleton, List.length_replicate]; omega
    calc _ < 256 ^ ([0x01] ++ (List.replicate (octetLen n - T.length - 3) 0xff ++ ([0x00] ++ T))).length :=
          os2ip_lt _
      _ = 2 ^ (8 * (octetLen n - 1)) := by rw [hl, pow_mul]; norm_num
      _ ≤ 2 ^ (n.size - 1) := Nat.pow_le_pow_right (by norm_num) (by unfold octetLen; omega)
      _ ≤ n := two_pow_size_le n hn

theorem mgf1_length (H : List Byte → List Byte) (hLen : Nat) (hL : 0 < hLen)
    (hH : ∀ m, (H m).length = hLen) (seed : List Byte) (n : Nat) : (mgf1 H hLen seed n).length = n := by
  unfold mgf1
  rw [rind.exec.bytesBE_eq, List.length_take, List.length_flatMap]
  have : (List.map (fun a => (H (seed ++ (BitVec.ofNat 32 a).toBEBytes)).length)
      (List.range ((n + hLen - 1) / hLen))) = List.replicate ((n + hLen - 1) / hLen) hLen := by
    apply List.ext_getElem <;> simp [hH]
  rw [this, List.sum_replicate, smul_eq_mul]
  apply min_eq_left
  have h1 := Nat.div_add_mod (n + hLen - 1) hLen
  have h2 := Nat.mod_lt (n + hLen - 1) hL
  rw [Nat.mul_comm] at h1
  omega

/-- EMSA-PSS's encoding is `emLen` octets whose representative is below
`2^emBits`, as its leftmost `8 emLen - emBits` bits are zero. -/
theorem emsaPssEncode_lt (H : List Byte → List Byte) (hLen : Nat) (hL : 0 < hLen)
    (hH : ∀ m, (H m).length = hLen) (M salt : List Byte) (emBits : Nat) (EM : List Byte)
    (h : emsaPssEncode H hLen M salt emBits = some EM) :
    EM.length = (emBits + 7) / 8 ∧ os2ip EM < 2 ^ emBits := by
  unfold emsaPssEncode at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hk
    cases h
    set emLen := (emBits + 7) / 8
    set DB := List.replicate (emLen - salt.length - hLen - 2) (0x00 : Byte) ++ [0x01] ++ salt
    set H' := H (List.replicate 8 0x00 ++ H M ++ salt)
    set t := 8 * emLen - emBits
    have hDB : DB.length = emLen - hLen - 1 := by
      simp only [DB, List.length_append, List.length_replicate, List.length_singleton]; omega
    have hX : (List.zipWith (· ^^^ ·) DB (mgf1 H hLen H' (emLen - hLen - 1))).length = emLen - hLen - 1 := by
      rw [List.length_zipWith, hDB, mgf1_length H hLen hL hH]; simp
    obtain ⟨x, xs, hxs⟩ : ∃ x xs, List.zipWith (· ^^^ ·) DB (mgf1 H hLen H' (emLen - hLen - 1)) = x :: xs := by
      cases hc : List.zipWith (· ^^^ ·) DB (mgf1 H hLen H' (emLen - hLen - 1)) with
      | nil => rw [hc] at hX; simp at hX; omega
      | cons x xs => exact ⟨x, xs, rfl⟩
    rw [hxs] at hX ⊢
    simp only [List.modifyHead_cons, List.cons_append]
    have hH'l : H'.length = hLen := hH _
    have hlen : (xs ++ H' ++ [0xbc]).length = emLen - 1 := by
      simp only [List.length_append, List.length_singleton, hH'l]; simp at hX; omega
    refine ⟨by simp only [List.length_cons, hlen]; omega, ?_⟩
    rw [show (x &&& BitVec.ofNat 8 (2 ^ (8 - t) - 1)) :: (xs ++ H' ++ [0xbc]) =
      [x &&& BitVec.ofNat 8 (2 ^ (8 - t) - 1)] ++ (xs ++ H' ++ [0xbc]) from rfl, os2ip_append, hlen]
    have hb : os2ip [x &&& BitVec.ofNat 8 (2 ^ (8 - t) - 1)] < 2 ^ (8 - t) := by
      simp only [os2ip, List.foldl_cons, List.foldl_nil, mul_zero, zero_add, BitVec.toNat_and,
        BitVec.toNat_ofNat]
      have ht : t ≤ 7 := by omega
      have h1 : (2 ^ (8 - t) - 1) % 2 ^ 8 = 2 ^ (8 - t) - 1 := by
        apply Nat.mod_eq_of_lt
        have : 2 ^ (8 - t) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 0 < 2 ^ (8 - t) := by positivity
        omega
      rw [h1]
      have := Nat.and_le_right (n := x.toNat) (m := 2 ^ (8 - t) - 1)
      have : 0 < 2 ^ (8 - t) := by positivity
      omega
    have hr := os2ip_lt (xs ++ H' ++ [0xbc])
    rw [hlen] at hr
    have hpow : (2 : Nat) ^ emBits = 2 ^ (8 - t) * 256 ^ (emLen - 1) := by
      rw [show (256 : Nat) = 2 ^ 8 by norm_num, ← pow_mul, ← pow_add]
      congr 1
      omega
    rw [hpow]
    have h1 : os2ip [x &&& BitVec.ofNat 8 (2 ^ (8 - t) - 1)] + 1 ≤ 2 ^ (8 - t) := hb
    calc _ < os2ip [x &&& BitVec.ofNat 8 (2 ^ (8 - t) - 1)] * 256 ^ (emLen - 1) + 256 ^ (emLen - 1) := by omega
      _ = (os2ip [x &&& BitVec.ofNat 8 (2 ^ (8 - t) - 1)] + 1) * 256 ^ (emLen - 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h1

end rind.spec.rsa
