module
public import Rind.Asm
public import Rind.Poly1305Limbs
@[expose] public section

open VG rind.asm rind.spec.poly1305
open VG.Spec.Poly1305 (bytesAt)

/-! Byte stores and the output prefix shared by both ChaCha20-Poly1305 assembly backends. -/

namespace rind.chacha20poly1305mem

theorem toLEBytes_length' {n : Nat} (v : BitVec (8 * n)) : v.toLEBytes.length = n := by
  rw [BitVec.toLEBytes_length]; omega

/-- Byte `i` of a value's little-endian bytes. -/
theorem getElem_toLEBytes' {n : Nat} (v : BitVec (8 * n)) (i : Nat) (hi : i < v.toLEBytes.length) :
    v.toLEBytes[i] = v.extractLsb' (8 * i) 8 := by
  have hl := toLEBytes_length' v
  apply BitVec.eq_of_getElem_eq
  intro k hk
  rw [BitVec.getElem_toLEBytes_eq_getElem _ _ _ hi hk (by omega), BitVec.getElem_extractLsb',
    BitVec.getLsbD_eq_getElem (by omega)]

theorem toLEBytes_byte (b : BitVec 8) : b.toLEBytes = [b] :=
  bytes_ext (by simp) (by rw [leNum_toLEBytes]; simp [leNum, Nat.ofDigits_cons, Nat.ofDigits_nil])

theorem leNum_take_mod (l : List (BitVec 8)) (k : Nat) (hk : k ≤ l.length) :
    leNum (l.take k) = leNum l % 256 ^ k := by
  have hlt := leNum_lt (l.take k)
  rw [List.length_take, Nat.min_eq_left hk] at hlt
  conv_rhs => rw [← List.take_append_drop k l]
  rw [leNum_append, List.length_take, Nat.min_eq_left hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

theorem inRegions_rw {rd wr : List Region} {a : Addr} {n : Nat} (h : InRegions wr a n) :
    InRegions (rd ++ wr) a n := by
  obtain ⟨r, hr, hc⟩ := h
  exact ⟨r, List.mem_append_right _ hr, hc⟩

theorem toNat_sub_add (x b : Addr) (L : Nat) (hL : L < 2 ^ 64) :
    (x - (b + BitVec.ofNat 64 L)).toNat =
      if L ≤ (x - b).toNat then (x - b).toNat - L else (x - b).toNat + 2 ^ 64 - L := by
  split <;> bv_omega

/-- `M` holds `out` from `buf` on, and what `Mb` held elsewhere. -/
def MemOut (M Mb : Mem) (buf : Addr) (out : List (BitVec 8)) : Prop :=
  ∀ x, M x = out[(x - buf).toNat]?.getD (Mb x)

/-- A store just past `out` extends it. -/
theorem memOut_write {M Mb : Mem} {buf : Addr} {out : List (BitVec 8)} (h : MemOut M Mb buf out) (L n : Nat)
    (hL : out.length = L) (v : BitVec (8 * n)) (hl : L + n < 2 ^ 64) :
    MemOut (M.write (buf + BitVec.ofNat 64 L) n v) Mb buf (out ++ v.toLEBytes) := by
  intro x
  have hx := (x - buf).isLt
  have e := toNat_sub_add x buf L (by omega)
  have hv := toLEBytes_length' v
  simp only [Mem.write]
  by_cases h1 : (x - buf).toNat < L
  · have c : ¬ (x - (buf + BitVec.ofNat 64 L)).toNat < n := by rw [e, ite_eq_right (by omega)]; omega
    rw [ite_eq_right c, h x, List.getElem?_append_left (by omega)]
  · have e' : (x - (buf + BitVec.ofNat 64 L)).toNat = (x - buf).toNat - L := by
      rw [e, ite_eq_left (by omega)]
    by_cases h2 : (x - buf).toNat < L + n
    · rw [ite_eq_left (by omega), e', List.getElem?_append_right (by omega),
        List.getElem?_eq_getElem (by rw [hv]; omega), Option.getD_some, getElem_toLEBytes', hL]
    · rw [ite_eq_right (by omega), h x, List.getElem?_eq_none (by omega),
        List.getElem?_eq_none (by simp only [List.length_append, hv]; omega)]

/-- `M` holds what `Mb` did at the `n` bytes from `a`. -/
def Agree (M Mb : Mem) (a : Addr) (n : Nat) : Prop :=
  ∀ k < n, M (a + BitVec.ofNat 64 k) = Mb (a + BitVec.ofNat 64 k)

theorem bytesAt_agree {M Mb : Mem} {a : Addr} {n : Nat} (h : Agree M Mb a n) :
    bytesAt M a n = bytesAt Mb a n := by
  simp only [bytesAt]
  exact List.map_congr_left fun k hk => h k (List.mem_range.1 hk)

/-- Memory past the output is as it was. -/
theorem MemOut.agree {M Mb : Mem} {buf : Addr} {out : List (BitVec 8)} (h : MemOut M Mb buf out) (a : Addr)
    (n : Nat) (ha : ∀ k < n, out.length ≤ (a + BitVec.ofNat 64 k - buf).toNat) : Agree M Mb a n :=
  fun k hk => by rw [h, List.getElem?_eq_none (ha k hk), Option.getD_none]

/-- The output's bytes, read back. -/
theorem MemOut.bytes {M Mb : Mem} {buf : Addr} {out : List (BitVec 8)} (h : MemOut M Mb buf out) (i n : Nat)
    (hi : i + n ≤ out.length) (hl : out.length < 2 ^ 64) :
    bytesAt M (buf + BitVec.ofNat 64 i) n = (out.drop i).take n := by
  apply List.ext_getElem
  · simp only [bytesAt_length, List.length_take, List.length_drop]; omega
  · intro k h1 h2
    have hk : k < n := by rw [bytesAt_length] at h1; exact h1
    simp only [bytesAt, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    rw [h, BitVec.add_assoc, ← BitVec.ofNat_add, add_sub_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      List.getElem?_eq_getElem (by omega), Option.getD_some]

end rind.chacha20poly1305mem
