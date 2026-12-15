module
public import Rind.X86_64.Sha2Table
import VerifiedGarbage.Proof.Framework.AddrArith
@[expose] public section

/-! # The buffer, stack and table reads at any iteration -/

open VG VG.X86_64 Rind.X86_64.Sha2 rind.x86_64.asm

namespace rind.x86_64.sha2asm

def blockWords {n : Nat} (a : Scalar n) (mem : Mem) (ptr : Addr) :=
  (List.range 16).map fun i => a.swap (mem.readW (atWord ptr n i) n)

def message : (p : Path) → Mem → Addr → Block p
  | .scalar256 | .ssse3 | .avx => blockWords .sha256
  | .scalar512 => blockWords .sha512

def buffer (p : Path) (ptr : Addr) (count : Nat) : Region := ⟨ptr, 16*p.bytes*count⟩

structure View (p : Path) (mem : Mem) (src : Region) (u : S) : Prop where
  input : src ∈ u.vg.rd
  block : src.Contains (u.vg.gpr .rsi) (16*p.bytes)
  same : ∀ x, src.Contains x 1 → u.vg.mem x = mem x
  separate : src.Disjoint (ring p (u.vg.gpr .rsp))
  tab : tableRegion p (u.vg.syms p.name) ∈ u.vg.rd
  keys : TableAt p u.vg.mem (u.vg.syms p.name)
  disjoint : (tableRegion p (u.vg.syms p.name)).Disjoint (ring p (u.vg.gpr .rsp))
  aligned : (u.vg.syms p.name).toNat % 16 = 0
  writable : ∀ a n, (ring p (u.vg.gpr .rsp)).Contains a n → InRegions u.vg.wr a n
  fp : (u.vg.gpr .rsp).toNat % 16 = 0
  masks : MaskRegs p u

variable {p : Path} {u : S} {mem : Mem} {src : Region} {n : Nat} {a : Scalar n}

theorem within {b : Addr} {m n : Nat} (h : src.Contains b m) (o : Nat) (ho : o+n ≤ m) :
    src.Contains (b + BitVec.ofNat 64 o) n := by
  unfold Region.Contains at *
  rw [show b + BitVec.ofNat 64 o - src.base = b - src.base + BitVec.ofNat 64 o by bv_omega,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  have := Nat.mod_le (o) (2^64)
  have := Nat.mod_le ((b-src.base).toNat + o % 2^64) (2^64)
  omega

theorem word_at (a : Scalar n) (h : src.Contains (u.vg.gpr .rsi) (16*(n/8)))
    (same : ∀ x, src.Contains x 1 → u.vg.mem x = mem x) (i : Nat) (hi : i < 16) :
    a.swap (u.vg.mem.readW (atWord (u.vg.gpr .rsi) n i) n) =
      (blockWords a mem (u.vg.gpr .rsi))[i]! := by
  have sub : src.Contains (atWord (u.vg.gpr .rsi) n i) (n/8) :=
    within h _ (by cases a <;> simp only [Nat.reduceDiv] <;> omega)
  rw [blockWords, getElem!_pos _ i (by simp [hi]), List.getElem_map, List.getElem_range]
  congr 1
  apply Mem.readW_congr
  intro j hj
  exact same _ (sub.byte (by rw [Mem.sub_ofNat_toNat _ (by have := a.width; omega)]; exact hj))

theorem scalar_data (a : Scalar n) (h : View a.path mem src u) :
    Scalar.Data a (u.vg.syms a.path.name) (blockWords a mem (u.vg.gpr .rsi)) u := by
  have size : a.path.bytes = n/8 := by cases a <;> rfl
  have sub := h.block
  rw [size] at sub
  have addr (i : Nat) (hi : i < 16) : src.Contains (atWord (u.vg.gpr .rsi) n i) (n/8) :=
    within sub _ (by cases a <;> simp only [Nat.reduceDiv] <;> omega)
  have sep := h.separate
  have dis := h.disjoint
  simp only [ring, size] at dis sep
  refine ⟨by simp [blockWords], ?_, fun i hi => ⟨_, List.mem_append_left _ h.input, addr i hi⟩,
    fun i hi => ⟨_, List.mem_append_left _ h.tab, scalar_in a _ i hi⟩,
    fun i hi => ⟨_, List.mem_append_left _ h.tab, sentinel_in a _ i hi⟩, ?_, ?_, ?_⟩
  · intro i hi
    apply h.writable
    simp only [Region.Contains, ring, size, atWord, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
    cases a <;> simp only [Nat.reduceDiv] <;> omega
  · intro m f i hi
    rw [f.readW (addr i hi) (by simpa [Scalar.region] using sep) (by have := a.width; omega)]
    exact word_at a sub h.same i hi
  · intro m f i hi
    exact scalar_word (a := a) (h.keys.keep f (by simpa [Scalar.region] using dis)) i hi
  · intro m f i hi
    exact sentinel_byte (a := a) (h.keys.keep f (by simpa [Scalar.region] using dis)) i hi

theorem vector_keys {b : Addr} (h : TableAt .scalar256 mem b) (hb : b.toNat % 16 = 0)
    (i : Fin 3) (j : Fin 4) : (keyAddr b i j).toNat % 16 = 0 ∧
      mem.readW (keyAddr b i j) 128 = pack k256 (16*i.val+4*j.val+16) := by
  have addr : keyAddr b i j = pairAddr b (4*(i.val+1)+j.val) := by
    rw [keyAddr, keyPtr, BitVec.add_assoc, ← BitVec.ofNat_add, pairAddr]
    congr 2; omega
  rw [addr, h _ (show 4*(i.val+1)+j.val < 19 by omega), pair_words,
    show 4*(4*(i.val+1)+j.val) = 16*i.val+4*j.val+16 by omega]
  exact ⟨aligned_pair hb _, rfl⟩

theorem vector_data (hp : p = .avx ∨ p = .ssse3) (h : View p mem src u) :
    VectorData p (blockWords .sha256 mem (u.vg.gpr .rsi)) u := by
  have bytes : p.bytes = 4 := by rcases hp with rfl | rfl <;> rfl
  let b := u.vg.syms p.name
  have tab : tableRegion .scalar256 b ∈ u.vg.rd := by
    rcases hp with rfl | rfl <;> exact h.tab
  have keys : TableAt .scalar256 u.vg.mem b := by rcases hp with rfl | rfl <;> exact h.keys
  have align : b.toNat % 16 = 0 := h.aligned
  have addr := h.block
  rw [bytes] at addr
  have write := h.writable
  simp only [ring, bytes] at write
  refine ⟨⟨by simp [blockWords], word_at .sha256 addr h.same, ?_, ?_, ?_, ?_, ?_⟩, h.masks,
    ⟨?_, ?_, ?_⟩, ⟨tab, ?_, fun i j => (vector_keys keys align i j).1,
    fun i j => (vector_keys keys align i j).2, ?_⟩⟩
  · intro i hi
    exact ⟨_, List.mem_append_left _ h.input, within addr _ (by omega)⟩
  · exact (keys.load tab 16 (by decide)).trans (congrArg some masks.1)
  · exact aligned_pair align 16
  · intro i hi
    exact (keys.load tab i (show i < 19 by omega)).trans (congrArg some (pair_words i))
  · intro i _
    exact aligned_pair align i
  · intro i hi
    have r := write (slot u 4 i) 4 (by
      simp only [slot, BitVec.ofInt_natCast, Region.Contains, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
      omega)
    obtain ⟨r, hr, hsub⟩ := r
    exact ⟨r, List.mem_append_right _ hr, hsub⟩
  · intro i hi
    apply write
    simp only [Region.Contains, quadAddr, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
    omega
  · intro i _
    have := h.fp
    simp only [quadAddr, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · have sep := h.disjoint
    rcases hp with rfl | rfl <;> exact sep
  · intro i
    have e : testAddr b i = Scalar.sentinel b 32 i := by
      rw [testAddr, keyPtr, Scalar.sentinel, Scalar.key]
      change b + _ + BitVec.ofNat 64 131 = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2; omega
    change u.vg.mem (testAddr b i) = _
    rw [e]
    exact sentinel_byte (a := .sha256) keys i i.isLt

theorem View.data (h : View p mem src u) : Data p (message p mem (u.vg.gpr .rsi)) u := by
  cases p with
  | scalar256 => exact scalar_data .sha256 h
  | scalar512 => exact scalar_data .sha512 h
  | ssse3 => exact vector_data (.inr rfl) h
  | avx => exact vector_data (.inl rfl) h

end rind.x86_64.sha2asm
