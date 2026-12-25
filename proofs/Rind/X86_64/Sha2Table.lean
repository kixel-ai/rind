module
public import Rind.X86_64.Sha2Entry
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.AddrArith
@[expose] public section

/-! # The constant reads, including both loop sentinels, from the byte-checked tables -/

open VG VG.X86_64 Rind.X86_64.Sha2 rind.x86_64.asm

namespace rind.x86_64.sha2asm

def groups (p : Path) := if p = .scalar512 then 41 else 19

/-- FIPS round constants in the two-lane layout, followed by the byte-swap
and shuffle masks. The registration checks the whole table against the ELF. -/
def constants (p : Path) : List (BitVec 64) :=
  if p = .scalar512 then
    duplicate (spec.fips512.K ++ [0x0001020304050607, 0x08090a0b0c0d0e0f])
  else
    duplicate (((List.range 32).map fun i =>
      spec.sha256.K.getD (2*i+1) 0 ++ spec.sha256.K.getD (2*i) 0) ++
      [0x0405060700010203, 0x0c0d0e0f08090a0b, 0x0b0a090803020100, 0xffffffffffffffff,
       0xffffffffffffffff, 0x0b0a090803020100])

theorem constants_registered (p : Path) :
    constants p = if p = .scalar512 then table512 else table256 := by
  cases p <;> rfl

def pair (p : Path) (j : Nat) := (constants p)[4*j+1]! ++ (constants p)[4*j]!

def tableRegion (p : Path) (b : Addr) : Region := ⟨b, 32*groups p⟩

def pairAddr (b : Addr) (j : Nat) := b + BitVec.ofNat 64 (32*j)

/-- The upper 16 bytes of each 32-byte group are unused duplicates. -/
def TableAt (p : Path) (m : Mem) (b : Addr) : Prop :=
  ∀ j < groups p, m.readW (pairAddr b j) 128 = pair p j

variable {p : Path} {b : Addr} {mem m' : Mem} {n : Nat} {a : Scalar n}

theorem pair_in (j : Nat) (hj : j < groups p) : (tableRegion p b).Contains (pairAddr b j) 16 := by
  simp only [tableRegion, pairAddr, Region.Contains, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
  omega

theorem TableAt.keep {rs : List Region} (h : TableAt p mem b) (hf : VG.Frame rs mem m')
    (sep : ∀ r ∈ rs, (tableRegion p b).Disjoint r) : TableAt p m' b := by
  intro j hj
  rw [hf.readW (pair_in j hj) sep (by decide)]
  exact h j hj

theorem TableAt.load {g : State} (h : TableAt p g.mem b) (hr : tableRegion p b ∈ g.rd)
    (j : Nat) (hj : j < groups p) : g.load128 (pairAddr b j) = some (pair p j) := by
  have r : InRegions (g.rd ++ g.wr) (pairAddr b j) 16 :=
    ⟨_, List.mem_append_left _ hr, pair_in _ hj⟩
  simp only [State.load128, r, ↓reduceIte, h j hj]

theorem aligned_pair (hb : b.toNat % 16 = 0) (j : Nat) : (pairAddr b j).toNat % 16 = 0 := by
  simp only [pairAddr, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem pair_words (i : Nat) : pair .scalar256 i =
    ofDwords (k256 (4*i)) (k256 (4*i+1)) (k256 (4*i+2)) (k256 (4*i+3)) := by
  have split (x y : BitVec 64) : y ++ x = ofDwords (x.extractLsb' 0 32) (x.extractLsb' 32 32)
      (y.extractLsb' 0 32) (y.extractLsb' 32 32) := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_append, getLsbD_ofDwords, BitVec.getLsbD_extractLsb']
    split_ifs <;> first | omega | (simp (disch := omega) only [decide_eq_true, Bool.true_and]; congr 1; omega)
  unfold k256
  rw [show pair .scalar256 i = table256[4*i+1]! ++ table256[4*i]! by rfl, split]
  congr 1 <;> congr 1 <;> first | omega | (congr 1; omega)

private theorem qword_append_0 (h l : BitVec 64) : qword (h ++ l) 0 = l := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [qword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.mul_zero, Nat.zero_add,
    hi, decide_true, Bool.true_and, ite_true]

private theorem qword_append_1 (h l : BitVec 64) : qword (h ++ l) 1 = h := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [qword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.mul_one, hi, decide_true,
    Bool.true_and, show ¬ 64 + i < 64 by omega, ite_false, Nat.add_sub_cancel_left]

theorem scalar_in (a : Scalar n) (b : Addr) (i : Nat) (hi : i < 16*(a.count+1)) :
    (tableRegion a.path b).Contains (Scalar.key b n i) (n/8) := by
  cases a <;> simp only [Scalar.count, Scalar.key, tableRegion, groups, Scalar.path, reduceCtorEq,
    ↓reduceIte, Region.Contains, Offset.add_sub_cancel_left, BitVec.toNat_ofNat, Nat.reduceDiv] at * <;> omega

theorem scalar_word (h : TableAt a.path mem b) (i : Nat) (hi : i < 16*(a.count+1)) :
    mem.readW (Scalar.key b n i) n = a.k i := by
  cases a with
  | sha256 =>
    change i < 64 at hi
    have lane := readW_extract mem (pairAddr b (i/4)) (w := 128) (k := 4*(i%4)) (n := 4) (by omega)
    rw [h _ (show i/4 < 19 by omega), Scalar.path, pair_words, show 8*(4*(i%4)) = 32*(i%4) by omega,
      pairAddr, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 32*(i/4)+4*(i%4) = 32/8*i+16*(i/(128/32)) by omega] at lane
    rw [Scalar.key, ← lane]
    change dword (ofDwords (k256 (4*(i/4))) (k256 (4*(i/4)+1)) (k256 (4*(i/4)+2)) (k256 (4*(i/4)+3))) (i%4) = k256 i
    generalize hx : i%4 = d
    have hd : d < 4 := by omega
    interval_cases d <;> simp only [dword_ofDwords_0, dword_ofDwords_1,
      dword_ofDwords_2, dword_ofDwords_3] <;> congr 1 <;> omega
  | sha512 =>
    change i < 80 at hi
    have lane := readW_extract mem (pairAddr b (i/2)) (w := 128) (k := 8*(i%2)) (n := 8) (by omega)
    rw [h _ (show i/2 < 41 by omega), pairAddr, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 32*(i/2)+8*(i%2) = 64/8*i+16*(i/(128/64)) by omega] at lane
    rw [Scalar.key, ← lane]
    change (table512[4*(i/2)+1]! ++ table512[4*(i/2)]!).extractLsb' (8*(8*(i%2))) 64 = k512 i
    unfold k512
    rcases Nat.mod_two_eq_zero_or_one i with e | e <;> rw [e]
    · exact qword_append_0 _ _
    · exact qword_append_1 _ _

theorem sentinel_addr (a : Scalar n) (b : Addr) (i : Nat) :
    Scalar.sentinel b n i = pairAddr b ((16*(i+2))/(128/n)) + BitVec.ofNat 64 (n/8-1) := by
  cases a <;> unfold Scalar.sentinel Scalar.key pairAddr <;> congr 3 <;> omega

theorem sentinel_in (a : Scalar n) (b : Addr) (i : Nat) (hi : i < a.count) :
    (tableRegion a.path b).Contains (Scalar.sentinel b n i) 1 := by
  rw [sentinel_addr a]
  refine (pair_in (p := a.path) (b := b) (16*(i+2)/(128/n)) ?_).byte ?_
  · cases a <;> simp [groups, Scalar.path, Scalar.count] at hi ⊢ <;> omega
  · simp only [Offset.add_sub_cancel_left, BitVec.toNat_ofNat]; cases a <;> decide

theorem sentinel_byte (h : TableAt a.path mem b) (i : Nat) (hi : i < a.count) :
    mem (Scalar.sentinel b n i) = (a.k (32+16*i)).extractLsb' (n-8) 8 := by
  rw [sentinel_addr a]
  have byte (j k : Nat) (hj : j < groups a.path) (hk : k < 16) :
      mem (pairAddr b j + BitVec.ofNat 64 k) = (pair a.path j).extractLsb' (8*k) 8 := by
    rw [← h _ hj]; exact (Mem.extractLsb'_read mem _ hk).symm
  rw [byte _ _ (by cases a <;> change i < _ at hi <;> simp [Scalar.count] at hi <;>
    simp [groups, Scalar.path] <;> omega) (by cases a <;> decide)]
  cases a <;> simp [Scalar.count] at hi <;> interval_cases i <;> decide +kernel

end rind.x86_64.sha2asm
