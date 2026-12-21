module
public import Rind.X86_64.SlhDsa.Kernels
public import Rind.Keccak
public import Rind.ValeBytes
@[expose] public section
open Aeneas Aeneas.Std Result rind.simd rind.spec rind.vale rind.x86_64.slhdsa

/-!
# SLH-DSA's four-way SHAKE256 vectors

`low::x86_64::sha3_keccak4x_avx2` hashes four one-block inputs at once, each
vector holding one lane of all four states: element `i` of vector `k` is lane
`k` of state `i`. AVX2 runs the rounds in assembly, which
`Rind.X86_64.KeccakPermuteProof` proves. With AVX-512 VL they are XKCP's
`KeccakP1600times4_PermuteAll_24rounds` in intrinsics, which carry θ's column
parities from one round to the next: `round_vl_eq` proves a round of the
vectors is `keccakRound` on each state's lanes, and its parities the parities
of the result, by unfolding both, over `Rind.X86_64.Simd`'s models of the
intrinsics.
-/

namespace rind.x86_64.keccak4x

/-! ## Vectors of four 64-bit elements -/

/-- A vector from its four 64-bit elements, element 0 lowest. -/
local notation "Q" => ofLanes64x4

theorem getLsbD_Q (f : Nat → BitVec 64) (k : Nat) :
    (Q f).getLsbD k = (decide (k < 256) && (f (k / 64)).getLsbD (k % 64)) := by
  by_cases hk : k < 256
  · simp only [ofLanes64x4, BitVec.getLsbD_append]
    split_ifs <;>
    first
    | rw [show k / 64 = 0 by omega, show k % 64 = k by omega]; simp [show k < 256 by omega]
    | rw [show k / 64 = 1 by omega, show k % 64 = k - 64 by omega]; simp [show k < 256 by omega]
    | rw [show k / 64 = 2 by omega, show k % 64 = k - 64 - 64 by omega]; simp [show k < 256 by omega]
    | rw [show k / 64 = 3 by omega, show k % 64 = k - 64 - 64 - 64 by omega]; simp [show k < 256 by omega]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp [hk]

theorem lane_Q (f : Nat → BitVec 64) (i : Nat) (h : i < 4) : lane64x4 (Q f) i = f i := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [lane64x4, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, getLsbD_Q]
  simp [show 64 * i + k < 256 by omega, show (64 * i + k) / 64 = i by omega,
    show (64 * i + k) % 64 = k by omega]

theorem Q_lane (x : BitVec 256) : Q (lane64x4 x) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLsbD_Q, hk, decide_true, Bool.true_and, lane64x4, BitVec.getLsbD_extractLsb']
  simp [show k % 64 < 64 by omega, show 64 * (k / 64) + k % 64 = k by omega]

theorem Q_congr {f g : Nat → BitVec 64} (h : ∀ i < 4, f i = g i) : Q f = Q g := by
  simp only [ofLanes64x4, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

theorem Q_ext {f g : Nat → BitVec 64} : Q f = Q g ↔ ∀ i < 4, f i = g i :=
  ⟨fun h i hi => by rw [← lane_Q f i hi, ← lane_Q g i hi, h], Q_congr⟩

theorem xor_Q (f g : Nat → BitVec 64) : Q f ^^^ Q g = Q fun i => f i ^^^ g i := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_xor, getLsbD_Q, hk, decide_true, Bool.true_and]

theorem and_Q (f g : Nat → BitVec 64) : Q f &&& Q g = Q fun i => f i &&& g i := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_and, getLsbD_Q, hk, decide_true, Bool.true_and]

theorem not_Q (f : Nat → BitVec 64) : ~~~Q f = Q fun i => ~~~f i := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_not, getLsbD_Q, hk, decide_true, Bool.true_and, show k % 64 < 64 by omega]

theorem zero_Q : (0 : BitVec 256) = Q fun _ => 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro k _
  rw [getLsbD_Q]; simp

/-! ## The intrinsics on such vectors -/

theorem xor256_Q (f g : Nat → BitVec 64) :
    core.core_arch.x86.avx2._mm256_xor_si256 (Q f) (Q g) = ok (Q fun i => f i ^^^ g i) := by
  simp only [core.core_arch.x86.avx2._mm256_xor_si256, xor_Q]

theorem andnot_Q (f g : Nat → BitVec 64) :
    core.core_arch.x86.avx2._mm256_andnot_si256 (Q f) (Q g) = ok (Q fun i => ~~~f i &&& g i) := by
  simp only [core.core_arch.x86.avx2._mm256_andnot_si256, not_Q, and_Q]

theorem set1_Q (a : Std.I64) :
    core.core_arch.x86.avx._mm256_set1_epi64x a = ok (Q fun _ => a.bv) := rfl

theorem set_Q (e3 e2 e1 e0 : Std.I64) :
    core.core_arch.x86.avx._mm256_set_epi64x e3 e2 e1 e0 =
      ok (Q fun i => [e0.bv, e1.bv, e2.bv, e3.bv][i]!) := rfl

theorem setzero_Q : core.core_arch.x86.avx._mm256_setzero_si256 = ok (Q fun _ => 0) := by
  rw [← zero_Q]; rfl

/-- `rol_vl`, the AVX-512 VL rotation. -/
theorem rol_vl_Q' (L R : Std.I32) (n : Nat) (hL : L.bv.toNat = n) (hn : n < 64) (f : Nat → BitVec 64) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl L R (Q f) = ok (Q fun i => (f i).rotateLeft n) := by
  simp only [low.x86_64.sha3_keccak4x_avx2.rol_vl, core.core_arch.x86.avx512f._mm256_rol_epi64, hL,
    Nat.mod_eq_of_lt hn]
  apply congrArg ok; apply Q_congr; intro i hi
  simp only [lane_Q _ _ hi]

theorem getLsbD_ofHalves (g : Nat → BitVec 128) (k : Nat) :
    (ofHalves g).getLsbD k = (decide (k < 256) && (g (k / 128)).getLsbD (k % 128)) := by
  by_cases hk : k < 256
  · simp only [ofHalves, BitVec.getLsbD_append]
    by_cases h0 : k < 128
    · simp [h0, hk, Nat.div_eq_of_lt h0, Nat.mod_eq_of_lt h0]
    · simp [h0, hk, show k / 128 = 1 by omega, show k % 128 = k - 128 by omega]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp [hk]

theorem getLsbD_half (x : BitVec 256) (j m : Nat) :
    (half x j).getLsbD m = (decide (m < 128) && x.getLsbD (128 * j + m)) := by
  simp [half, BitVec.getLsbD_extractLsb']

/-- `VPSHUFB` of a vector of 64-bit elements, bit by bit. -/
theorem shuffle_bits (f : Nat → BitVec 64) (m : BitVec 256) (k : Nat) (hk : k < 256) :
    (ofHalves fun j => ofBytes fun i =>
      if (byte (half m j) i).msb then 0 else byte (half (Q f) j) ((byte (half m j) i).toNat % 16)).getLsbD k =
      if (byte (half m (k / 128)) (k % 128 / 8)).msb then false else
        (f ((128 * (k / 128) + 8 * ((byte (half m (k / 128)) (k % 128 / 8)).toNat % 16) + k % 8) / 64)).getLsbD
          ((128 * (k / 128) + 8 * ((byte (half m (k / 128)) (k % 128 / 8)).toNat % 16) + k % 8) % 64) := by
  rw [getLsbD_ofHalves]
  simp only [hk, decide_true, Bool.true_and]
  rw [getLsbD_ofBytes _ (Nat.mod_lt _ (by omega))]
  split
  · simp
  · rw [getLsbD_byte _ _ (by omega), getLsbD_half, getLsbD_Q]
    generalize (byte (half m (k / 128)) (k % 128 / 8)).toNat = t
    have h16 : t % 16 < 16 := Nat.mod_lt _ (by omega)
    rw [show k % 128 % 8 = k % 8 by omega]
    simp [show 8 * (t % 16) + k % 8 < 128 by omega, show 128 * (k / 128) + (8 * (t % 16) + k % 8) < 256 by omega,
      Nat.add_assoc]

/-- The byte shuffle `rho8` returns. -/
theorem rho8_eq : low.x86_64.sha3_keccak4x_avx2.rho8 =
    ok 0x1E1D1C1B1A19181F_1615141312111017_0E0D0C0B0A09080F_0605040302010007#256 := rfl

/-- The byte shuffle `rho56` returns. -/
theorem rho56_eq : low.x86_64.sha3_keccak4x_avx2.rho56 =
    ok 0x181F1E1D1C1B1A19_1017161514131211_080F0E0D0C0B0A09_0007060504030201#256 := rfl

theorem rot8_Q (f : Nat → BitVec 64) :
    core.core_arch.x86.avx2._mm256_shuffle_epi8 (Q f)
      0x1E1D1C1B1A19181F_1615141312111017_0E0D0C0B0A09080F_0605040302010007#256 =
    ok (Q fun i => (f i).rotateLeft 8) := by
  simp only [core.core_arch.x86.avx2._mm256_shuffle_epi8, ok.injEq]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [shuffle_bits _ _ _ hk, getLsbD_Q]
  simp only [hk, decide_true, Bool.true_and, BitVec.getLsbD_rotateLeft]
  interval_cases k <;> simp +decide [byte, half]

theorem rot56_Q (f : Nat → BitVec 64) :
    core.core_arch.x86.avx2._mm256_shuffle_epi8 (Q f)
      0x181F1E1D1C1B1A19_1017161514131211_080F0E0D0C0B0A09_0007060504030201#256 =
    ok (Q fun i => (f i).rotateLeft 56) := by
  simp only [core.core_arch.x86.avx2._mm256_shuffle_epi8, ok.injEq]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [shuffle_bits _ _ _ hk, getLsbD_Q]
  simp only [hk, decide_true, Bool.true_and, BitVec.getLsbD_rotateLeft]
  interval_cases k <;> simp +decide [byte, half]

/-! ## The round -/

/-! Each rotation the round runs, by its offset. -/

theorem rol_vl1_Q (f : Nat → BitVec 64) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 1#i32 63#i32 (Q f) = ok (Q fun i => (f i).rotateLeft 1) :=
  rol_vl_Q' _ _ 1 (by decide) (by decide) f

theorem rol_vl44_Q (f : Nat → BitVec 64) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 44#i32 20#i32 (Q f) = ok (Q fun i => (f i).rotateLeft 44) :=
  rol_vl_Q' _ _ 44 (by decide) (by decide) f

theorem rol_vl43_Q (f : Nat → BitVec 64) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 43#i32 21#i32 (Q f) = ok (Q fun i => (f i).rotateLeft 43) :=
  rol_vl_Q' _ _ 43 (by decide) (by decide) f

theorem rol_vl21_Q (f : Nat → BitVec 64) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 21#i32 43#i32 (Q f) = ok (Q fun i => (f i).rotateLeft 21) :=
  rol_vl_Q' _ _ 21 (by decide) (by decide) f

theorem rol_vl14_Q (f : Nat → BitVec 64) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 14#i32 50#i32 (Q f) = ok (Q fun i => (f i).rotateLeft 14) :=
  rol_vl_Q' _ _ 14 (by decide) (by decide) f

theorem rol_vl28_Q (f : Nat → BitVec 64) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 28#i32 36#i32 (Q f) = ok (Q fun i => (f i).rotateLeft 28) :=
  rol_vl_Q' _ _ 28 (by decide) (by decide) f

theorem rol_vl20_Q (f : Nat → BitVec 64) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 20#i32 44#i32 (Q f) = ok (Q fun i => (f i).rotateLeft 20) :=
  rol_vl_Q' _ _ 20 (by decide) (by decide) f

theorem rol_vl3_Q (f : Nat → BitVec 64) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 3#i32 61#i32 (Q f) = ok (Q fun i => (f i).rotateLeft 3) :=
  rol_vl_Q' _ _ 3 (by decide) (by decide) f

theorem rol_vl45_Q (f : Nat → BitVec 64) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 45#i32 19#i32 (Q f) = ok (Q fun i => (f i).rotateLeft 45) :=
  rol_vl_Q' _ _ 45 (by decide) (by decide) f

theorem rol_vl61_Q (f : Nat → BitVec 64) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 61#i32 3#i32 (Q f) = ok (Q fun i => (f i).rotateLeft 61) :=
  rol_vl_Q' _ _ 61 (by decide) (by decide) f

theorem rol_vl6_Q (f : Nat → BitVec 64) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 6#i32 58#i32 (Q f) = ok (Q fun i => (f i).rotateLeft 6) :=
  rol_vl_Q' _ _ 6 (by decide) (by decide) f

theorem rol_vl25_Q (f : Nat → BitVec 64) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 25#i32 39#i32 (Q f) = ok (Q fun i => (f i).rotateLeft 25) :=
  rol_vl_Q' _ _ 25 (by decide) (by decide) f

theorem rol_vl18_Q (f : Nat → BitVec 64) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 18#i32 46#i32 (Q f) = ok (Q fun i => (f i).rotateLeft 18) :=
  rol_vl_Q' _ _ 18 (by decide) (by decide) f

theorem rol_vl27_Q (f : Nat → BitVec 64) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 27#i32 37#i32 (Q f) = ok (Q fun i => (f i).rotateLeft 27) :=
  rol_vl_Q' _ _ 27 (by decide) (by decide) f

theorem rol_vl36_Q (f : Nat → BitVec 64) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 36#i32 28#i32 (Q f) = ok (Q fun i => (f i).rotateLeft 36) :=
  rol_vl_Q' _ _ 36 (by decide) (by decide) f

theorem rol_vl10_Q (f : Nat → BitVec 64) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 10#i32 54#i32 (Q f) = ok (Q fun i => (f i).rotateLeft 10) :=
  rol_vl_Q' _ _ 10 (by decide) (by decide) f

theorem rol_vl15_Q (f : Nat → BitVec 64) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 15#i32 49#i32 (Q f) = ok (Q fun i => (f i).rotateLeft 15) :=
  rol_vl_Q' _ _ 15 (by decide) (by decide) f

theorem rol_vl62_Q (f : Nat → BitVec 64) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 62#i32 2#i32 (Q f) = ok (Q fun i => (f i).rotateLeft 62) :=
  rol_vl_Q' _ _ 62 (by decide) (by decide) f

theorem rol_vl55_Q (f : Nat → BitVec 64) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 55#i32 9#i32 (Q f) = ok (Q fun i => (f i).rotateLeft 55) :=
  rol_vl_Q' _ _ 55 (by decide) (by decide) f

theorem rol_vl39_Q (f : Nat → BitVec 64) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 39#i32 25#i32 (Q f) = ok (Q fun i => (f i).rotateLeft 39) :=
  rol_vl_Q' _ _ 39 (by decide) (by decide) f

theorem rol_vl41_Q (f : Nat → BitVec 64) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 41#i32 23#i32 (Q f) = ok (Q fun i => (f i).rotateLeft 41) :=
  rol_vl_Q' _ _ 41 (by decide) (by decide) f

theorem rol_vl2_Q (f : Nat → BitVec 64) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 2#i32 62#i32 (Q f) = ok (Q fun i => (f i).rotateLeft 2) :=
  rol_vl_Q' _ _ 2 (by decide) (by decide) f


/-- Four states as 25 vectors: element `i` of vector `k` is lane `k` of state `i`. -/
def vecs (S : Nat → List (BitVec 64)) : Std.Array core.core_arch.x86.__m256i 25#usize :=
  Array.make 25#usize ((List.range 25).map fun k => Q fun i => (S i)[k]!) (by simp)

theorem vecs_eq (S : Nat → List (BitVec 64)) :
    vecs S = Array.make 25#usize [Q fun i => (S i)[0]!, Q fun i => (S i)[1]!, Q fun i => (S i)[2]!, Q fun i => (S i)[3]!, Q fun i => (S i)[4]!, Q fun i => (S i)[5]!, Q fun i => (S i)[6]!, Q fun i => (S i)[7]!, Q fun i => (S i)[8]!, Q fun i => (S i)[9]!, Q fun i => (S i)[10]!, Q fun i => (S i)[11]!, Q fun i => (S i)[12]!, Q fun i => (S i)[13]!, Q fun i => (S i)[14]!, Q fun i => (S i)[15]!, Q fun i => (S i)[16]!, Q fun i => (S i)[17]!, Q fun i => (S i)[18]!, Q fun i => (S i)[19]!, Q fun i => (S i)[20]!, Q fun i => (S i)[21]!, Q fun i => (S i)[22]!, Q fun i => (S i)[23]!, Q fun i => (S i)[24]!] := rfl

/-- θ's parity of column `x` of four states, as `x5` computes it. -/
def par (S : Nat → List (BitVec 64)) (x : Nat) : BitVec 256 :=
  Q fun i => (S i)[x]! ^^^ (S i)[x + 5]! ^^^ ((S i)[x + 10]! ^^^ (S i)[x + 15]!) ^^^ (S i)[x + 20]!

/-- The five column parities, the rounds' `c`. -/
def pars (S : Nat → List (BitVec 64)) : Std.Array core.core_arch.x86.__m256i 5#usize :=
  Array.make 5#usize [par S 0, par S 1, par S 2, par S 3, par S 4] (by simp)

theorem hcast_I64_bv (x : U64) : (UScalar.hcast .I64 x).bv = x.bv := by
  rw [UScalar.hcast_bv_eq]; exact BitVec.setWidth_eq x.bv

theorem rotl0 (x : BitVec 64) : x.rotateLeft 0 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.getLsbD_rotateLeft, hk]

theorem zero_xor64 (x : BitVec 64) : 0 ^^^ x = x := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk; simp

/-- The parities a round accumulates of the vectors it writes. -/
def colpar (E : Std.Array core.core_arch.x86.__m256i 25#usize) : Std.Array core.core_arch.x86.__m256i 5#usize :=
  Array.make 5#usize ((List.range 5).map fun x =>
    (Q fun _ => 0) ^^^ E.val[x]! ^^^ E.val[x + 5]! ^^^ E.val[x + 10]! ^^^ E.val[x + 15]! ^^^ E.val[x + 20]!)
    (by simp)

theorem colpar_vecs (X : Nat → List (BitVec 64)) : colpar (vecs X) = pars X := by
  apply Aeneas.Std.Array.ext
  simp only [colpar, pars, par, vecs_eq, Array.make_val, List.range_succ, List.range_zero,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.getElem!_cons_succ,
    List.getElem!_cons_zero, Nat.reduceAdd, xor_Q, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply Q_congr; intro i _
    simp only [zero_xor64]
    ac_rfl

theorem pair_eq (X : Nat → List (BitVec 64)) (A : Std.Array core.core_arch.x86.__m256i 25#usize)
    (C : Std.Array core.core_arch.x86.__m256i 5#usize) (hA : A = vecs X) (hC : C = colpar A) :
    (ok (A, C) : Result _) = ok (vecs X, pars X) := by
  subst hA hC; rw [colpar_vecs]

theorem repeat5 (x : core.core_arch.x86.__m256i) :
    Std.Array.repeat 5#usize x = Array.make 5#usize [x, x, x, x, x] := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- A round of the vectors is `keccakRound` on each state, and leaves the
result's parities in `c`; what `e` held is overwritten. -/
theorem round_vl_eq (S T : Nat → List (BitVec 64)) (rc : U64) :
    low.x86_64.sha3_keccak4x_avx2.round_vl (vecs S) (vecs T) (pars S) rc =
      ok (vecs fun i => keccakRound rc.bv (S i), pars fun i => keccakRound rc.bv (S i)) := by
  unfold low.x86_64.sha3_keccak4x_avx2.round_vl
  rw [vecs_eq, vecs_eq]
  simp (maxSteps := 10000000) only [pars, par, rho8_eq, rho56_eq, bind_ok, Array.index_usize, Array.getElem?_Usize_eq,
    Array.make_val, Array.update, Array.from_val, repeat5, setzero_Q, Nat.reduceAdd,
    List.getElem?_cons_succ, List.getElem?_cons_zero, List.set_cons_zero, List.set_cons_succ,
    show (0#usize : Usize).val = 0 from rfl, show (1#usize : Usize).val = 1 from rfl,
    show (2#usize : Usize).val = 2 from rfl, show (3#usize : Usize).val = 3 from rfl,
    show (4#usize : Usize).val = 4 from rfl, show (5#usize : Usize).val = 5 from rfl,
    show (6#usize : Usize).val = 6 from rfl, show (7#usize : Usize).val = 7 from rfl,
    show (8#usize : Usize).val = 8 from rfl, show (9#usize : Usize).val = 9 from rfl,
    show (10#usize : Usize).val = 10 from rfl, show (11#usize : Usize).val = 11 from rfl,
    show (12#usize : Usize).val = 12 from rfl, show (13#usize : Usize).val = 13 from rfl,
    show (14#usize : Usize).val = 14 from rfl, show (15#usize : Usize).val = 15 from rfl,
    show (16#usize : Usize).val = 16 from rfl, show (17#usize : Usize).val = 17 from rfl,
    show (18#usize : Usize).val = 18 from rfl, show (19#usize : Usize).val = 19 from rfl,
    show (20#usize : Usize).val = 20 from rfl, show (21#usize : Usize).val = 21 from rfl,
    show (22#usize : Usize).val = 22 from rfl, show (23#usize : Usize).val = 23 from rfl,
    show (24#usize : Usize).val = 24 from rfl,
    rol_vl1_Q, rol_vl44_Q, rol_vl43_Q, rol_vl21_Q, rol_vl14_Q, rol_vl28_Q, rol_vl20_Q, rol_vl3_Q, rol_vl45_Q, rol_vl61_Q, rol_vl6_Q, rol_vl25_Q, rol_vl18_Q, rol_vl27_Q, rol_vl36_Q, rol_vl10_Q, rol_vl15_Q, rol_vl62_Q, rol_vl55_Q, rol_vl39_Q, rol_vl41_Q, rol_vl2_Q,
    xor256_Q, andnot_Q, set1_Q, rot8_Q, rot56_Q, lift]
  apply pair_eq
  · apply Aeneas.Std.Array.ext
    simp only [Array.from_val, vecs_eq, Array.make_val, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩ <;>
    · apply Q_congr; intro i _
      simp only [keccakRound, List.getElem!_cons_succ, List.getElem!_cons_zero, hcast_I64_bv, rotl0]
      ac_rfl
  · apply Aeneas.Std.Array.ext
    simp only [colpar, Array.from_val, Array.make_val, List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.getElem!_cons_succ,
      List.getElem!_cons_zero, Nat.reduceAdd, xor_Q]

/-! ## The 4x4 transpose -/

/-- Four vectors from a matrix: element `i` of vector `j` is `m j i`. -/
def mat (m : Nat → Nat → BitVec 64) : Std.Array core.core_arch.x86.__m256i 4#usize :=
  Array.make 4#usize [Q (m 0), Q (m 1), Q (m 2), Q (m 3)]

/-- `transpose` transposes. -/
theorem transpose_eq (m : Nat → Nat → BitVec 64) :
    low.x86_64.sha3_keccak4x_avx2.transpose (mat m) = ok (mat fun j i => m i j) := by
  unfold low.x86_64.sha3_keccak4x_avx2.transpose
  apply congrArg ok
  apply Aeneas.Std.Array.ext
  have word (f : Nat → BitVec 64) (i : Nat) (hi : i < 4) :
      (Q f).extractLsb' (64 * i) 64 = f i := lane_Q f i hi
  simp (disch := decide) only [Array.make_val, mat, columns, List.map_cons, List.map_nil, word]
  rfl

theorem mat_lane (r : Std.Array core.core_arch.x86.__m256i 4#usize) :
    r = mat fun j => lane64x4 (r.val[j]!) := by
  apply Aeneas.Std.Array.ext
  have hl : r.val.length = 4 := by simp
  simp only [mat, Array.make_val, Q_lane]
  apply List.ext_getElem (by simp [hl]); intro k h1 h2
  rw [← getElem!_pos r.val k h1]
  have hk : k < 4 := by omega
  interval_cases k <;> rfl

theorem lane_mat (m : Nat → Nat → BitVec 64) (j i : Nat) (hj : j < 4) (hi : i < 4) :
    lane64x4 ((mat m).val[j]!) i = m j i := by
  simp only [mat, Array.make_val]
  interval_cases j <;> simp [lane_Q _ _ hi]

/-- `transpose`, element by element. -/
@[step]
theorem transpose_spec (r : Std.Array core.core_arch.x86.__m256i 4#usize) :
    low.x86_64.sha3_keccak4x_avx2.transpose r ⦃ t =>
      ∀ j < 4, ∀ i < 4, lane64x4 (t.val[j]!) i = lane64x4 (r.val[i]!) j ⦄ := by
  rw [mat_lane r, transpose_eq, WP.spec_ok]
  intro j hj i hi
  rw [lane_mat _ _ _ hj hi, lane_mat _ _ _ hi hj]

end rind.x86_64.keccak4x
