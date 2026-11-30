import Rind.Aarch64.VgChaCha20
import Rind.Aarch64.ChaCha20Generic
import Rind.GcmSpec
import Rind.ValeBytes
open Aeneas Aeneas.Std Result rind.spec rind.simd rind.vale

/-!
# rind's NEON ChaCha20, proven to RFC 8439

`low::aarch64::chacha20::cipher_neon` XORs ChaCha20's keystream into a
buffer 256 bytes at a time with `core_x4`, which holds four consecutive
blocks' states in sixteen 128-bit vectors, one word of the state each, block
`i`'s in lane `i`, then runs HACL*'s rounds, `low::generic::chacha20::cipher`,
over what is left, which `Rind.Aarch64.ChaCha20Generic` proves. `neon`
proves `Rind.Aarch64.VgChaCha20`'s `Neon`, the NEON code's contract, over
`Rind.Aarch64.Neon`'s models of the intrinsics, which `admin/neon-vectors.rs`
tests on an aarch64 CPU, and `Rind.Aarch64.ChaCha20NeonModel`'s of the
transmutes, so `chacha20_apply_keystream_all` proves `cipher::ChaCha20` at
every length on every aarch64 CPU.
-/

namespace rind.aarch64.neon

open core.core_arch.arm_shared.neon.generated core.core_arch.aarch64.neon.generated

/-! ## Vectors as four 32-bit lanes -/

local notation "V" => ofLanes32

theorem lane_V (f : Nat → BitVec 32) (i : Nat) (h : i < 4) : lane32 (V f) i = f i := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_lane32, getLsbD_ofLanes32]
  simp [hk, show 32 * i + k < 128 by omega, show (32 * i + k) / 32 = i by omega,
    show (32 * i + k) % 32 = k by omega]

theorem getElem_V (f : Nat → BitVec 32) (k : Nat) (hk : k < 128) :
    (V f)[k] = (f (k / 32))[k % 32]'(Nat.mod_lt _ (by omega)) := by
  have := getLsbD_ofLanes32 f k
  simp only [hk, decide_true, Bool.true_and] at this
  simpa [BitVec.getLsbD_eq_getElem hk, BitVec.getLsbD_eq_getElem (Nat.mod_lt k (by omega : 32 > 0))] using this

theorem V_lane (x : BitVec 128) : V (lane32 x) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_ofLanes32, getLsbD_lane32]
  simp [hk, show k % 32 < 32 by omega, show 32 * (k / 32) + k % 32 = k by omega]

theorem V_congr {f g : Nat → BitVec 32} (h : ∀ i < 4, f i = g i) : V f = V g := by
  simp only [ofLanes32, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

theorem add_V (f g : Nat → BitVec 32) : vaddq_u32 (V f) (V g) = ok (V fun i => f i + g i) := by
  simp only [vaddq_u32, ok.injEq]
  exact V_congr fun i hi => by rw [lane_V _ _ hi, lane_V _ _ hi]

theorem xor_V (f g : Nat → BitVec 32) : veorq_u32 (V f) (V g) = ok (V fun i => f i ^^^ g i) := by
  simp only [veorq_u32, ok.injEq]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_xor, getLsbD_ofLanes32, hk, decide_true, Bool.true_and]

theorem or_V (f g : Nat → BitVec 32) : vorrq_u32 (V f) (V g) = ok (V fun i => f i ||| g i) := by
  simp only [vorrq_u32, ok.injEq]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_or, getLsbD_ofLanes32, hk, decide_true, Bool.true_and]

theorem shl_V (n : Std.I32) (f : Nat → BitVec 32) :
    vshlq_n_u32 n (V f) = ok (V fun i => f i <<< (n.bv.toNat % 32)) := by
  simp only [vshlq_n_u32, ok.injEq]
  exact V_congr fun i hi => by rw [lane_V _ _ hi]

theorem shr_V (n : Std.I32) (f : Nat → BitVec 32) :
    vshrq_n_u32 n (V f) = ok (V fun i => f i >>> n.bv.toNat) := by
  simp only [vshrq_n_u32, ok.injEq]
  exact V_congr fun i hi => by rw [lane_V _ _ hi]

theorem rotl12 (x : BitVec 32) : x <<< 12 ||| x >>> 20 = x.rotateLeft 12 := rotl x 12 (by decide)
theorem rotl7 (x : BitVec 32) : x <<< 7 ||| x >>> 25 = x.rotateLeft 7 := rotl x 7 (by decide)

/-- `REV32` of halfwords rotates each word by 16. -/
theorem rev16_V (f : Nat → BitVec 32) : vrev32q_u16 (V f) = ok (V fun i => (f i).rotateLeft 16) := by
  simp only [vrev32q_u16, ok.injEq]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_ofLanes32]
  simp only [hk, decide_true, Bool.true_and, BitVec.getLsbD_rotateLeft]
  simp only [ofLanes16, lane16, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', getLsbD_ofLanes32]
  interval_cases k <;> simp

/-- `TBL` by `ROTATE_LEFT_8` rotates each word by 8. -/
theorem rot8_V (f : Nat → BitVec 32) :
    vqtbl1q_u8 (V f) 0x0e0d0c0f_0a09080b_06050407_02010003#128 = ok (V fun i => (f i).rotateLeft 8) := by
  simp only [vqtbl1q_u8, ok.injEq]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_ofBytes _ hk, getLsbD_ofLanes32]
  simp only [hk, decide_true, Bool.true_and, BitVec.getLsbD_rotateLeft]
  interval_cases k <;> simp +decide [byte, getElem_V]

/-! ## The double round -/

/-- Block `i`'s state: lane `i` of each of the sixteen vectors. -/
def blk (v : List (BitVec 128)) (i : Nat) : List (BitVec 32) := v.map (lane32 · i)

abbrev Cols := BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 ×
  BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 ×
  BitVec 128 × BitVec 128 × BitVec 128

/-- The sixteen vectors, `a0` first. -/
def Cols.list : Cols → List (BitVec 128)
  | (a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3, d0, d1, d2, d3) =>
    [a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3, d0, d1, d2, d3]

theorem body_V (it : core.ops.range.Range Usize) (hlt : it.start.val < it.end.val)
    (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 : Nat → BitVec 32) :
    low.aarch64.chacha20.core_x4_loop.body it (V f0) (V f1) (V f2) (V f3) (V f4) (V f5) (V f6) (V f7)
      (V f8) (V f9) (V f10) (V f11) (V f12) (V f13) (V f14) (V f15) ⦃ r =>
      ∃ (it' : core.ops.range.Range Usize) (c : Cols), r = .cont (it', c) ∧ it'.start.val = it.start.val + 1 ∧ it'.end = it.end ∧
        ∀ i < 4, blk c.list i = chacha20.innerBlock (blk [V f0, V f1, V f2, V f3, V f4, V f5, V f6, V f7,
          V f8, V f9, V f10, V f11, V f12, V f13, V f14, V f15] i) ⦄ := by
  unfold low.aarch64.chacha20.core_x4_loop.body
  step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
  subst ho
  simp only [add_V, xor_V, vreinterpretq_u16_u32, vreinterpretq_u32_u16, rev16_V, shl_V, shr_V, or_V,
    vreinterpretq_u8_u32, vreinterpretq_u32_u8, low.aarch64.chacha20.ROTATE_LEFT_8, rot8_V, bind_ok,
    WP.spec_ok, show (12#i32).bv.toNat = 12 from rfl, show (20#i32).bv.toNat = 20 from rfl,
    show (7#i32).bv.toNat = 7 from rfl, show (25#i32).bv.toNat = 25 from rfl, Nat.reduceMod]
  refine ⟨_, _, rfl, hst, hen, ?_⟩
  intro i hi
  simp only [blk, Cols.list, List.map_cons, List.map_nil]
  simp (disch := omega) only [lane_V]
  simp [chacha20.innerBlock, chacha20.quarterRound, chacha20.qr, rotl12, rotl7]

end rind.aarch64.neon
