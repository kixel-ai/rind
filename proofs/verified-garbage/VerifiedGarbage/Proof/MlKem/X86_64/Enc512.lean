module

public import VerifiedGarbage.Impl.MlKem.X86_64.Enc512
public import VerifiedGarbage.Proof.MlKem.X86_64.Dec512
public import VerifiedGarbage.Proof.MlKem.X86_64.KpkeEnc
public import VerifiedGarbage.Proof.MlKem.X86_64.DecMul
public import VerifiedGarbage.Proof.MlKem.X86_64.KgMul16
import VerifiedGarbage.Proof.MlKem.X86_64.S4Cmp
import VerifiedGarbage.Proof.MlKem.PolyW
public import VerifiedGarbage.Proof.MlKem.Bits
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Words
import VerifiedGarbage.Proof.Framework.X86_64.Masked
import VerifiedGarbage.Proof.Framework.WriteBytes
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Lit

/-!
# ML-KEM on x86-64: K-PKE encryption with AVX-512

`Z.encrypt` (`Impl/MlKem/X86_64/Enc512.lean`) meets `kpkeEncK` (`wp_enc`).
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64.Z

open VG VG.X86_64 VG.Impl.MlKem.X86_64 VG.Impl.MlKem.X86_64.Z
open VG.Spec.MlKem (Zq Poly)
open VG.Proof.MlKem.X86_64 (Rep wordAt wAddr pR)
open VG.Spec.Sha3 (bytesAt)

/-! ## Values next to each other -/

/-- The rows of `prows`, for values of `w` bits in the words `p 0`, `p 1`, …. -/
abbrev PR (w : Nat) (p : Nat → Nat) (o : Nat) : Prop := ∀ j < 32, rowW o j = BitVec.ofNat 16 (16 * j % w) ∧
  rowW (o + 1) j = BitVec.ofNat 16 (if w - 16 * j % w < 16 then 2 ^ (w - 16 * j % w) else 0) ∧
  rowW (o + 2) j = BitVec.ofNat 16 (if 2 * w - 16 * j % w < 16 then 2 ^ (2 * w - 16 * j % w) else 0) ∧
  rowW (o + 3) j = BitVec.ofNat 16 (p (16 * j / w) % 32) ∧ rowW (o + 4) j = BitVec.ofNat 16 (p (16 * j / w + 1) % 32) ∧
  rowW (o + 5) j = BitVec.ofNat 16 (p (16 * j / w + 2) % 32)

theorem pr_rows : PR 10 id 122 ∧ PR 11 id 132 ∧ PR 8 (2 * ·) 142 ∧ PR 10 (2 * ·) 152 := by decide +kernel

/-- Bit `t` of three values of `w` bits next to each other, from bit `s` of the first on. -/
theorem three_bits {w s : Nat} {a b c : BitVec 16} (hs : s < w) (ha : a.toNat < 2 ^ w) {t : Nat} (hb : w ≤ s + t → b.toNat < 2 ^ w) (ht : t < 16) :
    (a >>> s ||| b * BitVec.ofNat 16 (if w - s < 16 then 2 ^ (w - s) else 0) |||
      c * BitVec.ofNat 16 (if 2 * w - s < 16 then 2 ^ (2 * w - s) else 0)).getLsbD t =
    if s + t < w then a.getLsbD (s + t) else if s + t < 2 * w then b.getLsbD (s + t - w) else c.getLsbD (s + t - 2 * w) := by
  have shl : ∀ (x : BitVec 16) (n : Nat), (x * BitVec.ofNat 16 (if n < 16 then 2 ^ n else 0)).getLsbD t = (decide (n ≤ t) && x.getLsbD (t - n)) := fun x n => by
    split
    · rw [show BitVec.ofNat 16 (2 ^ n) = BitVec.twoPow 16 n from BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_twoPow, BitVec.toNat_ofNat]),
        BitVec.mul_twoPow_eq_shiftLeft, BitVec.getLsbD_shiftLeft]
      by_cases h : t < n <;> simp [h, ht, Nat.not_le.mpr, Nat.not_lt.mp]
    · simp [show ¬ n ≤ t by omega]
  have hi : ∀ {x : BitVec 16}, x.toNat < 2 ^ w → ∀ i, w ≤ i → x.getLsbD i = false := fun hx i h =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) h))
  rw [BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, shl, shl]
  by_cases h1 : s + t < w
  · simp [h1, show ¬ w - s ≤ t by omega, show ¬ 2 * w - s ≤ t by omega]
  · rw [hi ha _ (by omega), ite_eq_right h1]
    by_cases h2 : s + t < 2 * w
    · simp [h2, show w - s ≤ t by omega, show ¬ 2 * w - s ≤ t by omega, show t - (w - s) = s + t - w by omega]
    · rw [hi (hb (by omega)) _ (by omega)]
      simp [h2, show 2 * w - s ≤ t by omega, show t - (2 * w - s) = s + t - 2 * w by omega]

/-- The constants of `pack`. -/
structure PC (w : Nat) (s : State) : Prop where
  c9 : ∀ e < 32, s.zword .xmm9 e = BitVec.ofNat 16 (16 * e % w)
  c10 : ∀ e < 32, s.zword .xmm10 e = BitVec.ofNat 16 (if w - 16 * e % w < 16 then 2 ^ (w - 16 * e % w) else 0)
  c11 : ∀ e < 32, s.zword .xmm11 e = BitVec.ofNat 16 (if 2 * w - 16 * e % w < 16 then 2 ^ (2 * w - 16 * e % w) else 0)

theorem pack_ok {w o N : Nat} {p f : Nat → Nat} {s : State} (hc : PC w s) (hr : PR w p o) (ho : o + 6 ≤ 165)
    (h9 : s.gpr .r9 = s.syms zTbl) (hw : 8 ≤ w) (hw' : w ≤ 12) (hN : w * N ≤ 512)
    (hf : ∀ i < N, (s.zword .xmm0 (p i % 32)).toNat = f i ∧ f i < 2 ^ w) :
    WP isa (.block (pack (o + 3))) s fun s' => Same [.xmm1, .xmm2, .xmm3] s s' ∧
      ∀ P < w * N, (s'.zword .xmm1 (P / 16)).getLsbD (P % 16) = (f (P / w)).testBit (P % w) := by
  rw [show pack (o + 3) = ([(.xmm1, o + 3), (.xmm2, o + 4), (.xmm3, o + 5)] : List (XReg × Nat)).map (fun p => zrow p.1 p.2) ++
    ([pw .xmm1 .xmm1 .xmm0, pw .xmm2 .xmm2 .xmm0, pw .xmm3 .xmm3 .xmm0, .zop (.vpsrlvw .xmm1 .xmm1 .xmm9), zb .vpmullw .xmm2 .xmm2 .xmm10,
      zb .vpmullw .xmm3 .xmm3 .xmm11, zb .vporq .xmm1 .xmm1 .xmm2, zb .vporq .xmm1 .xmm1 .xmm3] : List Instr) from rfl, WP.block_append_iff]
  refine WP.mono (zrows_ok _ (by simp only [List.map_cons, List.map_nil]; decide) (fun p hp => ?_) h9) fun s1 ⟨u1, v1⟩ => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> dsimp only <;> omega
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.map_cons, List.map_nil] at v1 u1
  obtain ⟨r1, r2, r3⟩ := v1
  refine wp_zop (upd_permw s1 .xmm1 .xmm1 .xmm0) fun s2 u2 => wp_zop (upd_permw s2 .xmm2 .xmm2 .xmm0) fun s3 u3 =>
    wp_zop (upd_permw s3 .xmm3 .xmm3 .xmm0) fun s4 u4 => wp_zop (upd_srlv s4 .xmm1 .xmm1 .xmm9) fun s5 u5 =>
    wp_zop (upd_mullw s5 .xmm2 .xmm2 .xmm10) fun s6 u6 => wp_zop (upd_mullw s6 .xmm3 .xmm3 .xmm11) fun s7 u7 =>
    wp_zop (upd_or s7 .xmm1 .xmm1 .xmm2) fun s8 u8 => wp_zop (upd_or s8 .xmm1 .xmm1 .xmm3) fun s9 u9 => WP.block_nil
      ⟨((((((((u1.trans u2.same).trans u3.same).trans u4.same).trans u5.same).trans u6.same).trans u7.same).trans u8.same).trans u9.same).mono (by decide),
        fun P hP => ?_⟩
  have h32 : w * N ≤ 512 := hN
  obtain ⟨j, hj⟩ : ∃ j, j = P / 16 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = P % 16 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 16 * j / w := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 16 * j % w := ⟨_, rfl⟩
  have hP' : P = 16 * j + t := by omega
  have hj' : j < 32 := by omega
  have ht' : t < 16 := by omega
  have hbw : b < w := by rw [hb]; exact Nat.mod_lt _ (by omega)
  have hab : w * a + b = 16 * j := by rw [ha, hb]; exact Nat.div_add_mod ..
  obtain ⟨-, -, -, i1, i2, i3⟩ := hr j hj'
  have x0 : ∀ i, p i % 32 < 32 := fun i => Nat.mod_lt _ (by decide)
  have k0 : ∀ e < 32, s1.zword .xmm0 e = s.zword .xmm0 e := fun e he => u1.other _ (by decide) e he
  have ix : ∀ x, (BitVec.ofNat 16 (x % 32)).toNat % 32 = x % 32 := fun x => by rw [BitVec.toNat_ofNat]; omega
  have c9 : s4.zword .xmm9 j = BitVec.ofNat 16 b := by
    rw [u4.other _ (by decide) j hj', u3.other _ (by decide) j hj', u2.other _ (by decide) j hj', u1.other _ (by decide) j hj', hc.c9 j hj', hb]
  have c10 : s5.zword .xmm10 j = BitVec.ofNat 16 (if w - b < 16 then 2 ^ (w - b) else 0) := by
    rw [u5.other _ (by decide) j hj', u4.other _ (by decide) j hj', u3.other _ (by decide) j hj', u2.other _ (by decide) j hj',
      u1.other _ (by decide) j hj', hc.c10 j hj', hb]
  have c11 : s6.zword .xmm11 j = BitVec.ofNat 16 (if 2 * w - b < 16 then 2 ^ (2 * w - b) else 0) := by
    rw [u6.other _ (by decide) j hj', u5.other _ (by decide) j hj', u4.other _ (by decide) j hj', u3.other _ (by decide) j hj',
      u2.other _ (by decide) j hj', u1.other _ (by decide) j hj', hc.c11 j hj', hb]
  have v1 : s4.zword .xmm1 j = s.zword .xmm0 (p a % 32) := by
    rw [u4.other _ (by decide) j hj', u3.other _ (by decide) j hj', u2.val j hj', r1 j hj', i1, ix, k0 _ (x0 _), ha]
  have v2 : s5.zword .xmm2 j = s.zword .xmm0 (p (a + 1) % 32) := by
    rw [u5.other _ (by decide) j hj', u4.other _ (by decide) j hj', u3.val j hj', u2.other _ (by decide) j hj', r2 j hj', i2, ix,
      u2.other _ (by decide) _ (x0 _), k0 _ (x0 _), ha]
  have v3 : s6.zword .xmm3 j = s.zword .xmm0 (p (a + 2) % 32) := by
    rw [u6.other _ (by decide) j hj', u5.other _ (by decide) j hj', u4.val j hj', u3.other _ (by decide) j hj', u2.other _ (by decide) j hj', r3 j hj',
      i3, ix, u3.other _ (by decide) _ (x0 _), u2.other _ (by decide) _ (x0 _), k0 _ (x0 _), ha]
  have hn : ∀ i, w * i ≤ P → i < N := fun i h => Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt h hP)
  rw [← hj, ← ht, u9.val j hj', u8.val j hj', u8.other _ (by decide) j hj', u7.val j hj', u7.other _ (by decide) j hj', u7.other _ (by decide) j hj',
    u6.other _ (by decide) j hj', u6.val j hj', u5.val j hj', State.srlvWord, v1, v2, v3, c9, c10, c11]
  simp only [NttR.lo_mul, BitVec.toNat_ofNat, show b % 2 ^ 16 = b by omega, ite_eq_left (show b < 16 by omega)]
  rw [three_bits hbw (by rw [(hf a (hn a (by omega))).1]; exact (hf a (hn a (by omega))).2) (fun h => by
    have := hn (a + 1) (by rw [Nat.mul_succ]; omega)
    rw [(hf _ this).1]; exact (hf _ this).2) ht']
  have hd : ∀ i r, r < w → b + t = w * i + r → (s.zword .xmm0 (p (a + i) % 32)).getLsbD r = (f (P / w)).testBit (P % w) := fun i r hr e => by
    have e' : P = r + w * (a + i) := by rw [Nat.mul_add]; omega
    have := hn (a + i) (by omega)
    rw [BitVec.getLsbD, (hf _ this).1, e', Nat.add_mul_div_left _ _ (by omega), Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr,
      Nat.zero_add]
  split
  · exact hd 0 _ (by omega) (by omega)
  · split
    · exact hd 1 _ (by omega) (by omega)
    · exact hd 2 _ (by omega) (by omega)

/-! ## `Compress_d` -/

open VG.Proof.MlKem (val_mul)

/-- The word that `comp` leaves of `x`. -/
def compW (d : Nat) (x : BitVec 16) : BitVec 16 :=
  (1664#16 - W.caddW (W.montW (x + BitVec.ofNat 16 (1664 * 1665 ^ d % 3329)) (BitVec.ofNat 16 (2 ^ d * R % 3329)))) * 62209#16 &&&
    BitVec.ofNat 16 (2 ^ d - 1)

abbrev DS (d : Nat) : Prop := d = 10 ∨ d = 11 ∨ d = 4 ∨ d = 5

/-- The quotient by `q`, modulo a power of 2, from the remainder. -/
theorem quot_eq {D E r v Q : Nat} (hD : D * E = 65536) (h : D * v + 1664 = 3329 * Q + r) (hr : r < 3329) :
    (65536 - r + 1664) % 65536 * 62209 % 65536 % D = Q % D := by
  obtain ⟨W, hW⟩ : ∃ W, (65536 - r + 1664) % 65536 * 62209 + 62209 * (D * v) = Q + 65536 * W := by
    by_cases h' : r ≤ 1664
    · exact ⟨3160 * Q, by omega⟩
    · exact ⟨3160 * Q + 62209, by omega⟩
  rw [Nat.mod_mod_of_dvd _ ⟨E, hD.symm⟩, ← Nat.add_mul_mod_self_left _ D (62209 * v), Nat.mul_left_comm, hW, ← hD, Nat.mul_assoc, Nat.add_mul_mod_self_left]

theorem compW_eq {d : Nat} (hd : DS d) {x : BitVec 16} {v : Zq} (hx : x.toNat % 3329 = v.val) (hb : x.toNat < 10000) :
    (compW d x).toNat = Spec.MlKem.compress d v := by
  obtain ⟨K, hK, hK', hz⟩ : ∃ K, K = 1664 * 1665 ^ d % 3329 ∧ K ≤ 1250 ∧ BitVec.ofNat 16 (2 ^ d * R % 3329) = zw (Spec.MlKem.ofNat (2 ^ d)) := by
    rcases hd with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, by decide, by decide⟩
  have hn : (x + BitVec.ofNat 16 K).toNat = x.toNat + K := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hi : (x + BitVec.ofNat 16 K).toInt = x.toNat + K := by
    rw [BitVec.toInt_eq_toNat_of_lt (by omega), hn]; rfl
  have m := mont_rep (y := Spec.MlKem.ofNat (x.toNat + K)) (Spec.MlKem.ofNat (2 ^ d)) (d := x + BitVec.ofNat 16 K) (by
    rw [hi, show (Spec.MlKem.ofNat (x.toNat + K)).val = (x.toNat + K) % 3329 from rfl]; omega)
  have c := cadd_rep m
  rw [← hz, val_mul, show (Spec.MlKem.ofNat (x.toNat + K)).val = (x.toNat + K) % 3329 from rfl,
    show (Spec.MlKem.ofNat (2 ^ d)).val = 2 ^ d % 3329 from rfl, show Spec.MlKem.q = 3329 from rfl] at c
  have hv : Spec.MlKem.compress d v = (2 * (2 ^ d * v.val) + 3329) / (2 * 3329) % 2 ^ d := rfl
  have hl := VG.Proof.MlKem.val_lt v
  rw [hv, compW, ← hK, BitVec.toNat_and]
  clear hv hz hn hi m
  generalize W.caddW _ = y at c ⊢
  have hy : y.toNat < 3329 := by rw [c]; exact Nat.mod_lt _ (by decide)
  rw [BitVec.toNat_mul, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  generalize y.toNat = r at c hy ⊢
  generalize v.val = v at hx hl ⊢
  generalize x.toNat = x at hx c hb
  rcases hd with rfl | rfl | rfl | rfl
  all_goals
    simp only [Nat.reducePow, Nat.reduceMod, Nat.reduceMul, Nat.reduceSub] at c hK ⊢
    first | rw [Nat.and_two_pow_sub_one_eq_mod _ 10] | rw [Nat.and_two_pow_sub_one_eq_mod _ 11] | rw [Nat.and_two_pow_sub_one_eq_mod _ 4] | rw [Nat.and_two_pow_sub_one_eq_mod _ 5]
    subst hK
    first | obtain e : r = (1024 * v + 1664) % 3329 := by omega
          | obtain e : r = (2048 * v + 1664) % 3329 := by omega
          | obtain e : r = (16 * v + 1664) % 3329 := by omega
          | obtain e : r = (32 * v + 1664) % 3329 := by omega
    clear c hx hb
    first | refine (quot_eq (E := 64) (v := v) (Q := (1024 * v + 1664) / 3329) rfl (by omega) hy).trans (congrArg (· % 1024) (by omega))
          | refine (quot_eq (E := 32) (v := v) (Q := (2048 * v + 1664) / 3329) rfl (by omega) hy).trans (congrArg (· % 2048) (by omega))
          | refine (quot_eq (E := 4096) (v := v) (Q := (16 * v + 1664) / 3329) rfl (by omega) hy).trans (congrArg (· % 16) (by omega))
          | refine (quot_eq (E := 2048) (v := v) (Q := (32 * v + 1664) / 3329) rfl (by omega) hy).trans (congrArg (· % 32) (by omega))

/-- The rows of `crows`. -/
abbrev CR (d o : Nat) : Prop := ∀ e < 32, (rowW o e = BitVec.ofNat 16 (1664 * 1665 ^ d % 3329) ∧
  rowW (o + 1) e = BitVec.ofNat 16 (2 ^ d * R % 3329) ∧ rowW (o + 2) e = BitVec.ofNat 16 (2 ^ d * R % 3329) * 62209#16) ∧
  rowW (o + 3) e = BitVec.ofNat 16 (2 ^ d - 1)

theorem cr_rows : CR 10 118 ∧ CR 11 128 ∧ CR 4 138 ∧ CR 5 148 := by decide +kernel

theorem mg_rows : ∀ j < 16, rowW 158 (2 * j) = 1#16 ∧ rowW 158 (2 * j + 1) = 16#16 ∧ rowW 159 (2 * j) = 1#16 ∧ rowW 159 (2 * j + 1) = 32#16 := by
  decide +kernel

theorem c_rows : ∀ e < 32, rowW 79 e = 1664#16 ∧ rowW 83 e = 62209#16 := by decide +kernel

/-- The constants of `comp`. -/
structure CC (d : Nat) (s : State) : Prop where
  c12 : ∀ e < 32, s.zword .xmm12 e = BitVec.ofNat 16 (1664 * 1665 ^ d % 3329)
  c4 : ∀ e < 32, s.zword .xmm4 e = BitVec.ofNat 16 (2 ^ d * R % 3329)
  c5 : ∀ e < 32, s.zword .xmm5 e = BitVec.ofNat 16 (2 ^ d * R % 3329) * 62209#16
  c8 : ∀ e < 32, s.zword .xmm8 e = BitVec.ofNat 16 (2 ^ d - 1)
  c : ∀ e < 32, s.zword .xmm6 e = 1664#16 ∧ s.zword .xmm7 e = 62209#16 ∧ s.zword .xmm14 e = 1#16 ∧ s.zword .xmm15 e = 3329#16

theorem comp_ok {d : Nat} {s : State} (hc : CC d s) :
    WP isa (.block comp) s fun s' => Same [.xmm0, .xmm1] s s' ∧ ∀ e < 32, s'.zword .xmm0 e = compW d (s.zword .xmm0 e) := by
  rw [show comp = ([zb .vpaddw .xmm0 .xmm0 .xmm12] : List Instr) ++ (mt .xmm0 .xmm1 .xmm4 .xmm5 ++
    (([zb .vpmulhw .xmm1 .xmm0 .xmm14, zb .vpandq .xmm1 .xmm1 .xmm15, zb .vpaddw .xmm0 .xmm0 .xmm1] : List Instr) ++
    ([zb .vpsubw .xmm0 .xmm6 .xmm0, zb .vpmullw .xmm0 .xmm0 .xmm7, zb .vpandq .xmm0 .xmm0 .xmm8] : List Instr))) from rfl]
  refine WP.block_append_iff.mpr (wp_zop (upd_addw s .xmm0 .xmm0 .xmm12) fun s1 u1 => WP.block_nil (WP.block_append_iff.mpr
    (WP.mono (mt_ok (by decide) (by decide) (by decide) (by decide)
      fun e he => by rw [u1.other _ (by decide) e he]; exact (hc.c e he).2.2.2) fun s2 ⟨u2, v2⟩ => WP.block_append_iff.mpr ?_)))
  have k2 : ∀ r, r ∉ [XReg.xmm0, .xmm1] → ∀ e < 32, s2.zword r e = s.zword r e := fun r hr e he => by
    rw [u2.other r hr e he, u1.other r (fun h => hr (by rw [h]; decide)) e he]
  refine WP.mono (cadd_ok (by decide) (by decide) (fun e he => by rw [k2 _ (by decide) e he]; exact (hc.c e he).2.2.1)
    (fun e he => by rw [k2 _ (by decide) e he]; exact (hc.c e he).2.2.2)) fun s3 ⟨u3, v3⟩ => ?_
  have k3 : ∀ r, r ∉ [XReg.xmm0, .xmm1] → ∀ e < 32, s3.zword r e = s.zword r e := fun r hr e he => by
    rw [u3.other r hr e he, k2 r hr e he]
  refine wp_zop (upd_subw s3 .xmm0 .xmm6 .xmm0) fun s4 u4 => wp_zop (upd_mullw s4 .xmm0 .xmm0 .xmm7) fun s5 u5 =>
    wp_zop (upd_and s5 .xmm0 .xmm0 .xmm8) fun s6 u6 => WP.block_nil
      ⟨(((((u1.same.trans u2).trans u3).trans u4.same).trans u5.same).trans u6.same).mono (by decide), fun e he => ?_⟩
  rw [u6.val e he, u5.val e he, u5.other .xmm8 (by decide) e he, u4.val e he, u4.other .xmm8 (by decide) e he, u4.other .xmm7 (by decide) e he,
    k3 .xmm8 (by decide) e he, k3 .xmm7 (by decide) e he, k3 .xmm6 (by decide) e he, hc.c8 e he, (hc.c e he).1, (hc.c e he).2.1, v3 e he,
    v2 e he (by rw [u1.other _ (by decide) e he, u1.other _ (by decide) e he, hc.c4 e he, hc.c5 e he]), u1.val e he, u1.other .xmm4 (by decide) e he,
    hc.c4 e he, hc.c12 e he, NttR.lo_mul, compW]

theorem muls_ofNat {a b : BitVec 16} (ha : a.toNat < 2 ^ 15) (hb : b.toNat < 2 ^ 15) : mulWordsSigned a b = BitVec.ofNat 32 (a.toNat * b.toNat) := by
  rw [mulWordsSigned, BitVec.signExtend_eq_setWidth_of_msb_false (by rw [BitVec.msb_eq_decide]; exact decide_eq_false (by omega)),
    BitVec.signExtend_eq_setWidth_of_msb_false (by rw [BitVec.msb_eq_decide]; exact decide_eq_false (by omega))]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := a.toNat) (by omega),
    Nat.mod_eq_of_lt (a := b.toNat) (by omega)]

/-- Pairs of values of `d` bits, in doublewords. -/
theorem merge_ok {d : Nat} (hd : d = 4 ∨ d = 5) {s : State} (hm : ∀ j < 16, s.zword .xmm13 (2 * j) = 1#16 ∧ s.zword .xmm13 (2 * j + 1) = BitVec.ofNat 16 (2 ^ d))
    {c : Nat → Nat} (h : ∀ e < 32, (s.zword .xmm0 e).toNat = c e ∧ c e < 2 ^ d) :
    WP isa (.block [zb .vpmaddwd .xmm0 .xmm0 .xmm13]) s fun s' => Same [.xmm0] s s' ∧
      ∀ i < 16, (s'.zword .xmm0 (2 * i % 32)).toNat = 2 ^ d * c (2 * i + 1) + c (2 * i) := by
  refine wp_dop (dupd_madd s .xmm0 .xmm0 .xmm13) fun s1 u1 => WP.block_nil ⟨u1.same, fun i hi => ?_⟩
  obtain ⟨a1, a2⟩ := h (2 * i) (by omega)
  obtain ⟨b1, b2⟩ := h (2 * i + 1) (by omega)
  have hp : 2 ^ d ≤ 32 := by rcases hd with rfl | rfl <;> decide
  have w := zdword_word s1 .xmm0 (2 * i)
  rw [show 2 * i / 2 = i by omega, show 2 * i % 2 = 0 by omega, u1.val i hi, (hm i hi).1, (hm i hi).2, Nat.mul_zero] at w
  have hq : (BitVec.ofNat 16 (2 ^ d)).toNat = 2 ^ d := by rw [BitVec.toNat_ofNat]; omega
  have hcb : 2 ^ d * c (2 * i + 1) ≤ 32 * 32 := Nat.mul_le_mul hp (by omega)
  rw [Nat.mod_eq_of_lt (show 2 * i < 32 by omega), w, muls_ofNat (by omega) (by decide), muls_ofNat (by omega) (by omega), a1, b1, hq, ← BitVec.ofNat_add,
    BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, show (1#16).toNat = 1 from rfl, Nat.mul_one, Nat.shiftRight_zero, Nat.add_comm, Nat.mul_comm]
  omega

/-- The constants of `cStep`. -/
structure KC (d : Nat) (s : State) : Prop where
  cc : CC d s
  pc : PC (if d < 10 then 2 * d else d) s
  mc : d < 10 → ∀ j < 16, s.zword .xmm13 (2 * j) = 1#16 ∧ s.zword .xmm13 (2 * j + 1) = BitVec.ofNat 16 (2 ^ d)
  rax : s.gpr .rax = BitVec.ofNat 64 (2 ^ (4 * d) - 1)
  r9 : s.gpr .r9 = s.syms zTbl

theorem KC.of {d : Nat} {s s' : State} (h : KC d s) (hv : ∀ r, r ∉ [XReg.xmm0, .xmm1, .xmm2, .xmm3] → ∀ e < 32, s'.zword r e = s.zword r e)
    (ha : s'.gpr .rax = s.gpr .rax) (h9 : s'.gpr .r9 = s.gpr .r9) (hs : s'.syms = s.syms) : KC d s' := by
  refine ⟨⟨fun e he => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_⟩, ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_⟩,
    fun hd j hj => ?_, by rw [ha]; exact h.rax, by rw [h9, hs]; exact h.r9⟩
  · rw [hv _ (by decide) e he]; exact h.cc.c12 e he
  · rw [hv _ (by decide) e he]; exact h.cc.c4 e he
  · rw [hv _ (by decide) e he]; exact h.cc.c5 e he
  · rw [hv _ (by decide) e he]; exact h.cc.c8 e he
  · rw [hv _ (by decide) e he, hv _ (by decide) e he, hv _ (by decide) e he, hv _ (by decide) e he]; exact h.cc.c e he
  · rw [hv _ (by decide) e he]; exact h.pc.c9 e he
  · rw [hv _ (by decide) e he]; exact h.pc.c10 e he
  · rw [hv _ (by decide) e he]; exact h.pc.c11 e he
  · rw [hv _ (by decide) _ (by omega), hv _ (by decide) _ (by omega)]; exact h.mc hd j hj

theorem x01 : ∀ r ∈ [XReg.xmm0, .xmm1], r ∈ [XReg.xmm0, .xmm1, .xmm2, .xmm3] := by decide

/-- 32 coefficients compressed, next to each other. -/
theorem cWords_ok {d : Nat} (hd : DS d) {s : State} (hc : KC d s) {v : Nat → Zq}
    (hv : ∀ e < 32, (s.zword .xmm0 e).toNat % 3329 = (v e).val ∧ (s.zword .xmm0 e).toNat < 10000) :
    WP isa (.block (comp ++ (if d < 10 then [zb .vpmaddwd .xmm0 .xmm0 .xmm13] else []) ++ pack (cRow d + 7))) s fun s' =>
      Same [.xmm0, .xmm1, .xmm2, .xmm3] s s' ∧
      ∀ P < 32 * d, (s'.zword .xmm1 (P / 16)).getLsbD (P % 16) = (Spec.MlKem.compress d (v (P / d))).testBit (P % d) := by
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (comp_ok hc.cc) fun s1 ⟨u1, v1⟩ => ?_
  have k1 := hc.of (fun r hr e he => u1.other r (fun h => hr (x01 r h)) e he) (by rw [u1.gpr]) (by rw [u1.gpr]) u1.syms
  have v1 : ∀ e < 32, (s1.zword .xmm0 e).toNat = Spec.MlKem.compress d (v e) ∧ Spec.MlKem.compress d (v e) < 2 ^ d := fun e he =>
    ⟨by rw [v1 e he, compW_eq hd (hv e he).1 (hv e he).2], Nat.mod_lt _ (Nat.two_pow_pos d)⟩
  obtain ⟨p10, p11, p4, p5⟩ := pr_rows
  by_cases h10 : d < 10
  · have hd' : d = 4 ∨ d = 5 := by rcases hd with rfl | rfl | h | h <;> omega
    have hr : PR (2 * d) (2 * ·) (cRow d + 4) ∧ cRow d + 4 + 6 ≤ 165 := by rcases hd' with rfl | rfl <;> [exact ⟨p4, by decide⟩; exact ⟨p5, by decide⟩]
    rw [ite_eq_left h10]
    have hpc := k1.pc
    rw [ite_eq_left h10] at hpc
    refine WP.mono (merge_ok hd' (k1.mc h10) v1) fun s2 ⟨u2, v2⟩ => ?_
    have hf : ∀ i < 16, (s2.zword .xmm0 (2 * i % 32)).toNat = 2 ^ d * Spec.MlKem.compress d (v (2 * i + 1)) + Spec.MlKem.compress d (v (2 * i)) ∧
        2 ^ d * Spec.MlKem.compress d (v (2 * i + 1)) + Spec.MlKem.compress d (v (2 * i)) < 2 ^ (2 * d) := fun i hi => ⟨v2 i hi, by
      have a := (v1 (2 * i) (by omega)).2
      have b := (v1 (2 * i + 1) (by omega)).2
      have c := Nat.mul_le_mul_left (2 ^ d) (Nat.succ_le_of_lt b)
      rw [Nat.mul_succ, ← Nat.pow_add, ← Nat.two_mul] at c
      omega⟩
    refine WP.mono (pack_ok (w := 2 * d) (N := 16) (p := (2 * ·)) ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_⟩ hr.1 hr.2
      (by rw [u2.gpr, u2.syms]; exact k1.r9) (by omega) (by omega) (by omega) hf) fun s3 ⟨u3, v3⟩ => ⟨((u1.trans u2).trans u3).mono (by decide), fun P hP => ?_⟩
    · rw [u2.other _ (by decide) e he]; exact hpc.c9 e he
    · rw [u2.other _ (by decide) e he]; exact hpc.c10 e he
    · rw [u2.other _ (by decide) e he]; exact hpc.c11 e he
    · rw [v3 P (by omega), Nat.testBit_two_pow_mul_add _ (v1 _ (by rcases hd' with rfl | rfl <;> omega)).2]
      split
      · rcases hd' with rfl | rfl
        · rw [show 2 * (P / (2 * 4)) = P / 4 by omega, show P % (2 * 4) = P % 4 by omega]
        · rw [show 2 * (P / (2 * 5)) = P / 5 by omega, show P % (2 * 5) = P % 5 by omega]
      · rcases hd' with rfl | rfl
        · rw [show 2 * (P / (2 * 4)) + 1 = P / 4 by omega, show P % (2 * 4) - 4 = P % 4 by omega]
        · rw [show 2 * (P / (2 * 5)) + 1 = P / 5 by omega, show P % (2 * 5) - 5 = P % 5 by omega]
  · have hd' : d = 10 ∨ d = 11 := by rcases hd with h | h | h | h <;> omega
    have hr : PR d id (cRow d + 4) ∧ cRow d + 4 + 6 ≤ 165 := by rcases hd' with rfl | rfl <;> [exact ⟨p10, by decide⟩; exact ⟨p11, by decide⟩]
    rw [ite_eq_right h10]
    have hpc := k1.pc
    rw [ite_eq_right h10] at hpc
    refine WP.block_nil (WP.mono (pack_ok (N := 32) (f := fun i => Spec.MlKem.compress d (v i)) hpc hr.1 hr.2 k1.r9 (by omega) (by omega) (by omega)
      fun i hi => by rw [id, Nat.mod_eq_of_lt hi]; exact v1 i hi) fun s3 ⟨u3, v3⟩ => ⟨(u1.trans u3).mono (by decide), fun P hP => v3 P (by omega)⟩)

/-! ## The masked store -/

theorem kSt_ok {n : Nat} (hn : State.bOn (BitVec.ofNat 64 (2 ^ n - 1)) = List.range n) (hn' : n ≤ 64) {o c : Reg} {x : XReg} {s : State}
    (ha : s.gpr c = BitVec.ofNat 64 (2 ^ n - 1)) (hw : (Covers [⟨s.gpr o, n⟩] s.wr)) :
    WP isa (.block [.kStore8 (at_ o 0) c x]) s fun s' => ∃ m, s' = { s with mem := m } ∧ Frame [⟨s.gpr o, n⟩] s.mem m ∧
      ∀ j < n, m (s.gpr o + BitVec.ofNat 64 j) = (s.zmm x).extractLsb' (8 * j) 8 := by
  have ea : s.ea (at_ o 0) = s.gpr o := by rw [ea_at, add_ofNat_zero]
  have hj : ∀ j ∈ List.range n, (⟨s.gpr o, n⟩ : Region).Contains (s.gpr o + BitVec.ofNat 64 j) 1 := fun j h =>
    Offset.contains_base _ (List.mem_range.mp h) (by have := List.mem_range.mp h; omega)
  refine WP.block_cons_iff.mpr ⟨{ s with mem := (List.range n).foldl (fun m j => m.writeW (s.gpr o + BitVec.ofNat 64 j) ((s.zmm x).extractLsb' (8 * j) 8)) s.mem }, ?_, WP.block_nil ⟨_, rfl, ?_, fun j hj => ?_⟩⟩
  rotate_left
  · exact foldl_bwrites_frame (fun j => (s.zmm x).extractLsb' (8 * j) 8) (List.range n) (fun j h => ⟨_, List.mem_singleton_self _, hj j h⟩) (Frame.refl _ _)
  · exact S4.foldl_bytes (fun j => (s.zmm x).extractLsb' (8 * j) 8) _ n _ (by omega) j hj
  · simp only [exec, State.storeMasked512B, ea, ha, hn]
    exact ifp (show ∀ j ∈ List.range n, InRegions s.wr (s.gpr o + BitVec.ofNat 64 j) 1 from
      fun j h => hw _ _ ⟨_, List.mem_singleton_self _, hj j h⟩) _ _

/-! ## A polynomial of the ciphertext -/

/-- After `i` groups of the polynomial `V`, the sum of those at `p` and `e`, from `σ`. -/
structure CI (d : Nat) (σ : State) (out p e : Addr) (V : Poly) (i : Nat) (s : State) : Prop where
  keep : Keep [.rcx, .rdi, .rdx, .r11] σ s
  syms : s.syms = σ.syms
  k : KC d s
  rdi : s.gpr .rdi = p + BitVec.ofNat 64 (64 * i)
  rdx : s.gpr .rdx = e + BitVec.ofNat 64 (64 * i)
  r11 : s.gpr .r11 = out + BitVec.ofNat 64 (4 * d * i)
  frame : Frame [⟨out, 32 * d⟩] σ.mem s.mem
  done : ∀ P < 32 * d * i, (s.mem (out + BitVec.ofNat 64 (P / 8))).getLsbD (P % 8) = (Spec.MlKem.compress d V[P / d]!).testBit (P % d)

theorem KC.one {d : Nat} {r : Reg} {v : BitVec 64} {s s' : State} (o : One r v s s') (h : KC d s) (ha : r ≠ .rax) (h9 : r ≠ .r9) : KC d s' :=
  h.of (fun r _ e _ => o.zw r e) (o.keep.gpr (by simpa using Ne.symm ha)) (o.keep.gpr (by simpa using Ne.symm h9)) o.syms

theorem CI.rcx {d : Nat} {σ : State} {out p e : Addr} {V : Poly} {i : Nat} {v : BitVec 64} {s s' : State} (o : One .rcx v s s')
    (h : CI d σ out p e V i s) : CI d σ out p e V i s' where
  keep := (h.keep.trans o.keep).mono (by decide)
  syms := o.syms.trans h.syms
  k := h.k.one o (by decide) (by decide)
  rdi := by rw [o.keep.gpr (by decide)]; exact h.rdi
  rdx := by rw [o.keep.gpr (by decide)]; exact h.rdx
  r11 := by rw [o.keep.gpr (by decide)]; exact h.r11
  frame := by rw [o.mem]; exact h.frame
  done := by rw [o.mem]; exact h.done

/-- The sum of the polynomials of words at `p` and `e`. -/
def SumIs (m : Mem) (p e : Addr) (V : Poly) : Prop := ∀ n < 256,
  ((wordAt m p n).toNat + (wordAt m e n).toNat) % 3329 = (V[n]!).val ∧ (wordAt m p n).toNat + (wordAt m e n).toNat < 10000

theorem zmm_bit (s : State) (r : XReg) {b : Nat} (hb : b < 512) : (s.zmm r).getLsbD b = (s.zword r (b / 16)).getLsbD (b % 16) := by
  rw [← zmm_word s r (by omega), BitVec.getLsbD_extractLsb', show 8 * (2 * (b / 16)) + b % 16 = b by omega]
  simp [Nat.mod_lt b (show 0 < 8 * 2 by decide)]

section
variable {d : Nat} (hd : DS d) {σ : State} {out p e : Addr} {V : Poly} (hV : SumIs σ.mem p e V)
  (hp : Covers [⟨p, 512⟩] (σ.rd ++ σ.wr)) (he : Covers [⟨e, 512⟩] (σ.rd ++ σ.wr)) (ho : Covers [⟨out, 32 * d⟩] σ.wr)
  (dp : Region.Disjoint ⟨p, 512⟩ ⟨out, 32 * d⟩) (de : Region.Disjoint ⟨e, 512⟩ ⟨out, 32 * d⟩)
include hd hV hp he ho dp de

theorem c_step {i : Nat} (hi : i < 8) {s : State} (h : CI d σ out p e V i s) :
    WP isa (.block (cStep d)) s fun s' => CI d σ out p e V (i + 1) s' ∧ s'.gpr .rcx = s.gpr .rcx := by
  have hd' : 4 ≤ d ∧ d ≤ 11 := by rcases hd with rfl | rfl | rfl | rfl <;> decide
  have hdi : 4 * d * i + 4 * d ≤ 32 * d := by rw [← Nat.mul_succ, Nat.mul_assoc, Nat.mul_comm d, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right d (by omega)
  have wf : ∀ {q : Addr}, Region.Disjoint ⟨q, 512⟩ ⟨out, 32 * d⟩ → ∀ n < 256, wordAt s.mem q n = wordAt σ.mem q n := fun dq n hn =>
    h.frame.readW (r := ⟨_, 512⟩) (Offset.contains_base _ (by omega) (by omega)) (fun r hr => by rw [List.mem_singleton.mp hr]; exact dq) (by decide)
  have rr : ∀ {q : Addr}, Covers [⟨q, 512⟩] (σ.rd ++ σ.wr) → InRegions (s.rd ++ s.wr) (q + BitVec.ofNat 64 (64 * i)) 64 := fun cq => by
    rw [h.keep.2.1, h.keep.2.2]
    exact cq _ _ ⟨_, List.mem_singleton_self _, Offset.contains_base _ (by omega) (by omega)⟩
  rw [show cStep d = ([.vmovdqu32Load .xmm0 (at_ .rdi 0)] : List Instr) ++ (([.vmovdqu32Load .xmm1 (at_ .rdx 0)] : List Instr) ++
    (([zb .vpaddw .xmm0 .xmm0 .xmm1] : List Instr) ++ ((comp ++ (if d < 10 then [zb .vpmaddwd .xmm0 .xmm0 .xmm13] else []) ++ pack (cRow d + 7)) ++
    (([.kStore8 (at_ .r11 0) .rax .xmm1] : List Instr) ++ (([.alu .add .rdi (.imm 64), .alu .add .rdx (.imm 64)] : List Instr) ++
      ([.alu .add .r11 (.imm (BitVec.ofNat 32 (4 * d)))] : List Instr)))))) from by simp only [cStep, List.append_assoc]; rfl]
  have ea1 : s.ea (at_ .rdi 0) = p + BitVec.ofNat 64 (64 * i) := by rw [ea_at, add_ofNat_zero, h.rdi]
  refine WP.block_append_iff.mpr (WP.mono (zload_ok (by rw [ea1]; exact rr hp)) fun s1 u1 => ?_)
  have ea2 : s1.ea (at_ .rdx 0) = e + BitVec.ofNat 64 (64 * i) := by rw [ea_at, add_ofNat_zero, u1.gpr, h.rdx]
  refine WP.block_append_iff.mpr (WP.mono (zload_ok (by rw [ea2, u1.rd, u1.wr]; exact rr he)) fun s2 u2 => ?_)
  refine WP.block_append_iff.mpr (wp_zop (upd_addw s2 .xmm0 .xmm0 .xmm1) fun s3 u3 => WP.block_nil (WP.block_append_iff.mpr ?_))
  have S3 : Same [.xmm0, .xmm1] s s3 := ((u1.same.trans u2.same).trans u3.same).mono (by decide)
  have k3 : KC d s3 := h.k.of (fun r hr e he => S3.other r (fun h => hr (x01 r h)) e he) (by rw [S3.gpr]) (by rw [S3.gpr]) S3.syms
  refine WP.mono (cWords_ok hd k3 (v := fun e => V[32 * i + e]!) fun t ht => ?_) fun s4 ⟨S4, v4⟩ => WP.block_append_iff.mpr ?_
  · obtain ⟨a, b⟩ := hV (32 * i + t) (by omega)
    have : (s3.zword .xmm0 t).toNat = (wordAt σ.mem p (32 * i + t)).toNat + (wordAt σ.mem e (32 * i + t)).toNat := by
      rw [u3.val t ht, u2.other _ (by decide) t ht, u1.val t ht, u2.val t ht, ea1, ea2, u1.mem, show 64 * i = 2 * (32 * i) by omega, wordAt_off, wordAt_off,
        wf dp _ (by omega), wf de _ (by omega), BitVec.toNat_add]
      omega
    rw [this]; exact ⟨a, b⟩
  have S := (S3.trans S4).mono (ds' := [.xmm0, .xmm1, .xmm2, .xmm3]) (by decide)
  have k4 : KC d s4 := h.k.of S.other (by rw [S.gpr]) (by rw [S.gpr]) S.syms
  have hon : State.bOn (BitVec.ofNat 64 (2 ^ (4 * d) - 1)) = List.range (4 * d) := by rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel
  have r4 : s4.gpr .r11 = out + BitVec.ofNat 64 (4 * d * i) := by rw [S.gpr, h.r11]
  have hin : (⟨out, 32 * d⟩ : Region).Contains (out + BitVec.ofNat 64 (4 * d * i)) (4 * d) := Offset.contains_base _ hdi (by omega)
  refine WP.mono (kSt_ok hon (by omega) k4.rax (by rw [r4, S.wr, h.keep.2.2]; exact (Covers.one ⟨_, List.mem_singleton_self _, hin⟩).trans ho)) fun s5 ⟨m, e5, f5, v5⟩ => ?_
  rw [r4, S.mem] at f5
  rw [r4] at v5
  have g5 : s5.gpr = s.gpr := by rw [e5]; exact S.gpr
  have k5 : KC d s5 := k4.of (fun r _ e _ => by rw [e5]; rfl) (by rw [e5]) (by rw [e5]) (by rw [e5])
  have K5 : Keep [] s s5 := ⟨fun r _ => by rw [g5], by rw [e5]; exact S.rd, by rw [e5]; exact S.wr⟩
  have m5 : s5.mem = m := by rw [e5]
  have y5 : s5.syms = s.syms := by rw [e5]; exact S.syms
  clear e5
  have F5 : Frame [⟨out, 32 * d⟩] s.mem m := f5.sub fun r hr => by
    rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_singleton_self _, Offset.sub_base _ hdi⟩
  have D5 : ∀ P < 32 * d * (i + 1), (m (out + BitVec.ofNat 64 (P / 8))).getLsbD (P % 8) = (Spec.MlKem.compress d V[P / d]!).testBit (P % d) := fun P hP => by
    have e1 : 32 * d * i = 8 * (4 * d * i) := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    have e2 : 32 * d * i = d * (32 * i) := by rw [Nat.mul_comm 32, Nat.mul_assoc]
    rw [Nat.mul_succ] at hP
    by_cases hPi : P < 32 * d * i
    · rw [f5.bytes (R := ⟨out, 4 * d * i⟩) (fun r hr => by
        rw [List.mem_singleton.mp hr]; exact Offset.base_disjoint out (Nat.le_refl _) (by omega)) (show 4 * d * i ≤ _ by omega) (show P / 8 < 4 * d * i by omega)]
      exact h.done P hPi
    · obtain ⟨Q, rfl⟩ : ∃ Q, P = 32 * d * i + Q := ⟨P - 32 * d * i, by omega⟩
      have a := v5 (Q / 8) (by omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at a
      rw [show (32 * d * i + Q) / 8 = 4 * d * i + Q / 8 by omega, a, BitVec.getLsbD_extractLsb', show 8 * (Q / 8) + (32 * d * i + Q) % 8 = Q by omega,
        zmm_bit _ _ (by omega), v4 Q (by omega), e2, Nat.mul_add_div (by omega), Nat.mul_add_mod]
      simp [Nat.mod_lt _ (show 0 < 8 by decide)]
  refine WP.block_append_iff.mpr (WP.mono (add2_ok s5 .rdi .rdx (c := 64) (c' := 64) (by decide) (by decide)) fun s7 ⟨s6, o6, o7⟩ =>
    WP.mono (add_ok s7 .r11 (c := 4 * d) (by omega)) fun s8 o8 => ⟨?_, by
      rw [o8.keep.gpr (by decide), o7.keep.gpr (by decide), o6.keep.gpr (by decide), g5]⟩)
  have m8 : s8.mem = m := by rw [o8.mem, o7.mem, o6.mem, m5]
  exact {
    keep := ((((h.keep.trans K5).trans o6.keep).trans o7.keep).trans o8.keep).mono (by decide)
    syms := by rw [o8.syms, o7.syms, o6.syms, y5]; exact h.syms
    k := ((k5.one o6 (by decide) (by decide)).one o7 (by decide) (by decide)).one o8 (by decide) (by decide)
    rdi := by rw [o8.keep.gpr (by decide), o7.keep.gpr (by decide), o6.val, g5, h.rdi]; exact ptr_step ..
    rdx := by rw [o8.keep.gpr (by decide), o7.val, o6.keep.gpr (by decide), g5, h.rdx]; exact ptr_step ..
    r11 := by rw [o8.val, o7.keep.gpr (by decide), o6.keep.gpr (by decide), g5, h.r11]; exact ptr_step ..
    frame := by rw [m8]; exact h.frame.trans F5
    done := by rw [m8]; exact D5 }

theorem cLoop_ok (hk : KC d σ) (h1 : σ.gpr .rdi = p) (h2 : σ.gpr .rdx = e) (h3 : σ.gpr .r11 = out) :
    WP isa (rcxLoop 8 (cStep d)) σ (CI d σ out p e V 8) :=
  rcxLoop_ok (by decide) (by decide) (CI d σ out p e V) (fun _ _ _ _ o h => h.rcx o) (fun i hi s h => c_step hd hV hp he ho dp de hi h) {
    keep := Keep.refl _ _
    syms := rfl
    k := hk
    rdi := by rw [h1, Nat.mul_zero, add_ofNat_zero]
    rdx := by rw [h2, Nat.mul_zero, add_ofNat_zero]
    r11 := by rw [h3, Nat.mul_zero, add_ofNat_zero]
    frame := Frame.refl _ _
    done := fun _ h => absurd h (Nat.not_lt_zero _) }

end

theorem cRows_ok {d : Nat} (hd : DS d) {s : State} (h9 : s.gpr .r9 = s.syms zTbl) (hq : ∀ e < 32, s.zword .xmm15 e = 3329#16) :
    WP isa (.block (cRows d)) s fun s' => KC d s' ∧ Keep [.rax] s s' ∧ s'.mem = s.mem ∧ s'.syms = s.syms := by
  obtain ⟨o, ⟨c, p, ho⟩, e⟩ : ∃ o, (CR d o ∧ PR (if d < 10 then 2 * d else d) (if d < 10 then (2 * ·) else id) (o + 4) ∧ o ≤ 148) ∧ cRows d =
      ([(.xmm12, o), (.xmm4, o + 1), (.xmm5, o + 2), (.xmm8, o + 3), (.xmm9, o + 4), (.xmm10, o + 5), (.xmm11, o + 6), (.xmm6, 79), (.xmm7, 83),
        (.xmm14, 82)] : List (XReg × Nat)).map (fun p => zrow p.1 p.2) ++ (([.movImm64 .rax (BitVec.ofNat 64 (2 ^ (4 * d) - 1))] : List Instr) ++
          (if d < 10 then [zrow .xmm13 (154 + d)] else [])) := by
    rcases hd with rfl | rfl | rfl | rfl
    · exact ⟨118, ⟨cr_rows.1, pr_rows.1, by decide⟩, rfl⟩
    · exact ⟨128, ⟨cr_rows.2.1, pr_rows.2.1, by decide⟩, rfl⟩
    · exact ⟨138, ⟨cr_rows.2.2.1, pr_rows.2.2.1, by decide⟩, rfl⟩
    · exact ⟨148, ⟨cr_rows.2.2.2, pr_rows.2.2.2, by decide⟩, rfl⟩
  rw [e, WP.block_append_iff]
  refine WP.mono (zrows_ok _ (by simp only [List.map_cons, List.map_nil]; decide) (fun p hp => ?_) h9) fun s1 ⟨u1, v1⟩ => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      dsimp only
      omega
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.map_cons, List.map_nil] at v1 u1
  obtain ⟨v12, v4, v5, v8, v9, v10, v11, v6, v7, v14⟩ := v1
  have o2 : One .rax (BitVec.ofNat 64 (2 ^ (4 * d) - 1)) s1 (s1.setReg .rax (BitVec.ofNat 64 (2 ^ (4 * d) - 1))) := one_of ..
  refine WP.block_append_iff.mpr (WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ?_⟩)
  generalize s1.setReg .rax (BitVec.ofNat 64 (2 ^ (4 * d) - 1)) = s2 at o2
  have fin : ∀ {s3 : State}, Same [.xmm13] s2 s3 → (d < 10 → ∀ e < 32, s3.zword .xmm13 e = rowW (154 + d) e) →
      KC d s3 ∧ Keep [.rax] s s3 ∧ s3.mem = s.mem ∧ s3.syms = s.syms := fun {s3} u3 v13 => by
    have z : ∀ r, r ≠ .xmm13 → ∀ e < 32, s3.zword r e = s1.zword r e := fun r hr e he => by rw [u3.other r (by simpa using hr) e he, o2.zw]
    refine ⟨⟨⟨fun e he => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_, fun e he => ⟨?_, ?_, ?_, ?_⟩⟩, ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_⟩,
      fun h j hj => ?_, by rw [u3.gpr]; exact o2.val, by rw [u3.gpr, o2.keep.gpr (by decide), u1.gpr, u3.syms, o2.syms, u1.syms]; exact h9⟩,
      ⟨fun r hr => by rw [u3.gpr, o2.keep.gpr hr, u1.gpr], by rw [u3.rd, o2.keep.2.1, u1.rd], by rw [u3.wr, o2.keep.2.2, u1.wr]⟩,
      by rw [u3.mem, o2.mem, u1.mem], by rw [u3.syms, o2.syms, u1.syms]⟩
    · rw [z _ (by decide) e he, v12 e he]; exact (c e he).1.1
    · rw [z _ (by decide) e he, v4 e he]; exact (c e he).1.2.1
    · rw [z _ (by decide) e he, v5 e he]; exact (c e he).1.2.2
    · rw [z _ (by decide) e he, v8 e he]; exact (c e he).2
    · rw [z _ (by decide) e he, v6 e he]; exact (c_rows e he).1
    · rw [z _ (by decide) e he, v7 e he]; exact (c_rows e he).2
    · rw [z _ (by decide) e he, v14 e he]; exact (one_rows e he).2.1.2.2.2
    · rw [z _ (by decide) e he, u1.other _ (by decide) e he]; exact hq e he
    · rw [z _ (by decide) e he, v9 e he]; exact (p e he).1
    · rw [z _ (by decide) e he, v10 e he]; exact (p e he).2.1
    · rw [z _ (by decide) e he, v11 e he]; exact (p e he).2.2.1
    · rw [v13 h _ (by omega), v13 h _ (by omega)]
      rcases hd with rfl | rfl | rfl | rfl
      · omega
      · omega
      · exact ⟨(mg_rows j hj).1, (mg_rows j hj).2.1⟩
      · exact ⟨(mg_rows j hj).2.2.1, (mg_rows j hj).2.2.2⟩
  split
  · rename_i h
    refine WP.mono (ztbl_ok (by omega) (by rw [o2.keep.gpr (by decide), u1.gpr, o2.syms, u1.syms]; exact h9)) fun s3 u3 => fin u3.same fun _ => u3.val
  · rename_i h
    exact WP.block_nil (fin ⟨fun _ _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩ fun h' => absurd h' h)

/-- `ByteEncode_d`, from its bits. -/
theorem enc_bytes {d : Nat} (hd : 0 < d) {m : Mem} {out : Addr} {F : Vector Nat Spec.MlKem.n} (hF : ∀ a ∈ F.toList, a < 2 ^ d)
    (h : ∀ P < 32 * d * 8, (m (out + BitVec.ofNat 64 (P / 8))).getLsbD (P % 8) = (F[P / d]!).testBit (P % d)) :
    bytesAt m out (32 * d) = Spec.MlKem.byteEncode d F := by
  refine VG.Proof.MlKem.bytesAt_eq! (VG.Proof.MlKem.byteEncode_length d _) fun k hk => ?_
  rw [VG.Proof.MlKem.byteEncode_getElem hd hF hk]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hb := h (8 * k + j) (by omega)
  rw [show (8 * k + j) / 8 = k by omega, show (8 * k + j) % 8 = j by omega] at hb
  rw [hb, BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq (x := _ / _), Nat.div_div_eq_div_mul, ← Nat.pow_add, VG.Proof.MlKem.digits_bit hd hF, decide_eq_true hj, Bool.true_and,
    Nat.testBit_eq_decide_div_mod_eq]
  have hn : (8 * k + j) / d < 256 := Nat.div_lt_of_lt_mul (by omega)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [Vector.length_toList]; exact hn), getElem!_pos F _ hn]
  simp

/-- The bytes of a polynomial of the ciphertext, from their bits. -/
theorem c_bytes {d : Nat} (hd : 0 < d) {m : Mem} {out : Addr} {V : Poly}
    (h : ∀ P < 32 * d * 8, (m (out + BitVec.ofNat 64 (P / 8))).getLsbD (P % 8) = (Spec.MlKem.compress d V[P / d]!).testBit (P % d)) :
    bytesAt m out (32 * d) = Spec.MlKem.compressEncode d V := by
  refine enc_bytes hd (fun a ha => ?_) fun P hP => ?_
  · rw [Vector.toList_map] at ha
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    exact Nat.mod_lt _ (Nat.two_pow_pos d)
  · have hn : P / d < 256 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm 32, Nat.mul_assoc] at hP; exact hP)
    rw [h P hP, getElem!_pos V _ hn, getElem!_pos (V.map (Spec.MlKem.compress d)) _ hn, Vector.getElem_map]

/-! ## `μ` -/

/-- 16 words. -/
theorem yload_ok {s : State} {d : XReg} {m : MemOp} (h : InRegions (s.rd ++ s.wr) (s.ea m) 32) :
    WP isa (.block [.vmovdquLoad .l256 d m]) s fun s' => Same [d] s s' ∧ ∀ e < 16, s'.zword d e = wordAt s.mem (s.ea m) e := by
  refine WP.block_cons_iff.mpr ⟨s.setV .l256 d ((s.mem.readW (s.ea m) 256).extractLsb' 0 128) ((s.mem.readW (s.ea m) 256).extractLsb' 128 128), by
    simp only [exec, State.load256]
    rw [ifp h]; rfl, WP.block_nil ⟨⟨fun r hr e _ => ?_, rfl, rfl, rfl, rfl, rfl⟩, fun e he => ?_⟩⟩
  · have hr : r ≠ d := by simpa using hr
    simp [State.zword, State.zlane, State.lane, State.setV, hr]
  · have : (s.setV .l256 d ((s.mem.readW (s.ea m) 256).extractLsb' 0 128) ((s.mem.readW (s.ea m) 256).extractLsb' 128 128)).zword d e =
        (s.mem.readW (s.ea m) 256).extractLsb' (8 * (2 * e)) (8 * 2) := by
      have hl : ∀ {v : BitVec 256} {l : Nat}, l < 2 → (s.setV .l256 d (v.extractLsb' 0 128) (v.extractLsb' 128 128)).zlane d l = v.extractLsb' (128 * l) 128 :=
        fun {v l} h => by rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl <;> simp [State.zlane, State.lane, State.setV]
      rw [State.zword, hl (by omega)]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [word, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, decide_eq_true (show 16 * (e % 8) + i < 128 by omega)]
      exact congrArg _ (by omega)
    rw [this, readW_extract _ _ (by omega)]
    rfl

/-- A coefficient of `μ`, from the word `w` with its bit. -/
theorem mu_word (w : BitVec 16) {b : Nat} (hb : b < 16) :
    (mulWordsSigned (w * BitVec.ofNat 16 (2 ^ (15 - b))) 1#16).extractLsb' 16 16 &&& 1665#16 = if w.getLsbD b then 1665#16 else 0#16 := by
  have h15 : (w * BitVec.ofNat 16 (2 ^ (15 - b))).msb = w.getLsbD b := by
    rw [show BitVec.ofNat 16 (2 ^ (15 - b)) = BitVec.twoPow 16 (15 - b) from BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_twoPow, BitVec.toNat_ofNat]),
      BitVec.mul_twoPow_eq_shiftLeft, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft]
    simp [show ¬ 15 < 15 - b by omega, show 15 - (15 - b) = b by omega]
  rw [hi_one]
  generalize w * BitVec.ofNat 16 (2 ^ (15 - b)) = x at h15
  rw [← h15]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_sshiftRight]
  by_cases h0 : i = 0
  · subst h0
    rw [BitVec.msb_eq_getLsbD_last]
    cases h : x.getLsbD (16 - 1) <;> simp_all
  · cases x.msb <;> simp [hi, show ¬ 15 + i < 16 by omega]

/-- `μ`. -/
abbrev muF (s : State) : Poly := Spec.MlKem.decodeDecompress 1 (bytesAt s.mem (s.gpr .r8) 32)

theorem muF_val (s : State) {n : Nat} (hn : n < 256) :
    ((muF s)[n]!).val = if (wordAt s.mem (s.gpr .r8) (n / 16)).getLsbD (n % 16) then 1665 else 0 := by
  have h := dd_get (d := 1) (by decide) (bytesAt s.mem (s.gpr .r8) 32) 0 hn
  rw [List.drop_zero, List.take_of_length_le (by rw [VG.Proof.MlKem.bytesAt_length]), Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.one_mul] at h
  have hw := word_num s.mem (s.gpr .r8) (n := 32) (k := 2 * (n / 16)) (by omega)
  have hb : (wordAt s.mem (s.gpr .r8) (n / 16)).getLsbD (n % 16) = decide (num (bytesAt s.mem (s.gpr .r8) 32) / 2 ^ n % 2 ^ 1 = 1) := by
    change (s.mem.readW (s.gpr .r8 + BitVec.ofNat 64 (2 * (n / 16))) 16).toNat.testBit (n % 16) = _
    rw [hw, Nat.testBit_mod_two_pow, Nat.testBit_eq_decide_div_mod_eq, Nat.div_div_eq_div_mul, ← Nat.pow_add,
      show 8 * (2 * (n / 16)) + n % 16 = n by omega, decide_eq_true (Nat.mod_lt n (show 0 < 16 by decide)), Bool.true_and]
  rw [h, hb]
  have : num (bytesAt s.mem (s.gpr .r8) 32) / 2 ^ n % 2 ^ 1 = 0 ∨ num (bytesAt s.mem (s.gpr .r8) 32) / 2 ^ n % 2 ^ 1 = 1 := by omega
  rcases this with e | e
  all_goals rw [e]; rfl

theorem mu_rows : ∀ e < 32, rowW 160 e = BitVec.ofNat 16 (e / 16) ∧ rowW 80 e = 2#16 ∧ rowW 161 e = BitVec.ofNat 16 (2 ^ (15 - e % 16)) ∧
    rowW 82 e = 1#16 ∧ rowW 81 e = 1665#16 := by decide +kernel

/-- The registers `encrypt` writes. -/
abbrev ecRegs : List Reg := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]

/-- The place of `e₂`. -/
abbrev e2P (L : Kem) (s : State) : Addr := s.gpr .rcx + BitVec.ofNat 64 (512 * (2 * L.k))

/-- What `encrypt` writes before the ciphertext. -/
abbrev eW (L : Kem) (s : State) : List Region := [⟨s.gpr .r9, kScrE⟩, ⟨e2P L s, 512⟩]

/-- A coefficient of `μ`. -/
abbrev muW (s : State) (n : Nat) : BitVec 16 := if (wordAt s.mem (s.gpr .r8) (n / 16)).getLsbD (n % 16) then 1665#16 else 0#16

/-- After `i` registers of `e₂ + μ`. -/
structure UM (L : Kem) (s₀ : State) (i : Nat) (s : State) : Prop extends Base ecRegs (eW L s₀) s₀ s where
  r8 : s.gpr .r8 = s₀.gpr .r9
  rdi : s.gpr .rdi = s₀.gpr .rdi
  rsi : s.gpr .rsi = s₀.gpr .rsi
  rdx : s.gpr .rdx = s₀.gpr .rdx
  rcx : s.gpr .rcx = s₀.gpr .rcx
  r11 : s.gpr .r11 = s₀.gpr .r9
  rax : s.gpr .rax = e2P L s₀ + BitVec.ofNat 64 (64 * i)
  c1 : ∀ e < 16, s.zword .xmm1 e = wordAt s₀.mem (s₀.gpr .r8) e
  c2 : ∀ e < 32, s.zword .xmm2 e = BitVec.ofNat 16 (e / 16 + 2 * i)
  c : ∀ e < 32, s.zword .xmm3 e = 2#16 ∧ s.zword .xmm4 e = BitVec.ofNat 16 (2 ^ (15 - e % 16)) ∧ s.zword .xmm5 e = 1#16 ∧ s.zword .xmm6 e = 1665#16
  done : ∀ n < 256, wordAt s.mem (e2P L s₀) n = wordAt s₀.mem (e2P L s₀) n + if n < 32 * i then muW s₀ n else 0#16

theorem UM.r10 {L : Kem} {s₀ : State} {i : Nat} {v : BitVec 64} {s s' : State} (o : One .r10 v s s') (h : UM L s₀ i s) : UM L s₀ i s' where
  toBase := h.toBase.one o (by decide) (by decide)
  r8 := by rw [o.keep.gpr (by decide)]; exact h.r8
  rdi := by rw [o.keep.gpr (by decide)]; exact h.rdi
  rsi := by rw [o.keep.gpr (by decide)]; exact h.rsi
  rdx := by rw [o.keep.gpr (by decide)]; exact h.rdx
  rcx := by rw [o.keep.gpr (by decide)]; exact h.rcx
  r11 := by rw [o.keep.gpr (by decide)]; exact h.r11
  rax := by rw [o.keep.gpr (by decide)]; exact h.rax
  c1 e he := by rw [o.zw]; exact h.c1 e he
  c2 e he := by rw [o.zw]; exact h.c2 e he
  c e he := by rw [o.zw, o.zw, o.zw, o.zw]; exact h.c e he
  done := by rw [o.mem]; exact h.done

section
open KpkeEnc (EP rW tB yHat prods)

variable {L : Kem} {s₀ : State} (E : EP L s₀) (W : PS L)
include E W

theorem mu_step {i : Nat} (hi : i < 8) {s : State} (h : UM L s₀ i s) :
    WP isa (.block muStep) s fun s' => UM L s₀ (i + 1) s' ∧ s'.gpr .r10 = s.gpr .r10 := by
  have hk := W.ct.2.2.2.1
  have ce : (⟨s₀.gpr .rcx, 512 * (2 * L.k + 1)⟩ : Region).Contains (e2P L s₀ + BitVec.ofNat 64 (64 * i)) 64 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact Offset.contains_base _ (by omega) (by omega)
  have hwr : InRegions s.wr (e2P L s₀ + BitVec.ofNat 64 (64 * i)) 64 := by
    rw [h.keep.2.2, E.wr]; exact ⟨_, by simp, ce⟩
  refine wp_zop (upd_permw s .xmm0 .xmm2 .xmm1) fun s1 u1 => wp_zop (upd_mullw s1 .xmm0 .xmm0 .xmm4) fun s2 u2 =>
    wp_zop (upd_mulhw s2 .xmm0 .xmm0 .xmm5) fun s3 u3 => wp_zop (upd_and s3 .xmm0 .xmm0 .xmm6) fun s4 u4 => ?_
  have S4 : Same [.xmm0] s s4 := (((u1.same.trans u2.same).trans u3.same).trans u4.same).mono (by decide)
  have v4 : ∀ e < 32, s4.zword .xmm0 e = muW s₀ (32 * i + e) := fun e he => by
    obtain ⟨_, c4, c5, c6⟩ := h.c e he
    rw [u4.val e he, u3.val e he, u3.other .xmm6 (by decide) e he, u2.other .xmm6 (by decide) e he, u1.other .xmm6 (by decide) e he, c6, u2.val e he,
      u2.other .xmm5 (by decide) e he, u1.other .xmm5 (by decide) e he, c5, u1.val e he, u1.other .xmm4 (by decide) e he, c4, h.c2 e he, BitVec.toNat_ofNat,
      show (e / 16 + 2 * i) % 2 ^ 16 % 32 = e / 16 + 2 * i by omega, h.c1 _ (by omega), NttR.lo_mul, mu_word _ (Nat.mod_lt _ (by decide)), muW,
      show (32 * i + e) / 16 = e / 16 + 2 * i by omega, show (32 * i + e) % 16 = e % 16 by omega]
  have ea4 : s4.ea (at_ .rax 0) = e2P L s₀ + BitVec.ofNat 64 (64 * i) := by rw [ea_at, add_ofNat_zero, S4.gpr, h.rax]
  refine (WP.block_append_iff (M := isa) (l₁ := ([.vmovdqu32Load .xmm7 (at_ .rax 0)] : List Instr))).mpr
    (WP.mono (zload_ok (by rw [ea4, S4.rd, S4.wr]; obtain ⟨r, a, b⟩ := hwr; exact ⟨r, List.mem_append_right _ a, b⟩)) fun s5 u5 => ?_)
  refine wp_zop (upd_addw s5 .xmm0 .xmm0 .xmm7) fun s6 u6 => ?_
  have S6 : Same [.xmm0, .xmm7] s s6 := ((S4.trans u5.same).trans u6.same).mono (by decide)
  have ea6 : s6.ea (at_ .rax 0) = e2P L s₀ + BitVec.ofNat 64 (64 * i) := by rw [ea_at, add_ofNat_zero, S6.gpr, h.rax]
  have v6 : ∀ e < 32, s6.zword .xmm0 e = wordAt s₀.mem (e2P L s₀) (32 * i + e) + muW s₀ (32 * i + e) := fun e he => by
    rw [u6.val e he, u5.other _ (by decide) e he, v4 e he, u5.val e he, ea4, S4.mem, show 64 * i = 2 * (32 * i) by omega, wordAt_off,
      h.done _ (by omega), ite_eq_right (by omega), BitVec.add_zero, BitVec.add_comm]
  refine (WP.block_append_iff (M := isa) (l₁ := ([.vmovdqu32Store (at_ .rax 0) .xmm0] : List Instr))).mpr
    (WP.mono (zstore_ok (by rw [ea6, S6.wr]; exact hwr)) fun s7 e7 => ?_)
  rw [ea6, S6.mem] at e7
  have z7 : ∀ r e, s7.zword r e = s6.zword r e := fun r e => by rw [e7]; rfl
  have g7 : s7.gpr = s.gpr := by rw [e7]; exact S6.gpr
  have m7 : s7.mem = s.mem.writeW (e2P L s₀ + BitVec.ofNat 64 (64 * i)) (s6.zmm .xmm0) := by rw [e7]
  have b7 : Base ecRegs (eW L s₀) s₀ s7 := {
    keep := by rw [e7]; exact (h.toBase.same S6 (by decide)).keep
    frame := by
      rw [m7]
      exact h.frame.writeW (r := ⟨e2P L s₀, 512⟩) (by simp) _ (Offset.contains_base _ (by omega) (by omega))
    r9 := by rw [e7]; exact (h.toBase.same S6 (by decide)).r9
    q := fun e he => by rw [z7]; exact (h.toBase.same S6 (by decide)).q e he }
  clear e7
  have d7 : ∀ n < 256, wordAt s7.mem (e2P L s₀) n = wordAt s₀.mem (e2P L s₀) n + if n < 32 * (i + 1) then muW s₀ n else 0#16 := fun n hn => by
    rw [m7, wordAt_write512 _ _ (by omega) _ (by omega)]
    split
    · rename_i hni
      rw [zmm_word _ _ (by omega), v6 _ (by omega), show 32 * i + n % 32 = n by omega, ite_eq_left (by omega)]
    · rename_i hni
      rw [h.done n hn]
      exact congrArg _ (ite_congr (by simp only [eq_iff_iff]; omega) (fun _ => rfl) fun _ => rfl)
  refine wp_zop (upd_addw s7 .xmm2 .xmm2 .xmm3) fun s8 u8 => WP.mono (add_ok s8 .rax (c := 64) (by decide)) fun s9 o9 => ⟨?_, by
    rw [o9.keep.gpr (by decide), u8.gpr, g7]⟩
  have z9 : ∀ r, r ∉ [XReg.xmm0, .xmm7, .xmm2] → ∀ e < 32, s9.zword r e = s.zword r e := fun r hr e he => by
    rw [o9.zw, u8.other _ (fun h => hr (by simp [h])) e he, z7, S6.other r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; exact h.elim .inl fun h => .inr (.inl h))) e he]
  have g9 : ∀ r, r ≠ .rax → s9.gpr r = s.gpr r := fun r hr => by rw [o9.keep.gpr (by simpa using hr), u8.gpr, g7]
  exact {
    toBase := (b7.same u8.same (by decide)).one o9 (by decide) (by decide)
    r8 := by rw [g9 _ (by decide)]; exact h.r8
    rdi := by rw [g9 _ (by decide)]; exact h.rdi
    rsi := by rw [g9 _ (by decide)]; exact h.rsi
    rdx := by rw [g9 _ (by decide)]; exact h.rdx
    rcx := by rw [g9 _ (by decide)]; exact h.rcx
    r11 := by rw [g9 _ (by decide)]; exact h.r11
    rax := by rw [o9.val, u8.gpr, g7, h.rax]; exact ptr_step ..
    c1 := fun e he => by rw [z9 _ (by decide) e (by omega)]; exact h.c1 e he
    c2 := fun e he => by
      rw [o9.zw, u8.val e he, z7, z7, S6.other _ (by decide) e he, S6.other _ (by decide) e he, h.c2 e he, (h.c e he).1, ← BitVec.ofNat_add]; rfl
    c := fun e he => by rw [z9 _ (by decide) e he, z9 _ (by decide) e he, z9 _ (by decide) e he, z9 _ (by decide) e he]; exact h.c e he
    done := by rw [o9.mem, u8.mem]; exact d7 }

theorem mu_start : WP isa (.block (([.mov .r11 (.reg .r9)] : List Instr) ++ pro ++ muRows ++
    ([.mov .r8 (.reg .r11), .mov .rax (.reg .rcx), .alu .add .rax (.imm (BitVec.ofNat 32 (1024 * L.k)))] : List Instr))) s₀ (UM L s₀ 0) := by
  have hk := W.ct.2.2.2.1
  refine (WP.block_append_iff (M := isa) (l₁ := ([.mov .r11 (.reg .r9)] : List Instr))).mpr (WP.mono (mov_ok s₀ .r11 .r9) fun s1 o1 => WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩)
  have o2 : One .r9 (s1.syms zTbl) s1 (s1.setReg .r9 (s1.syms zTbl)) := one_of ..
  generalize s1.setReg .r9 (s1.syms zTbl) = s2 at o2
  refine (WP.block_append_iff (M := isa) (l₁ := ([zrow .xmm15 0] : List Instr))).mpr (WP.mono (ztbl_ok (by decide) (by rw [o2.val, o2.syms])) fun s3 u3 => ?_)
  have g3 : ∀ r, r ≠ .r9 → r ≠ .r11 → s3.gpr r = s₀.gpr r := fun r h9 h11 => by
    rw [u3.gpr, o2.keep.gpr (by simpa using h9), o1.keep.gpr (by simpa using h11)]
  have ea3 : s3.ea (at_ .r8 0) = s₀.gpr .r8 := by rw [ea_at, add_ofNat_zero, g3 _ (by decide) (by decide)]
  refine (WP.block_append_iff (M := isa) (l₁ := ([.vmovdquLoad .l256 .xmm1 (at_ .r8 0)] : List Instr))).mpr (WP.mono (yload_ok (by
    rw [ea3, u3.rd, u3.wr, o2.keep.2.1, o2.keep.2.2, o1.keep.2.1, o1.keep.2.2, E.rd]
    exact ⟨⟨s₀.gpr .r8, 32⟩, List.mem_append_left _ (by simp), Region.contains_self _ _⟩)) fun s4 ⟨u4, v4⟩ => ?_)
  have h9 : s4.gpr .r9 = s4.syms zTbl := by rw [u4.gpr, u3.gpr, o2.val, u4.syms, u3.syms, o2.syms]
  refine (WP.block_append_iff (M := isa) (l₁ := ([(.xmm2, 160), (.xmm3, 80), (.xmm4, 161), (.xmm5, 82), (.xmm6, 81)] : List (XReg × Nat)).map
    fun p => zrow p.1 p.2)).mpr (WP.mono (zrows_ok _ (by decide) (by decide) h9) fun s5 ⟨u5, v5⟩ => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at v5
  obtain ⟨v2, v3, v4', v5, v6⟩ := v5
  refine (WP.block_append_iff (M := isa) (l₁ := ([.mov .r8 (.reg .r11)] : List Instr))).mpr (WP.mono (mov_ok s5 .r8 .r11) fun s6 o6 =>
    (WP.block_append_iff (M := isa) (l₁ := ([.mov .rax (.reg .rcx)] : List Instr))).mpr (WP.mono (mov_ok s6 .rax .rcx) fun s7 o7 =>
      WP.mono (add_ok s7 .rax (c := 1024 * L.k) (by omega)) fun s8 o8 => ?_))
  have g5 : s5.gpr = s3.gpr := by rw [u5.gpr, u4.gpr]
  have g : ∀ r, r ≠ .r9 → r ≠ .r11 → r ≠ .r8 → r ≠ .rax → s8.gpr r = s₀.gpr r := fun r h1 h2 h3 h4 => by
    rw [o8.keep.gpr (by simpa using h4), o7.keep.gpr (by simpa using h4), o6.keep.gpr (by simpa using h3), g5, g3 r h1 h2]
  have r11 : s3.gpr .r11 = s₀.gpr .r9 := by rw [u3.gpr, o2.keep.gpr (by decide), o1.val]
  have z8 : ∀ r e, s8.zword r e = s5.zword r e := fun r e => by rw [o8.zw, o7.zw, o6.zw]
  have m8 : s8.mem = s₀.mem := by rw [o8.mem, o7.mem, o6.mem, u5.mem, u4.mem, u3.mem, o2.mem, o1.mem]
  exact {
    keep := ⟨fun r hr => g r (by rintro rfl; exact hr (by decide)) (by rintro rfl; exact hr (by decide)) (by rintro rfl; exact hr (by decide))
        (by rintro rfl; exact hr (by decide)), by
      rw [o8.keep.2.1, o7.keep.2.1, o6.keep.2.1, u5.rd, u4.rd, u3.rd, o2.keep.2.1, o1.keep.2.1], by
      rw [o8.keep.2.2, o7.keep.2.2, o6.keep.2.2, u5.wr, u4.wr, u3.wr, o2.keep.2.2, o1.keep.2.2]⟩
    frame := by rw [m8]; exact Frame.refl _ _
    r9 := by
      rw [o8.keep.gpr (by decide), o7.keep.gpr (by decide), o6.keep.gpr (by decide), u5.gpr, h9, o8.syms, o7.syms, o6.syms, u5.syms]
    q := fun e he => by rw [z8, u5.other _ (by decide) e he, u4.other _ (by decide) e he, u3.val e he]; exact (const_rows.1 e he).1
    r8 := by rw [o8.keep.gpr (by decide), o7.keep.gpr (by decide), o6.val, g5, r11]
    rdi := g _ (by decide) (by decide) (by decide) (by decide)
    rsi := g _ (by decide) (by decide) (by decide) (by decide)
    rdx := g _ (by decide) (by decide) (by decide) (by decide)
    rcx := g _ (by decide) (by decide) (by decide) (by decide)
    r11 := by rw [o8.keep.gpr (by decide), o7.keep.gpr (by decide), o6.keep.gpr (by decide), g5, r11]
    rax := by
      rw [o8.val, o7.val, o6.keep.gpr (by decide), g5, g3 _ (by decide) (by decide), Nat.mul_zero, add_ofNat_zero, e2P, ← Nat.mul_assoc]
    c1 := fun e he => by
      rw [z8, u5.other _ (by decide) e (by omega), v4 e he, ea3, u3.mem, o2.mem, o1.mem]
    c2 := fun e he => by rw [z8, v2 e he, (mu_rows e he).1]; rfl
    c := fun e he => by rw [z8, z8, z8, z8, v3 e he, v4' e he, v5 e he, v6 e he]; exact (mu_rows e he).2
    done := fun n hn => by rw [m8, ite_eq_right (by omega), BitVec.add_zero] }

end

/-! ## The transforms and the rows -/

/-- Words of a polynomial that a block leaves. -/
theorem word_keep {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {p : Addr} (hd : ∀ r ∈ rs, Region.Disjoint ⟨p, 512⟩ r) {n : Nat} (hn : n < 256) :
    wordAt m' p n = wordAt m p n :=
  hf.readW (r := ⟨p, 512⟩) (Offset.contains_base p (by omega) (by omega)) hd (by decide)

section
open KpkeEnc (EP tB yHat)
open DecMul (cov_one)

/-- What holds from `e₂ + μ` on. -/
structure EB (L : Kem) (s₀ s : State) : Prop extends Base ecRegs (eW L s₀) s₀ s where
  r8 : s.gpr .r8 = s₀.gpr .r9
  e2 : ∀ n < 256, (wordAt s.mem (e2P L s₀) n).toNat ≤ 4993 ∧
    (wordAt s.mem (e2P L s₀) n).toNat % 3329 = ((VG.Spec.MlKem.add (KpkeEnc.rW s₀ (2 * L.k)) (muF s₀))[n]!).val

variable {L : Kem} {s₀ : State} (E : EP L s₀) (W : PS L)

theorem EB.one {s s' : State} (h : EB L s₀ s) {r : Reg} {v : BitVec 64} (o : One r v s s') (hr : r ∈ ecRegs) (h9 : r ≠ .r9) (h8 : r ≠ .r8) : EB L s₀ s' where
  toBase := h.toBase.one o hr h9
  r8 := by rw [o.keep.gpr (by simpa using Ne.symm h8)]; exact h.r8
  e2 := by rw [o.mem]; exact h.e2

theorem EB.same {s s' : State} (h : EB L s₀ s) {ds : List XReg} (u : Same ds s s') (hd : .xmm15 ∉ ds) : EB L s₀ s' where
  toBase := h.toBase.same u hd
  r8 := by rw [u.gpr]; exact h.r8
  e2 := by rw [u.mem]; exact h.e2

/-- The sums of products: `v`'s, then `u`'s. -/
abbrev eL (L : Kem) (s : State) (i : Nat) : List Poly :=
  if i = 0 then VG.Spec.MlKem.decodeVec L.k (tB L s) else EncMulY.colW s.mem (s.gpr .rsi) L.k (i - 1)

abbrev eS (L : Kem) (s : State) (i : Nat) : Poly := VG.Proof.MlKem.X86_64.dotP (eL L s i) (yHat L s) L.k

/-- The place of sum `i`. -/
abbrev wQ (L : Kem) (s : State) (i : Nat) : Addr := s.gpr .r9 + BitVec.ofNat 64 (1024 * (L.k + i))

/-- The place of factor `j`. -/
abbrev fQ (s : State) (j : Nat) : Addr := s.gpr .r9 + BitVec.ofNat 64 (1024 * j)

theorem eL_length (L : Kem) (s : State) (i : Nat) : (eL L s i).length = L.k := by
  rw [eL]; split
  · simp [VG.Spec.MlKem.decodeVec]
  · exact EncMulY.colW_length ..

theorem yHat_length (L : Kem) (s : State) : (yHat L s).length = L.k := by rw [yHat, List.length_map, VG.Proof.MlKem.vecAtW_length]

theorem eS_acc (L : Kem) (s : State) (i : Nat) :
    Acc (fun j => (eL L s i)[j]!) (fun j => (yHat L s)[j]!) (VG.Proof.MlKem.X86_64.dotP (eL L s i) (yHat L s)) L.k :=
  ⟨VG.Proof.MlKem.X86_64.dotP_zero _ _, fun j hj => VG.Proof.MlKem.X86_64.dotP_succ (by rw [eL_length]; exact hj) (by rw [yHat_length]; exact hj)⟩

/-- After `j` transforms. -/
structure EN (L : Kem) (s₀ : State) (j : Nat) (s : State) : Prop extends EB L s₀ s where
  rdi : s.gpr .rdi = s₀.gpr .rdi
  rsi : s.gpr .rsi = s₀.gpr .rsi
  rdx : s.gpr .rdx = s₀.gpr .rdx
  rcx : s.gpr .rcx = s₀.gpr .rcx + BitVec.ofNat 64 (512 * j)
  r11 : s.gpr .r11 = fQ s₀ j
  fac : ∀ j' < j, Fac s.mem (fQ s₀ j') (yHat L s₀)[j']!

/-- Before sum `i`. -/
structure ES (L : Kem) (s₀ : State) (i : Nat) (s : State) : Prop extends EB L s₀ s where
  rdi : s.gpr .rdi = wQ L s₀ i
  r11 : s.gpr .r11 = s₀.gpr .rdi
  fac : ∀ j < L.k, Fac s.mem (fQ s₀ j) (yHat L s₀)[j]!
  sumC : SumC s
  done : ∀ i' < i, ∀ e < 256, Rep 1 (wordAt s.mem (wQ L s₀ i') e) (eS L s₀ i')[e]!

/-- After `i` rows of `Â`. -/
structure ER (L : Kem) (s₀ : State) (i : Nat) (s : State) : Prop extends ES L s₀ (i + 1) s where
  rsi : s.gpr .rsi = s₀.gpr .rsi + BitVec.ofNat 64 (512 * i)
  rdx : s.gpr .rdx = s₀.gpr .rcx + BitVec.ofNat 64 (512 * L.k)

/-- After `i` inverse transforms. -/
structure EV (L : Kem) (s₀ : State) (i : Nat) (s : State) : Prop extends EB L s₀ s where
  rdi : s.gpr .rdi = wQ L s₀ i
  r11 : s.gpr .r11 = s₀.gpr .rdi
  rdx : s.gpr .rdx = s₀.gpr .rcx + BitVec.ofNat 64 (512 * L.k)
  done : ∀ i' < i, ∀ e < 256, (wordAt s.mem (wQ L s₀ i') e).toNat = ((VG.Spec.MlKem.nttInv (eS L s₀ i'))[e]!).val
  rest : ∀ i', i ≤ i' → i' < L.k + 1 → ∀ e < 256, Rep 1 (wordAt s.mem (wQ L s₀ i') e) (eS L s₀ i')[e]!

theorem EN.r10 {j : Nat} {v : BitVec 64} {s s' : State} (o : One .r10 v s s') (h : EN L s₀ j s) : EN L s₀ j s' where
  toEB := h.toEB.one o (by decide) (by decide) (by decide)
  rdi := by rw [o.keep.gpr (by decide)]; exact h.rdi
  rsi := by rw [o.keep.gpr (by decide)]; exact h.rsi
  rdx := by rw [o.keep.gpr (by decide)]; exact h.rdx
  rcx := by rw [o.keep.gpr (by decide)]; exact h.rcx
  r11 := by rw [o.keep.gpr (by decide)]; exact h.r11
  fac := by rw [o.mem]; exact h.fac

theorem ES.one {i : Nat} {r : Reg} {v : BitVec 64} {s s' : State} (o : One r v s s') (h : ES L s₀ i s) (hr : r ∈ [Reg.rax, .rcx, .rdx, .rsi, .r10]) :
    ES L s₀ i s' := by
  have e : r ∈ ecRegs ∧ r ≠ .r9 ∧ r ≠ .r8 ∧ .rdi ∉ [r] ∧ .r11 ∉ [r] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
  exact {
    toEB := h.toEB.one o e.1 e.2.1 e.2.2.1
    rdi := by rw [o.keep.gpr e.2.2.2.1]; exact h.rdi
    r11 := by rw [o.keep.gpr e.2.2.2.2]; exact h.r11
    fac := by rw [o.mem]; exact h.fac
    sumC := h.sumC.one o
    done := by rw [o.mem]; exact h.done }

theorem ER.r10 {j : Nat} {v : BitVec 64} {s s' : State} (o : One .r10 v s s') (h : ER L s₀ j s) : ER L s₀ j s' where
  toES := h.toES.one o (by decide)
  rsi := by rw [o.keep.gpr (by decide)]; exact h.rsi
  rdx := by rw [o.keep.gpr (by decide)]; exact h.rdx

theorem EV.r10 {j : Nat} {v : BitVec 64} {s s' : State} (o : One .r10 v s s') (h : EV L s₀ j s) : EV L s₀ j s' where
  toEB := h.toEB.one o (by decide) (by decide) (by decide)
  rdi := by rw [o.keep.gpr (by decide)]; exact h.rdi
  r11 := by rw [o.keep.gpr (by decide)]; exact h.r11
  rdx := by rw [o.keep.gpr (by decide)]; exact h.rdx
  done := by rw [o.mem]; exact h.done
  rest := by rw [o.mem]; exact h.rest

include E W

omit W in
/-- Polynomial `N` of `r`. -/
theorem r_is {N : Nat} (hN : N < 2 * L.k + 1) : VG.Proof.MlKem.PolyIsW 16 s₀.mem (s₀.gpr .rcx + BitVec.ofNat 64 (512 * N)) (KpkeEnc.rW s₀ N) :=
  ⟨E.redR N hN, rfl⟩

omit E W in
theorem sub_s {o n : Nat} (h : o + n ≤ 9216) : Region.Sub ⟨s₀.gpr .r9 + BitVec.ofNat 64 o, n⟩ ⟨s₀.gpr .r9, kScrE⟩ :=
  Offset.sub_base _ (by simp only [kScrE]; omega)

omit W in
theorem e2_scr {N : Nat} (hN : N < 2 * L.k + 1) : Region.Disjoint ⟨s₀.gpr .rcx + BitVec.ofNat 64 (512 * N), 512⟩ ⟨s₀.gpr .r9, kScrE⟩ :=
  E.rS.sub_left (Offset.sub_base _ (by omega))

/-- Polynomial `N` of `r`, unless it is `e₂`. -/
theorem r_word {m : Mem} (hf : Frame (eW L s₀) s₀.mem m) {N : Nat} (hN : N < 2 * L.k) {n : Nat} (hn : n < 256) :
    (wordAt m (s₀.gpr .rcx + BitVec.ofNat 64 (512 * N)) n).toNat = ((KpkeEnc.rW s₀ N)[n]!).val := by
  have hk := W.ct.2.2.2.1
  rw [word_keep hf (fun r hr => ?_) hn]
  · exact VG.Proof.MlKem.polyIsW_toNat (r_is E (by omega)) hn
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact e2_scr E (by omega)
    · exact Offset.disjoint _ (by omega) (by omega) (by omega)

omit W in
/-- A block that writes to the working space. -/
theorem EB.step {s s' : State} (h : EB L s₀ s) (b : Base ecRegs (eW L s₀) s₀ s') (g : s'.gpr .r8 = s.gpr .r8) {o : Addr}
    (hf : Frame [pR o] s.mem s'.mem) (ho : Region.Sub (pR o) ⟨s₀.gpr .r9, kScrE⟩) : EB L s₀ s' where
  toBase := b
  r8 := by rw [g]; exact h.r8
  e2 := fun n hn => by
    rw [word_keep hf (fun r hr => by rw [List.mem_singleton.mp hr]; exact (e2_scr E (by omega)).sub_right ho) hn]
    exact h.e2 n hn

omit W in
theorem EB.kept {s s' : State} (h : EB L s₀ s) {o : Addr} (K : Kept o s s') (ho : Region.Sub (pR o) ⟨s₀.gpr .r9, kScrE⟩) : EB L s₀ s' :=
  h.step E (h.toBase.kept K ⟨_, List.mem_cons_self .., ho⟩) (by rw [K.gpr]) K.frame ho

theorem en_step {j : Nat} (hj : j < L.k) {s : State} (h : EN L s₀ j s) :
    WP isa nttGB s fun s' => EN L s₀ (j + 1) s' ∧ s'.gpr .r10 = s.gpr .r10 := by
  have hk := W.ct.2.2.2.1
  rw [nttGB, WP.block_append_iff]
  refine WP.mono (nttG_ok (F := KpkeEnc.rW s₀ j) h.r9 h.q ?_ ?_ fun i hi => ?_) fun s1 ⟨F, K⟩ => ?_
  · rw [h.rcx, h.keep.2.2, h.keep.2.1, E.wr]
    exact cov_one (R := ⟨s₀.gpr .rcx, 512 * (2 * L.k + 1)⟩) (by simp) (Offset.contains_base _ (by omega) (by omega))
  · rw [h.r11, h.keep.2.2, E.wr]
    exact cov_one (R := ⟨s₀.gpr .r9, kScrE⟩) (by simp) (Offset.contains_base _ (by simp only [kScrE]; omega) (by omega))
  · rw [h.rcx]; exact Rep.of_can (r_word E W h.frame (by omega) hi)
  rw [h.r11] at F K
  have b1 := h.toEB.kept E K (sub_s (by omega))
  refine WP.mono (add2_ok s1 .rcx .r11 (c := 512) (c' := 1024) (by decide) (by decide)) fun s3 ⟨s2, o2, o3⟩ => ⟨?_, by
    rw [o3.keep.gpr (by decide), o2.keep.gpr (by decide), K.gpr]⟩
  exact {
    toEB := (b1.one o2 (by decide) (by decide) (by decide)).one o3 (by decide) (by decide) (by decide)
    rdi := by rw [o3.keep.gpr (by decide), o2.keep.gpr (by decide), K.gpr]; exact h.rdi
    rsi := by rw [o3.keep.gpr (by decide), o2.keep.gpr (by decide), K.gpr]; exact h.rsi
    rdx := by rw [o3.keep.gpr (by decide), o2.keep.gpr (by decide), K.gpr]; exact h.rdx
    rcx := by rw [o3.keep.gpr (by decide), o2.val, K.gpr, h.rcx]; exact ptr_step ..
    r11 := by rw [o3.val, o2.keep.gpr (by decide), K.gpr, h.r11]; exact ptr_step ..
    fac := fun j' hj' => by
      rw [o3.mem, o2.mem]
      by_cases e : j' = j
      · subst e; rw [EncMulY.vecAtW16_map_get _ _ hj]; exact F
      · exact (h.fac j' (by omega)).frame K.frame fun r hr => by
          rw [List.mem_singleton.mp hr]
          exact Offset.disjoint _ (by omega) (by omega) (by omega) }

/-- What `rowLoop_ok` needs of memory. -/
theorem es_mem {i : Nat} (hi : i < L.k + 1) {s : State} (h : ES L s₀ i s) :
    (∀ j < L.k, Fac s.mem (s.gpr .r8 + BitVec.ofNat 64 (1024 * j)) (yHat L s₀)[j]!) ∧
    (∀ j < L.k, (pR (s.gpr .r8 + BitVec.ofNat 64 (1024 * j))).Disjoint (pR (s.gpr .rdi))) ∧
    Covers [⟨s.gpr .r8, 1024 * L.k⟩] (s.rd ++ s.wr) ∧ Covers [pR (s.gpr .rdi)] s.wr := by
  have hk := W.ct.2.2.2.1
  rw [h.r8, h.rdi, h.keep.2.2, E.wr]
  refine ⟨h.fac, fun j hj => Offset.disjoint _ (by omega) (by omega) (by omega), Covers.right ?_, ?_⟩
  · have := Offset.contains_base (s₀.gpr .r9) (n := 1024 * L.k) (d := 0) (k := kScrE) (by simp only [kScrE]; omega) (by omega)
    rw [add_ofNat_zero] at this
    exact cov_one (by simp) this
  · exact cov_one (R := ⟨s₀.gpr .r9, kScrE⟩) (by simp) (Offset.contains_base _ (by simp only [kScrE]; omega) (by omega))

/-- Sum `i`, from `rowLoop_ok` for it. -/
theorem es_end {i : Nat} (hi : i < L.k + 1) {D : Nat → Addr} {s s1 : State} (h : ES L s₀ i s) (r : RInv s D (eS L s₀ i) 8 s1) {s2 : State}
    (o : One .rdi (s1.gpr .rdi + BitVec.ofNat 64 1024) s1 s2) : ES L s₀ (i + 1) s2 := by
  have hk := W.ct.2.2.2.1
  have hf := r.frame
  have hd := r.done
  rw [h.rdi] at hf hd
  have hs : Region.Sub (pR (wQ L s₀ i)) ⟨s₀.gpr .r9, kScrE⟩ := sub_s (by omega)
  have b1 : EB L s₀ s1 := h.toEB.step E {
    keep := (h.keep.trans r.keep).mono (by decide)
    frame := h.frame.trans (hf.sub fun r hr => by rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_cons_self .., hs⟩)
    r9 := by rw [r.keep.gpr (by decide), r.syms]; exact h.r9
    q := fun e he => by rw [r.vec _ (by decide) e he]; exact h.q e he } (r.keep.gpr (by decide)) hf hs
  exact {
    toEB := b1.one o (by decide) (by decide) (by decide)
    rdi := by rw [o.val, r.keep.gpr (by decide), h.rdi]; exact ptr_step ..
    r11 := by rw [o.keep.gpr (by decide), r.keep.gpr (by decide)]; exact h.r11
    fac := fun j hj => by
      rw [o.mem]
      exact (h.fac j hj).frame hf fun r hr => by rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (by omega) (by omega) (by omega)
    sumC := SumC.one o ⟨fun e he => by rw [r.vec _ (by decide) e he]; exact h.sumC.c13 e he, fun d hd => by
      rw [r.vec _ (by decide) _ (by omega), r.vec _ (by decide) _ (by omega)]; exact h.sumC.c14 d hd⟩
    done := fun i' hi' => by
      rw [o.mem]
      by_cases e : i' = i
      · subst e; exact hd
      · exact words_frame hf (fun r hr => by
          rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (by omega) (by omega) (by omega)) (h.done i' (by omega)) }

omit W in
/-- `Â`. -/
theorem a_is {m : Mem} (hf : Frame (eW L s₀) s₀.mem m) {e : Nat} (he : e < L.k * L.k) :
    VG.Proof.MlKem.PolyIsW 16 m (s₀.gpr .rsi + BitVec.ofNat 64 (512 * e)) (VG.Proof.MlKem.polyAtW 16 s₀.mem (s₀.gpr .rsi + BitVec.ofNat 64 (512 * e))) := by
  have hs : Region.Sub ⟨s₀.gpr .rsi + BitVec.ofNat 64 (512 * e), 512⟩ ⟨s₀.gpr .rsi, 512 * (L.k * L.k)⟩ := Offset.sub_base _ (by omega)
  refine VG.Proof.MlKem.polyIsW16_frame hf (fun r hr => ?_) ⟨E.redA e he, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact E.aS.sub_left hs
  · exact (E.aR.sub_left hs).sub_right (Offset.sub_base _ (by omega))

/-- `t̂`. -/
theorem t_is {m : Mem} (hf : Frame (eW L s₀) s₀.mem m) : bytesAt m (s₀.gpr .rdx) (384 * L.k) = tB L s₀ := by
  have hk := W.ct.2.2.2.1
  refine bytesAt_frame hf (fun r hr => ?_) (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact E.tS
  · exact E.tR.sub_right (Offset.sub_base _ (by omega))

omit E W in
theorem eL_t {j : Nat} (hj : j < L.k) : (eL L s₀ 0)[j]! = VG.Proof.MlKem.dcS (tB L s₀) j := by
  rw [eL, ite_eq_left rfl, getElem!_pos _ j (by simpa [VG.Spec.MlKem.decodeVec] using hj)]
  simp [VG.Spec.MlKem.decodeVec, VG.Proof.MlKem.dcS]

theorem eRow12_ok {s : State} (h : ES L s₀ 0 s) (hc : SC s) (hdx : s.gpr .rdx = s₀.gpr .rdx) :
    WP isa (row12 L.k) s (RInv s (fun b => s₀.gpr .rdx + BitVec.ofNat 64 (48 * b)) (eS L s₀ 0) 8) := by
  have hk := W.ct.2.2.2.1
  obtain ⟨m1, m2, m3, m4⟩ := es_mem E W (by omega) h
  refine rowLoop_ok (ld := sLd) (D := fun b => s₀.gpr .rdx + BitVec.ofNat 64 (48 * b)) (by omega) (by omega) (eS_acc L s₀ 0)
    (by rw [hdx, Nat.mul_zero, add_ofNat_zero]) h.sumC m1 m2 m3 m4 (fun b hb u r j hj => ?_) fun b _ u hu => ?_
  · change LdOk _ ((eL L s₀ 0)[j]!) b u
    rw [eL_t hj]
    refine sLd_ok (P := s₀.gpr .rdx) (n := 384 * L.k) hb (by omega) (by omega) (by omega) (hc.of r.vec) ?_ r.rdx ?_
    · refine t_is E W (h.frame.trans (r.frame.sub fun r hr => ?_))
      rw [List.mem_singleton.mp hr, h.rdi]; exact ⟨_, List.mem_cons_self .., sub_s (by omega)⟩
    · rw [r.keep.2.1, h.keep.2.1, E.rd]
      have := Offset.contains_base (s₀.gpr .rdx) (n := 384 * L.k) (d := 0) (k := 384 * L.k) (by omega) (by omega)
      rw [add_ofNat_zero] at this
      exact cov_one (R := ⟨s₀.gpr .rdx, 384 * L.k⟩) (by simp) this
  · have := add_ok u .rdx (c := 48) (by decide)
    rw [hu, ptr_step] at this
    exact this

theorem er_step {i : Nat} (hi : i < L.k) {s : State} (h : ER L s₀ i s) :
    WP isa (.seq (row (512 * L.k) L.k) (.block [.alu .add .rdi (.imm 1024), .alu .add .rsi (.imm 512)])) s fun s' =>
      ER L s₀ (i + 1) s' ∧ s'.gpr .r10 = s.gpr .r10 := by
  have hk := W.ct.2.2.2.1
  obtain ⟨m1, m2, m3, m4⟩ := es_mem E W (by omega) h.toES
  have hL : ∀ j < L.k, (eL L s₀ (i + 1))[j]! = VG.Proof.MlKem.polyAtW 16 s₀.mem (s₀.gpr .rsi + BitVec.ofNat 64 (512 * (L.k * j + i))) := fun j hj => by
    rw [eL, ite_eq_right (Nat.succ_ne_zero i), Nat.add_sub_cancel, EncMulY.colW_get _ _ hi hj]
  have hkk : ∀ j < L.k, L.k * j + i < L.k * L.k := fun j hj =>
    Nat.lt_of_lt_of_le (by rw [Nat.mul_succ]; omega) (Nat.mul_le_mul_left L.k (Nat.succ_le_of_lt hj))
  have h16 : L.k * L.k ≤ 16 := Nat.mul_le_mul (show L.k ≤ 4 by omega) (show L.k ≤ 4 by omega)
  rw [row, ← List.append_nil (_ ++ sumOut .rdi)]
  refine WP.seq (WP.mono (rowLoop_ok (ld := fun j => [.vmovdqu32Load .xmm0 (ax .rsi (512 * L.k * j))]) (ex := [])
    (D := fun _ => s₀.gpr .rcx + BitVec.ofNat 64 (512 * L.k)) (by omega) (by omega)
    (eS_acc L s₀ (i + 1)) h.rdx h.sumC m1 m2 m3 m4 (fun b hb u r j hj => ?_) (fun _ _ u hu => WP.block_nil ?_)) fun s1 r => ?_)
  · change LdOk _ ((eL L s₀ (i + 1))[j]!) b u
    have hsi : u.gpr .rsi = s₀.gpr .rsi + BitVec.ofNat 64 (512 * i) := (r.keep.gpr (by decide)).trans h.rsi
    have hf := h.frame.trans (r.frame.sub (rs' := eW L s₀) fun r hr => by
      rw [List.mem_singleton.mp hr, h.rdi]; exact ⟨_, List.mem_cons_self .., sub_s (by omega)⟩)
    rw [hL j hj]
    refine ld16_ok hb r.rax (by rw [hsi, EncMulY.a16_addr]) ?_ fun e he => VG.Proof.MlKem.polyIsW_toNat (a_is E hf (hkk j hj)) he
    rw [r.keep.2.1, h.keep.2.1, E.rd]
    have h1 := hkk j hj
    exact cov_one (R := ⟨s₀.gpr .rsi, 512 * (L.k * L.k)⟩) (by simp) (Offset.contains_base _ (by omega) (by omega))
  · exact ⟨hu, Keep.refl _ _, rfl, fun _ _ => rfl, rfl⟩
  refine (WP.block_append_iff (M := isa) (l₁ := ([.alu .add .rdi (.imm 1024)] : List Instr))).mpr
    (WP.mono (add_ok s1 .rdi (c := 1024) (by decide)) fun s2 o2 => WP.mono (add_ok s2 .rsi (c := 512) (by decide)) fun s3 o3 => ⟨?_, by
      rw [o3.keep.gpr (by decide), o2.keep.gpr (by decide), r.keep.gpr (by decide)]⟩)
  exact {
    toES := (es_end E W (by omega) h.toES r o2).one o3 (by decide)
    rsi := by rw [o3.val, o2.keep.gpr (by decide), r.keep.gpr (by decide), h.rsi]; exact ptr_step ..
    rdx := by rw [o3.keep.gpr (by decide), o2.keep.gpr (by decide)]; exact r.rdx }

theorem ev_step {i : Nat} (hi : i < L.k + 1) {s : State} (h : EV L s₀ i s) :
    WP isa (.seq nttInvWB (.block [.alu .add .rdi (.imm 1024)])) s fun s' => EV L s₀ (i + 1) s' ∧ s'.gpr .r10 = s.gpr .r10 := by
  have hk := W.ct.2.2.2.1
  refine WP.seq (WP.mono (nttInvW_ok (F := eS L s₀ i) h.r9 h.q ?_ (by rw [h.rdi]; exact h.rest i (Nat.le_refl _) hi)) fun s1 ⟨F, K⟩ => ?_)
  · rw [h.rdi, h.keep.2.2, E.wr]
    exact cov_one (R := ⟨s₀.gpr .r9, kScrE⟩) (by simp) (Offset.contains_base _ (by simp only [kScrE]; omega) (by omega))
  rw [h.rdi] at F K
  refine WP.mono (add_ok s1 .rdi (c := 1024) (by decide)) fun s2 o => ⟨?_, by rw [o.keep.gpr (by decide), K.gpr]⟩
  have hd : ∀ i' < L.k + 1, i' ≠ i → ∀ r ∈ [pR (wQ L s₀ i)], (pR (wQ L s₀ i')).Disjoint r :=
    fun i' hi' e r hr => by rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (by omega) (by omega) (by omega)
  exact {
    toEB := (h.toEB.kept E K (sub_s (by omega))).one o (by decide) (by decide) (by decide)
    rdi := by rw [o.val, K.gpr, h.rdi]; exact ptr_step ..
    r11 := by rw [o.keep.gpr (by decide), K.gpr]; exact h.r11
    rdx := by rw [o.keep.gpr (by decide), K.gpr]; exact h.rdx
    done := fun i' hi' e he => by
      rw [o.mem]
      by_cases e' : i' = i
      · subst e'; exact F e he
      · rw [wordAt_frame K.frame (hd i' (by omega) e') (by omega)]; exact h.done i' (by omega) e he
    rest := fun i' h1 h2 => by
      rw [o.mem]; exact words_frame K.frame (hd i' h2 (by omega)) (h.rest i' (by omega) h2) }

end

/-! ## The ciphertext -/

/-- Polynomial `i` of `u`. -/
abbrev eU (L : Kem) (s : State) (i : Nat) : Poly := VG.Spec.MlKem.add (VG.Spec.MlKem.nttInv (eS L s (i + 1))) (KpkeEnc.rW s (L.k + i))

/-- Before the compression of `u`. -/
structure EU (L : Kem) (s₀ σ : State) : Prop where
  keep : Keep ecRegs s₀ σ
  frame : Frame (eW L s₀) s₀.mem σ.mem
  u : ∀ i < L.k, SumIs σ.mem (wQ L s₀ (i + 1)) (s₀.gpr .rcx + BitVec.ofNat 64 (512 * (L.k + i))) (eU L s₀ i)
  v : SumIs σ.mem (wQ L s₀ 0) (e2P L s₀)
    (VG.Spec.MlKem.add (VG.Spec.MlKem.nttInv (eS L s₀ 0)) (VG.Spec.MlKem.add (KpkeEnc.rW s₀ (2 * L.k)) (muF s₀)))

/-- After `i` polynomials of `u`. -/
structure EP' (L : Kem) (s₀ σ : State) (i : Nat) (s : State) : Prop where
  keep : Keep ecRegs s₀ s
  k : KC L.du s
  rdi : s.gpr .rdi = wQ L s₀ (i + 1)
  rdx : s.gpr .rdx = s₀.gpr .rcx + BitVec.ofNat 64 (512 * (L.k + i))
  r11 : s.gpr .r11 = s₀.gpr .rdi + BitVec.ofNat 64 (32 * L.du * i)
  frame : Frame [⟨s₀.gpr .rdi, L.ctLen⟩] σ.mem s.mem
  done : ∀ i' < i, bytesAt s.mem (s₀.gpr .rdi + BitVec.ofNat 64 (32 * L.du * i')) (32 * L.du) = Spec.MlKem.compressEncode L.du (eU L s₀ i')

section
open KpkeEnc (EP tB yHat)
open DecMul (cov_one)

variable {L : Kem} {s₀ : State}

theorem EP'.r10 {σ : State} {i : Nat} {v : BitVec 64} {s s' : State} (o : One .r10 v s s') (h : EP' L s₀ σ i s) : EP' L s₀ σ i s' where
  keep := (h.keep.trans o.keep).mono (by decide)
  k := h.k.one o (by decide) (by decide)
  rdi := by rw [o.keep.gpr (by decide)]; exact h.rdi
  rdx := by rw [o.keep.gpr (by decide)]; exact h.rdx
  r11 := by rw [o.keep.gpr (by decide)]; exact h.r11
  frame := by rw [o.mem]; exact h.frame
  done := by rw [o.mem]; exact h.done

variable (E : EP L s₀) (W : PS L)
include E W

omit E W in
theorem sumIs_frame {rs : List Region} {m m' : Mem} {p e : Addr} {V : Poly} (hf : Frame rs m m') (hp : ∀ r ∈ rs, Region.Disjoint ⟨p, 512⟩ r)
    (he : ∀ r ∈ rs, Region.Disjoint ⟨e, 512⟩ r) (h : SumIs m p e V) : SumIs m' p e V := fun n hn => by
  rw [word_keep hf hp hn, word_keep hf he hn]; exact h n hn

/-- A polynomial that is part of the working space, and one that is part of `r`. -/
theorem pe_ok {i N : Nat} (hi : i < L.k + 1) (hN : N < 2 * L.k + 1) :
    Covers [⟨wQ L s₀ i, 512⟩] (s₀.rd ++ s₀.wr) ∧ Covers [⟨s₀.gpr .rcx + BitVec.ofNat 64 (512 * N), 512⟩] (s₀.rd ++ s₀.wr) ∧
    Region.Disjoint ⟨wQ L s₀ i, 512⟩ ⟨s₀.gpr .rdi, L.ctLen⟩ ∧
    Region.Disjoint ⟨s₀.gpr .rcx + BitVec.ofNat 64 (512 * N), 512⟩ ⟨s₀.gpr .rdi, L.ctLen⟩ := by
  have hk := W.ct.2.2.2.1
  refine ⟨?_, ?_, (E.cS.sub_right (sub_s (by omega))).symm, (E.cR.sub_right (Offset.sub_base _ (by omega))).symm⟩
  · rw [E.wr]
    exact cov_one (R := ⟨s₀.gpr .r9, kScrE⟩) (by simp) (Offset.contains_base _ (by simp only [kScrE]; omega) (by omega))
  · rw [E.wr]
    exact cov_one (R := ⟨s₀.gpr .rcx, 512 * (2 * L.k + 1)⟩) (by simp) (Offset.contains_base _ (by omega) (by omega))

omit E in
/-- The place of polynomial `i` of `u` in the ciphertext. -/
theorem du_le {i : Nat} (hi : i < L.k) : 32 * L.du * i + 32 * L.du ≤ 32 * L.du * L.k ∧ 32 * L.du * L.k + 32 * L.dv = L.ctLen ∧ L.ctLen ≤ 1568 := by
  refine ⟨?_, W.ct.1.symm, W.ct.2.2.1⟩
  rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi

omit W in
/-- Part of the ciphertext. -/
theorem ct_cov {o n : Nat} (h : o + n ≤ L.ctLen) (ho : o < 2 ^ 64) : Covers [⟨s₀.gpr .rdi + BitVec.ofNat 64 o, n⟩] s₀.wr := by
  rw [E.wr]
  exact cov_one (R := ⟨s₀.gpr .rdi, L.ctLen⟩) (by simp) (Offset.contains_base _ h ho)

theorem eu_step {σ : State} (hσ : EU L s₀ σ) {i : Nat} (hi : i < L.k) {s : State} (h : EP' L s₀ σ i s) :
    WP isa (.seq (rcxLoop 8 (cStep L.du)) (.block [.alu .add .rdi (.imm 512)])) s fun s' => EP' L s₀ σ (i + 1) s' ∧ s'.gpr .r10 = s.gpr .r10 := by
  obtain ⟨hct0, _, _, hk, hdu, _, _⟩ := W.ct
  obtain ⟨d1, d2, d3⟩ := du_le W hi
  obtain ⟨c1, c2, j1, j2⟩ := pe_ok E W (i := i + 1) (N := L.k + i) (by omega) (by omega)
  have hso : Region.Sub ⟨s₀.gpr .rdi + BitVec.ofNat 64 (32 * L.du * i), 32 * L.du⟩ ⟨s₀.gpr .rdi, L.ctLen⟩ := Offset.sub_base _ (by omega)
  have hrw : s.rd ++ s.wr = s₀.rd ++ s₀.wr := by rw [h.keep.2.1, h.keep.2.2]
  refine WP.seq (WP.mono (cLoop_ok (hdu.elim .inl fun h => .inr (.inl h))
    (sumIs_frame h.frame (fun r hr => by rw [List.mem_singleton.mp hr]; exact j1) (fun r hr => by rw [List.mem_singleton.mp hr]; exact j2) (hσ.u i hi))
    (by rw [hrw]; exact c1) (by rw [hrw]; exact c2) (by rw [h.keep.2.2]; exact ct_cov E (by omega) (by omega)) (j1.sub_right hso) (j2.sub_right hso)
    h.k h.rdi h.rdx h.r11) fun s1 h1 => WP.mono (add_ok s1 .rdi (c := 512) (by decide)) fun s2 o2 => ⟨?_, by
      rw [o2.keep.gpr (by decide), h1.keep.gpr (by decide)]⟩)
  exact {
    keep := ((h.keep.trans h1.keep).trans o2.keep).mono (by decide)
    k := h1.k.one o2 (by decide) (by decide)
    rdi := by rw [o2.val, h1.rdi, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]; exact congrArg _ (congrArg _ (by omega))
    rdx := by rw [o2.keep.gpr (by decide), h1.rdx, BitVec.add_assoc, ← BitVec.ofNat_add]; exact congrArg _ (congrArg _ (by omega))
    r11 := by
      rw [o2.keep.gpr (by decide), h1.r11, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg _ (congrArg _ (by rw [Nat.mul_succ (32 * L.du) i]; omega))
    frame := by
      rw [o2.mem]
      exact h.frame.trans (h1.frame.sub fun r hr => by rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_singleton_self _, hso⟩)
    done := fun i' hi' => by
      rw [o2.mem]
      by_cases e : i' = i
      · subst e; exact c_bytes (by omega) h1.done
      · have := (du_le W (i := i') (by omega)).1
        have hl : 32 * L.du * i' + 32 * L.du ≤ 32 * L.du * i := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
        rw [bytesAt_frame h1.frame (fun r hr => by rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (.inl hl) (by omega) (by omega)) (by omega)]
        exact h.done i' (by omega) }

omit E W in
theorem eS_dot (i : Nat) : eS L s₀ i = VG.Spec.MlKem.dot (eL L s₀ i) (yHat L s₀) := dotP_full (eL_length ..) (yHat_length ..)

omit E W in
theorem prods_u {i : Nat} (hi : i < L.k) : (KpkeEnc.prods L s₀).getD i VG.Spec.MlKem.zero = VG.Spec.MlKem.nttInv (eS L s₀ (i + 1)) := by
  rw [KpkeEnc.prods, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [EncMulY.mmtv_length]; exact hi), ← List.getD_eq_getElem?_getD,
    EncMulY.mmtv_getD _ _ hi, eS_dot, eL, ite_eq_right (Nat.succ_ne_zero i), Nat.add_sub_cancel]

omit E W in
theorem prods_v : (KpkeEnc.prods L s₀).getD L.k VG.Spec.MlKem.zero = VG.Spec.MlKem.nttInv (eS L s₀ 0) := by
  rw [KpkeEnc.prods, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [EncMulY.mmtv_length]), EncMulY.mmtv_length, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some, eS_dot, eL, ite_eq_left rfl]

omit E W in
theorem add_assoc_poly (a b c : Poly) : VG.Spec.MlKem.add (VG.Spec.MlKem.add a b) c = VG.Spec.MlKem.add a (VG.Spec.MlKem.add b c) := by
  apply Vector.ext; intro i hi
  simp only [VG.Spec.MlKem.add, Vector.getElem_zipWith]
  grind

omit E W in
theorem zq_add (a b : Zq) : (a + b).val = (a.val + b.val) % 3329 := VG.Proof.MlKem.val_add' a b

omit E W in
theorem sumIs_add {m : Mem} {p e : Addr} {A B : Poly} (ha : ∀ n < 256, (wordAt m p n).toNat = (A[n]!).val)
    (hb : ∀ n < 256, (wordAt m e n).toNat ≤ 4993 ∧ (wordAt m e n).toNat % 3329 = (B[n]!).val) : SumIs m p e (VG.Spec.MlKem.add A B) := fun n hn => by
  have h1 : (A[n]!).val < 3329 := VG.Proof.MlKem.val_lt _
  obtain ⟨b1, b2⟩ := hb n hn
  rw [VG.Proof.MlKem.add_get _ _ (by rw [VG.Proof.MlKem.n_eq]; omega), zq_add, ← b2, ha n hn]
  omega

theorem wp_enc : WP isa (encrypt L.k L.du L.dv) s₀ fun s' => gprPreserved s₀ s' ∧ (kpkeEncK L).post s₀ s' := by
  obtain ⟨hct0, hct1, hct2, hk, hdu, hdv, _⟩ := W.ct
  refine WP.seq (WP.mono (mu_start E W) fun s1 h1 => ?_)
  refine WP.seq (WP.mono (r10Loop_ok (by decide) (by decide) (UM L s₀) (fun _ _ _ _ o h => h.r10 o) (fun i hi s h => mu_step E W hi h) h1) fun s2 h2 => ?_)
  have b2 : EB L s₀ s2 := {
    toBase := h2.toBase
    r8 := h2.r8
    e2 := fun n hn => by
      have h := VG.Proof.MlKem.polyIsW_toNat (r_is E (N := 2 * L.k) (by omega)) hn
      have h' : (wordAt s₀.mem (e2P L s₀) n).toNat = _ := h
      have hl : ((KpkeEnc.rW s₀ (2 * L.k))[n]!).val < 3329 := VG.Proof.MlKem.val_lt _
      have hm := muF_val s₀ hn
      rw [h2.done n hn, ite_eq_left (by omega), VG.Proof.MlKem.add_get _ _ (by rw [VG.Proof.MlKem.n_eq]; omega), zq_add, hm, muW, BitVec.toNat_add, h']
      split <;> (simp only [BitVec.toNat_ofNat]; omega) }
  have h2' : EN L s₀ 0 s2 := {
    toEB := b2
    rdi := h2.rdi
    rsi := h2.rsi
    rdx := h2.rdx
    rcx := by rw [h2.rcx, Nat.mul_zero, add_ofNat_zero]
    r11 := by rw [h2.r11, fQ, Nat.mul_zero, add_ofNat_zero]
    fac := fun _ h => absurd h (Nat.not_lt_zero _) }
  refine WP.seq (WP.mono (r10Loop_ok (by omega) (by omega) (EN L s₀) (fun _ _ _ _ o h => h.r10 o) (fun i hi s h => en_step E W hi h) h2') fun s3 h3 => ?_)
  refine WP.seq (WP.block_append_iff.mpr (WP.mono (sRows_ok h3.r9 h3.q) fun s4 ⟨u4, c4, m4⟩ => ?_))
  refine (WP.block_append_iff (M := isa) (l₁ := ([.mov .r10 (.reg .rcx)] : List Instr))).mpr (WP.mono (mov_ok s4 .r10 .rcx) fun s5 o5 =>
    (WP.block_append_iff (M := isa) (l₁ := ([.mov .rax (.reg .rdi)] : List Instr))).mpr (WP.mono (mov_ok s5 .rax .rdi) fun s6 o6 =>
    (WP.block_append_iff (M := isa) (l₁ := ([.mov .rdi (.reg .r11)] : List Instr))).mpr (WP.mono (mov_ok s6 .rdi .r11) fun s7 o7 =>
    WP.mono (mov_ok s7 .r11 .rax) fun s8 o8 => ?_)))
  have z8 : ∀ r e, s8.zword r e = s4.zword r e := fun r e => by rw [o8.zw, o7.zw, o6.zw, o5.zw]
  have h8 : ES L s₀ 0 s8 := {
    toEB := ((((h3.toEB.same u4 (by decide)).one o5 (by decide) (by decide) (by decide)).one o6 (by decide) (by decide) (by decide)).one o7 (by decide)
      (by decide) (by decide)).one o8 (by decide) (by decide) (by decide)
    rdi := by rw [o8.keep.gpr (by decide), o7.val, o6.keep.gpr (by decide), o5.keep.gpr (by decide), u4.gpr]; exact h3.r11
    r11 := by rw [o8.val, o7.keep.gpr (by decide), o6.val, o5.keep.gpr (by decide), u4.gpr]; exact h3.rdi
    fac := by rw [o8.mem, o7.mem, o6.mem, o5.mem, u4.mem]; exact h3.fac
    sumC := ⟨fun e he => by rw [z8]; exact m4.c13 e he, fun d hd => by rw [z8, z8]; exact m4.c14 d hd⟩
    done := fun _ h => absurd h (Nat.not_lt_zero _) }
  refine WP.seq (WP.mono (eRow12_ok E W h8 (c4.of fun r _ e _ => z8 r e) ?_) fun s9 r9 => ?_)
  · rw [o8.keep.gpr (by decide), o7.keep.gpr (by decide), o6.keep.gpr (by decide), o5.keep.gpr (by decide), u4.gpr]; exact h3.rdx
  refine WP.seq ((WP.block_append_iff (M := isa) (l₁ := ([.alu .add .rdi (.imm 1024)] : List Instr))).mpr
    (WP.mono (add_ok s9 .rdi (c := 1024) (by decide)) fun s10 o10 => WP.mono (mov_ok s10 .rdx .r10) fun s11 o11 => ?_))
  have h11 : ER L s₀ 0 s11 := {
    toES := (es_end E W (by omega) h8 r9 o10).one o11 (by decide)
    rsi := by
      rw [o11.keep.gpr (by decide), o10.keep.gpr (by decide), r9.keep.gpr (by decide), o8.keep.gpr (by decide), o7.keep.gpr (by decide), o6.keep.gpr (by decide),
        o5.keep.gpr (by decide), u4.gpr, h3.rsi, Nat.mul_zero, add_ofNat_zero]
    rdx := by
      rw [o11.val, o10.keep.gpr (by decide), r9.keep.gpr (by decide), o8.keep.gpr (by decide), o7.keep.gpr (by decide), o6.keep.gpr (by decide), o5.val, u4.gpr, h3.rcx] }
  refine WP.seq (WP.mono (r10Loop_ok (by omega) (by omega) (ER L s₀) (fun _ _ _ _ o h => h.r10 o) (fun i hi s h => er_step E W hi h) h11) fun s12 h12 => ?_)
  refine WP.seq (WP.mono (sub_ok s12 .rdi (c := 1024 * (L.k + 1)) (by omega)) fun s13 o13 => ?_)
  have h13 : EV L s₀ 0 s13 := {
    toEB := h12.toEB.one o13 (by decide) (by decide) (by decide)
    rdi := by rw [o13.val, h12.rdi, wQ, Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]; rfl
    r11 := by rw [o13.keep.gpr (by decide)]; exact h12.r11
    rdx := by rw [o13.keep.gpr (by decide)]; exact h12.rdx
    done := fun _ h => absurd h (Nat.not_lt_zero _)
    rest := fun i' _ h => by rw [o13.mem]; exact h12.done i' h }
  refine WP.seq (WP.mono (r10Loop_ok (by omega) (by omega) (EV L s₀) (fun _ _ _ _ o h => h.r10 o) (fun i hi s h => ev_step E W hi h) h13) fun s14 h14 => ?_)
  refine WP.seq ((WP.block_append_iff (M := isa) (l₁ := ([.alu .sub .rdi (.imm (BitVec.ofNat 32 (1024 * L.k)))] : List Instr))).mpr
    (WP.mono (sub_ok s14 .rdi (c := 1024 * L.k) (by omega)) fun s15 o15 => ?_))
  have b15 := h14.toEB.one o15 (by decide) (by decide) (by decide)
  refine WP.mono (cRows_ok (hdu.elim .inl fun h => .inr (.inl h)) b15.r9 b15.q) fun s16 ⟨k16, K16, m16, y16⟩ => ?_
  have hσ : EU L s₀ s16 := {
    keep := (b15.keep.trans K16).mono (by decide)
    frame := by rw [m16]; exact b15.frame
    u := fun i hi => by
      rw [m16, o15.mem]
      refine sumIs_add (h14.done (i + 1) (by omega)) fun n hn => ?_
      have := r_word E W h14.frame (N := L.k + i) (by omega) hn
      have hl : ((KpkeEnc.rW s₀ (L.k + i))[n]!).val < 3329 := VG.Proof.MlKem.val_lt _
      rw [this]
      exact ⟨by omega, Nat.mod_eq_of_lt hl⟩
    v := by
      rw [m16, o15.mem]
      exact sumIs_add (h14.done 0 (by omega)) h14.e2 }
  have h16 : EP' L s₀ s16 0 s16 := {
    keep := hσ.keep
    k := k16
    rdi := by
      rw [K16.gpr (by decide), o15.val, h14.rdi, wQ, show 1024 * (L.k + (L.k + 1)) = 1024 * (L.k + (0 + 1)) + 1024 * L.k by omega, BitVec.ofNat_add,
        ← BitVec.add_assoc, BitVec.add_sub_cancel]
    rdx := by rw [K16.gpr (by decide), o15.keep.gpr (by decide)]; exact h14.rdx
    r11 := by rw [K16.gpr (by decide), o15.keep.gpr (by decide), h14.r11, Nat.mul_zero, add_ofNat_zero]
    frame := Frame.refl _ _
    done := fun _ h => absurd h (Nat.not_lt_zero _) }
  refine WP.seq (WP.mono (r10Loop_ok (by omega) (by omega) (EP' L s₀ s16) (fun _ _ _ _ o h => h.r10 o) (fun i hi s h => eu_step E W hσ hi h) h16) fun s17 h17 => ?_)
  refine WP.seq ((WP.block_append_iff (M := isa) (l₁ := ([.alu .sub .rdi (.imm (BitVec.ofNat 32 (1024 * (L.k + 1))))] : List Instr))).mpr
    (WP.mono (sub_ok s17 .rdi (c := 1024 * (L.k + 1)) (by omega)) fun s18 o18 => ?_))
  refine WP.mono (cRows_ok (d := L.dv) (.inr (.inr hdv)) (by rw [o18.keep.gpr (by decide), o18.syms]; exact h17.k.r9)
    fun e he => by rw [o18.zw]; exact (h17.k.cc.c e he).2.2.2) fun s19 ⟨k19, K19, m19, y19⟩ => ?_
  have K := ((h17.keep.trans o18.keep).trans K19).mono (rs' := ecRegs) (by decide)
  have hrw : s19.rd ++ s19.wr = s₀.rd ++ s₀.wr := by rw [K.2.1, K.2.2]
  have f19 : Frame [⟨s₀.gpr .rdi, L.ctLen⟩] s16.mem s19.mem := by rw [m19, o18.mem]; exact h17.frame
  obtain ⟨c1, c2, j1, j2⟩ := pe_ok E W (i := 0) (N := 2 * L.k) (by omega) (by omega)
  have hso : Region.Sub ⟨s₀.gpr .rdi + BitVec.ofNat 64 (32 * L.du * L.k), 32 * L.dv⟩ ⟨s₀.gpr .rdi, L.ctLen⟩ := Offset.sub_base _ (by omega)
  refine WP.seq (WP.mono (cLoop_ok (.inr (.inr hdv))
    (sumIs_frame f19 (fun r hr => by rw [List.mem_singleton.mp hr]; exact j1) (fun r hr => by rw [List.mem_singleton.mp hr]; exact j2) hσ.v)
    (by rw [hrw]; exact c1) (by rw [hrw]; exact c2) (by rw [K.2.2]; exact ct_cov E (by omega) (by omega)) (j1.sub_right hso) (j2.sub_right hso) k19
    ?_ ?_ ?_) fun s20 h20 => ?_)
  · rw [K19.gpr (by decide), o18.val, h17.rdi, wQ, Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]; rfl
  · rw [K19.gpr (by decide), o18.keep.gpr (by decide), h17.rdx, ← Nat.two_mul]
  · rw [K19.gpr (by decide), o18.keep.gpr (by decide), h17.r11]
  have f20 : Frame [⟨s₀.gpr .rdi, L.ctLen⟩] s16.mem s20.mem :=
    f19.trans (h20.frame.sub fun r hr => by rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_singleton_self _, hso⟩)
  refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ⟨⟨fun r hr => ((K.trans h20.keep).mono (rs' := ecRegs) (by decide)).gpr ?_, ?_⟩, ?_⟩⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · refine Eq.trans (f20.readW (r := retR s₀) (Region.contains_self _ _) (fun r hr => ?_) (by decide))
      (hσ.frame.readW (r := retR s₀) (Region.contains_self _ _) (fun r hr => ?_) (by decide))
    · rw [List.mem_singleton.mp hr]; exact E.xC
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact E.xS
      · exact E.xR.sub_right (Offset.sub_base _ (by omega))
  · change bytesAt s20.mem _ _ = _
    refine KpkeEnc.ct_eq (fun i hi => ?_) ?_
    · obtain ⟨d1, _, _⟩ := du_le W hi
      rw [bytesAt_frame h20.frame (fun r hr => by rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (.inl d1) (by omega) (by omega)) (by omega), m19, o18.mem,
        h17.done i hi, prods_u hi]
    · rw [prods_v, add_assoc_poly]
      exact c_bytes (by omega) h20.done

end

end VG.Proof.MlKem.X86_64.Z
