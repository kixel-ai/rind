module
public import Rind.AesSbox
public import Rind.GcmSpec
public import VerifiedGarbage.Spec.Gcm
@[expose] public section
open Polynomial

/-!
# pyca/verified-garbage's AES-GCM spec is Vale's

pyca/verified-garbage's (VG's) NIST SP 800-38D spec of GCM, `Spec/Gcm.lean`
over FIPS 197's AES in `Spec/Aes.lean`, which `admin/import-vg-models`
vendors and its theorems about the AES-GCM routines state their results
against, is `Rind.Vale`'s `gcmEncrypt` and `gcmDecrypt` for a key of any of AES's
three sizes, a 96-bit IV, and a 16-byte tag. The theorems are about VG's own definitions,
so a re-pin that changes them fails here.

The two specs lay a block out in opposite byte orders: VG's `Block` holds its
first byte in its most significant bits, Vale's `quad32` in its least, so a
VG block is a Vale one with its bytes reversed (`reverseBytesQuad32`). VG
multiplies blocks bit by bit (SP 800-38D's Algorithm 1, `VG.Spec.Gcm.mul`),
Vale as polynomials; `toPoly_mul` proves the two products equal.
-/

local notation "P" => Polynomial (ZMod 2)

set_option maxRecDepth 20000

namespace rind.vale.vg

/-! ## GHASH's product -/

/-- SP 800-38D's `V >> 1`, with `R` added back if the bit shifted out was 1:
one step of Algorithm 1, multiplication by `x`. -/
def step (v : BitVec 128) : BitVec 128 :=
  if v.getLsbD 0 then (v >>> 1) ^^^ VG.Spec.Gcm.R else v >>> 1

/-- A block's polynomial as SP 800-38D reads it: its leftmost bit is the
constant term. -/
noncomputable def msbPoly (v : BitVec 128) : P := reflect 127 (toPoly v)

theorem coeff_msbPoly (v : BitVec 128) (j : Nat) :
    (msbPoly v).coeff j = if j ≤ 127 ∧ v.getLsbD (127 - j) then 1 else 0 := by
  rw [msbPoly, coeff_reflect127]
  by_cases hj : j ≤ 127
  · rw [ite_eq_left hj, coeff_toPoly]; simp [hj]
  · rw [ite_eq_right hj, coeff_toPoly, BitVec.getLsbD_of_ge v j (by omega)]; simp [hj]

theorem small_msbPoly (v : BitVec 128) : Small (msbPoly v) := small_reflect (small_toPoly v)

theorem msbPoly_xor (a b : BitVec 128) : msbPoly (a ^^^ b) = msbPoly a + msbPoly b := by
  rw [msbPoly, toPoly_xor, reflect_add]; rfl

theorem getLsbD_R (k : Nat) : VG.Spec.Gcm.R.getLsbD k = (k = 120 ∨ k = 125 ∨ k = 126 ∨ k = 127 : Bool) := by
  by_cases hk : k < 128
  · interval_cases k <;> decide
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp; omega

/-- One step of Algorithm 1 multiplies by `x`, as `msbPoly` reads blocks. -/
theorem msbPoly_step (v : BitVec 128) :
    msbPoly (step v) + X * msbPoly v = C (if v.getLsbD 0 then 1 else 0) * gf128Modulus := by
  ext j
  rw [coeff_add, coeff_C_mul, coeff_modulus]
  have hs : ∀ k, (step v).getLsbD k =
      ((v >>> 1).getLsbD k ^^ (v.getLsbD 0 && VG.Spec.Gcm.R.getLsbD k)) := by
    intro k; unfold step; cases v.getLsbD 0 <;> simp
  rcases j with _ | j
  · simp only [coeff_msbPoly, hs, getLsbD_R, coeff_X_mul_zero]
    cases h0 : v.getLsbD 0 <;> simp
  · rw [coeff_X_mul, coeff_msbPoly, coeff_msbPoly, hs, getLsbD_R, BitVec.getLsbD_ushiftRight]
    by_cases hj : j ≤ 126
    · rw [show 1 + (127 - (j + 1)) = 127 - j by omega]
      have hS : (127 - (j + 1) = 120 ∨ 127 - (j + 1) = 125 ∨ 127 - (j + 1) = 126 ∨ 127 - (j + 1) = 127) ↔
          (j + 1 = 0 ∨ j + 1 = 1 ∨ j + 1 = 2 ∨ j + 1 = 7) := by omega
      simp only [hS, show j + 1 ≤ 127 by omega, show j ≤ 127 by omega, true_and,
        show j + 1 ≠ 128 by omega, ite_false, zero_add]
      cases v.getLsbD 0 <;> cases v.getLsbD (127 - j) <;>
        split_ifs <;> simp_all <;> decide
    · by_cases h127 : j = 127
      · subst h127; cases v.getLsbD 0 <;> simp
      · simp [show ¬ j + 1 ≤ 127 by omega, show ¬ j ≤ 127 by omega, show j + 1 ≠ 128 by omega]
        omega

/-- A polynomial of degree below 128 is its own remainder. -/
theorem mod_small {p : P} (hp : Small p) : p %ₘ gf128Modulus = p :=
  eq_of_dvd (small_mod p) hp ⟨-(p /ₘ gf128Modulus), by
    linear_combination modByMonic_add_div p gf128Modulus⟩

/-- Algorithm 1's step is the product by `x` reduced modulo the field's polynomial. -/
theorem msbPoly_step_mod (v : BitVec 128) : msbPoly (step v) = (X * msbPoly v) %ₘ gf128Modulus := by
  have h := msbPoly_step v
  have h2 : (2 : P) = 0 := two_eq_zero_P
  refine eq_of_dvd (small_msbPoly _) (small_mod _)
    ⟨C (if v.getLsbD 0 then 1 else 0) + (X * msbPoly v) /ₘ gf128Modulus, ?_⟩
  linear_combination h - modByMonic_add_div (X * msbPoly v) gf128Modulus - X * msbPoly v * h2

/-- The coefficients of `p` below `k`. -/
noncomputable def low (p : P) (k : Nat) : P := ∑ i ∈ Finset.range k, C (p.coeff i) * X ^ i

theorem low_succ (p : P) (k : Nat) : low p (k + 1) = low p k + C (p.coeff k) * X ^ k := by
  rw [low, Finset.sum_range_succ]; rfl

theorem low_small {p : P} (hp : Small p) : low p 128 = p := by
  ext j
  rw [low, coeff_sum_C_mul_X_pow]
  split
  · rfl
  · rw [hp.coeff (by omega)]

/-- One step of Algorithm 1's loop, on bit `i` of `x`. -/
def mulStep (x : BitVec 128) (zv : BitVec 128 × BitVec 128) (i : Nat) : BitVec 128 × BitVec 128 :=
  (if x.getMsbD i then zv.1 ^^^ zv.2 else zv.1, step zv.2)

theorem mul_eq (x y : BitVec 128) :
    VG.Spec.Gcm.mul x y = ((List.range 128).foldl (mulStep x) (0, y)).1 := by
  unfold VG.Spec.Gcm.mul
  congr 2

/-- Algorithm 1's state after `k` of its 128 steps: `Z` holds `x`'s bits
before `k` times `y`, and `V` holds `y` times `x^k`. -/
theorem mul_fold (x y : BitVec 128) : ∀ k, k ≤ 128 →
    msbPoly ((List.range k).foldl (mulStep x) (0, y)).1 =
        (low (msbPoly x) k * msbPoly y) %ₘ gf128Modulus ∧
      msbPoly ((List.range k).foldl (mulStep x) (0, y)).2 = (X ^ k * msbPoly y) %ₘ gf128Modulus
  | 0, _ => by
    simp only [List.range_zero, List.foldl_nil, low, Finset.range_zero, Finset.sum_empty, zero_mul,
      zero_modByMonic, pow_zero, one_mul, mod_small (small_msbPoly y), and_true]
    rw [msbPoly, toPoly_zero, reflect_zero]
  | k + 1, hk => by
    have ih := mul_fold x y k (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range k).foldl (mulStep x) (0, y) = zv at ih ⊢
    obtain ⟨z, v⟩ := zv
    obtain ⟨hz, hv⟩ := ih
    simp only [mulStep] at hz hv ⊢
    refine ⟨?_, ?_⟩
    · have hb : (msbPoly x).coeff k = if x.getMsbD k then 1 else 0 := by
        rw [coeff_msbPoly, BitVec.getMsbD_eq_getLsbD]
        by_cases hx : x.getLsbD (127 - k) <;>
          simp [hx, show k ≤ 127 by omega, show k < 128 by omega]
      rw [low_succ, hb, add_mul, add_modByMonic]
      split
      · rw [msbPoly_xor, hz, hv, map_one, one_mul]
      · rw [hz, map_zero, zero_mul, zero_mul, zero_modByMonic, add_zero]
    · rw [msbPoly_step_mod, hv, mul_comm, mod_mul_mod, pow_succ]
      congr 1; ring

/-- SP 800-38D's product, Algorithm 1, is Vale's `gf128_mul_rev` of the
blocks' polynomials. -/
theorem toPoly_mul (x y : BitVec 128) :
    toPoly (VG.Spec.Gcm.mul x y) = gf128MulRev (toPoly x) (toPoly y) := by
  have h := (mul_fold x y 128 le_rfl).1
  rw [low_small (small_msbPoly x), ← mul_eq] at h
  have hr : ∀ v : BitVec 128, reverse (toPoly v) 127 = msbPoly v :=
    fun v => reverse_eq_reflect (small_toPoly v)
  rw [gf128MulRev, hr, hr, gf128Mul, ← show msbPoly (VG.Spec.Gcm.mul x y) = _ from h,
    reverse_eq_reflect (small_msbPoly _), msbPoly, reflect_reflect]

/-- SP 800-38D's `GHASH`, continued from `y`, is Vale's on the blocks' polynomials. -/
theorem toPoly_ghashFrom (h : BitVec 128) : ∀ (xs : List (BitVec 128)) (y : BitVec 128),
    toPoly (VG.Spec.Gcm.ghashFrom h y xs) = ghashPoly (toPoly h) (toPoly y) (xs.map toPoly)
  | [], y => by rw [VG.Spec.Gcm.ghashFrom, List.foldl_nil, List.map_nil, ghashPoly_nil]
  | x :: xs, y => by
    rw [VG.Spec.Gcm.ghashFrom, List.foldl_cons, ← VG.Spec.Gcm.ghashFrom, toPoly_ghashFrom h xs,
      toPoly_mul, toPoly_xor, List.map_cons, ghashPoly_cons]

/-! ## Blocks and bytes -/

theorem testBit_foldl (l : List (BitVec 8)) (k : Nat) :
    (l.foldl (fun (acc : Nat) (b : BitVec 8) => 256 * acc + b.toNat) 0).testBit k =
      (decide (k < 8 * l.length) && (l[l.length - 1 - k / 8]!).getLsbD (k % 8)) := by
  induction l using List.reverseRecOn generalizing k with
  | nil => simp
  | append_singleton l b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
    generalize List.foldl (fun (acc : Nat) (b : BitVec 8) => 256 * acc + b.toNat) 0 l = N at ih ⊢
    rw [show 256 * N + b.toNat = 2 ^ 8 * N + b.toNat from rfl, Nat.testBit_two_pow_mul_add _ b.isLt]
    by_cases hk : k < 8
    · rw [ite_eq_left hk, show l.length + 1 - 1 - k / 8 = l.length by omega,
        getElem!_append_of_ge _ _ (le_refl _), Nat.sub_self]
      simp [Nat.mod_eq_of_lt hk, BitVec.getLsbD, show k < 8 * (l.length + 1) by omega]
    · rw [ite_eq_right hk, ih]
      by_cases hk' : k < 8 * (l.length + 1)
      · rw [decide_eq_true (by omega : k - 8 < 8 * l.length), decide_eq_true hk',
          getElem!_append_of_lt _ _ (by omega), show (k - 8) / 8 = k / 8 - 1 by omega,
          show (k - 8) % 8 = k % 8 by omega, show l.length + 1 - 1 - k / 8 = l.length - 1 - (k / 8 - 1) by omega]
      · rw [decide_eq_false (by omega), decide_eq_false hk']; rfl

/-- SP 800-38D's block of 16 bytes, its first byte the most significant, is
Vale's of the same bytes with the bytes reversed. -/
theorem ofBytes_eq (l : List (BitVec 8)) (hl : l.length = 16) :
    VG.Spec.Gcm.ofBytes l = reverseBytesQuad32 (leBytesToQuad32 l) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [VG.Spec.Gcm.ofBytes, BitVec.getLsbD_ofNat, testBit_foldl, getLsbD_reverseBytesQuad32 _ hk,
    getLsbD_leBytesToQuad32 _ (by omega), hl]
  simp only [hk, decide_true, Bool.true_and, show 8 * 16 = 128 by rfl]
  rw [show 16 - 1 - k / 8 = 15 - k / 8 by omega, show (8 * (15 - k / 8) + k % 8) / 8 = 15 - k / 8 by omega,
    show (8 * (15 - k / 8) + k % 8) % 8 = k % 8 by omega]

/-- A block's 16 bytes, the most significant first, are Vale's of the block
with its bytes reversed. -/
theorem toBytes_eq (x : BitVec 128) : VG.Spec.Gcm.toBytes x = leQuad32ToBytes (reverseBytesQuad32 x) := by
  apply List.ext_getElem (by simp [VG.Spec.Gcm.toBytes, leQuad32ToBytes])
  intro i h1 _
  have hi : i < 16 := by simpa [VG.Spec.Gcm.toBytes] using h1
  have := leQuad32ToBytes_getElem! (reverseBytesQuad32 x) hi
  rw [getElem!_pos _ _ (by simp [leQuad32ToBytes]; omega)] at this
  rw [this, byte_reverseBytes _ hi]
  simp [VG.Spec.Gcm.toBytes, byte]

/-! ## AES -/

/-- Whether VG's S-box and its products by 2 and 3 agree with Vale's on byte `n`. -/
def tablesAgree (n : Nat) : Bool :=
  let b := BitVec.ofNat 8 n
  VG.Spec.Aes.sbox b == sboxTree b && VG.Spec.Aes.mul 0x02 b == xtime b &&
    VG.Spec.Aes.mul 0x03 b == (xtime b ^^^ b)

theorem tablesAgree_all : (List.range 256).all tablesAgree = true := by decide +kernel

theorem tablesAgree_of (b : BitVec 8) : tablesAgree b.toNat = true := by
  have h := tablesAgree_all
  rw [List.all_eq_true] at h
  exact h b.toNat (List.mem_range.2 b.isLt)

theorem sbox_eq (b : BitVec 8) : VG.Spec.Aes.sbox b = sbox b := by
  have h := tablesAgree_of b
  simp only [tablesAgree, BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1.1, sbox_eq_tree]

theorem mul2_eq (b : BitVec 8) : VG.Spec.Aes.mul 0x02 b = xtime b := by
  have h := tablesAgree_of b
  simp only [tablesAgree, BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

theorem mul3_eq (b : BitVec 8) : VG.Spec.Aes.mul 0x03 b = xtime b ^^^ b := by
  have h := tablesAgree_of b
  simp only [tablesAgree, BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

/-- VG's AES state, byte `r + 4c` being row `r` of column `c`, as Vale's
`quad32`, the same byte its byte `r + 4c`. -/
def toQ (s : VG.Spec.Aes.State) : Quad32 := ofBytes fun i => s.getD i 0

theorem byte_toQ (s : VG.Spec.Aes.State) {i : Nat} (hi : i < 16) : byte (toQ s) i = s.getD i 0 :=
  byte_ofBytes _ hi

theorem getD_ofFn (f : Fin 16 → BitVec 8) {i : Nat} (hi : i < 16) :
    (Vector.ofFn f).getD i 0 = f ⟨i, hi⟩ := by
  simp [Vector.getD, hi]

theorem list_getD (l : List (BitVec 8)) (i : Nat) : l.getD i 0 = l[i]! := by
  simp [List.getElem!_eq_getElem?_getD]; rfl

theorem toQ_subBytes (s : VG.Spec.Aes.State) : toQ (VG.Spec.Aes.subBytes s) = subBytes (toQ s) := by
  apply eq_of_byte_eq; intro i hi
  rw [byte_toQ _ hi, byte_subBytes _ hi, byte_toQ _ hi, VG.Spec.Aes.subBytes, ← sbox_eq]
  simp [Vector.getD, hi]

theorem toQ_shiftRows (s : VG.Spec.Aes.State) : toQ (VG.Spec.Aes.shiftRows s) = shiftRows (toQ s) := by
  apply eq_of_byte_eq; intro i hi
  rw [byte_toQ _ hi, byte_shiftRows _ hi, byte_toQ _ (by omega), VG.Spec.Aes.shiftRows, getD_ofFn _ hi]

theorem toQ_mixColumns (s : VG.Spec.Aes.State) : toQ (VG.Spec.Aes.mixColumns s) = mixColumns (toQ s) := by
  rw [mixColumns_eq]
  apply eq_of_byte_eq; intro i hi
  rw [byte_toQ _ hi, fips197MixColumns, byte_ofBytes _ hi, VG.Spec.Aes.mixColumns, getD_ofFn _ hi]
  simp only [mul2_eq, mul3_eq]
  rw [byte_toQ _ (by omega), byte_toQ _ (by omega), byte_toQ _ (by omega), byte_toQ _ (by omega)]
  have e : ∀ k, (i % 4 + k) % 4 + 4 * (i / 4) = i / 4 * 4 + (i % 4 + k) % 4 := fun k => by omega
  simp only [e]
  ac_rfl

theorem toQ_addRoundKey (s : VG.Spec.Aes.State) (rk : List (BitVec 8)) :
    toQ (VG.Spec.Aes.addRoundKey s rk) = toQ s ^^^ leBytesToQuad32 rk := by
  apply eq_of_byte_eq; intro i hi
  rw [byte_toQ _ hi, byte_xor, byte_toQ _ hi, byte_leBytesToQuad32 _ hi, VG.Spec.Aes.addRoundKey,
    getD_ofFn _ hi, list_getD]

/-- A round key of a schedule laid out as its round keys' bytes is that round key. -/
theorem roundKey_eq (rks : List Quad32) {j : Nat} (hj : j < rks.length) :
    leBytesToQuad32 (VG.Spec.Aes.roundKey (leSeqQuad32ToBytes rks) j) = rks[j]! := by
  apply eq_of_byte_eq; intro i hi
  rw [byte_leBytesToQuad32 _ hi, VG.Spec.Aes.roundKey, getElem!_take_drop _ _ _ _ hi,
    getElem!_leSeq _ (by omega), show (16 * j + i) / 16 = j by omega, show (16 * j + i) % 16 = i by omega]

theorem cipher_rounds (rks : List Quad32) (s : VG.Spec.Aes.State) : ∀ n, n + 1 ≤ rks.length →
    toQ ((List.range n).foldl (fun s j => VG.Spec.Aes.addRoundKey
        (VG.Spec.Aes.mixColumns (VG.Spec.Aes.shiftRows (VG.Spec.Aes.subBytes s)))
        (VG.Spec.Aes.roundKey (leSeqQuad32ToBytes rks) (j + 1))) s) = evalRounds (toQ s) rks n
  | 0, _ => rfl
  | n + 1, h => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, toQ_addRoundKey,
      toQ_mixColumns, toQ_shiftRows, toQ_subBytes, cipher_rounds rks s n (by omega), roundKey_eq _ (by omega),
      evalRounds, evalRound]

/-- FIPS 197's cipher, on a schedule laid out as Vale's round keys' bytes, is
Vale's `eval_cipher` on those round keys. -/
theorem toQ_cipher (alg : Algorithm) (rks : List Quad32) (h : nr alg + 1 ≤ rks.length) (s : VG.Spec.Aes.State) :
    toQ (VG.Spec.Aes.cipher (nr alg) (leSeqQuad32ToBytes rks) s) = evalCipher alg (toQ s) rks := by
  rw [VG.Spec.Aes.cipher, evalCipher]
  rw [toQ_addRoundKey, toQ_shiftRows, toQ_subBytes, cipher_rounds _ _ _ (by omega), toQ_addRoundKey,
    roundKey_eq _ (by omega), roundKey_eq _ (by omega)]

theorem toQ_toList (s : VG.Spec.Aes.State) : leBytesToQuad32 s.toList = toQ s := by
  apply eq_of_byte_eq; intro i hi
  rw [byte_leBytesToQuad32 _ hi, byte_toQ _ hi]
  simp [Vector.getD, hi]

/-- VG's `CIPH_K` on a schedule laid out as Vale's round keys' bytes is
Vale's cipher on those round keys, the blocks' bytes reversed. -/
theorem aesWith_eq (alg : Algorithm) (rks : List Quad32) (h : nr alg + 1 ≤ rks.length) (x : BitVec 128) :
    VG.Spec.Gcm.aesWith (nr alg) (leSeqQuad32ToBytes rks) x =
      reverseBytesQuad32 (evalCipher alg (reverseBytesQuad32 x) rks) := by
  have hin : toQ (Vector.ofFn fun i => (VG.Spec.Gcm.toBytes x).getD i 0) = reverseBytesQuad32 x := by
    apply eq_of_byte_eq; intro i hi
    rw [byte_toQ _ hi, getD_ofFn _ hi, list_getD, toBytes_eq, leQuad32ToBytes_getElem! _ hi]
  rw [VG.Spec.Gcm.aesWith, ofBytes_eq _ (by simp), toQ_toList, toQ_cipher _ _ h, hin]

/-! ## The key schedule -/

/-- A word's 4 bytes, the least significant first, as VG's key schedule holds it. -/
def wb (w : BitVec 32) : List (BitVec 8) := (List.range 4).map fun j => w.extractLsb' (8 * j) 8

theorem wb_xor (a b : BitVec 32) : wb (a ^^^ b) = VG.Spec.Aes.xorWord (wb a) (wb b) := by
  apply List.ext_getElem (by simp [wb, VG.Spec.Aes.xorWord])
  intro i h1 _
  have hi : i < 4 := by simpa [wb] using h1
  simp only [VG.Spec.Aes.xorWord, List.getElem_zipWith, wb, List.getElem_map, List.getElem_range]
  exact wbyte_xor a b i

theorem wb_subWord (w : BitVec 32) : wb (subWord w) = VG.Spec.Aes.subWord (wb w) := by
  apply List.ext_getElem (by simp [wb, VG.Spec.Aes.subWord])
  intro i h1 _
  have hi : i < 4 := by simpa [wb] using h1
  simp only [VG.Spec.Aes.subWord, wb, List.getElem_map, List.getElem_range, sbox_eq]
  exact wbyte_subWord w hi

theorem wb_rotWord (w : BitVec 32) : wb (rotWord w) = VG.Spec.Aes.rotWord (wb w) := by
  have e : ∀ v : BitVec 32, wb v = [wbyte v 0, wbyte v 1, wbyte v 2, wbyte v 3] := fun _ => rfl
  rw [e, e, wbyte_rotWord _ (by omega), wbyte_rotWord _ (by omega), wbyte_rotWord _ (by omega),
    wbyte_rotWord _ (by omega)]
  rfl

theorem rcon_eq {j : Nat} (h1 : 1 ≤ j) (h2 : j ≤ 10) : VG.Spec.Aes.rcon j = wb (aesRcon (j - 1)) := by
  interval_cases j <;> decide

/-- The words of a key, read as Vale reads them, have the key's bytes. -/
theorem wb_key (key : List (BitVec 8)) {i : Nat} (hi : 4 * i + 4 ≤ key.length) :
    wb (seqNat8ToSeqNat32LE key)[i]! = (key.drop (4 * i)).take 4 := by
  have hk : i < key.length / 4 := by omega
  rw [seqNat8ToSeqNat32LE, getElem!_range_map _ hk]
  apply List.ext_getElem (by simp [wb]; omega)
  intro j h1 _
  have hj : j < 4 := by simpa [wb] using h1
  simp only [wb, List.getElem_map, List.getElem_range]
  rw [byte_word _ hj, getElem!_pos _ _ (by simp; omega)]

theorem length_expandKey (alg : Algorithm) (kw : List (BitVec 32)) :
    ∀ n, (expandKey alg kw n).length = n
  | 0 => rfl
  | n + 1 => by
    rw [expandKey]; simp only []
    split <;> simp [length_expandKey alg kw n]

theorem getD_map_wb (ws : List (BitVec 32)) {i : Nat} (hi : i < ws.length) :
    (ws.map wb).getD i [] = wb ws[i]! := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- VG's key schedule is Vale's, word by word, for the `4 (Nr + 1)` words it has. -/
theorem expandWords_eq (alg : Algorithm) (key : List (BitVec 8)) (hk : key.length = 4 * nk alg) :
    ∀ n, n ≤ 4 * (nr alg + 1) →
      VG.Spec.Aes.expandWords key (nk alg) n = (expandKey alg (seqNat8ToSeqNat32LE key) n).map wb
  | 0, _ => rfl
  | n + 1, h => by
    have ih := expandWords_eq alg key hk n (by omega)
    have hl := length_expandKey alg (seqNat8ToSeqNat32LE key) n
    have hnz : 0 < nk alg := by cases alg <;> decide
    rw [VG.Spec.Aes.expandWords, expandKey, ih]
    by_cases hn : n < nk alg
    · simp only [hn, ↓reduceIte, List.map_append, List.map_singleton, wb_key _ (by omega : 4 * n + 4 ≤ key.length)]
    · simp only [hn, ↓reduceIte, List.map_append, List.map_singleton]
      rw [getD_map_wb _ (by omega), getD_map_wb _ (by omega), wb_xor]
      by_cases h0 : n % nk alg = 0
      · have h1 : 1 ≤ n / nk alg := (Nat.le_div_iff_mul_le hnz).2 (by omega)
        have h10 : n / nk alg ≤ 10 := by cases alg <;> simp only [nr, nk] at h ⊢ <;> omega
        simp only [h0, ↓reduceIte]
        rw [wb_xor, wb_subWord, wb_rotWord, rcon_eq h1 h10]
      · by_cases hs : nk alg > 6 ∧ n % nk alg = 4
        · simp only [ite_eq_right h0, ite_eq_left hs, wb_subWord]
        · simp only [ite_eq_right h0, ite_eq_right hs]

theorem leQuad32ToBytes_mkfour (a b c d : BitVec 32) :
    leQuad32ToBytes (mkfour a b c d) = wb a ++ wb b ++ wb c ++ wb d := by
  apply List.ext_getElem (by simp [leQuad32ToBytes, wb])
  intro i h1 _
  have hi : i < 16 := by simpa [leQuad32ToBytes] using h1
  have := leQuad32ToBytes_getElem! (mkfour a b c d) hi
  rw [getElem!_pos _ _ (by simp [leQuad32ToBytes]; omega)] at this
  rw [this, byte_mkfour _ _ _ _ hi]
  have e : ∀ v : BitVec 32, wb v = [wbyte v 0, wbyte v 1, wbyte v 2, wbyte v 3] := fun _ => rfl
  simp only [e, List.cons_append, List.nil_append]
  interval_cases i <;> rfl

theorem leSeq_keySchedule (ws : List (BitVec 32)) :
    ∀ r, 4 * r ≤ ws.length → leSeqQuad32ToBytes (keyScheduleToRoundKeys r ws) = ((ws.take (4 * r)).map wb).flatten
  | 0, _ => by simp [keyScheduleToRoundKeys, leSeqQuad32ToBytes]
  | r + 1, h => by
    rw [keyScheduleToRoundKeys, leSeqQuad32ToBytes, List.flatMap_append, ← leSeqQuad32ToBytes,
      leSeq_keySchedule ws r (by omega), List.flatMap_singleton, leQuad32ToBytes_mkfour]
    have ht : ws.take (4 * (r + 1)) = ws.take (4 * r) ++ [ws[4 * r]!, ws[4 * r + 1]!, ws[4 * r + 2]!, ws[4 * r + 3]!] := by
      apply List.ext_getElem (by simp; omega)
      intro i h1 h2
      simp only [List.length_take, List.length_append, List.length_cons, List.length_nil] at h1 h2
      rw [List.getElem_take]
      by_cases hi : i < 4 * r
      · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_take, show min (4 * r) ws.length = 4 * r by omega]
        obtain ⟨k, rfl, hk⟩ : ∃ k, i = 4 * r + k ∧ k < 4 := ⟨i - 4 * r, by omega, by omega⟩
        simp only [Nat.add_sub_cancel_left]
        interval_cases k <;>
          simp [getElem!_pos ws (4 * r) (by omega), getElem!_pos ws (4 * r + 1) (by omega),
            getElem!_pos ws (4 * r + 2) (by omega), getElem!_pos ws (4 * r + 3) (by omega)]
    rw [ht, List.map_append, List.flatten_append]
    simp [List.append_assoc]

/-- VG's key schedule, as bytes, is Vale's round keys' bytes. -/
theorem expandKey_eq (alg : Algorithm) (key : List (BitVec 8)) (hk : key.length = 4 * nk alg) :
    VG.Spec.Aes.expandKey key = leSeqQuad32ToBytes (keyToRoundKeys alg (seqNat8ToSeqNat32LE key)) := by
  have hnk : key.length / 4 = nk alg := by omega
  have hr : VG.Spec.Aes.rounds (nk alg) = nr alg := by cases alg <;> rfl
  rw [VG.Spec.Aes.expandKey, hnk, hr, expandWords_eq alg key hk _ le_rfl, keyToRoundKeys, nb,
    leSeq_keySchedule _ _ (by rw [length_expandKey]), List.take_of_length_le (by rw [length_expandKey])]

theorem length_keyToRoundKeys (alg : Algorithm) (kw : List (BitVec 32)) :
    (keyToRoundKeys alg kw).length = nr alg + 1 := by
  have : ∀ r ws, (keyScheduleToRoundKeys r ws).length = r := by
    intro r ws; induction r with
    | zero => rfl
    | succ r ih => simp [keyScheduleToRoundKeys, ih]
  exact this _ _

/-- VG's AES is Vale's, the blocks' bytes reversed. -/
theorem aes_eq (alg : Algorithm) (key : List (BitVec 8)) (hk : key.length = 4 * nk alg) (x : BitVec 128) :
    VG.Spec.Gcm.aes key x =
      reverseBytesQuad32 (aesEncrypt alg (seqNat8ToSeqNat32LE key) (reverseBytesQuad32 x)) := by
  have hr : VG.Spec.Aes.rounds (key.length / 4) = nr alg := by rw [hk]; cases alg <;> rfl
  rw [VG.Spec.Gcm.aes, expandKey_eq alg key hk, hr, aesWith_eq _ _ (by rw [length_keyToRoundKeys]), aesEncrypt]

/-! ## GCM -/

theorem rev_zero : reverseBytesQuad32 0 = 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_reverseBytesQuad32 _ hi]; simp

/-- VG's `inc₃₂` applied `n` times is Vale's `inc32` by `n`. -/
theorem repeat_inc32 (x : BitVec 128) : ∀ n, Nat.repeat VG.Spec.Gcm.inc32 n x = inc32 x n
  | 0 => (inc32_zero x).symm
  | n + 1 => by
    rw [Nat.repeat, repeat_inc32 x n, ← inc32_inc32]
    rfl

/-- VG's keystream, as bytes, is Vale's: its counter blocks' encryptions. -/
theorem keystream_eq (alg : Algorithm) (key : List (BitVec 8)) (hk : key.length = 4 * nk alg)
    (icb : BitVec 128) (n : Nat) :
    (VG.Spec.Gcm.keystream (VG.Spec.Gcm.aes key) icb n).flatMap VG.Spec.Gcm.toBytes =
      leSeqQuad32ToBytes ((List.range n).map fun i =>
        aesEncrypt alg (seqNat8ToSeqNat32LE key) (reverseBytesQuad32 (inc32 icb i))) := by
  rw [VG.Spec.Gcm.keystream, leSeqQuad32ToBytes, List.flatMap_map, List.flatMap_map]
  congr 1; funext i
  rw [toBytes_eq, aes_eq alg _ hk, reverseBytesQuad32_involutive, repeat_inc32]

/-- SP 800-38D's `GCTR` with AES is Vale's. -/
theorem gctr_eq (alg : Algorithm) (key : List (BitVec 8)) (hk : key.length = 4 * nk alg) (icb : BitVec 128)
    (x : List (BitVec 8)) :
    VG.Spec.Gcm.gctr (VG.Spec.Gcm.aes key) icb x = gctrEncrypt icb x alg (seqNat8ToSeqNat32LE key) := by
  have hks := keystream_eq alg key hk icb ((x.length + 15) / 16)
  have hkl : x.length ≤ ((VG.Spec.Gcm.keystream (VG.Spec.Gcm.aes key) icb ((x.length + 15) / 16)).flatMap
      VG.Spec.Gcm.toBytes).length := by
    rw [hks, length_leSeqQuad32ToBytes]; simp; omega
  apply eq_gctr
  · simp only [VG.Spec.Gcm.gctr, List.length_zipWith]; omega
  · intro j hj
    simp only [VG.Spec.Gcm.gctr]
    rw [getElem!_pos _ j (by simp only [List.length_zipWith]; omega), List.getElem_zipWith,
      ← getElem!_pos x j hj, ← getElem!_pos _ j (by omega), hks,
      getElem!_leSeq _ (by simp; omega), getElem!_range_map _ (by omega), ksByte]

/-- SP 800-38D's pre-counter block of a 96-bit IV is Vale's. -/
theorem j0_eq (h : BitVec 128) (hLE : Quad32) (iv : List (BitVec 8)) (hiv : iv.length = 12) :
    VG.Spec.Gcm.j0 h iv = computeIvBE hLE iv := by
  rw [VG.Spec.Gcm.j0, ite_eq_left hiv, computeIvBE_96 _ _ hiv, ofBytes_eq _ (by simp [hiv])]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_reverseBytesQuad32 _ hk, getLsbD_leBytesToQuad32 _ (by omega), BitVec.getLsbD_append]
  by_cases h32 : k < 32
  · rw [ite_eq_left h32, show (8 * (15 - k / 8) + k % 8) / 8 = 15 - k / 8 by omega,
      show (8 * (15 - k / 8) + k % 8) % 8 = k % 8 by omega, getElem!_append_of_ge _ _ (by omega), hiv,
      show 15 - k / 8 - 12 = 3 - k / 8 by omega]
    interval_cases k <;> decide
  · rw [ite_eq_right h32, BitVec.getLsbD_extractLsb', decide_eq_true (by omega), Bool.true_and,
      show 32 + (k - 32) = k by omega, getLsbD_reverseBytesQuad32 _ hk, getLsbD_leBytesToQuad32 _ (by omega),
      show (8 * (15 - k / 8) + k % 8) / 8 = 15 - k / 8 by omega,
      show (8 * (15 - k / 8) + k % 8) % 8 = k % 8 by omega,
      getElem!_append_of_lt _ _ (by omega), getElem!_append_of_lt _ _ (by omega)]

/-- VG's padding to a whole number of blocks is Vale's. -/
theorem pad_eq (a : List (BitVec 8)) : a ++ VG.Spec.Gcm.zeros (VG.Spec.Gcm.padLen a.length) = padTo128Bits a := by
  rw [padTo128Bits, VG.Spec.Gcm.zeros, VG.Spec.Gcm.padLen]
  split
  · rename_i h; rw [h]; simp
  · rename_i h; rw [Nat.mod_eq_of_lt (by omega)]

theorem length_pad (a : List (BitVec 8)) : (padTo128Bits a).length % 16 = 0 := by
  rw [padTo128Bits]; split
  · assumption
  · simp; omega

theorem testBit_be64 (x : Nat) {k : Nat} (hk : k < 64) :
    ((VG.Spec.Gcm.be64 x)[7 - k / 8]!).getLsbD (k % 8) = x.testBit k := by
  rw [VG.Spec.Gcm.be64, getElem!_range_map _ (by omega), BitVec.getLsbD_ofNat,
    show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, Nat.testBit_div_two_pow,
    show 7 - (7 - k / 8) = k / 8 by omega]
  simp [Nat.mod_lt k (by omega : 8 > 0), show k % 8 + 8 * (k / 8) = k by omega]

theorem getLsbD_hi (A : Nat) (y : BitVec 64) {j : Nat} (hj : j < 64) :
    (BitVec.ofNat 64 A ++ y).getLsbD (64 + j) = A.testBit j := by
  rw [BitVec.getLsbD_append, ite_eq_right (by omega), Nat.add_sub_cancel_left, BitVec.getLsbD_ofNat]; simp [hj]

/-- SP 800-38D's length block is Vale's. -/
theorem lengths_block (A C : Nat) :
    leBytesToQuad32 (VG.Spec.Gcm.be64 A ++ VG.Spec.Gcm.be64 C) =
      reverseBytesQuad32 (insertNat64 (insertNat64 (mkfour 0 0 0 0) A 1) C 0) := by
  have hl : (VG.Spec.Gcm.be64 A ++ VG.Spec.Gcm.be64 C).length = 16 := by simp [VG.Spec.Gcm.be64]
  rw [← reverseBytesQuad32_involutive (leBytesToQuad32 _), ← ofBytes_eq _ hl]
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [VG.Spec.Gcm.ofBytes, BitVec.getLsbD_ofNat, testBit_foldl, hl]
  simp only [insertNat64, Nat.one_ne_zero, ite_false, ite_true, BitVec.getLsbD_append,
    BitVec.getLsbD_ofNat, hk, decide_true, Bool.true_and, show 8 * 16 = 128 from rfl]
  have hb : (VG.Spec.Gcm.be64 A).length = 8 := by simp [VG.Spec.Gcm.be64]
  by_cases h64 : k < 64
  · rw [ite_eq_left h64, getElem!_append_of_ge _ _ (by rw [hb]; omega), hb,
      show 16 - 1 - k / 8 - 8 = 7 - k / 8 by omega, testBit_be64 _ h64]
    simp [h64]
  · rw [ite_eq_right h64, getElem!_append_of_lt _ _ (by rw [hb]; omega),
      show 16 - 1 - k / 8 = 7 - (k - 64) / 8 by omega, show k % 8 = (k - 64) % 8 by omega,
      testBit_be64 _ (by omega)]
    rw [BitVec.getLsbD_extractLsb', decide_eq_true (by omega : k - 64 < 64), Bool.true_and,
      getLsbD_hi _ _ (by omega)]

/-- VG's blocks of bytes whose length is a multiple of 16 are Vale's, the bytes reversed. -/
theorem blocks_eq (bs : List (BitVec 8)) :
    (VG.Spec.Gcm.blocks bs).map reverseBytesQuad32 = leBytesToSeqQuad32 bs := by
  have hb : VG.Spec.Gcm.blocks bs = (chunksOf 16 bs).map VG.Spec.Gcm.ofBytes := by
    simp only [VG.Spec.Gcm.blocks, chunksOf, List.map_map]; rfl
  rw [leBytesToSeqQuad32_eq, hb, List.map_map]
  apply List.map_congr_left
  intro c hc
  rw [Function.comp_apply, ofBytes_eq _ (chunksOf_length_mem hc), reverseBytesQuad32_involutive]

/-- SP 800-38D's `S`, the hash the tag encrypts, is Vale's `gcm_hash`, the bytes reversed. -/
theorem ghash_eq (hLE : Quad32) (a c : List (BitVec 8)) :
    VG.Spec.Gcm.ghash (reverseBytesQuad32 hLE) (VG.Spec.Gcm.authBlocks a c) =
      reverseBytesQuad32 (gcmHash hLE a c) := by
  have hrev : ∀ q, polyLE (reverseBytesQuad32 q) = toPoly q := fun q => by
    rw [polyLE, reverseBytesQuad32_involutive]
  have hlist : (VG.Spec.Gcm.authBlocks a c).map reverseBytesQuad32 =
      leBytesToSeqQuad32 (padTo128Bits a) ++ (leBytesToSeqQuad32 (padTo128Bits c) ++
        [reverseBytesQuad32 (insertNat64 (insertNat64 (mkfour 0 0 0 0) (8 * a.length) 1) (8 * c.length) 0)]) := by
    rw [VG.Spec.Gcm.authBlocks, blocks_eq, List.append_assoc, List.append_assoc, List.append_assoc, pad_eq,
      ← List.append_assoc c, pad_eq]
    have ha := length_pad a
    have hc := length_pad c
    rw [leBytesToSeqQuad32_eq, leBytesToSeqQuad32_eq, leBytesToSeqQuad32_eq,
      chunksOf_append (by omega) ((padTo128Bits a).length / 16) _ _ (by omega),
      chunksOf_append (by omega) ((padTo128Bits c).length / 16) _ _ (by omega),
      chunksOf_16 (VG.Spec.Gcm.be64 (8 * a.length) ++ VG.Spec.Gcm.be64 (8 * c.length))
        (by simp [VG.Spec.Gcm.be64]), List.map_append, List.map_append, List.map_singleton,
      lengths_block]
  apply toPoly_inj
  rw [VG.Spec.Gcm.ghash, toPoly_ghashFrom, toPoly_zero,
    show toPoly (reverseBytesQuad32 (gcmHash hLE a c)) = polyLE (gcmHash hLE a c) from rfl,
    show toPoly (reverseBytesQuad32 hLE) = polyLE hLE from rfl]
  simp only [gcmHash]
  rw [polyLE_ghashLE, ← hlist, List.map_map]
  congr 1
  apply List.map_congr_left; intro q _
  simp [Function.comp, polyLE, reverseBytesQuad32_involutive]

/-- SP 800-38D's untruncated tag with AES and a 96-bit IV is Vale's. -/
theorem fullTag_eq (alg : Algorithm) (key iv a c : List (BitVec 8)) (hk : key.length = 4 * nk alg)
    (hiv : iv.length = 12) :
    VG.Spec.Gcm.fullTag (VG.Spec.Gcm.aes key) (VG.Spec.Gcm.aes key 0) iv a c =
      gcmTag alg key iv c a := by
  have hh : VG.Spec.Gcm.aes key 0 =
      reverseBytesQuad32 (aesEncrypt alg (seqNat8ToSeqNat32LE key) (mkfour 0 0 0 0)) := by
    rw [aes_eq alg _ hk, rev_zero]; rfl
  rw [VG.Spec.Gcm.fullTag, gcmTag, gctr_eq alg _ hk, j0_eq _ (aesEncrypt alg (seqNat8ToSeqNat32LE key)
    (mkfour 0 0 0 0)) _ hiv, hh, ghash_eq, toBytes_eq, reverseBytesQuad32_involutive]

theorem gctr_inc32_eq (alg : Algorithm) (key iv p : List (BitVec 8)) (hk : key.length = 4 * nk alg)
    (hiv : iv.length = 12) :
    VG.Spec.Gcm.gctr (VG.Spec.Gcm.aes key)
        (VG.Spec.Gcm.inc32 (VG.Spec.Gcm.j0 (VG.Spec.Gcm.aes key 0) iv)) p =
      gctrEncrypt (inc32 (computeIvBE (aesEncrypt alg (seqNat8ToSeqNat32LE key) (mkfour 0 0 0 0)) iv) 1)
        p alg (seqNat8ToSeqNat32LE key) := by
  rw [gctr_eq alg _ hk, j0_eq _ (aesEncrypt alg (seqNat8ToSeqNat32LE key) (mkfour 0 0 0 0)) _ hiv]
  rfl

/-- VG's GCM-AE with AES, a 96-bit IV, and a 16-byte tag is Vale's
`gcm_encrypt_LE`. -/
theorem encryptWith_eq (alg : Algorithm) (key iv p a : List (BitVec 8)) (hk : key.length = 4 * nk alg)
    (hiv : iv.length = 12) :
    VG.Spec.Gcm.encryptWith (VG.Spec.Gcm.aes key) (VG.Spec.Gcm.aes key 0) 16 iv p a =
      gcmEncrypt alg key iv p a := by
  rw [VG.Spec.Gcm.encryptWith, fullTag_eq alg _ _ _ _ hk hiv, gctr_inc32_eq alg _ _ _ hk hiv,
    List.take_of_length_le (by rw [length_gcmTag])]
  rfl

/-- VG's GCM-AD with AES, a 96-bit IV, and a 16-byte tag is Vale's
`gcm_decrypt_LE`: the plaintext where the tag matches, and FAIL where not. -/
theorem decryptWith_eq (alg : Algorithm) (key iv c a tag : List (BitVec 8)) (hk : key.length = 4 * nk alg)
    (hiv : iv.length = 12) :
    VG.Spec.Gcm.decryptWith (VG.Spec.Gcm.aes key) (VG.Spec.Gcm.aes key 0) 16 iv c a tag =
      if (gcmDecrypt alg key iv c a tag).2 then some (gcmDecrypt alg key iv c a tag).1 else none := by
  rw [VG.Spec.Gcm.decryptWith, fullTag_eq alg _ _ _ _ hk hiv, gctr_inc32_eq alg _ _ _ hk hiv,
    List.take_of_length_le (by rw [length_gcmTag])]
  have hd : gcmDecrypt alg key iv c a tag =
      (gctrEncrypt (inc32 (computeIvBE (aesEncrypt alg (seqNat8ToSeqNat32LE key) (mkfour 0 0 0 0)) iv) 1) c
        alg (seqNat8ToSeqNat32LE key), gcmTag alg key iv c a == tag) := rfl
  rw [hd]
  by_cases h : gcmTag alg key iv c a = tag <;> simp [h]

/-! ## AES-192 reads six key words -/

/-- An AES-192 key's bytes from its first six words, all its key schedule reads. -/
def key192 (kw : List (BitVec 32)) : List (BitVec 8) := seqNat32ToSeqNat8LE ((List.range 6).map fun i => kw[i]!)

theorem length_key192 (kw : List (BitVec 32)) : (key192 kw).length = 24 := by
  simp [key192, seqNat32ToSeqNat8LE, List.range_succ]

theorem expandKey_congr (alg : Algorithm) (kw kw' : List (BitVec 32)) (h : ∀ i < nk alg, kw[i]! = kw'[i]!) :
    ∀ n, expandKey alg kw n = expandKey alg kw' n
  | 0 => rfl
  | n + 1 => by
    rw [expandKey, expandKey, expandKey_congr alg kw kw' h n]
    by_cases hn : n < nk alg
    · simp only [hn, ↓reduceIte, h n hn]
    · simp only [hn, ↓reduceIte]

theorem keyToRoundKeys_key192 (kw : List (BitVec 32)) :
    keyToRoundKeys .AES_192 (seqNat8ToSeqNat32LE (key192 kw)) = keyToRoundKeys .AES_192 kw := by
  rw [key192, seqNat8ToSeqNat32LE_seqNat32ToSeqNat8LE, keyToRoundKeys, keyToRoundKeys,
    expandKey_congr _ _ kw (fun i hi => getElem!_range_map _ (by simpa [nk] using hi))]

theorem aesEncrypt_key192 (kw : List (BitVec 32)) :
    aesEncrypt .AES_192 (seqNat8ToSeqNat32LE (key192 kw)) = aesEncrypt .AES_192 kw := by
  funext x; rw [aesEncrypt, aesEncrypt, keyToRoundKeys_key192]

theorem gctr_key192 (kw : List (BitVec 32)) (icb : Quad32) (p : List (BitVec 8)) :
    gctrEncrypt icb p .AES_192 (seqNat8ToSeqNat32LE (key192 kw)) = gctrEncrypt icb p .AES_192 kw := by
  refine (eq_gctr _ _ _ _ _ (by rw [length_gctrEncrypt]) fun j hj => ?_).symm
  rw [gctr_getElem! _ _ _ _ hj, ksByte, ksByte, aesEncrypt_key192]

/-- AES-192-GCM's encryption reads only the key's first six words. -/
theorem gcmEncrypt_key192 (kw : List (BitVec 32)) :
    gcmEncrypt .AES_192 (key192 kw) = gcmEncrypt .AES_192 (seqNat32ToSeqNat8LE kw) := by
  funext iv p a
  simp only [gcmEncrypt, gctr_key192, aesEncrypt_key192, seqNat8ToSeqNat32LE_seqNat32ToSeqNat8LE]

/-- AES-192-GCM's decryption reads only the key's first six words. -/
theorem gcmDecrypt_key192 (kw : List (BitVec 32)) :
    gcmDecrypt .AES_192 (key192 kw) = gcmDecrypt .AES_192 (seqNat32ToSeqNat8LE kw) := by
  funext iv c a t
  simp only [gcmDecrypt, gctr_key192, aesEncrypt_key192, seqNat8ToSeqNat32LE_seqNat32ToSeqNat8LE]

end rind.vale.vg
