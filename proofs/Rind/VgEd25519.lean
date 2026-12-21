module
public import Rind.Ed25519Points
public import Rind.VgCurve25519
public import Rind.VgNist
public import Rind.VgPbkdf2
@[expose] public section

/-! # RFC 8032 on the IFMA path

Interpret VG's extended coordinates in the same group as Rind's affine
Ed25519 specification. Scalar multiplication uses the full scalar, since a
decoded public key need not have prime order.
-/

namespace rind.spec.vgEd
open VG.Spec.Ed25519 Aeneas Aeneas.Std
open VG.Spec.X25519 (Fe)

private abbrev GroupPoint := rind.edwards.Point dF

-- Fin and ZMod at this nonzero modulus share their arithmetic.
private abbrev field (x : Fe) : Fp := x

private theorem field_pow (a : Fe) (e : Nat) : field (VG.Spec.X25519.pow a e) = field a ^ e := by
  induction e using Nat.strong_induction_on generalizing a with
  | ind e ih =>
    rw [VG.Spec.X25519.pow]
    by_cases he : e = 0
    · subst e; rfl
    rw [ite_eq_right he]
    have h := ih (e / 2) (by omega) (a * a)
    change _ = (field a * field a) ^ _ at h
    rw [← pow_two (field a), ← pow_mul] at h
    dsimp only
    split
    · rw [h, show 2 * (e / 2) = e by omega]
    · change field a * field _ = _
      rw [h, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]

private def Represents (p : Point) (P : GroupPoint) : Prop :=
  IsExtended P (field p.X) (field p.Y) (field p.Z) (field p.T)

private theorem field_d : field d = dF := by decide +kernel

private theorem add {p q : Point} {P Q : GroupPoint} (hp : Represents p P) (hq : Represents q Q) :
    Represents (pointAdd p q) (P + Q) := by
  have hc : IsCached Q (field (q.Y - q.X)) (field (q.Y + q.X)) (2 * field q.Z)
      (2 * dF * field q.T) := by
    obtain ⟨hz, hx, hy, ht⟩ := hq
    refine ⟨field q.Z, hz, ?_, ?_, rfl, ?_⟩
    · change field q.Y - field q.X = _
      rw [hx, hy, mul_sub]
    · change field q.Y + field q.X = _
      rw [hx, hy, mul_add]
    · rw [ht]; ring
  have ha := IsExtended.add hp hc
  dsimp only at ha
  rw [show field p.T * (2 * dF * field q.T) = field (p.T * 2 * d * q.T) by
        change _ = field p.T * 2 * field d * field q.T
        rw [field_d]; ring,
      show field p.Z * (2 * field q.Z) = field (p.Z * 2 * q.Z) by
        change _ = field p.Z * 2 * field q.Z
        ring] at ha
  exact ha

private theorem mul (s : Nat) {p : Point} {P : GroupPoint} (hp : Represents p P) :
    Represents (pointMul s p) (s • P) := by
  induction s using Nat.strong_induction_on generalizing p P with
  | ind s ih =>
    rw [pointMul]
    split
    · subst s; rw [zero_smul]; exact isExtended_zero
    have h := ih (s / 2) (by omega) (add hp hp)
    rw [← two_nsmul, smul_smul] at h
    dsimp only
    split
    · rwa [show s / 2 * 2 = s by omega] at h
    · have e := add h hp
      rwa [← succ_nsmul, show s / 2 * 2 + 1 = s by omega] at e

private theorem encode {p : Point} {P : GroupPoint} (hp : Represents p P) :
    encodePoint p = bvs (leBytesOf 32 (edEncode (ofPoint P))) := by
  have h := IsExtended.coords hp
  have inv : field (VG.Spec.X25519.pow p.Z (VG.Spec.X25519.P - 2)) = (field p.Z)⁻¹ := by
    rw [field_pow]; exact vgNist.pow_sub_two_eq_inv (by decide) _
  rw [encodePoint, encodeLE_eq]
  congr 2
  have reduce (x : Fp) : edModEncode (x.val : Int) = x.val := by
    rw [edModEncode, Int.emod_eq_of_lt (by omega) (by exact_mod_cast x.val_lt), Int.toNat_natCast]
  simp only [edEncode, ofPoint, reduce, h, ← inv]
  rw [Nat.add_comm, Nat.mul_comm]
  rfl

private theorem represents_base : Represents basePoint (toPoint edB edOnCurve_B) := by
  unfold Represents IsExtended
  exact ⟨one_ne_zero, rfl, rfl, rfl⟩

private theorem base (s : Nat) :
    encodePoint (pointMul s basePoint) = bvs (leBytesOf 32 (edEncode (edPow edB s))) := by
  rw [encode (mul s represents_base), ← edPow_ofPoint, ofPoint_toPoint]

private theorem clamp (k : Nat) : ((k &&& (2 ^ 254 - 8)) ||| 2 ^ 254) = edClamp k := by
  rw [show edClamp k = curve25519.clamp k by unfold edClamp curve25519.clamp; omega]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [vgX25519Bridge.clamp_bits, Nat.or_comm, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_and,
    show 2 ^ 254 - 8 = 2 ^ 3 * (2 ^ 251 - 1) by decide, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
  by_cases hi : 3 ≤ i
  · simp [hi, show i - 3 < 251 ↔ i < 254 by omega, Bool.and_comm]
  · simp [hi]

private theorem expand (seed : List U8) :
    expandSecret (bvs seed) = (ed25519Scalar seed, bvs ((sha512 seed).drop 32)) := by
  rw [expandSecret, show VG.Spec.Sha512.sha512 (bvs seed) = bvs (sha512 seed) from vg.sha512_eq _]
  simp only [prune, ed25519Scalar, bvs, ← List.map_take, ← List.map_drop]
  rw [clamp, ← decodeLE_bvs]; rfl

/-- RFC 8032 §5.1.5 on the same affine base point as the non-IFMA path. -/
theorem publicKey_eq (seed : List U8) :
    publicKey (bvs seed) = bvs (ed25519PublicKey seed) := by
  rw [publicKey, expand, base]; rfl

private theorem hash (xs : List U8) :
    decodeLE (VG.Spec.Sha512.sha512 (bvs xs)) = leNat (sha512 xs) := by
  rw [← decodeLE_bvs]; exact congrArg decodeLE (vg.sha512_eq _)

private theorem append (a b : List U8) : bvs a ++ bvs b = bvs (a ++ b) :=
  (List.map_append ..).symm

/-- RFC 8032 §5.1.6 uses the same nonce, commitment and reduced challenge. -/
theorem sign_eq (seed msg : List U8) :
    sign (bvs seed) (bvs msg) = bvs (ed25519Sign seed msg) := by
  simp only [sign, expand, base, append, hash, encodeLE_eq, ed25519Sign, ed25519PublicKey]
  rw [Nat.add_comm]
  rfl

/-! ## Canonical decoding

The candidate in §5.1.3 is u v³ (u v⁷)^((p-5)/8). For u = v X² and
v ≠ 0, Fermat cancels the factor v^(p-1). The remaining power of X²
squares to X² or its negative. -/

private def candidate (u v : Fe) : Fe :=
  u * VG.Spec.X25519.pow v 3 * VG.Spec.X25519.pow (u * VG.Spec.X25519.pow v 7)
    ((VG.Spec.X25519.P - 5) / 8)

private theorem candidate_eq (u v : Fe) (X : Fp) (hv : field v ≠ 0)
    (hu : field u = field v * X ^ 2) :
    field (candidate u v) = (X ^ 2) ^ ((p25519 + 3) / 8) := by
  let e := (p25519 - 5) / 8
  change field u * field (VG.Spec.X25519.pow v 3) *
    field (VG.Spec.X25519.pow (u * VG.Spec.X25519.pow v 7) e) = _
  rw [field_pow, field_pow, show field (u * VG.Spec.X25519.pow v 7) =
    field u * field v ^ 7 from congrArg (field u * ·) (field_pow v 7), hu]
  rw [show field v * X ^ 2 * field v ^ 7 = field v ^ 8 * X ^ 2 by ring, mul_pow]
  calc
    _ = field v ^ (8 * e + 4) * (X ^ 2) ^ (e + 1) := by
      rw [pow_add, pow_succ, pow_mul]; ring
    _ = _ := by
      rw [show 8 * e + 4 = p25519 - 1 by decide, ZMod.pow_card_sub_one_eq_one hv, one_mul]
      rw [show e + 1 = (p25519 + 3) / 8 by decide]

private def root (u v : Fe) : Option Fe :=
  let x := candidate u v
  if v * x * x = u then some x
  else if v * x * x = 0 - u then some (x * VG.Spec.Ed25519.sqrtM1) else none

private theorem root_exists (u v : Fe) (X : Fp) (hv : field v ≠ 0)
    (hu : field u = field v * X ^ 2) : ∃ x, root u v = some x := by
  have h := pow_dichotomy X
  rw [← candidate_eq u v X hv hu] at h
  unfold root
  dsimp only
  split
  · exact ⟨_, rfl⟩
  rename_i hne
  rcases h with h | h
  · exfalso
    apply hne
    change field v * field (candidate u v) * field (candidate u v) = field u
    rw [mul_assoc, h, hu]
  · have he : v * candidate u v * candidate u v = 0 - u := by
      change field v * field (candidate u v) * field (candidate u v) = 0 - field u
      rw [mul_assoc, h, hu]; ring
    rw [ite_eq_left he]
    exact ⟨_, rfl⟩

private theorem root_sound {u v x : Fe} (hx : root u v = some x) :
    field v * field x ^ 2 = field u := by
  have hi : field VG.Spec.Ed25519.sqrtM1 ^ 2 = -1 := by decide +kernel
  unfold root at hx
  dsimp only at hx
  split at hx
  · cases hx
    rwa [pow_two, ← mul_assoc]
  split at hx
  · rename_i h
    cases hx
    change field v * (field (candidate u v) * field VG.Spec.Ed25519.sqrtM1) ^ 2 = field u
    change field v * field (candidate u v) * field (candidate u v) = 0 - field u at h
    rw [mul_pow, hi, pow_two, ← mul_assoc, ← mul_assoc, h]; ring
  contradiction

private theorem recover (y : Fe) (s : Bool) :
    recoverX y s = (root (y * y - 1) (d * y * y + 1)).bind fun x =>
      if x = 0 && s then none else some (if (x.val % 2 == 1) == s then x else 0 - x) := by
  unfold recoverX root candidate
  dsimp only
  split_ifs <;> rfl

private theorem root_curve {x y : Fe} (h : root (y * y - 1) (d * y * y + 1) = some x) :
    rind.edwards.OnCurve dF (field x, field y) := by
  have e := root_sound h
  change (field d * field y * field y + 1) * field x ^ 2 = field y * field y - 1 at e
  rw [field_d] at e
  simp only [rind.edwards.OnCurve]
  linear_combination -e

private theorem recover_sound {x y : Fe} {s : Bool} (h : recoverX y s = some x) :
    rind.edwards.OnCurve dF (field x, field y) ∧ (x.val % 2 == 1) = s := by
  rw [recover, Option.bind_eq_some_iff] at h
  obtain ⟨z, hz, hx⟩ := h
  have hc := root_curve hz
  split at hx
  · contradiction
  rename_i hn
  split at hx
  · cases hx; exact ⟨hc, by simpa using ‹((x.val % 2 == 1) == s) = true›⟩
  rename_i hp
  cases hx
  constructor
  · have hn : field (0 - z) = -field z := by exact zero_sub (field z)
    rw [hn]
    simpa only [rind.edwards.OnCurve, neg_sq] using hc
  · have hnz : z ≠ 0 := by
      intro e; subst z; cases s <;> simp_all
    have hv : 0 < z.val := Nat.pos_of_ne_zero (fun h => hnz (Fin.ext h))
    have hl : z.val < p25519 := z.isLt
    have he : (0 - z).val = p25519 - z.val := by
      rw [Fin.sub_def, Fin.val_mk]
      change (p25519 - z.val + 0) % p25519 = _
      rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    rw [he]
    cases s <;> simp at hp ⊢ <;> have := p25519_odd <;> omega

private theorem recover_complete (X : Fp) (y : Fe)
    (h : rind.edwards.OnCurve dF (X, field y)) :
    ∃ x, recoverX y (X.val % 2 == 1) = some x := by
  change -X ^ 2 + field y ^ 2 = 1 + dF * X ^ 2 * field y ^ 2 at h
  have hv : field (d * y * y + 1) = dF * field y ^ 2 + 1 := by
    change field d * field y * field y + 1 = _
    rw [field_d]; ring
  obtain ⟨z, hz⟩ := root_exists (y * y - 1) (d * y * y + 1) X
    (by rw [hv]; exact v_ne h) (by
      rw [hv]; change field y * field y - 1 = _
      linear_combination h)
  rw [recover, hz, Option.bind_some]
  split
  · rename_i bad
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at bad
    obtain ⟨rfl, hs⟩ := bad
    have he := root_sound hz
    rw [hv, show field 0 = 0 by rfl, zero_pow two_ne_zero, mul_zero] at he
    change 0 = field y * field y - 1 at he
    have h0 := x_sq h
    rw [pow_two (field y), ← he, zero_mul] at h0
    have : X = 0 := by simpa using h0
    simp [this] at hs
  · exact ⟨_, rfl⟩

private theorem encoding (P : GroupPoint) :
    edEncode (ofPoint P) = 2 ^ 255 * (P.1.1.val % 2) + P.1.2.val := by
  have reduce (x : Fp) : edModEncode (x.val : Int) = x.val := by
    rw [edModEncode, Int.emod_eq_of_lt (by omega) (by exact_mod_cast x.val_lt), Int.toNat_natCast]
  simp only [edEncode, ofPoint, reduce]

private theorem decode_sound {bs : List U8} {p : Point}
    (h : decodePoint (bvs bs) = some p) :
    ∃ P, Represents p P ∧ edEncode (ofPoint P) = leNat bs := by
  unfold decodePoint at h
  simp only [length_bvs, decodeLE_bvs] at h
  split at h
  · contradiction
  rename_i hl
  simp at hl
  split at h
  · rename_i hy
    simp only [Bind.bind, Option.bind] at h
    split at h
    · contradiction
    rename_i x hx
    cases h
    obtain ⟨hc, hs⟩ := recover_sound hx
    refine ⟨⟨_, hc⟩, ⟨one_ne_zero, (one_mul _).symm, (one_mul _).symm, (one_mul _).symm⟩, ?_⟩
    erw [encoding]
    change 2 ^ 255 * (x.val % 2) + leNat bs % 2 ^ 255 = leNat bs
    have hlt : leNat bs < 256 ^ 32 := by
      rw [← decodeLE_bvs, ← leBytesOf_leNat bs, ← encodeLE_eq, decodeLE_encodeLE, hl]
      exact Nat.mod_lt _ (by decide)
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq] at hs
    omega
  · contradiction

private theorem decode_complete (bs : List U8) (hl : bs.length = 32) (P : GroupPoint)
    (he : edEncode (ofPoint P) = leNat bs) :
    ∃ p, decodePoint (bvs bs) = some p ∧ Represents p P := by
  have he' := he
  rw [encoding] at he'
  have hy := P.1.2.val_lt
  have hp := p25519_lt
  have lo : leNat bs % 2 ^ 255 = P.1.2.val := by omega
  have hi : leNat bs / 2 ^ 255 = P.1.1.val % 2 := by omega
  obtain ⟨x, hx⟩ := recover_complete P.1.1 P.1.2 P.2
  have hd : decodePoint (bvs bs) = some ⟨x, P.1.2, 1, x * (⟨P.1.2.val, hy⟩ : Fe)⟩ := by
    simp only [decodePoint, length_bvs, hl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      decodeLE_bvs, lo, hi]
    rw [dite_eq_left (show P.1.2.val < VG.Spec.X25519.P from hy)]
    change recoverX (⟨P.1.2.val, hy⟩ : Fe) _ = _ at hx
    rw [hx]
    rfl
  obtain ⟨Q, hQ, henc⟩ := decode_sound hd
  have eq := edEncode_inj (edOnCurve_ofPoint Q) (edOnCurve_ofPoint P) (henc.trans he.symm)
  have hqp : Q = P := by
    apply Subtype.ext
    apply Prod.ext
    · simpa only [cast_ofPoint_fst] using congrArg (fun R : EdPoint => (R.1 : Fp)) eq
    · simpa only [cast_ofPoint_snd] using congrArg (fun R : EdPoint => (R.2 : Fp)) eq
  exact ⟨_, hd, hqp ▸ hQ⟩

private theorem equal {p q : Point} {P Q : GroupPoint} (hp : Represents p P) (hq : Represents q Q) :
    pointEqual p q = true ↔ P = Q := by
  obtain ⟨hz, hx, hy, -⟩ := hp
  obtain ⟨hw, ha, hb, -⟩ := hq
  simp only [pointEqual, Bool.and_eq_true, beq_iff_eq]
  change field p.X * field q.Z = field q.X * field p.Z ∧
    field p.Y * field q.Z = field q.Y * field p.Z ↔ _
  rw [hx, hy, ha, hb]
  constructor
  · rintro ⟨ex, ey⟩
    apply Subtype.ext
    apply Prod.ext
    · apply mul_left_cancel₀ (mul_ne_zero hz hw)
      linear_combination ex
    · apply mul_left_cancel₀ (mul_ne_zero hz hw)
      linear_combination ey
  · rintro rfl
    constructor <;> ring

private theorem equation (R : List U8) (hr : R.length = 32) {p : Point} {P : GroupPoint}
    (hp : Represents p P) (s k : Nat) :
    (match decodePoint (bvs R) with
    | some r => pointEqual (pointMul s basePoint) (pointAdd r (pointMul k p))
    | none => false) = true ↔
      leNat R = edEncode (edMul (edPow (edNeg (ofPoint P)) k) (edPow edB s)) := by
  let B := toPoint edB edOnCurve_B
  have hb : Represents basePoint B := represents_base
  have he : edB = ofPoint B := (ofPoint_toPoint edB edOnCurve_B).symm
  rw [edNeg_ofPoint, he, edPow_ofPoint, edPow_ofPoint, edMul_ofPoint, smul_neg]
  constructor
  · cases h : decodePoint (bvs R) with
    | none => simp
    | some r =>
      obtain ⟨Q, hq, henc⟩ := decode_sound h
      intro e
      have eq := (equal (mul s hb) (add hq (mul k hp))).mp e
      rw [eq, show -(k • P) + (Q + k • P) = Q by abel]
      exact henc.symm
  · intro e
    obtain ⟨r, hd, hq⟩ := decode_complete R hr _ e.symm
    rw [hd]
    exact (equal (mul s hb) (add hq (mul k hp))).mpr (by abel)

/-- RFC 8032 §5.1.7 with the reduced challenge, for every loaded key.
The decoder checks R's canonical encoding, including the sign of zero. -/
theorem verify_iff (key msg sig : List U8) (hl : key.length = 32)
    {A : EdPoint} (ha : edOnCurve A) (he : edEncode A = leNat key) :
    verify (bvs key) (bvs msg) (bvs sig) = true ↔ ed25519Verifies A key msg sig := by
  obtain ⟨P, rfl⟩ := exists_ofPoint ha
  obtain ⟨a, hd, hp⟩ := decode_complete key hl P he
  by_cases hs : sig.length = 64
  · let k := leNat (sha512 (sig.take 32 ++ key ++ msg)) % n25519
    have hk : k < 256 ^ 64 := lt_trans (Nat.mod_lt _ (by decide : 0 < n25519)) (by decide)
    unfold k at hk
    have eq := equation (sig.take 32) (by simp [hs]) hp (leNat (sig.drop 32)) k
    have tk : (bvs sig).take 32 = bvs (sig.take 32) := (List.map_take ..).symm
    have dr : (bvs sig).drop 32 = bvs (sig.drop 32) := (List.map_drop ..).symm
    have len (x : Nat) : (encodeLE 64 x).length = 64 := by simp [encodeLE]
    simp only [verify, verifyEquation, tk, dr, append, hash, length_bvs, hl, hs, len,
      bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hd, decodeLE_bvs,
      decodeLE_encodeLE, show L = n25519 from rfl, Nat.mod_eq_of_lt hk, ed25519Verifies, true_and]
    cases h : decodePoint (bvs (sig.take 32)) <;>
      simp only [h, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, false_iff] at eq ⊢
    · exact fun h => eq h.2
    · exact and_congr_right fun _ => eq
  · simp [verify, verifyEquation, length_bvs, hs, ed25519Verifies]

/-- A generated key encodes the base point times the pruned scalar. -/
theorem publicKey_encoding (seed : List U8) :
    edEncode (edPow edB (ed25519Scalar seed)) = leNat (ed25519PublicKey seed) := by
  rw [ed25519PublicKey, ← decodeLE_bvs, ← encodeLE_eq, decodeLE_encodeLE, Nat.mod_eq_of_lt]
  rw [← ofPoint_toPoint edB edOnCurve_B, edPow_ofPoint, encoding]
  have h := ((ed25519Scalar seed • toPoint edB edOnCurve_B).1.2.val_lt).trans p25519_lt
  omega

end rind.spec.vgEd
