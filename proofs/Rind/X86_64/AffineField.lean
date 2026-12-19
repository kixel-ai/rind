module
public import Rind.NistJacobian
public import Rind.P256Group
@[expose] public section

/-! The field calculation in the two aws-lc P-256 mixed additions.
The subtraction order and the explicit doubling follow the call sites.
A zero affine pair takes precedence, including when both inputs are infinity. -/

namespace rind.x86_64.affine
open rind.spec

abbrev F := ZMod p256
abbrev XYZ := nist.Jacobian p256

/-- Montgomery encoding in the four-word radix. -/
def enc (a : F) : Nat := (a * 2 ^ 256).val

def dec (x : Nat) : F := p256RInv * (x : F)

theorem inverse : (2 : F) ^ 256 * p256RInv = 1 := by
  have h := congrArg (fun x : Nat => (x : F)) p256RInv_spec.2
  simpa only [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using h

theorem enc_dec (x : Nat) (hx : x < p256) : enc (dec x) = x := by
  unfold enc dec
  rw [mul_comm _ ((2 : F) ^ 256), ← mul_assoc, inverse, one_mul, ZMod.val_natCast_of_lt hx]

theorem dec_enc (a : F) : dec (enc a) = a := by
  unfold dec enc
  rw [ZMod.natCast_zmod_val, mul_comm, mul_assoc, inverse, mul_one]

theorem enc_lt (a : F) : enc a < p256 := ZMod.val_lt _

theorem enc_zero : enc 0 = 0 := by simp [enc]

theorem enc_one : enc 1 = 2 ^ 256 % p256 := by
  rw [enc, one_mul, ← ZMod.val_natCast, Nat.cast_pow, Nat.cast_ofNat]

theorem enc_mul (a b : F) : p256RInv * enc a * enc b % p256 = enc (a * b) := by
  rw [← ZMod.val_natCast, Nat.cast_mul, Nat.cast_mul, ← dec, dec_enc]
  unfold enc
  rw [ZMod.natCast_zmod_val, mul_assoc]

theorem enc_sub (a b : F) : nist.sub p256 (enc a) (enc b) = enc (a - b) := by
  rw [enc, enc, nist.sub_val, enc, sub_mul]

theorem enc_double (a : F) : 2 * enc a % p256 = enc (2 * a) := by
  rw [two_mul, two_mul, enc, nist.val_add, enc, add_mul]

/-- The three coordinates written by the final mask selection. -/
def encode (a : XYZ) := (enc a.x, enc a.y, enc a.z)

theorem decoded (x : F) : p256RInv * enc x % p256 = x.val := by
  rw [← ZMod.val_natCast, Nat.cast_mul, ← dec, dec_enc]

theorem represents (a : XYZ) : p256Represents a.point (encode a) := by
  refine ⟨enc_lt _, enc_lt _, enc_lt _, ?_⟩
  simp only [encode, decoded, p256OfJacobian, nist.Jacobian.point, ZMod.val_eq_zero,
    ZMod.natCast_zmod_val, div_eq_mul_inv]

/-- Arithmetic before selecting either infinity case. -/
def body (a : XYZ) (u v : F) : XYZ :=
  let zz := a.z ^ 2
  let h := u * zz - a.x
  let zzz := a.z * zz
  let z := a.z * h
  let r := v * zzz - a.y
  let hh := h ^ 2
  let rr := r ^ 2
  let hhh := hh * h
  let w := a.x * hh
  let x := rr - 2 * w - hhh
  ⟨x, r * (w - x) - a.y * hhh, z⟩

theorem body_mix (a : XYZ) (u v : F) (hz : a.z ≠ 0) : body a u v = a.mix u v := by
  simp only [body, nist.Jacobian.mix, ite_eq_right hz, nist.Jacobian.sum]
  congr 1 <;> ring

def select (a : XYZ) (u v : F) : XYZ :=
  if u = 0 ∧ v = 0 then a else if a.z = 0 then ⟨u, v, 1⟩ else body a u v

/-- The wrapper's three guarantees, with the unequal-points condition
only in the finite case. -/
def Result (a : Nat × Nat × Nat) (q : Nat × Nat) (r : Nat × Nat × Nat) : Prop :=
  (q = (0, 0) → r = a) ∧
  (q ≠ (0, 0) → a.2.2 = 0 → r = (q.1, q.2, 2 ^ 256 % p256)) ∧
  (q ≠ (0, 0) → a.2.2 ≠ 0 → ∀ P Q, p256Represents P a → p256Represents2 Q q →
    P ≠ Q → p256Represents (p256Add P Q) r)

theorem selected (a : XYZ) (u v : F) :
    Result (encode a) (enc u, enc v) (encode (select a u v)) := by
  have zero (x : F) : enc x = 0 ↔ x = 0 := by
    refine ⟨fun h => ?_, fun h => h.symm ▸ enc_zero⟩
    rw [← dec_enc x, h]
    simp [dec]
  have pair : (enc u, enc v) = (0, 0) ↔ u = 0 ∧ v = 0 := by simp only [Prod.mk.injEq, zero]
  refine ⟨fun h => by rw [select, ite_eq_left (pair.mp h)], fun h hz => ?_, fun h hz P Q hp hq hn => ?_⟩
  · rw [select, ite_eq_right (mt pair.mpr h), ite_eq_left ((zero a.z).mp hz)]
    exact congrArg (fun z => (enc u, enc v, z)) enc_one
  · have nz := mt (zero a.z).mpr hz
    have hp' : a.point = P := (represents a).2.2.2.symm.trans hp.2.2.2
    have hq' : some (u.val, v.val) = Q := by
      simpa only [decoded] using hq.2.2
    subst P Q
    rw [select, ite_eq_right (mt pair.mpr h), ite_eq_right nz, body_mix a u v nz]
    rw [p256Add, ← nist.Jacobian.mix_point _ _ _ hn]
    exact represents _

end rind.x86_64.affine
