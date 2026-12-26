module
public import Rind.Bytes
public import Rind.X86_64.X25519Agreement
public import Rind.X86_64.P256Agreement
public import Rind.X86_64.P384Agreement
public import Rind.X86_64.P521Agreement
public import Rind.X86_64.AgreementParser
public import Rind.X86_64.EcdsaPublicKey
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec
open rind.x86_64.curves rind.x86_64.nist

/-! What `agreement::PublicKey::new` returns for every curve and any bytes.
`HpkeSetup` uses it for DHKEM and `AgreePublicKey` for the agreement API. -/

namespace rind.x86_64.setup

theorem from_encoding (a : high.agreement.Algorithm) (b : Slice U8) (point : high.agreement.Point) (hb : b.length ≤ 133) :
    high.agreement.PublicKey.from_encoding a b point ⦃ pk =>
      pk.point = point ∧ pk.algorithm = a ∧ high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ out => out = b ⦄ ⦄ := by
  unfold high.agreement.PublicKey.from_encoding low.generic.zeroise.ZeroableRef.new
  simp only [bind_ok]
  apply WP.spec_bind (Array.index_mut_SliceIndexRangeToUsizeSlice (Array.repeat 133#usize 0#u8)
    { «end» := b.len } (by scalar_tac))
  rintro ⟨s, back⟩ ⟨_, hs, hback⟩
  apply WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s b
    (by simp [Slice.length] at hs ⊢; omega))
  rintro _ rfl
  refine (WP.spec_ok _).mpr ⟨rfl, rfl, ?_⟩
  unfold high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref
  step as ⟨out, hout, _⟩
  apply Slice.ext
  rw [hout, Array.val_to_slice, hback, List.slice]
  rw [setSlice!_eq _ _ _ (by simpa [Slice.length] using hb)]
  simp

theorem x25519_parse (h : Runs) (b : Slice U8) :
    high.agreement.PublicKey.new .X25519 b ⦃ r =>
      if b.length = 32 then ∃ pk, r = .Ok pk ∧ x25519Peer pk = some (leNat b.val) ∧ pk.algorithm = .X25519 ∧
        high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ out => out = b ⦄
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.agreement.PublicKey.new high.agreement.x25519_public_key
  apply WP.spec_bind (try_from_slice_spec h b)
  intro r hr
  split at hr
  · obtain ⟨pt, rfl, hv⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, ite_eq_left (show b.length = 32 by assumption)]
    apply WP.spec_bind (from_encoding .X25519 b (.X25519 pt) (by omega))
    rintro pk ⟨he, hp⟩
    exact (WP.spec_ok _).mpr ⟨pk, rfl, by simp [x25519Peer, he, hv], hp⟩
  · subst r
    simp [*, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- The cached point and its normalized encoding represent the same key. -/
def Normalized (holds : high.agreement.PublicKey → nist.Point → Prop) (a : high.agreement.Algorithm) (n : Nat)
    (coords : List U8 → nist.Point) (q : nist.Point) (pk : high.agreement.PublicKey) : Prop :=
  holds pk q ∧ pk.algorithm = a ∧ ∃ u, high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ out => out = u ⦄ ∧
    u.length = n ∧ u.val.head? = some 4#u8 ∧ coords u.val = q

theorem p256_parse (h : Runs) (held : Held) (b : Slice U8) :
    high.agreement.PublicKey.new .ECDH_P256 b ⦃ r =>
      P256.sec1Outcome b.val (Normalized P256.p256Peer .ECDH_P256 65 (fun u => some (x962Coords u))) r ⦄ := by
  simp only [high.agreement.PublicKey.new, parseNist]
  refine P256.parse_sec1 h held 65#usize (by decide)
    (good := Normalized P256.p256Peer .ECDH_P256 65 (fun u => some (x962Coords u)))
    (parsePoint .ECDH_P256 .P256 mid.p256.PublicKey.from_x962_uncompressed) ?_ b
  intro u
  unfold parsePoint
  apply WP.spec_bind (P256.public_from_x962_spec h u)
  intro r hr
  unfold P256.x962Outcome
  simp only [Slice.length] at hr
  split at hr <;> simp only [*]
  · subst r; simp
  split at hr <;> simp only [*, ↓reduceIte]
  · split at hr <;> simp only [*, ↓reduceIte]
    · split at hr <;> simp only [*, ↓reduceIte]
      · obtain ⟨pt, rfl, hv⟩ := hr
        apply WP.spec_bind (from_encoding _ u (.P256 pt) (by simp only [Slice.length]; omega))
        rintro pk ⟨he, ha, hu⟩
        exact (WP.spec_ok _).mpr ⟨pk, rfl, ⟨pt, he, by assumption, hv⟩, ha, u, hu, by assumption, by simp_all, rfl⟩
      · subst r; simp
    · subst r; simp
  · subst r; simp

theorem p384_parse (h : Runs) (b : Slice U8) :
    high.agreement.PublicKey.new .ECDH_P384 b ⦃ r =>
      P384.sec1Outcome b.val (Normalized p384Peer .ECDH_P384 97 (fun u => some (p384Coords u))) r ⦄ := by
  simp only [high.agreement.PublicKey.new, parseNist]
  refine P384.parse_sec1 h 97#usize (by decide)
    (good := Normalized p384Peer .ECDH_P384 97 (fun u => some (p384Coords u)))
    (parsePoint .ECDH_P384 .P384 mid.p384.PublicKey.from_x962_uncompressed) ?_ b
  intro u
  unfold parsePoint
  apply WP.spec_bind (P384.public_from_x962_spec h u)
  intro r hr
  unfold P384.x962Outcome
  simp only [Slice.length] at hr
  split at hr <;> simp only [*]
  · subst r; simp
  split at hr <;> simp only [*, ↓reduceIte]
  · split at hr <;> simp only [*, ↓reduceIte]
    · split at hr <;> simp only [*, ↓reduceIte]
      · obtain ⟨pt, rfl, hv⟩ := hr
        apply WP.spec_bind (from_encoding _ u (.P384 pt) (by simp only [Slice.length]; omega))
        rintro pk ⟨he, ha, hu⟩
        exact (WP.spec_ok _).mpr ⟨pk, rfl, ⟨pt, he, by assumption, hv⟩, ha, u, hu, by assumption, by simp_all, rfl⟩
      · subst r; simp
    · subst r; simp
  · subst r; simp

theorem p521_parse (h : Runs) (b : Slice U8) :
    high.agreement.PublicKey.new .ECDH_P521 b ⦃ r =>
      P521.sec1Outcome b.val (Normalized p521Peer .ECDH_P521 133 (fun u => some (p521Coords u))) r ⦄ := by
  simp only [high.agreement.PublicKey.new, parseNist]
  refine P521.parse_sec1 h 133#usize (by decide)
    (good := Normalized p521Peer .ECDH_P521 133 (fun u => some (p521Coords u)))
    (parsePoint .ECDH_P521 .P521 mid.p521.PublicKey.from_x962_uncompressed) ?_ b
  intro u
  unfold parsePoint
  apply WP.spec_bind (P521.public_from_x962_spec h u)
  intro r hr
  unfold P521.x962Outcome
  simp only [Slice.length] at hr
  split at hr <;> simp only [*]
  · subst r; simp
  split at hr <;> simp only [*, ↓reduceIte]
  · split at hr <;> simp only [*, ↓reduceIte]
    · split at hr <;> simp only [*, ↓reduceIte]
      · obtain ⟨pt, rfl, hv⟩ := hr
        apply WP.spec_bind (from_encoding _ u (.P521 pt) (by simp only [Slice.length]; omega))
        rintro pk ⟨he, ha, hu⟩
        exact (WP.spec_ok _).mpr ⟨pk, rfl, ⟨pt, he, by assumption, hv⟩, ha, u, hu, by assumption, by simp_all, rfl⟩
      · subst r; simp
    · subst r; simp
  · subst r; simp

/-- `agreement::PublicKey::from_spki`, from the algorithm dispatch quoted
in `AgreementParser`. NIST accepts both RFC 5480 algorithm identifiers. -/
def high.agreement.PublicKey.from_spki (a : high.agreement.Algorithm) (der : Slice U8) :=
  let ec := (Array.make 2#usize [rind.der.ecPublicKeyOid, rind.der.ecDHOid]).to_slice
  let parse := high.agreement.PublicKey.new a
  match a with
  | .X25519 => spkiThen (Array.make 1#usize [rind.der.x25519Oid]).to_slice none parse der
  | .ECDH_P256 => spkiThen ec (some (.ObjectId rind.der.prime256v1Oid)) parse der
  | .ECDH_P384 => spkiThen ec (some (.ObjectId rind.der.secp384r1Oid)) parse der
  | .ECDH_P521 => spkiThen ec (some (.ObjectId rind.der.secp521r1Oid)) parse der

end rind.x86_64.setup
