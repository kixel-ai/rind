module
public import Rind.HaclHpke
public import Rind.X86_64.HpkeConstructors
public import Rind.X86_64.P256Hacl
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.hpke
open rind.x86_64.setup rind.x86_64.kdf rind.x86_64.curves

/-!
# DHKEM on P-256 and X25519, and export-only setup, are HACL*'s

`Rind.HaclHpke` transliterates HACL*'s `Spec.Agile.HPKE`. For DHKEM(P-256,
HKDF-SHA256) and DHKEM(X25519, HKDF-SHA256), the only KEMs it covers, the
theorems here say that rind's Rust returns what HACL*'s functions do:

- `encap_p256` and `encap_x25519`: `PublicKey::encapsulate` is `encap` of the
  scalar it drew;
- `decap_p256` and `decap_x25519`: `PrivateKey::decapsulate` is `decap`;
- `derive_p256` and `derive_x25519`: `PrivateKey::derive` is `derive_key_pair`;
- `exportOnly_iff` and `export_only`: an export-only context holds the exporter
  secret of `key_schedule` at `ExportOnly`, and exports as `context_export` does.

`transcript_dhkem` gives the shared secret as `Rind.Exec.HpkeSpec`'s
`Dhkem256.extractAndExpand`. Which error refuses an input is rind's own choice.
An encapsulated P-256 key here is SEC 1's uncompressed form, 65 bytes that start
with a 4: HACL* takes no other length and drops the first byte unread
(`haclHpke.correspondence.deserialize_tag`), where rind refuses a wrong one and
also takes compressed and hybrid keys. No theorem here covers P-384, P-521 or
draft-ietf-hpke-pq's KEMs. `admin/prove` writes the aarch64 proofs from this file by
renaming the target.
-/

namespace rind.x86_64.HpkeHacl
open rind.haclHpke (suite kemSha256 deserializePublicKey serializePublicKey)
open rind.x86_64.constructors (publicBytes DhKey DhPublic Key Random raw transcript wrap)

/-! ## Bytes -/

theorem natFromBytesLe_bv (b : List U8) : rind.hacl.curve25519.natFromBytesLe (bv b) = leNat b := by
  induction b with
  | nil => rfl
  | cons x b ih =>
    simp only [bv, List.map_cons, rind.hacl.curve25519.natFromBytesLe] at ih ⊢
    rw [ih]
    simp [leNat, Nat.ofDigits_cons]

/-- `b` is the `k` bytes of `n` as `nat_to_bytes_le` writes them. -/
theorem natToBytesLe_iff (b : List U8) (k n : Nat) (hn : n < 256 ^ k) :
    bv b = rind.hacl.curve25519.natToBytesLe k n ↔ b.length = k ∧ leNat b = n := by
  induction k generalizing b n with
  | zero =>
    obtain rfl : n = 0 := by simpa using hn
    cases b <;> simp [rind.hacl.curve25519.natToBytesLe, bv, leNat]
  | succ k ih =>
    cases b with
    | nil => simp [rind.hacl.curve25519.natToBytesLe, bv]
    | cons x b =>
      have hx := x.hBounds
      have h := ih b (n / 256) (by rw [pow_succ] at hn; omega)
      simp only [bv, List.map_cons, rind.hacl.curve25519.natToBytesLe, List.cons.injEq] at h ⊢
      rw [show 2 ^ 8 = 256 from rfl, h, List.length_cons, show leNat (x :: b) = x.val + 256 * leNat b by
        simp [leNat, Nat.ofDigits_cons]]
      have hv : x.bv = rind.hacl.u8 (n % 256) ↔ x.val = n % 256 := by
        rw [← BitVec.toNat_inj, rind.hacl.u8, BitVec.toNat_ofNat]
        change x.val = n % 256 % 2 ^ 8 ↔ _
        omega
      rw [hv]
      have : x.val < 256 := by scalar_tac
      omega

theorem rfcx25519_lt (k u : Nat) : rfcx25519 k u < 256 ^ 32 := by
  have : NeZero rind.spec.hol.p_25519 := ⟨by norm_num [rind.spec.hol.p_25519]⟩
  have hp : rind.spec.hol.p_25519 < 256 ^ 32 := by norm_num [rind.spec.hol.p_25519]
  rw [rfcx25519]
  exact (ZMod.val_lt _).trans hp

/-! ## The shared secret -/

/-- rind's descriptor of each KEM. -/
def descriptor : Dhkem256 → high.hpke.DhKem
  | .p256 => constructors.p256
  | .x25519 => constructors.x25519

/-- `transcript`, for these KEMs, is the slice of ExtractAndExpand HACL* covers. -/
theorem transcript_dhkem (c : Dhkem256) (kem : high.hpke.Kem) (hid : kem.id.val = c.id)
    (s : high.agreement.Secret) (enc pk : Slice U8) :
    transcript hmacSha256 32 kem.id.val (bv (raw s).val) (bv enc.val) (bv pk.val) =
      c.extractAndExpand (bv (raw s).val) (bv enc.val ++ bv pk.val) := by
  rw [transcript, hid]
  cases c <;> rfl

/-! ## HACL*'s Diffie-Hellman -/

variable (c : Dhkem256) (kdf : KdfId) (aead : AeadId)

theorem encap_some {skE pkR pkE z : List Byte}
    (hpk : rind.haclHpke.secretToPublic (suite c kdf aead).dh skE = some pkE)
    (hz : rind.haclHpke.dh (suite c kdf aead).dh skE pkR = some z) :
    rind.haclHpke.encap kemSha256 64 32 (suite c kdf aead) skE pkR =
      some (c.extractAndExpand (rind.haclHpke.prepareDh (suite c kdf aead) z)
        (serializePublicKey (suite c kdf aead) pkE ++ serializePublicKey (suite c kdf aead) pkR),
        serializePublicKey (suite c kdf aead) pkE) := by
  simp only [rind.haclHpke.encap, hpk, hz, rind.haclHpke.correspondence.dhkem_extractAndExpand]

theorem encap_none {skE pkR : List Byte} (hz : rind.haclHpke.dh (suite c kdf aead).dh skE pkR = none) :
    rind.haclHpke.encap kemSha256 64 32 (suite c kdf aead) skE pkR = none := by
  simp only [rind.haclHpke.encap, hz]
  split <;> rfl

theorem decap_some {enc skR pkR z : List Byte}
    (hz : rind.haclHpke.dh (suite c kdf aead).dh skR (deserializePublicKey (suite c kdf aead) enc) = some z)
    (hpk : rind.haclHpke.secretToPublic (suite c kdf aead).dh skR = some pkR) :
    rind.haclHpke.decap kemSha256 64 32 (suite c kdf aead) enc skR =
      some (c.extractAndExpand (rind.haclHpke.prepareDh (suite c kdf aead) z)
        (enc ++ serializePublicKey (suite c kdf aead) pkR)) := by
  simp only [rind.haclHpke.decap, hpk, hz, rind.haclHpke.correspondence.dhkem_extractAndExpand]

theorem decap_none {enc skR : List Byte}
    (hz : rind.haclHpke.dh (suite c kdf aead).dh skR (deserializePublicKey (suite c kdf aead) enc) = none) :
    rind.haclHpke.decap kemSha256 64 32 (suite c kdf aead) enc skR = none := by
  simp only [rind.haclHpke.decap, hz]

/-- `cpuX25519Base`'s number is the public key `secret_to_public` gives. -/
theorem x25519_public (sk own : List U8) :
    own.length = 32 ∧ leNat own = rfcx25519 (leNat sk) 9 ↔
      rind.haclHpke.secretToPublic .curve25519 (bv sk) = some (bv own) := by
  rw [← natToBytesLe_iff _ _ _ (rfcx25519_lt _ _), rind.haclHpke.secretToPublic,
    rind.hacl.curve25519.secretToPublic_eq, natFromBytesLe_bv, Option.some.injEq]
  exact eq_comm

/-- `dh` refuses X25519's zero, as rind does. -/
theorem x25519_dh (sk peer : List U8) :
    rind.haclHpke.dh .curve25519 (bv sk) (bv peer) =
      if rfcx25519 (leNat sk) (leNat peer) = 0 then none
      else some (rind.hacl.curve25519.natToBytesLe 32 (rfcx25519 (leNat sk) (leNat peer))) := by
  have h0 : rind.hacl.create 32 (rind.hacl.u8 0) = bv (List.replicate 32 0#u8) := by
    simp [rind.hacl.create, rind.hacl.u8, bv]
  have hz : leNat (List.replicate 32 0#u8) = 0 := by decide
  simp only [rind.haclHpke.dh, rind.hacl.curve25519.scalarmult_eq, natFromBytesLe_bv, rind.hacl.lbytesEq, h0,
    natToBytesLe_iff _ _ _ (rfcx25519_lt _ _), hz, List.length_replicate, true_and]
  by_cases h : rfcx25519 (leNat sk) (leNat peer) = 0
  · simp [h]
  · simp [h, Ne.symm h]

theorem transcript_x25519 (kem : high.hpke.Kem) (hid : kem.id.val = 32) (s : high.agreement.Secret)
    (enc pk : Slice U8) :
    transcript hmacSha256 32 kem.id.val (bv (raw s).val) (bv enc.val) (bv pk.val) =
      Dhkem256.x25519.extractAndExpand (rind.haclHpke.prepareDh (suite .x25519 kdf aead) (bv (raw s).val))
        (serializePublicKey (suite .x25519 kdf aead) (bv enc.val) ++
          serializePublicKey (suite .x25519 kdf aead) (bv pk.val)) :=
  transcript_dhkem .x25519 kem hid s enc pk

theorem x25519_agreement {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma} {sk peer : List U8}
    (hl : peer.length = 32) {a} (h : constructors.xAgreement o (leNat sk) peer a) :
    match a with
    | .Ok s => rind.haclHpke.dh .curve25519 (bv sk) (bv peer) = some (bv (raw s).val)
    | .Err _ => rind.haclHpke.dh .curve25519 (bv sk) (bv peer) = none := by
  rw [constructors.xAgreement, ite_eq_left hl] at h
  change if rfcx25519 (leNat sk) (leNat peer) = 0 then _ else ∃ s : Std.Array U8 32#usize, _ ∧ leNat s.val = rfcx25519 (leNat sk) (leNat peer) at h
  rw [x25519_dh]
  split at h
  · subst h; simp [*]
  · obtain ⟨s, rfl, hs⟩ := h
    simp only [*, ↓reduceIte, Option.some.injEq, raw, Array.val_to_slice]
    exact ((natToBytesLe_iff _ _ _ (rfcx25519_lt _ _)).mpr ⟨by simp, hs⟩).symm

theorem p256_public {sk own : List U8} (hn : beNat sk < n256) (h : p256PublicKey (beNat sk) own) :
    ∃ pk, rind.haclHpke.secretToPublic .p256 (bv sk) = some pk ∧
      serializePublicKey (suite .p256 kdf aead) pk = bv own := by
  obtain ⟨pk, hpk, hs⟩ := (P256Hacl.p256PublicKey_iff sk own hn).mp h
  exact ⟨pk, hpk, hs.symm⟩

theorem p256_raw {b : List U8} (h4 : b.head? = some 4#u8) :
    rind.spec.hacl.pkUncompressedToRaw (bv b) =
      some (deserializePublicKey (suite .p256 kdf aead) (bv b)) := by
  have h : rind.hacl.index (bv b) 0 = 4 := (P256Hacl.index_zero b 4#u8 (by decide)).mpr h4
  simp only [rind.spec.hacl.pkUncompressedToRaw, h, ne_eq, not_true_eq_false, ↓reduceIte]
  rfl

/-- An uncompressed key is what `serialize_public_key` writes after
`deserialize_public_key` reads it. -/
theorem p256_serialize {b : List U8} (hl : b.length = 65) (h4 : b.head? = some 4#u8) :
    serializePublicKey (suite .p256 kdf aead) (deserializePublicKey (suite .p256 kdf aead) (bv b)) = bv b := by
  cases b with
  | nil => simp at hl
  | cons t xy =>
    simp only [List.head?_cons, Option.some.injEq] at h4
    subst h4
    simp only [List.length_cons] at hl
    have : ((bv (4#u8 :: xy)).drop 1).take 64 = bv xy := by
      simp only [bv, List.map_cons, List.drop_succ_cons, List.drop_zero]
      exact List.take_of_length_le (by simp; omega)
    change rind.hacl.create 1 (rind.hacl.u8 4) ++ ((bv (4#u8 :: xy)).drop 1).take 64 = _
    rw [this]; rfl

theorem p256_dh_ok {sk b : List U8} (hn : beNat sk < n256) (h4 : b.head? = some 4#u8)
    {s : high.agreement.Secret} (h : p256Agreement (beNat sk) b (.Ok s)) :
    ∃ z, rind.haclHpke.dh .p256 (bv sk) (deserializePublicKey (suite .p256 kdf aead) (bv b)) = some z ∧
      rind.haclHpke.prepareDh (suite .p256 kdf aead) z = bv (raw s).val := by
  obtain ⟨x, rfl, -, pk, z, hpk, hz, hx⟩ := (P256Hacl.p256Agreement_ok sk b hn s).mp h
  cases (p256_raw kdf aead h4).symm.trans hpk
  refine ⟨z, hz, ?_⟩
  change rind.hacl.sub z 0 32 = _
  rw [← hx, raw, Array.val_to_slice]
  rfl

theorem p256_dh_err {sk b : List U8} (hn : beNat sk < n256) (hl : b.length = 65)
    (h4 : b.head? = some 4#u8) {e} (h : p256Agreement (beNat sk) b (.Err e)) :
    rind.haclHpke.dh .p256 (bv sk) (deserializePublicKey (suite .p256 kdf aead) (bv b)) = none := by
  rw [Option.eq_none_iff_forall_ne_some]
  intro z hz
  exact (P256Hacl.p256Agreement_err sk b hn).mp ⟨e, h⟩ ⟨_, hl, _, z, p256_raw kdf aead h4, hz, rfl⟩

/-! ## Keys -/

theorem key_p256 {d : high.hpke.DhKem} {k : DhKey} {n pub ag} (key : Key d k n pub ag)
    (hd : d = constructors.p256 := by rfl) :
    n < n256 ∧ p256Key n k ∧ pub = p256PublicKey n ∧ ag = p256Agreement n := by
  cases key with
  | p256 _ hn hk => exact ⟨hn, hk, rfl, rfl⟩
  | _ => cases hd

theorem key_x25519 {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma} {d : high.hpke.DhKem} {k : DhKey}
    {n m pub ag} (key : Key d k n pub ag) (hk : x25519Key o m k)
    (hd : d = constructors.x25519 := by rfl) :
    pub = (fun b => b.length = 32 ∧ leNat b = rfcx25519 m 9) ∧ ag = constructors.xAgreement o m := by
  cases key with
  | x _ hn =>
    obtain ⟨x, hx, rfl, -⟩ := hn
    obtain ⟨y, hy, rfl, -⟩ := hk
    cases hx.symm.trans hy
    exact ⟨rfl, rfl⟩
  | _ => cases hd

/-- Every number that fits is what some bytes encode. -/
theorem exists_beNat (k n : Nat) (hn : n < 256 ^ k) : ∃ b : List U8, b.length = k ∧ beNat b = n := by
  refine ⟨ofBv (rind.hacl.natToIntseqBe k n), by simp [ofBv, rind.spec.rsa.hacl_natToIntseqBe_length], ?_⟩
  rw [← rind.spec.hacl.natFromIntseqBe_bytes]
  have : rind.spec.hacl.bytes (ofBv (rind.hacl.natToIntseqBe k n)) = rind.hacl.natToIntseqBe k n := by
    simp [ofBv, rind.spec.hacl.bytes, List.map_map]
  rw [this, rind.spec.hacl.natFrom_natTo k n hn]

/-! ## Encapsulation -/

/-- What `encapsulate` returns for the scalar `sk` behind `k`: HACL*'s shared
secret and encapsulated key, or an error where HACL* gives none. -/
def Encapsulated (kem : high.hpke.Kem) (k : DhKey) (own : Slice U8) (expected : Option (List Byte × List Byte))
    (r : core.result.Result (high.hpke.Enc × high.hpke.SharedSecret) error.Error) : Prop :=
  match expected with
  | some (ss, enc) => bv own.val = enc ∧ ∃ sh, r = .Ok (.Dh k.public, sh) ∧ SharedSecretOf kem ss sh
  | none => ∃ e, r = .Err e

/-- `sk` is the 32 bytes of the scalar that `k` holds, which `p256Key` fixes.
`p256Keygen` says it is the first draw, `out`, wherever that is in [1, n). -/
theorem encap_p256 (kem : high.hpke.Kem) (hid : kem.id.val = 16) (h : Runs) (hr : RunsHmac .HMAC_SHA256)
    (hv : RunsP256) (d : core.result.Result Unit getrandom.error.Error) (out : Slice U8)
    (hf : getrandom.fill (Array.repeat 32#usize 0#u8).to_slice = ok (d, out))
    (peer : DhPublic) (b : Slice U8) (hp : publicBytes peer ⦃ p => p = b ⦄)
    (hl : b.length = 65) (h4 : b.val.head? = some 4#u8) :
    high.hpke.PublicKey.encapsulate ⟨kem, .Dh peer constructors.p256⟩ ⦃ r =>
      (p256Keygen d out (.Err .RngFailed) ∧ r = .Err .RngFailed) ∨
      ∃ k sk own, p256Keygen d out (.Ok k) ∧ sk.length = 32 ∧ p256Key (beNat sk) k ∧
        publicBytes k.public = ok own ∧
        Encapsulated kem k own (rind.haclHpke.encap kemSha256 64 32 (suite .p256 kdf aead) (bv sk)
          (deserializePublicKey (suite .p256 kdf aead) (bv b.val))) r ⦄ := by
  apply WP.spec_mono (constructors.encap_dh (d := constructors.p256) kem h hr (.p256 hv d out hf) peer hp (by omega))
  rintro r (hr | ⟨k, n, pub, ag, own, hg, key, hpub, hown, a, ha, hres⟩)
  · exact .inl hr
  refine .inr ?_
  obtain ⟨hn, hk, rfl, rfl⟩ := key_p256 key
  obtain ⟨sk, hsl, rfl⟩ := exists_beNat 32 n (hn.trans (by norm_num [n256]))
  refine ⟨k, sk, own, hg, hsl, hk, hown, ?_⟩
  obtain ⟨pk, hpk, hs⟩ := p256_public kdf aead hn hpub
  cases a with
  | Err e =>
    rw [encap_none .p256 kdf aead (p256_dh_err kdf aead hn hl h4 ha)]
    exact ⟨e, hres⟩
  | Ok s =>
    obtain ⟨z, hz, hx⟩ := p256_dh_ok kdf aead hn h4 ha
    rw [encap_some .p256 kdf aead hpk hz, hs, hx, p256_serialize kdf aead hl h4]
    obtain ⟨sh, rfl, hsh⟩ := hres
    exact ⟨rfl, sh, rfl, by rwa [← transcript_dhkem .p256 kem hid]⟩

theorem encap_x25519 {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma}
    (kem : high.hpke.Kem) (hid : kem.id.val = 32) (h : Runs) (hr : RunsHmac .HMAC_SHA256)
    (hc : CurveIfmaLadder o) (d : core.result.Result Unit getrandom.error.Error) (out : Slice U8)
    (hf : getrandom.fill (Array.repeat 32#usize 0#u8).to_slice = ok (d, out))
    (peer : DhPublic) (b : Slice U8) (hp : publicBytes peer ⦃ p => p = b ⦄) (hl : b.length = 32) :
    high.hpke.PublicKey.encapsulate ⟨kem, .Dh peer constructors.x25519⟩ ⦃ r =>
      match (generalizing := false) d with
      | .Err _ => r = core.result.Result.Err error.Error.RngFailed
      | .Ok _ => ∃ k own, x25519Key o (leNat out.val) k ∧ publicBytes k.public = ok own ∧
        Encapsulated kem k own (rind.haclHpke.encap kemSha256 64 32 (suite .x25519 kdf aead) (bv out.val)
          (deserializePublicKey (suite .x25519 kdf aead) (bv b.val))) r ⦄ := by
  apply WP.spec_mono (constructors.encap_dh (d := constructors.x25519) kem h hr (.x hc d out hf) peer hp (by omega))
  rintro r (⟨hg, hr⟩ | ⟨k, n, pub, ag, own, hg, key, hpub, hown, a, ha, hres⟩)
  · cases d with
    | Err _ => exact hr
    | Ok _ => obtain ⟨_, h, _⟩ := hg; cases h
  cases d with
  | Err _ => cases hg
  | Ok _ =>
    obtain ⟨_, h, hk⟩ := hg
    cases h
    obtain ⟨rfl, rfl⟩ := key_x25519 key hk
    have hpk := (x25519_public _ _).mp hpub
    have hz := x25519_agreement hl ha
    refine ⟨k, own, hk, hown, ?_⟩
    rw [show deserializePublicKey (suite .x25519 kdf aead) (bv b.val) = bv b.val from rfl]
    cases a with
    | Err e =>
      rw [encap_none .x25519 kdf aead hz]
      exact ⟨e, hres⟩
    | Ok s =>
      rw [encap_some .x25519 kdf aead hpk hz]
      obtain ⟨sh, rfl, hsh⟩ := hres
      exact ⟨rfl, sh, rfl, transcript_x25519 kdf aead kem hid s own b ▸ hsh⟩

/-! ## Decapsulation -/

/-- What `decapsulate` returns: HACL*'s shared secret, or an error where HACL*
gives none. -/
def Decapsulated (kem : high.hpke.Kem) (expected : Option (List Byte))
    (r : core.result.Result high.hpke.SharedSecret error.Error) : Prop :=
  match expected with
  | some ss => ∃ sh, r = .Ok sh ∧ SharedSecretOf kem ss sh
  | none => ∃ e, r = .Err e

/-- `p256Agreement` reads the coordinates alone, so normalizing a key changes
nothing. -/
theorem p256_parsed {b : Slice U8} (hl : b.length = 65) (h4 : b.val.head? = some 4#u8) {p}
    (h : constructors.Parsed constructors.p256 b p) (n : Nat) :
    match p with
    | .Ok pk => ∀ u, publicBytes pk = ok u → p256Agreement n u.val = p256Agreement n b.val
    | .Err _ => ¬ p256OnCurve (some (x962Coords b.val)) := by
  obtain ⟨t, xy, hb⟩ : ∃ t xy, b.val = t :: xy := by
    cases hb : b.val with
    | nil => simp [hb] at h4
    | cons t xy => exact ⟨t, xy, rfl⟩
  obtain rfl : t = 4#u8 := by simpa [hb] using h4
  have hl' : b.val.length = 65 := hl
  simp only [constructors.Parsed, P256.sec1Outcome, hb, ↓reduceIte] at h
  rw [← hb] at h
  simp only [P256.x962Outcome, h4, hl', ↓reduceIte] at h
  split at h
  · obtain ⟨pk, rfl, -, u, hu, hul, hu4, hc⟩ := h
    intro u' hu'
    rw [publicBytes] at hu'
    rw [hu', WP.spec_ok] at hu
    subst hu
    have hul' : u'.val.length = 65 := hul
    have hc := Option.some.inj hc
    funext r
    simp only [p256Agreement, hu4, h4, hul', hl', hc]
  · subst h; assumption

theorem p256_dh_off {sk : List U8} {b : List U8} (hn : beNat sk < n256) (hl : b.length = 65)
    (h4 : b.head? = some 4#u8) (hc : ¬ p256OnCurve (some (x962Coords b))) :
    rind.haclHpke.dh .p256 (bv sk) (deserializePublicKey (suite .p256 kdf aead) (bv b)) = none :=
  p256_dh_err kdf aead hn hl h4 (e := .KeyRejected .NotOnCurve) (by simp [p256Agreement, h4, hl, hc])

theorem decap_p256 (h : Runs) (held : Held) (hr : RunsHmac .HMAC_SHA256) (hv : RunsP256)
    (k : DhKey) (sk : List U8) (hn : beNat sk < n256) (hk : p256Key (beNat sk) k)
    (pk : high.hpke.PublicKey) (hid : pk.kem.id.val = 16)
    (b : Slice U8) (hl : b.length = 65) (h4 : b.val.head? = some 4#u8) :
    high.hpke.PrivateKey.decapsulate ⟨.Dh k constructors.p256, pk⟩ b ⦃ r =>
      Decapsulated pk.kem (rind.haclHpke.decap kemSha256 64 32 (suite .p256 kdf aead) (bv b.val) (bv sk)) r ⦄ := by
  apply WP.spec_mono (constructors.decap_dh (d := constructors.p256) h held hr (.p256 hv hn hk) pk (by omega))
  rintro r ⟨p, hp, hres⟩
  have hp := p256_parsed hl h4 hp (beNat sk)
  cases p with
  | Err e =>
    rw [decap_none .p256 kdf aead (p256_dh_off kdf aead hn hl h4 hp)]
    exact ⟨e, hres⟩
  | Ok peer =>
    obtain ⟨u, own, hu, hown, hpub, a, ha, hres⟩ := hres
    rw [hp u hu] at ha
    obtain ⟨pkR, hpk, hs⟩ := p256_public kdf aead hn hpub
    cases a with
    | Err e =>
      rw [decap_none .p256 kdf aead (p256_dh_err kdf aead hn hl h4 ha)]
      exact ⟨e, hres⟩
    | Ok s =>
      obtain ⟨z, hz, hx⟩ := p256_dh_ok kdf aead hn h4 ha
      rw [decap_some .p256 kdf aead hz hpk, hs, hx]
      obtain ⟨sh, rfl, hsh⟩ := hres
      exact ⟨sh, rfl, by rwa [← transcript_dhkem .p256 pk.kem hid]⟩

set_option maxRecDepth 2000 in
theorem decap_x25519 {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma}
    (h : Runs) (held : Held) (hr : RunsHmac .HMAC_SHA256) (hc : CurveIfmaLadder o)
    (k : DhKey) (sk : List U8) (hk : x25519Key o (leNat sk) k)
    (pk : high.hpke.PublicKey) (hid : pk.kem.id.val = 32) (b : Slice U8) (hl : b.length = 32) :
    high.hpke.PrivateKey.decapsulate ⟨.Dh k constructors.x25519, pk⟩ b ⦃ r =>
      Decapsulated pk.kem (rind.haclHpke.decap kemSha256 64 32 (suite .x25519 kdf aead) (bv b.val) (bv sk)) r ⦄ := by
  apply WP.spec_mono (constructors.decap_dh (d := constructors.x25519) h held hr (.x hc hk) pk (by omega))
  rintro r ⟨p, hp, hres⟩
  simp only [constructors.Parsed, hl, ↓reduceIte] at hp
  obtain ⟨peer, rfl, -, hb⟩ := hp
  obtain ⟨u, own, hu, hown, hpub, a, ha, hres⟩ := hres
  rw [hu, WP.spec_ok] at hb
  subst hb
  have hpk := (x25519_public _ _).mp hpub
  have hz := x25519_agreement hl ha
  cases a with
  | Err e =>
    rw [decap_none .x25519 kdf aead (enc := bv u.val) hz]
    exact ⟨e, hres⟩
  | Ok s =>
    rw [decap_some .x25519 kdf aead (enc := bv u.val) hz hpk]
    obtain ⟨sh, rfl, hsh⟩ := hres
    exact ⟨sh, rfl, transcript_x25519 kdf aead pk.kem hid s u own ▸ hsh⟩

/-! ## Key derivation -/

/-- What `derive` returns: a pair whose scalar, by `holds`, and public key are
HACL*'s, or a refusal where HACL*'s counter runs out. -/
def DerivedPair (kem : high.hpke.Kem) (d : high.hpke.DhKem) (holds : List Byte → DhKey → Prop)
    (expected : Option (List Byte × List Byte)) (r : core.result.Result high.hpke.PrivateKey error.Error) : Prop :=
  match expected with
  | some (sk, pk) => ∃ key own, r = .Ok ⟨.Dh key d, ⟨kem, .Dh key.public d⟩⟩ ∧ holds sk key ∧
      publicBytes key.public = ok own ∧ bv own.val = pk
  | none => r = .Err (.KeyRejected .ScalarOutOfRange)

theorem derive_p256 (he : ∃ e, low.entry.Entry.new_secret = ok e) (h : Runs) (hv : RunsP256)
    (hr : RunsHmac .HMAC_SHA256) (kem : high.hpke.Kem) (hid : kem.id.val = 16)
    (b : Slice U8) (hi : b.length ≤ 2 ^ 56) :
    constructors.high.hpke.PrivateKey.derive kem b ⦃ r =>
      DerivedPair kem constructors.p256 (fun sk => p256Key (rind.hacl.natFromIntseqBe sk))
        (rind.haclHpke.deriveKeyPair kemSha256 64 32 (suite .p256 kdf aead) (bv b.val)) r ⦄ := by
  apply WP.spec_mono (constructors.derive_p256 he h hv hr hid hi)
  rintro _ ⟨x, hx, rfl⟩
  rw [rind.haclHpke.correspondence.dhkem_deriveKeyPair]
  change Derived _ _ (Dhkem256.p256.deriveScalar (bv b.val)) x at hx
  cases hs : Dhkem256.p256.deriveScalar (bv b.val) with
  | none =>
    rw [hs] at hx
    subst hx; rfl
  | some sk =>
    rw [hs] at hx
    obtain ⟨key, rfl, hk⟩ := hx
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp
      (rind.haclHpke.correspondence.deriveScalar_public .p256 kdf aead hs)
    rw [Option.bind_some, hp]
    obtain ⟨pk, hpk, rfl⟩ := Option.map_eq_some_iff.mp hp
    have hskb : bv (ofBv sk) = sk := by simp [ofBv, bv, List.map_map]
    have hbe : beNat (ofBv sk) = rind.hacl.natFromIntseqBe sk := by
      rw [← rind.spec.hacl.natFromIntseqBe_bytes]; exact congrArg _ hskb
    rw [rind.haclHpke.correspondence.scalarValue_eq] at hk
    have hn := ((rind.haclHpke.correspondence.secretToPublic_isSome sk).mp (Option.isSome_iff_exists.mpr ⟨_, hpk⟩)).2
    have hk' := hk
    obtain ⟨-, -, -, hpub⟩ := hk'
    obtain ⟨own, hown, hpub⟩ := constructors.returned hpub
    rw [← hbe] at hpub hn
    obtain ⟨pk', hpk', hs'⟩ := p256_public kdf aead hn hpub
    rw [hskb] at hpk'
    cases hpk.symm.trans hpk'
    exact ⟨key, own, rfl, hk, hown, hs'.symm⟩

theorem derive_x25519 {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma}
    (he : ∃ e, low.entry.Entry.new_secret = ok e) (h : Runs) (hc : CurveIfma o)
    (hr : RunsHmac .HMAC_SHA256) (kem : high.hpke.Kem) (hid : kem.id.val = 32)
    (b : Slice U8) (hi : b.length ≤ 2 ^ 56) :
    constructors.high.hpke.PrivateKey.derive kem b ⦃ r =>
      DerivedPair kem constructors.x25519 (fun sk => x25519Key o (rind.hacl.curve25519.natFromBytesLe sk))
        (rind.haclHpke.deriveKeyPair kemSha256 64 32 (suite .x25519 kdf aead) (bv b.val)) r ⦄ := by
  apply WP.spec_mono (constructors.derive_x25519 he h hc hr hid hi)
  rintro _ ⟨key, rfl, hk⟩
  rw [rind.haclHpke.correspondence.dhkem_deriveKeyPair,
    ← rind.haclHpke.correspondence.deriveX25519_x25519]
  change x25519Key o (leNat (ofBv (deriveX25519 hmacSha256 (bv b.val)))) key at hk
  generalize deriveX25519 hmacSha256 (bv b.val) = sk at hk ⊢
  have hskb : bv (ofBv sk) = sk := by simp [ofBv, bv, List.map_map]
  have hk' := hk
  obtain ⟨-, -, -, hpub⟩ := hk'
  obtain ⟨own, hown, hpub⟩ := constructors.returned hpub
  have hpk := (x25519_public (ofBv sk) own.val).mp hpub
  rw [hskb] at hpk
  rw [← natFromBytesLe_bv, hskb] at hk
  have hw : rind.haclHpke.correspondence.withPublic (suite .x25519 kdf aead) sk = some (sk, bv own.val) := by
    change (rind.haclHpke.secretToPublic .curve25519 sk).map _ = _
    rw [hpk]; rfl
  rw [Option.bind_some, hw]
  exact ⟨key, own, rfl, hk, hown, rfl⟩

/-! ## Export-only setup -/

/-- rind's HKDF of each KDF. -/
def kdfAlgorithm : KdfId → high.hkdf.Algorithm
  | .hkdfSha256 => .HMAC_SHA256
  | .hkdfSha384 => .HMAC_SHA384
  | .hkdfSha512 => .HMAC_SHA512

theorem hmacHash_length (x : List Byte) :
    (hmacHash (kdfAlgorithm kdf) x).length = tagLen (kdfAlgorithm kdf) := by
  cases kdf with
  | hkdfSha256 => exact sha256_hash_length x
  | hkdfSha384 => simp [kdfAlgorithm, hmacHash, tagLen, sha384Bytes, bv, sha384, sha512Words_length sha384Iv rfl]
  | hkdfSha512 => simp [kdfAlgorithm, hmacHash, tagLen, sha512Bytes, bv, sha512, sha512Words_length sha512Iv rfl]

/-- HACL*'s `key_schedule` at `ExportOnly`, on rind's hash of the KDF. -/
def scheduled (ss info : List Byte) : rind.haclHpke.EncryptionContext :=
  rind.haclHpke.keyScheduleBase (hmacHash (kdfAlgorithm kdf)) (hmacBlock (kdfAlgorithm kdf))
    (tagLen (kdfAlgorithm kdf)) (suite c kdf .exportOnly) ss info

/-- `ExportOnly` says a context holds the exporter secret of HACL*'s
export-only `key_schedule` and its suite identifier. -/
theorem exportOnly_iff (k : high.hpke.Kdf) (hk : k.id.val = kdf.id) (ha : k.hkdf = kdfAlgorithm kdf)
    (kem : high.hpke.Kem) (hid : kem.id.val = c.id) (ss info : List Byte) (ex : high.hpke.Exporter) :
    ExportOnly k kem ss info ex ↔
      ExporterOf (kdfAlgorithm kdf) (rind.haclHpke.suiteIdHpke (suite c kdf .exportOnly))
        (scheduled c kdf ss info).2.2.2 ex := by
  rw [scheduled, rind.haclHpke.correspondence.exportOnly_keySchedule _ _ _ _ _ (hmacHash_length kdf),
    rind.haclHpke.correspondence.dhkem_scheduleSuiteId, ExportOnly, hk, ha, hid]
  rfl

/-- `Exporter::export` is HACL*'s `context_export`, refusing a length past
HKDF's bound. -/
theorem export_only (k : high.hpke.Kdf) (hk : k.id.val = kdf.id) (ha : k.hkdf = kdfAlgorithm kdf)
    (hr : RunsHmac (kdfAlgorithm kdf)) (kem : high.hpke.Kem) (hid : kem.id.val = c.id)
    (ss : List Byte) (info : Slice U8) (ex : high.hpke.Exporter) (h : ExportOnly k kem ss (bv info.val) ex)
    (ctx out : Slice U8) (hc : ctx.length ≤ 2 ^ 56) :
    high.hpke.Exporter.export ex ctx out ⦃ r =>
      if out.length ≤ 255 * tagLen (kdfAlgorithm kdf) then
        r.1 = .Ok () ∧ r.2.length = out.length ∧
          bv r.2.val = rind.haclHpke.contextExport (hmacHash (kdfAlgorithm kdf)) (hmacBlock (kdfAlgorithm kdf))
            (tagLen (kdfAlgorithm kdf)) (rind.haclHpke.suiteIdHpke (suite c kdf .exportOnly))
            (scheduled c kdf ss (bv info.val)).2.2.2 (bv ctx.val) out.length
      else r = (.Err .WrongLength, out) ⦄ := by
  apply WP.spec_mono (setup.export_only (kem := kem) k (by rwa [ha]) ex h ctx out hc)
  intro r he
  rw [Exported, hk, ha, hid] at he
  rw [scheduled, rind.haclHpke.correspondence.exportOnly_keySchedule _ _ _ _ _ (hmacHash_length kdf),
    rind.haclHpke.correspondence.suite_contextExport _ _ _ _ _ _ (hmacHash_length kdf)]
  exact he

end rind.x86_64.HpkeHacl
