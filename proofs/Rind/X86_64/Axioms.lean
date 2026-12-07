module
import all Rind.FunsExternal
import all Rind.X86_64.FunsExternal
public import Rind.X86_64.ChaChaApiWitnesses
public import Rind.X86_64.VrfWitnesses
public import Rind.X86_64.FrostWitnesses
public import Rind.X86_64.OprfWitnesses
public import Rind.X86_64.MlDsaWitnesses
public import Rind.X86_64.MlKemAvx2Witnesses
public import Rind.X86_64.EcdsaPublicWitnesses
public import Rind.X86_64.SwuWitnesses
public import Rind.X86_64.AgreementWitnesses
public import Rind.X86_64.ChaChaDispatchWitnesses
public import Rind.X86_64.Ed25519Witnesses
public import Rind.X86_64.GcmWitnesses
public import Rind.X86_64.KwWitnesses
public import Rind.X86_64.CurveWitnesses
public import Rind.X86_64.AesWitnesses
public import Rind.SpecWitnesses
public import Rind.X86_64.DispatchWitnesses
public import Rind.X86_64.MlKemWitnesses
public import Rind.X86_64.RsaWitnesses
public import Rind.X86_64.RngWitnesses
public import Rind.X86_64.RistrettoMul
public import Rind.X86_64.NistKeys
public import Rind.X86_64.NistSuites
public import Rind.X86_64.NistScalars
public import Rind.X86_64.RistrettoHash
public import Rind.X86_64.Xmd
public import Rind.X86_64.ChaChaWitnesses
public import Rind.X86_64.HashWitnesses
public import Rind.X86_64.KdfWitnesses
public import Rind.X86_64.Sha3Witnesses
public import Rind.X86_64.X25519
public import Rind.X86_64.HashToCurve
public import Rind.X86_64.Ristretto255
public import Rind.Ristretto255
public import Rind.X86_64.P256Agree
public import Rind.X86_64.P256
public import Rind.X86_64.P256Base
public import Rind.X86_64.P384
public import Rind.X86_64.P384Keygen
public import Rind.X86_64.Sha512
public import Rind.X86_64.Pbkdf2
public import Rind.X86_64.ChaCha20
public import Rind.X86_64.AesGcm
public import Rind.X86_64.ChaCha20Poly1305
public import Rind.X86_64.VgChaCha20Poly1305
public import Rind.X86_64.ChaCha20Cipher
public import Rind.X86_64.ChaCha20Poly1305Separate
public import Rind.X86_64.GcmKey
public import Rind.X86_64.HkdfAead
public import Rind.X86_64.Ed25519
public import Rind.X86_64.Ed25519Ifma
public import Rind.X86_64.Ed25519AvxIfma
public import Rind.X86_64.Ed25519Verify
public import Rind.X86_64.Vrf
public import Rind.X86_64.VrfEdwards
public import Rind.X86_64.VrfP256
public import Rind.X86_64.OprfRistretto
public import Rind.X86_64.OprfP384
public import Rind.X86_64.OprfP256
public import Rind.X86_64.FrostP256
public import Rind.X86_64.FrostEd25519
public import Rind.X86_64.FrostRistretto
public import Rind.X86_64.RsaDispatch
public import Rind.X86_64.RsaPrivate
public import Rind.X86_64.RsaPrivKey
public import Rind.X86_64.Sha3
public import Rind.X86_64.AesKw
public import Rind.X86_64.AesModesApi
public import Rind.X86_64.P256Signature
public import Rind.X86_64.P384Signature
public import Rind.X86_64.KeyLoad
public import Rind.X86_64.PointSelect
public import Rind.X86_64.MlKemCoding
public import Rind.X86_64.MlKemGeneric
public import Rind.X86_64.MlKemPortable
public import Rind.X86_64.VgMlKem768Ct
public import Rind.X86_64.MlKemCbd
public import Rind.X86_64.XWingWitnesses
public import Rind.X86_64.Sha256x8
public import Rind.X86_64.ShakeWitnesses

public import Rind.X86_64.MlKemRoutines
public import Rind.X86_64.MlKemApi
public import Rind.X86_64.MlKemSample8x
public import Rind.X86_64.XWing
public import Rind.X86_64.Sha256x8
public import Rind.X86_64.Shake8Avx512
public import Rind.X86_64.MlDsaRoutines
public import Rind.X86_64.MlDsaVerifyFips
public import Rind.X86_64.MlDsaApi
public import Rind.X86_64.MlDsaKeygen
public import Rind.X86_64.MlDsaKeyPair
public import Rind.X86_64.MlDsaSignApi
public import Rind.X86_64.MlDsaLoad
@[expose] public section
open rind.x86_64

/-!
The axioms each theorem rests on, beyond Lean's own: s2n-bignum's contracts
in `Rind.X86_64.S2nBignum` for X25519, P-256 key generation, ECDH, and
ECDSA, P-384, Ed25519, RSA verification, key loading, and the private
operation, and the Keccak-f of SHA-3 and ML-KEM's SHAKE; for the SHA-512
family, for HMAC, HKDF,
and PBKDF2, which cover SHA-384 and SHA-512, and for Ed25519's hashes, aws-lc's
AVX routine's in `Rind.X86_64.AwsLc` and rind's HOL Light proof there of
OpenSSL's AVX2 routine; for SHA-256, which the theorems over every HMAC algorithm cover,
rind's HOL Light proofs of its routines for the SHA extensions in
`Rind.X86_64.Sha256Shaext` and of OpenSSL's AVX2 routine in
`Rind.X86_64.ShaBlocks`; Vale's in
`Rind.X86_64.ValeAesGcm` for AES-GCM, rind's HOL Light proof of aws-lc's
`bn_mul_mont_nohw` in `Rind.X86_64.RsaMont` for RSA's Montgomery products at
the widths aws-lc's 4x and 8x routines do not take, and its Lean proofs there
of `bn_mul4x_mont` and `bn_mulx4x_mont` for the 4x products and of its
`bn_sqrx8x_mont` and `bn_sqr8x_mont` for the 8x squares, rind's HOL Light proofs
of its constant-time compares in `Rind.X86_64.CtEqual` for HMAC's and PBKDF2's
`verify`, AES-GCM's tag check, ChaCha20-Poly1305's one-pass tag check,
RSASSA-PSS's hash compare, and key wrap's `unwrap` and
`unwrap_padded` checks, and its HOL Light proofs of aws-lc's AES-NI routines
in `Rind.X86_64.AesModesLow` for AES-CTR and AES-CBC; for RSA's public
operation on AVX-512 IFMA, which
verification and the private operation's fault check run,
pyca/verified-garbage's Lean proof of its routine, which
`Rind.X86_64.VgRsa` restates; pyca/verified-garbage's for ChaCha20's
`apply_keystream` in `Rind.X86_64.VgChaCha20`, with rind's HOL Light proof of
aws-lc's SSSE3 routine in `Rind.X86_64.ChaCha20Cipher`, for X25519 and Ed25519 on
AVX-512 IFMA in `Rind.X86_64.VgCurve25519`, and with AVX-IFMA alone, for
X25519's ladder and Ed25519 verification of a loaded key, rind's re-encoding
of those in `Rind.X86_64.AvxIfmaCurve25519`, and for P-256's public key, ECDH,
and ECDSA verification in `Rind.X86_64.VgP256`, and for P-384's `d·G`,
which key generation and each ECDSA signature's nonce point take, and its
ECDSA verification, in `Rind.X86_64.VgP384`, and for ChaCha20-Poly1305's
and XChaCha20-Poly1305's one pass on AVX-512 IFMA in
`Rind.X86_64.VgChaCha20Poly1305`, and, for the leakage of its ML-KEM-768
routines (which no theorem about rind's wrappers uses), in
`Rind.X86_64.VgMlKem768Ct`; for ML-KEM's AVX2 polynomial routines,
s2n-bignum's and mlkem-native's contracts in `Rind.X86_64.MlKemRoutines`; for
ML-DSA's AVX2 NTTs, pointwise product, reduction, decomposition, hint use, norm
check, `z` unpacking, and rejection sampling, s2n-bignum's contracts, and for
its multiply-accumulates rind's HOL Light proofs, in `Rind.X86_64.MlDsaRoutines`.
Eight-way SHA-256 compression uses the `bv_decide` compiled-checker axioms
pinned below.
Ed25519 verification and ECVRF-EDWARDS25519 verification take the hypothesis
`MsmS2n`, that the CPU runs its multi-scalar multiplication over s2n-bignum's
point routines rather than the AVX2 port, and ECVRF-EDWARDS25519 proving takes
`MulAvx2`, that the AVX2 multiplication by a scalar multiplies every point.
ristretto255-SHA512's OPRF and VOPRF take both, since its group contract
bundles every group operation, and so does FROST(Ed25519, SHA-512), whose
element decoding multiplies by a scalar to check the subgroup;
FROST(ristretto255, SHA-512) takes `MsmS2n`.
ChaCha20-Poly1305's one pass also takes rind's copies of aws-lc's
seal and open as the hypotheses `RunsSeal` and `RunsOpen`, which no axiom states, whose `OnePass`
takes them on CPUs without IFMA, and on Zen 4 for short messages, and the AEAD API above it takes the one pass
as the hypotheses `Seals` and `Opens`. The separate-pass theorems
`seals_separate` and `opens_separate` take `RunsSeparateSeal` and
`RunsSeparateOpen` respectively, and both take `Poly1305Mac` as a separate
hypothesis. Both depend on the ChaCha20 cipher's axioms, and open also on
the constant-time compares. None of these hypotheses states an axiom. ChaCha20's
`apply_keystream` takes the hypothesis `LinuxBuild`, which no axiom states
either, where `new` picks no VG routine and finds SSSE3, since rind's HOL Light
proof of the SSSE3 routine covers the `x86_64-unknown-linux-gnu` build's object,
not Apple's, and so, as `AesModesBuild`, do AES-CTR's and AES-CBC's
theorems that run a mode; `Rind.X86_64.ChaCha20Avx2` proves rind's two-block kernel
over `Rind.X86_64.Simd`'s models of the AVX2 intrinsics, and
`Rind.X86_64.Keccak8Avx512` rind's eight-way Keccak-f, which SHA-3's and
SHAKE's theorems take on AVX-512, over its models of the AVX-512 ones and
`Rind.X86_64.FunsExternal`'s hand model of its one store, and
`Rind.X86_64.Shake4xAvx2` and `Rind.X86_64.Shake8Avx512` SLH-DSA's four-way
AVX2 and eight-way AVX-512 SHAKE256 over the same models and the hand models
there of the four-way kernel's slice compare, row load, and store.
ML-KEM-1024's matrix sampling, `MlKemSample8x.sample_ntt_fips`, takes
`RunsMlKem8x` for the eight-way sampler and `RunsSha3` for the SHA-3 entry
guard and dispatch. The sampler's AVX-512 body rests on that Keccak-f, those
models, and `Rind.X86_64.FunsExternal`'s hand models of its load and stores,
and its tails on s2n-bignum's Keccak-f. It also assumes `Halts` for each
input, as aarch64's sampling does. The generator tables' point selects rest on
no axiom, only on the hand model in
`Rind.X86_64.PointSelectModel`, as RSA's AVX2 table gather does on
`Rind.X86_64.GatherModel`; without AVX2, the gather rests on s2n-bignum's
`bignum_copy_row_from_table`. P-256's generator multiplication also rests
on `p256_point_add_affine_spec` in `Rind.X86_64.S2nBignum`, which restates
rind's HOL Light proofs of aws-lc's mixed addition.
X-Wing's construction rests on X25519's and SHA-3's axioms and the hand
model in `Rind.X86_64.XWingModel`; it takes ML-KEM-768's operations as
contracts, hypotheses no axiom states.
ML-DSA's key generation, signing, expanded private key loading, and
verification take the hypothesis `HasAvx2`, that the CPU has AVX2, so that
each wrapper runs s2n-bignum's routine. Key generation rests on SHA-3's
axioms and those routines' in `Rind.X86_64.MlDsaRoutines`, `Mcdt::enter`
returning, and `IsSet`; its key pair API also on the entry guard and
`ReuseCache::new` returning, and the `Params` impl's `keygen` (`IsKeygen`),
which the macro `Rind.X86_64.MlDsaApi` quotes writes. The random draw
`KeyPair::generate` expands is a hypothesis, outside the functional spec.
Verification rests also on SHA-3's axioms, and takes as hypotheses, which no
axiom states, that `ReuseCache::get_or_build` returns nothing or what its
builder returns (`Kept`), that `ReuseCache::new`, the entry guard, and
`Mcdt::enter`, which sets the MXCSR mitigation, return, and what the
parameter set's `Params` impl is (`IsSet`, `IsImpl`), a hand model of the
macro `Rind.X86_64.MlDsaApi` quotes, which `admin/prove` fails on when the
macro changes.
Eight-way SHA-256 compression uses the modeled AVX2 intrinsics and the
quote-checked code in `Rind.X86_64.Sha256x8Model`.
A change here is a
change to the trust base.
-/

set_option rind.requireWitness true

/-- info: rind.x86_64.witness.vrfSplitProof witnesses rind.x86_64.vrf_split_proof; outside facts: [] -/
#guard_msgs in
#check_witness vrf_split_proof using witness.vrfSplitProof

/-- info: 'rind.x86_64.vrf_split_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vrf_split_proof

/-- info: rind.x86_64.witness.vrfEdwardsResponse witnesses rind.x86_64.vrf_edwards_response; outside facts: [] -/
#guard_msgs in
#check_witness vrf_edwards_response using witness.vrfEdwardsResponse

/-- info: 'rind.x86_64.vrf_edwards_response' depends on axioms: [propext, Classical.choice, Quot.sound, bignum_cmp_lt_spec] -/
#guard_msgs in
#print axioms vrf_edwards_response

/-- info: rind.x86_64.witness.vrfEdwardsChallenge witnesses rind.x86_64.vrf_edwards_challenge; outside facts: [] -/
#guard_msgs in
#check_witness vrf_edwards_challenge using witness.vrfEdwardsChallenge

/-- info: 'rind.x86_64.vrf_edwards_challenge' depends on axioms: [propext, Classical.choice, Quot.sound, bignum_cmp_lt_spec] -/
#guard_msgs in
#print axioms vrf_edwards_challenge

/-- info: rind.x86_64.witness.vrfP256Response witnesses rind.x86_64.vrf_p256_response; outside facts: [] -/
#guard_msgs in
#check_witness vrf_p256_response using witness.vrfP256Response

/-- info: 'rind.x86_64.vrf_p256_response' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_eq_spec,
 bignum_mod_n256_spec] -/
#guard_msgs in
#print axioms vrf_p256_response

/-- info: rind.x86_64.witness.vrfEdwards.encodeToCurve witnesses rind.x86_64.Edwards25519.encode_to_curve_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness Edwards25519.encode_to_curve_spec using witness.vrfEdwards.encodeToCurve

/-- info: 'rind.x86_64.Edwards25519.encode_to_curve_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 compress_avx_spec,
 edwards25519_decode_alt_spec,
 edwards25519_decode_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms Edwards25519.encode_to_curve_spec

/-- info: rind.x86_64.witness.vrfEdwards.proofToHash witnesses rind.x86_64.Edwards25519.proof_to_hash_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness Edwards25519.proof_to_hash_spec using witness.vrfEdwards.proofToHash

/-- info: 'rind.x86_64.Edwards25519.proof_to_hash_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 compress_avx_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms Edwards25519.proof_to_hash_spec

/-- info: rind.x86_64.witness.vrfEdwards.fromSeed witnesses rind.x86_64.Edwards25519.from_seed_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness Edwards25519.from_seed_spec using witness.vrfEdwards.fromSeed

/-- info: 'rind.x86_64.Edwards25519.from_seed_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mod_n25519_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 compress_avx_spec,
 edwards25519_decode_alt_spec,
 edwards25519_decode_spec,
 edwards25519_scalarmulbase_alt_spec,
 edwards25519_scalarmulbase_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms Edwards25519.from_seed_spec

/-- info: rind.x86_64.witness.vrfEdwards.publicKeyNew witnesses rind.x86_64.Edwards25519.public_key_new_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness Edwards25519.public_key_new_spec using witness.vrfEdwards.publicKeyNew

/-- info: 'rind.x86_64.Edwards25519.public_key_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_eq_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 edwards25519_decode_alt_spec,
 edwards25519_decode_spec] -/
#guard_msgs in
#print axioms Edwards25519.public_key_new_spec

/-- info: 'rind.x86_64.Edwards25519.prove_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec,
 bignum_madd_n25519_alt_spec,
 bignum_madd_n25519_spec,
 bignum_mod_n25519_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_mux_spec,
 bignum_neg_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 compress_avx_spec,
 edwards25519_decode_alt_spec,
 edwards25519_decode_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec,
 edwards25519_scalarmulbase_alt_spec,
 edwards25519_scalarmulbase_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms Edwards25519.prove_spec

/-- info: 'rind.x86_64.Edwards25519.verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_neg_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 compress_avx_spec,
 edwards25519_decode_alt_spec,
 edwards25519_decode_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms Edwards25519.verify_spec

/-- info: rind.x86_64.witness.vrfP256.encodeToCurve witnesses rind.x86_64.VrfP256.encode_to_curve_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t)] -/
#guard_msgs in
#check_witness VrfP256.encode_to_curve_spec using witness.vrfP256.encodeToCurve

/-- info: 'rind.x86_64.VrfP256.encode_to_curve_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 finish_padded_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec] -/
#guard_msgs in
#print axioms VrfP256.encode_to_curve_spec

/-- info: rind.x86_64.witness.vrfP256.proofToHash witnesses rind.x86_64.VrfP256.proof_to_hash_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t)] -/
#guard_msgs in
#check_witness VrfP256.proof_to_hash_spec using witness.vrfP256.proofToHash

/-- info: 'rind.x86_64.VrfP256.proof_to_hash_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 finish_padded_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec] -/
#guard_msgs in
#print axioms VrfP256.proof_to_hash_spec

/-- info: rind.x86_64.witness.vrfP256.fromSeed witnesses rind.x86_64.VrfP256.from_seed_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness VrfP256.from_seed_spec using witness.vrfP256.fromSeed

/-- info: 'rind.x86_64.VrfP256.from_seed_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_eq_spec,
 bignum_inv_p256_spec,
 bignum_mod_n256_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 p256_point_add_affine_spec] -/
#guard_msgs in
#print axioms VrfP256.from_seed_spec

/-- info: rind.x86_64.witness.vrfP256.publicKeyNew witnesses rind.x86_64.VrfP256.public_key_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness VrfP256.public_key_new_spec using witness.vrfP256.publicKeyNew

/-- info: 'rind.x86_64.VrfP256.public_key_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec] -/
#guard_msgs in
#print axioms VrfP256.public_key_new_spec

/-- info: rind.x86_64.witness.vrfP256.prove witnesses rind.x86_64.VrfP256.prove_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t)] -/
#guard_msgs in
#check_witness VrfP256.prove_spec using witness.vrfP256.prove

/-- info: 'rind.x86_64.VrfP256.prove_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p256_spec,
 bignum_mod_n256_spec,
 bignum_modadd_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec,
 bignum_montmul_spec,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 finish_padded_spec,
 p256_point_add_affine_spec,
 p256_scalarmul_alt_spec,
 p256_scalarmul_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec] -/
#guard_msgs in
#print axioms VrfP256.prove_spec

/-- info: rind.x86_64.witness.vrfP256.verify witnesses rind.x86_64.VrfP256.verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t)] -/
#guard_msgs in
#check_witness VrfP256.verify_spec using witness.vrfP256.verify

/-- info: 'rind.x86_64.VrfP256.verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_eq_spec,
 bignum_inv_p256_spec,
 bignum_mod_n256_spec,
 bignum_modsub_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 finish_padded_spec,
 p256_montjadd_alt_spec,
 p256_montjadd_spec,
 p256_montjdouble_alt_spec,
 p256_montjdouble_spec,
 p256_montjmixadd_alt_spec,
 p256_montjmixadd_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec] -/
#guard_msgs in
#print axioms VrfP256.verify_spec

/-- info: rind.x86_64.witness.oprf.ristrettoServerDerive witnesses rind.x86_64.OprfRistretto.server_derive; outside facts: [(((∃
         e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
       (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
         (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
           ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
     ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
             ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))) ∧
       low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok none) ∧
   low.x86_64.cpu.HaveAvx2.check_edwards25519 = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness OprfRistretto.server_derive using witness.oprf.ristrettoServerDerive

/-- info: 'rind.x86_64.OprfRistretto.server_derive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec,
 bignum_cmp_lt_spec,
 bignum_eq_spec,
 bignum_invsqrt_p25519_alt_spec,
 bignum_invsqrt_p25519_spec,
 bignum_madd_n25519_alt_spec,
 bignum_madd_n25519_spec,
 bignum_mod_n25519_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_mux_spec,
 bignum_neg_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 bignum_sub_p25519_spec,
 compress_avx_spec,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec,
 edwards25519_scalarmulbase_alt_spec,
 edwards25519_scalarmulbase_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms OprfRistretto.server_derive

/-- info: rind.x86_64.witness.oprf.ristrettoServerBlindEvaluate witnesses rind.x86_64.OprfRistretto.server_blind_evaluate; outside facts: [(((∃
         e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
       (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
         (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
           ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
     ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
             ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))) ∧
       low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok none) ∧
   low.x86_64.cpu.HaveAvx2.check_edwards25519 = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness OprfRistretto.server_blind_evaluate using witness.oprf.ristrettoServerBlindEvaluate

/-- info: 'rind.x86_64.OprfRistretto.server_blind_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec,
 bignum_cmp_lt_spec,
 bignum_eq_spec,
 bignum_invsqrt_p25519_alt_spec,
 bignum_invsqrt_p25519_spec,
 bignum_madd_n25519_alt_spec,
 bignum_madd_n25519_spec,
 bignum_mod_n25519_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_mux_spec,
 bignum_neg_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 bignum_sub_p25519_spec,
 compress_avx_spec,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec,
 edwards25519_scalarmulbase_alt_spec,
 edwards25519_scalarmulbase_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms OprfRistretto.server_blind_evaluate

/-- info: rind.x86_64.witness.oprf.ristrettoServerEvaluate witnesses rind.x86_64.OprfRistretto.server_evaluate; outside facts: [(((∃
         e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
       (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
         (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
           ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
     ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
             ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))) ∧
       low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok none) ∧
   low.x86_64.cpu.HaveAvx2.check_edwards25519 = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness OprfRistretto.server_evaluate using witness.oprf.ristrettoServerEvaluate

/-- info: 'rind.x86_64.OprfRistretto.server_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec,
 bignum_cmp_lt_spec,
 bignum_eq_spec,
 bignum_invsqrt_p25519_alt_spec,
 bignum_invsqrt_p25519_spec,
 bignum_madd_n25519_alt_spec,
 bignum_madd_n25519_spec,
 bignum_mod_n25519_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_mux_spec,
 bignum_neg_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 bignum_sub_p25519_spec,
 compress_avx_spec,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec,
 edwards25519_scalarmulbase_alt_spec,
 edwards25519_scalarmulbase_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms OprfRistretto.server_evaluate

/-- info: 'rind.x86_64.OprfRistretto.blind_finalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec,
 bignum_cmp_lt_spec,
 bignum_eq_spec,
 bignum_invsqrt_p25519_alt_spec,
 bignum_invsqrt_p25519_spec,
 bignum_madd_n25519_alt_spec,
 bignum_madd_n25519_spec,
 bignum_mod_n25519_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_mux_spec,
 bignum_neg_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 bignum_sub_p25519_spec,
 compress_avx_spec,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec,
 edwards25519_scalarmulbase_alt_spec,
 edwards25519_scalarmulbase_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms OprfRistretto.blind_finalize

/-- info: 'rind.x86_64.OprfRistretto.blind_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec,
 bignum_cmp_lt_spec,
 bignum_eq_spec,
 bignum_invsqrt_p25519_alt_spec,
 bignum_invsqrt_p25519_spec,
 bignum_madd_n25519_alt_spec,
 bignum_madd_n25519_spec,
 bignum_mod_n25519_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_mux_spec,
 bignum_neg_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 bignum_sub_p25519_spec,
 compress_avx_spec,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec,
 edwards25519_scalarmulbase_alt_spec,
 edwards25519_scalarmulbase_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms OprfRistretto.blind_new

/-- info: rind.x86_64.witness.oprf.ristrettoVoprfServerDerive witnesses rind.x86_64.OprfRistretto.voprf_server_derive; outside facts: [(((∃
         e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
       (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
         (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
           ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
     ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
             ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))) ∧
       low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok none) ∧
   low.x86_64.cpu.HaveAvx2.check_edwards25519 = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness OprfRistretto.voprf_server_derive using witness.oprf.ristrettoVoprfServerDerive

/-- info: 'rind.x86_64.OprfRistretto.voprf_server_derive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec,
 bignum_cmp_lt_spec,
 bignum_eq_spec,
 bignum_invsqrt_p25519_alt_spec,
 bignum_invsqrt_p25519_spec,
 bignum_madd_n25519_alt_spec,
 bignum_madd_n25519_spec,
 bignum_mod_n25519_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_mux_spec,
 bignum_neg_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 bignum_sub_p25519_spec,
 compress_avx_spec,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec,
 edwards25519_scalarmulbase_alt_spec,
 edwards25519_scalarmulbase_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms OprfRistretto.voprf_server_derive

/-- info: 'rind.x86_64.OprfRistretto.voprf_server_blind_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec,
 bignum_cmp_lt_spec,
 bignum_eq_spec,
 bignum_invsqrt_p25519_alt_spec,
 bignum_invsqrt_p25519_spec,
 bignum_madd_n25519_alt_spec,
 bignum_madd_n25519_spec,
 bignum_mod_n25519_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_mux_spec,
 bignum_neg_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 bignum_sub_p25519_spec,
 compress_avx_spec,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec,
 edwards25519_scalarmulbase_alt_spec,
 edwards25519_scalarmulbase_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms OprfRistretto.voprf_server_blind_evaluate

/-- info: 'rind.x86_64.OprfRistretto.voprf_server_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec,
 bignum_cmp_lt_spec,
 bignum_eq_spec,
 bignum_invsqrt_p25519_alt_spec,
 bignum_invsqrt_p25519_spec,
 bignum_madd_n25519_alt_spec,
 bignum_madd_n25519_spec,
 bignum_mod_n25519_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_mux_spec,
 bignum_neg_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 bignum_sub_p25519_spec,
 compress_avx_spec,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec,
 edwards25519_scalarmulbase_alt_spec,
 edwards25519_scalarmulbase_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms OprfRistretto.voprf_server_evaluate

/-- info: rind.x86_64.witness.oprf.ristrettoPublicKeyNew witnesses rind.x86_64.OprfRistretto.public_key_new; outside facts: [(((∃
         e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
       (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
         (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
           ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
     ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
             ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))) ∧
       low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok none) ∧
   low.x86_64.cpu.HaveAvx2.check_edwards25519 = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness OprfRistretto.public_key_new using witness.oprf.ristrettoPublicKeyNew

/-- info: 'rind.x86_64.OprfRistretto.public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec,
 bignum_cmp_lt_spec,
 bignum_eq_spec,
 bignum_invsqrt_p25519_alt_spec,
 bignum_invsqrt_p25519_spec,
 bignum_madd_n25519_alt_spec,
 bignum_madd_n25519_spec,
 bignum_mod_n25519_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_mux_spec,
 bignum_neg_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 bignum_sub_p25519_spec,
 compress_avx_spec,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec,
 edwards25519_scalarmulbase_alt_spec,
 edwards25519_scalarmulbase_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms OprfRistretto.public_key_new

/-- info: 'rind.x86_64.OprfRistretto.voprf_blind_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec,
 bignum_cmp_lt_spec,
 bignum_eq_spec,
 bignum_invsqrt_p25519_alt_spec,
 bignum_invsqrt_p25519_spec,
 bignum_madd_n25519_alt_spec,
 bignum_madd_n25519_spec,
 bignum_mod_n25519_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_mux_spec,
 bignum_neg_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 bignum_sub_p25519_spec,
 compress_avx_spec,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec,
 edwards25519_scalarmulbase_alt_spec,
 edwards25519_scalarmulbase_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms OprfRistretto.voprf_blind_new

/-- info: 'rind.x86_64.OprfRistretto.voprf_blind_finalize_batch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec,
 bignum_cmp_lt_spec,
 bignum_eq_spec,
 bignum_invsqrt_p25519_alt_spec,
 bignum_invsqrt_p25519_spec,
 bignum_madd_n25519_alt_spec,
 bignum_madd_n25519_spec,
 bignum_mod_n25519_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_mux_spec,
 bignum_neg_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 bignum_sub_p25519_spec,
 compress_avx_spec,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec,
 edwards25519_scalarmulbase_alt_spec,
 edwards25519_scalarmulbase_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms OprfRistretto.voprf_blind_finalize_batch

/-- info: 'rind.x86_64.OprfRistretto.voprf_blind_finalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec,
 bignum_cmp_lt_spec,
 bignum_eq_spec,
 bignum_invsqrt_p25519_alt_spec,
 bignum_invsqrt_p25519_spec,
 bignum_madd_n25519_alt_spec,
 bignum_madd_n25519_spec,
 bignum_mod_n25519_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_mux_spec,
 bignum_neg_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 bignum_sub_p25519_spec,
 compress_avx_spec,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec,
 edwards25519_scalarmulbase_alt_spec,
 edwards25519_scalarmulbase_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms OprfRistretto.voprf_blind_finalize

/-- info: rind.x86_64.witness.oprf.p384ServerDerive witnesses rind.x86_64.OprfP384.server_derive; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness OprfP384.server_derive using witness.oprf.p384ServerDerive

/-- info: 'rind.x86_64.OprfP384.server_derive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec,
 bignum_demont_p384_alt_spec,
 bignum_demont_p384_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p384_spec,
 bignum_mod_n384_spec,
 bignum_modadd_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_montmul_p384_alt_spec,
 bignum_montmul_p384_spec,
 bignum_montmul_spec,
 bignum_montsqr_p384_alt_spec,
 bignum_montsqr_p384_spec,
 bignum_mux_spec,
 bignum_neg_p384_spec,
 bignum_tomont_p384_alt_spec,
 bignum_tomont_p384_spec,
 compress_avx_spec,
 p384_montjadd_alt_spec,
 p384_montjadd_spec,
 p384_montjdouble_alt_spec,
 p384_montjdouble_spec,
 p384_montjmixadd_alt_spec,
 p384_montjmixadd_spec,
 p384_montjscalarmul_alt_spec,
 p384_montjscalarmul_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms OprfP384.server_derive

/-- info: rind.x86_64.witness.oprf.p384ServerBlindEvaluate witnesses rind.x86_64.OprfP384.server_blind_evaluate; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness OprfP384.server_blind_evaluate using witness.oprf.p384ServerBlindEvaluate

/-- info: 'rind.x86_64.OprfP384.server_blind_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec,
 bignum_demont_p384_alt_spec,
 bignum_demont_p384_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p384_spec,
 bignum_mod_n384_spec,
 bignum_modadd_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_montmul_p384_alt_spec,
 bignum_montmul_p384_spec,
 bignum_montmul_spec,
 bignum_montsqr_p384_alt_spec,
 bignum_montsqr_p384_spec,
 bignum_mux_spec,
 bignum_neg_p384_spec,
 bignum_tomont_p384_alt_spec,
 bignum_tomont_p384_spec,
 compress_avx_spec,
 p384_montjadd_alt_spec,
 p384_montjadd_spec,
 p384_montjdouble_alt_spec,
 p384_montjdouble_spec,
 p384_montjmixadd_alt_spec,
 p384_montjmixadd_spec,
 p384_montjscalarmul_alt_spec,
 p384_montjscalarmul_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms OprfP384.server_blind_evaluate

/-- info: rind.x86_64.witness.oprf.p384ServerEvaluate witnesses rind.x86_64.OprfP384.server_evaluate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness OprfP384.server_evaluate using witness.oprf.p384ServerEvaluate

/-- info: 'rind.x86_64.OprfP384.server_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec,
 bignum_demont_p384_alt_spec,
 bignum_demont_p384_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p384_spec,
 bignum_mod_n384_spec,
 bignum_modadd_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_montmul_p384_alt_spec,
 bignum_montmul_p384_spec,
 bignum_montmul_spec,
 bignum_montsqr_p384_alt_spec,
 bignum_montsqr_p384_spec,
 bignum_mux_spec,
 bignum_neg_p384_spec,
 bignum_tomont_p384_alt_spec,
 bignum_tomont_p384_spec,
 compress_avx_spec,
 p384_montjadd_alt_spec,
 p384_montjadd_spec,
 p384_montjdouble_alt_spec,
 p384_montjdouble_spec,
 p384_montjmixadd_alt_spec,
 p384_montjmixadd_spec,
 p384_montjscalarmul_alt_spec,
 p384_montjscalarmul_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms OprfP384.server_evaluate

/-- info: 'rind.x86_64.OprfP384.blind_finalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec,
 bignum_demont_p384_alt_spec,
 bignum_demont_p384_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p384_spec,
 bignum_mod_n384_spec,
 bignum_modadd_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_montmul_p384_alt_spec,
 bignum_montmul_p384_spec,
 bignum_montmul_spec,
 bignum_montsqr_p384_alt_spec,
 bignum_montsqr_p384_spec,
 bignum_mux_spec,
 bignum_neg_p384_spec,
 bignum_tomont_p384_alt_spec,
 bignum_tomont_p384_spec,
 compress_avx_spec,
 p384_montjadd_alt_spec,
 p384_montjadd_spec,
 p384_montjdouble_alt_spec,
 p384_montjdouble_spec,
 p384_montjmixadd_alt_spec,
 p384_montjmixadd_spec,
 p384_montjscalarmul_alt_spec,
 p384_montjscalarmul_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms OprfP384.blind_finalize

/-- info: 'rind.x86_64.OprfP384.blind_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec,
 bignum_demont_p384_alt_spec,
 bignum_demont_p384_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p384_spec,
 bignum_mod_n384_spec,
 bignum_modadd_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_montmul_p384_alt_spec,
 bignum_montmul_p384_spec,
 bignum_montmul_spec,
 bignum_montsqr_p384_alt_spec,
 bignum_montsqr_p384_spec,
 bignum_mux_spec,
 bignum_neg_p384_spec,
 bignum_tomont_p384_alt_spec,
 bignum_tomont_p384_spec,
 compress_avx_spec,
 p384_montjadd_alt_spec,
 p384_montjadd_spec,
 p384_montjdouble_alt_spec,
 p384_montjdouble_spec,
 p384_montjmixadd_alt_spec,
 p384_montjmixadd_spec,
 p384_montjscalarmul_alt_spec,
 p384_montjscalarmul_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms OprfP384.blind_new

/-- info: rind.x86_64.witness.oprf.p384VoprfServerDerive witnesses rind.x86_64.OprfP384.voprf_server_derive; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness OprfP384.voprf_server_derive using witness.oprf.p384VoprfServerDerive

/-- info: 'rind.x86_64.OprfP384.voprf_server_derive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec,
 bignum_demont_p384_alt_spec,
 bignum_demont_p384_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p384_spec,
 bignum_mod_n384_spec,
 bignum_modadd_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_montmul_p384_alt_spec,
 bignum_montmul_p384_spec,
 bignum_montmul_spec,
 bignum_montsqr_p384_alt_spec,
 bignum_montsqr_p384_spec,
 bignum_mux_spec,
 bignum_neg_p384_spec,
 bignum_tomont_p384_alt_spec,
 bignum_tomont_p384_spec,
 compress_avx_spec,
 p384_montjadd_alt_spec,
 p384_montjadd_spec,
 p384_montjdouble_alt_spec,
 p384_montjdouble_spec,
 p384_montjmixadd_alt_spec,
 p384_montjmixadd_spec,
 p384_montjscalarmul_alt_spec,
 p384_montjscalarmul_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms OprfP384.voprf_server_derive

/-- info: 'rind.x86_64.OprfP384.voprf_server_blind_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec,
 bignum_demont_p384_alt_spec,
 bignum_demont_p384_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p384_spec,
 bignum_mod_n384_spec,
 bignum_modadd_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_montmul_p384_alt_spec,
 bignum_montmul_p384_spec,
 bignum_montmul_spec,
 bignum_montsqr_p384_alt_spec,
 bignum_montsqr_p384_spec,
 bignum_mux_spec,
 bignum_neg_p384_spec,
 bignum_tomont_p384_alt_spec,
 bignum_tomont_p384_spec,
 compress_avx_spec,
 p384_montjadd_alt_spec,
 p384_montjadd_spec,
 p384_montjdouble_alt_spec,
 p384_montjdouble_spec,
 p384_montjmixadd_alt_spec,
 p384_montjmixadd_spec,
 p384_montjscalarmul_alt_spec,
 p384_montjscalarmul_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms OprfP384.voprf_server_blind_evaluate

/-- info: rind.x86_64.witness.oprf.p384VoprfServerEvaluate witnesses rind.x86_64.OprfP384.voprf_server_evaluate; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness OprfP384.voprf_server_evaluate using witness.oprf.p384VoprfServerEvaluate

/-- info: 'rind.x86_64.OprfP384.voprf_server_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec,
 bignum_demont_p384_alt_spec,
 bignum_demont_p384_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p384_spec,
 bignum_mod_n384_spec,
 bignum_modadd_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_montmul_p384_alt_spec,
 bignum_montmul_p384_spec,
 bignum_montmul_spec,
 bignum_montsqr_p384_alt_spec,
 bignum_montsqr_p384_spec,
 bignum_mux_spec,
 bignum_neg_p384_spec,
 bignum_tomont_p384_alt_spec,
 bignum_tomont_p384_spec,
 compress_avx_spec,
 p384_montjadd_alt_spec,
 p384_montjadd_spec,
 p384_montjdouble_alt_spec,
 p384_montjdouble_spec,
 p384_montjmixadd_alt_spec,
 p384_montjmixadd_spec,
 p384_montjscalarmul_alt_spec,
 p384_montjscalarmul_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms OprfP384.voprf_server_evaluate

/-- info: rind.x86_64.witness.oprf.p384PublicKeyNew witnesses rind.x86_64.OprfP384.public_key_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness OprfP384.public_key_new using witness.oprf.p384PublicKeyNew

/-- info: 'rind.x86_64.OprfP384.public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec,
 bignum_demont_p384_alt_spec,
 bignum_demont_p384_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p384_spec,
 bignum_mod_n384_spec,
 bignum_modadd_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_montmul_p384_alt_spec,
 bignum_montmul_p384_spec,
 bignum_montmul_spec,
 bignum_montsqr_p384_alt_spec,
 bignum_montsqr_p384_spec,
 bignum_mux_spec,
 bignum_neg_p384_spec,
 bignum_tomont_p384_alt_spec,
 bignum_tomont_p384_spec,
 compress_avx_spec,
 p384_montjadd_alt_spec,
 p384_montjadd_spec,
 p384_montjdouble_alt_spec,
 p384_montjdouble_spec,
 p384_montjmixadd_alt_spec,
 p384_montjmixadd_spec,
 p384_montjscalarmul_alt_spec,
 p384_montjscalarmul_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms OprfP384.public_key_new

/-- info: 'rind.x86_64.OprfP384.voprf_blind_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec,
 bignum_demont_p384_alt_spec,
 bignum_demont_p384_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p384_spec,
 bignum_mod_n384_spec,
 bignum_modadd_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_montmul_p384_alt_spec,
 bignum_montmul_p384_spec,
 bignum_montmul_spec,
 bignum_montsqr_p384_alt_spec,
 bignum_montsqr_p384_spec,
 bignum_mux_spec,
 bignum_neg_p384_spec,
 bignum_tomont_p384_alt_spec,
 bignum_tomont_p384_spec,
 compress_avx_spec,
 p384_montjadd_alt_spec,
 p384_montjadd_spec,
 p384_montjdouble_alt_spec,
 p384_montjdouble_spec,
 p384_montjmixadd_alt_spec,
 p384_montjmixadd_spec,
 p384_montjscalarmul_alt_spec,
 p384_montjscalarmul_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms OprfP384.voprf_blind_new

/-- info: 'rind.x86_64.OprfP384.voprf_blind_finalize_batch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec,
 bignum_demont_p384_alt_spec,
 bignum_demont_p384_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p384_spec,
 bignum_mod_n384_spec,
 bignum_modadd_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_montmul_p384_alt_spec,
 bignum_montmul_p384_spec,
 bignum_montmul_spec,
 bignum_montsqr_p384_alt_spec,
 bignum_montsqr_p384_spec,
 bignum_mux_spec,
 bignum_neg_p384_spec,
 bignum_tomont_p384_alt_spec,
 bignum_tomont_p384_spec,
 compress_avx_spec,
 p384_montjadd_alt_spec,
 p384_montjadd_spec,
 p384_montjdouble_alt_spec,
 p384_montjdouble_spec,
 p384_montjmixadd_alt_spec,
 p384_montjmixadd_spec,
 p384_montjscalarmul_alt_spec,
 p384_montjscalarmul_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms OprfP384.voprf_blind_finalize_batch

/-- info: 'rind.x86_64.OprfP384.voprf_blind_finalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec,
 bignum_demont_p384_alt_spec,
 bignum_demont_p384_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p384_spec,
 bignum_mod_n384_spec,
 bignum_modadd_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_montmul_p384_alt_spec,
 bignum_montmul_p384_spec,
 bignum_montmul_spec,
 bignum_montsqr_p384_alt_spec,
 bignum_montsqr_p384_spec,
 bignum_mux_spec,
 bignum_neg_p384_spec,
 bignum_tomont_p384_alt_spec,
 bignum_tomont_p384_spec,
 compress_avx_spec,
 p384_montjadd_alt_spec,
 p384_montjadd_spec,
 p384_montjdouble_alt_spec,
 p384_montjdouble_spec,
 p384_montjmixadd_alt_spec,
 p384_montjmixadd_spec,
 p384_montjscalarmul_alt_spec,
 p384_montjscalarmul_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms OprfP384.voprf_blind_finalize

/-- info: rind.x86_64.witness.oprf.p256ServerDerive witnesses rind.x86_64.OprfP256.server_derive; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t)] -/
#guard_msgs in
#check_witness OprfP256.server_derive using witness.oprf.p256ServerDerive

/-- info: 'rind.x86_64.OprfP256.server_derive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p256_spec,
 bignum_mod_n256_spec,
 bignum_modadd_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec,
 bignum_montmul_spec,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 finish_padded_spec,
 p256_montjadd_alt_spec,
 p256_montjadd_spec,
 p256_montjdouble_alt_spec,
 p256_montjdouble_spec,
 p256_montjmixadd_alt_spec,
 p256_montjmixadd_spec,
 p256_point_add_affine_spec,
 p256_scalarmul_alt_spec,
 p256_scalarmul_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec] -/
#guard_msgs in
#print axioms OprfP256.server_derive

/-- info: rind.x86_64.witness.oprf.p256ServerBlindEvaluate witnesses rind.x86_64.OprfP256.server_blind_evaluate; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t)] -/
#guard_msgs in
#check_witness OprfP256.server_blind_evaluate using witness.oprf.p256ServerBlindEvaluate

/-- info: 'rind.x86_64.OprfP256.server_blind_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p256_spec,
 bignum_mod_n256_spec,
 bignum_modadd_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec,
 bignum_montmul_spec,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 finish_padded_spec,
 p256_montjadd_alt_spec,
 p256_montjadd_spec,
 p256_montjdouble_alt_spec,
 p256_montjdouble_spec,
 p256_montjmixadd_alt_spec,
 p256_montjmixadd_spec,
 p256_point_add_affine_spec,
 p256_scalarmul_alt_spec,
 p256_scalarmul_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec] -/
#guard_msgs in
#print axioms OprfP256.server_blind_evaluate

/-- info: rind.x86_64.witness.oprf.p256ServerEvaluate witnesses rind.x86_64.OprfP256.server_evaluate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t)] -/
#guard_msgs in
#check_witness OprfP256.server_evaluate using witness.oprf.p256ServerEvaluate

/-- info: 'rind.x86_64.OprfP256.server_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p256_spec,
 bignum_mod_n256_spec,
 bignum_modadd_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec,
 bignum_montmul_spec,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 finish_padded_spec,
 p256_montjadd_alt_spec,
 p256_montjadd_spec,
 p256_montjdouble_alt_spec,
 p256_montjdouble_spec,
 p256_montjmixadd_alt_spec,
 p256_montjmixadd_spec,
 p256_point_add_affine_spec,
 p256_scalarmul_alt_spec,
 p256_scalarmul_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec] -/
#guard_msgs in
#print axioms OprfP256.server_evaluate

/-- info: 'rind.x86_64.OprfP256.blind_finalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p256_spec,
 bignum_mod_n256_spec,
 bignum_modadd_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec,
 bignum_montmul_spec,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 finish_padded_spec,
 p256_montjadd_alt_spec,
 p256_montjadd_spec,
 p256_montjdouble_alt_spec,
 p256_montjdouble_spec,
 p256_montjmixadd_alt_spec,
 p256_montjmixadd_spec,
 p256_point_add_affine_spec,
 p256_scalarmul_alt_spec,
 p256_scalarmul_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms OprfP256.blind_finalize

/-- info: 'rind.x86_64.OprfP256.blind_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p256_spec,
 bignum_mod_n256_spec,
 bignum_modadd_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec,
 bignum_montmul_spec,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 finish_padded_spec,
 p256_montjadd_alt_spec,
 p256_montjadd_spec,
 p256_montjdouble_alt_spec,
 p256_montjdouble_spec,
 p256_montjmixadd_alt_spec,
 p256_montjmixadd_spec,
 p256_point_add_affine_spec,
 p256_scalarmul_alt_spec,
 p256_scalarmul_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms OprfP256.blind_new

/-- info: rind.x86_64.witness.oprf.p256VoprfServerDerive witnesses rind.x86_64.OprfP256.voprf_server_derive; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t)] -/
#guard_msgs in
#check_witness OprfP256.voprf_server_derive using witness.oprf.p256VoprfServerDerive

/-- info: 'rind.x86_64.OprfP256.voprf_server_derive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p256_spec,
 bignum_mod_n256_spec,
 bignum_modadd_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec,
 bignum_montmul_spec,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 finish_padded_spec,
 p256_montjadd_alt_spec,
 p256_montjadd_spec,
 p256_montjdouble_alt_spec,
 p256_montjdouble_spec,
 p256_montjmixadd_alt_spec,
 p256_montjmixadd_spec,
 p256_point_add_affine_spec,
 p256_scalarmul_alt_spec,
 p256_scalarmul_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec] -/
#guard_msgs in
#print axioms OprfP256.voprf_server_derive

/-- info: 'rind.x86_64.OprfP256.voprf_server_blind_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p256_spec,
 bignum_mod_n256_spec,
 bignum_modadd_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec,
 bignum_montmul_spec,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 finish_padded_spec,
 p256_montjadd_alt_spec,
 p256_montjadd_spec,
 p256_montjdouble_alt_spec,
 p256_montjdouble_spec,
 p256_montjmixadd_alt_spec,
 p256_montjmixadd_spec,
 p256_point_add_affine_spec,
 p256_scalarmul_alt_spec,
 p256_scalarmul_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms OprfP256.voprf_server_blind_evaluate

/-- info: rind.x86_64.witness.oprf.p256VoprfServerEvaluate witnesses rind.x86_64.OprfP256.voprf_server_evaluate; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t)] -/
#guard_msgs in
#check_witness OprfP256.voprf_server_evaluate using witness.oprf.p256VoprfServerEvaluate

/-- info: 'rind.x86_64.OprfP256.voprf_server_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p256_spec,
 bignum_mod_n256_spec,
 bignum_modadd_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec,
 bignum_montmul_spec,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 finish_padded_spec,
 p256_montjadd_alt_spec,
 p256_montjadd_spec,
 p256_montjdouble_alt_spec,
 p256_montjdouble_spec,
 p256_montjmixadd_alt_spec,
 p256_montjmixadd_spec,
 p256_point_add_affine_spec,
 p256_scalarmul_alt_spec,
 p256_scalarmul_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec] -/
#guard_msgs in
#print axioms OprfP256.voprf_server_evaluate

/-- info: rind.x86_64.witness.oprf.p256PublicKeyNew witnesses rind.x86_64.OprfP256.public_key_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t)] -/
#guard_msgs in
#check_witness OprfP256.public_key_new using witness.oprf.p256PublicKeyNew

/-- info: 'rind.x86_64.OprfP256.public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p256_spec,
 bignum_mod_n256_spec,
 bignum_modadd_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec,
 bignum_montmul_spec,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 finish_padded_spec,
 p256_montjadd_alt_spec,
 p256_montjadd_spec,
 p256_montjdouble_alt_spec,
 p256_montjdouble_spec,
 p256_montjmixadd_alt_spec,
 p256_montjmixadd_spec,
 p256_point_add_affine_spec,
 p256_scalarmul_alt_spec,
 p256_scalarmul_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec] -/
#guard_msgs in
#print axioms OprfP256.public_key_new

/-- info: 'rind.x86_64.OprfP256.voprf_blind_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p256_spec,
 bignum_mod_n256_spec,
 bignum_modadd_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec,
 bignum_montmul_spec,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 finish_padded_spec,
 p256_montjadd_alt_spec,
 p256_montjadd_spec,
 p256_montjdouble_alt_spec,
 p256_montjdouble_spec,
 p256_montjmixadd_alt_spec,
 p256_montjmixadd_spec,
 p256_point_add_affine_spec,
 p256_scalarmul_alt_spec,
 p256_scalarmul_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms OprfP256.voprf_blind_new

/-- info: 'rind.x86_64.OprfP256.voprf_blind_finalize_batch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p256_spec,
 bignum_mod_n256_spec,
 bignum_modadd_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec,
 bignum_montmul_spec,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 finish_padded_spec,
 p256_montjadd_alt_spec,
 p256_montjadd_spec,
 p256_montjdouble_alt_spec,
 p256_montjdouble_spec,
 p256_montjmixadd_alt_spec,
 p256_montjmixadd_spec,
 p256_point_add_affine_spec,
 p256_scalarmul_alt_spec,
 p256_scalarmul_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms OprfP256.voprf_blind_finalize_batch

/-- info: 'rind.x86_64.OprfP256.voprf_blind_finalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p256_spec,
 bignum_mod_n256_spec,
 bignum_modadd_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec,
 bignum_montmul_spec,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 finish_padded_spec,
 p256_montjadd_alt_spec,
 p256_montjadd_spec,
 p256_montjdouble_alt_spec,
 p256_montjdouble_spec,
 p256_montjmixadd_alt_spec,
 p256_montjmixadd_spec,
 p256_point_add_affine_spec,
 p256_scalarmul_alt_spec,
 p256_scalarmul_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms OprfP256.voprf_blind_finalize

/-- info: rind.x86_64.witness.frostP256.dealWith witnesses rind.x86_64.FrostP256.deal_with; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t)] -/
#guard_msgs in
#check_witness FrostP256.deal_with using witness.frostP256.dealWith

/-- info: 'rind.x86_64.FrostP256.deal_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p256_spec,
 bignum_mod_n256_spec,
 bignum_modadd_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec,
 bignum_montmul_spec,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 finish_padded_spec,
 p256_montjadd_alt_spec,
 p256_montjadd_spec,
 p256_montjdouble_alt_spec,
 p256_montjdouble_spec,
 p256_montjmixadd_alt_spec,
 p256_montjmixadd_spec,
 p256_point_add_affine_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec] -/
#guard_msgs in
#print axioms FrostP256.deal_with

/-- info: rind.x86_64.witness.frostP256.commitWith witnesses rind.x86_64.FrostP256.commit_with; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t)] -/
#guard_msgs in
#check_witness FrostP256.commit_with using witness.frostP256.commitWith

/-- info: 'rind.x86_64.FrostP256.commit_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p256_spec,
 bignum_mod_n256_spec,
 bignum_modadd_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec,
 bignum_montmul_spec,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 finish_padded_spec,
 p256_montjadd_alt_spec,
 p256_montjadd_spec,
 p256_montjdouble_alt_spec,
 p256_montjdouble_spec,
 p256_montjmixadd_alt_spec,
 p256_montjmixadd_spec,
 p256_point_add_affine_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec] -/
#guard_msgs in
#print axioms FrostP256.commit_with

/-- info: rind.x86_64.witness.frostP256.packageNew witnesses rind.x86_64.FrostP256.package_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t)] -/
#guard_msgs in
#check_witness FrostP256.package_new using witness.frostP256.packageNew

/-- info: 'rind.x86_64.FrostP256.package_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p256_spec,
 bignum_mod_n256_spec,
 bignum_modadd_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec,
 bignum_montmul_spec,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 finish_padded_spec,
 p256_montjadd_alt_spec,
 p256_montjadd_spec,
 p256_montjdouble_alt_spec,
 p256_montjdouble_spec,
 p256_montjmixadd_alt_spec,
 p256_montjmixadd_spec,
 p256_point_add_affine_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec] -/
#guard_msgs in
#print axioms FrostP256.package_new

/-- info: rind.x86_64.witness.frostP256.sign witnesses rind.x86_64.FrostP256.sign; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness FrostP256.sign using witness.frostP256.sign

/-- info: 'rind.x86_64.FrostP256.sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p256_spec,
 bignum_mod_n256_spec,
 bignum_modadd_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec,
 bignum_montmul_spec,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 finish_padded_spec,
 p256_montjadd_alt_spec,
 p256_montjadd_spec,
 p256_montjdouble_alt_spec,
 p256_montjdouble_spec,
 p256_montjmixadd_alt_spec,
 p256_montjmixadd_spec,
 p256_point_add_affine_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec] -/
#guard_msgs in
#print axioms FrostP256.sign

/-- info: rind.x86_64.witness.frostP256.verifyShare witnesses rind.x86_64.FrostP256.verify_share; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t)] -/
#guard_msgs in
#check_witness FrostP256.verify_share using witness.frostP256.verifyShare

/-- info: 'rind.x86_64.FrostP256.verify_share' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p256_spec,
 bignum_mod_n256_spec,
 bignum_modadd_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec,
 bignum_montmul_spec,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 finish_padded_spec,
 p256_montjadd_alt_spec,
 p256_montjadd_spec,
 p256_montjdouble_alt_spec,
 p256_montjdouble_spec,
 p256_montjmixadd_alt_spec,
 p256_montjmixadd_spec,
 p256_point_add_affine_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec] -/
#guard_msgs in
#print axioms FrostP256.verify_share

/-- info: rind.x86_64.witness.frostP256.aggregate witnesses rind.x86_64.FrostP256.aggregate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t)] -/
#guard_msgs in
#check_witness FrostP256.aggregate using witness.frostP256.aggregate

/-- info: 'rind.x86_64.FrostP256.aggregate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p256_spec,
 bignum_mod_n256_spec,
 bignum_modadd_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec,
 bignum_montmul_spec,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 finish_padded_spec,
 p256_montjadd_alt_spec,
 p256_montjadd_spec,
 p256_montjdouble_alt_spec,
 p256_montjdouble_spec,
 p256_montjmixadd_alt_spec,
 p256_montjmixadd_spec,
 p256_point_add_affine_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec] -/
#guard_msgs in
#print axioms FrostP256.aggregate

/-- info: rind.x86_64.witness.frostP256.verify witnesses rind.x86_64.FrostP256.verify; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t)] -/
#guard_msgs in
#check_witness FrostP256.verify using witness.frostP256.verify

/-- info: 'rind.x86_64.FrostP256.verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p256_spec,
 bignum_mod_n256_spec,
 bignum_modadd_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec,
 bignum_montmul_spec,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 finish_padded_spec,
 p256_montjadd_alt_spec,
 p256_montjadd_spec,
 p256_montjdouble_alt_spec,
 p256_montjdouble_spec,
 p256_montjmixadd_alt_spec,
 p256_montjmixadd_spec,
 p256_point_add_affine_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec] -/
#guard_msgs in
#print axioms FrostP256.verify

/-- info: rind.x86_64.witness.frostP256.publicKeyNew witnesses rind.x86_64.FrostP256.public_key_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t)] -/
#guard_msgs in
#check_witness FrostP256.public_key_new using witness.frostP256.publicKeyNew

/-- info: 'rind.x86_64.FrostP256.public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p256_spec,
 bignum_mod_n256_spec,
 bignum_modadd_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec,
 bignum_montmul_spec,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 finish_padded_spec,
 p256_montjadd_alt_spec,
 p256_montjadd_spec,
 p256_montjdouble_alt_spec,
 p256_montjdouble_spec,
 p256_montjmixadd_alt_spec,
 p256_montjmixadd_spec,
 p256_point_add_affine_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec] -/
#guard_msgs in
#print axioms FrostP256.public_key_new

/-- info: rind.x86_64.witness.frostP256.vssNew witnesses rind.x86_64.FrostP256.vss_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t)] -/
#guard_msgs in
#check_witness FrostP256.vss_new using witness.frostP256.vssNew

/-- info: 'rind.x86_64.FrostP256.vss_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p256_spec,
 bignum_mod_n256_spec,
 bignum_modadd_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec,
 bignum_montmul_spec,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 finish_padded_spec,
 p256_montjadd_alt_spec,
 p256_montjadd_spec,
 p256_montjdouble_alt_spec,
 p256_montjdouble_spec,
 p256_montjmixadd_alt_spec,
 p256_montjmixadd_spec,
 p256_point_add_affine_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec] -/
#guard_msgs in
#print axioms FrostP256.vss_new

/-- info: rind.x86_64.witness.frostP256.fromScalar witnesses rind.x86_64.FrostP256.from_scalar; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t)] -/
#guard_msgs in
#check_witness FrostP256.from_scalar using witness.frostP256.fromScalar

/-- info: 'rind.x86_64.FrostP256.from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p256_spec,
 bignum_mod_n256_spec,
 bignum_modadd_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec,
 bignum_montmul_spec,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 finish_padded_spec,
 p256_montjadd_alt_spec,
 p256_montjadd_spec,
 p256_montjdouble_alt_spec,
 p256_montjdouble_spec,
 p256_montjmixadd_alt_spec,
 p256_montjmixadd_spec,
 p256_point_add_affine_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec] -/
#guard_msgs in
#print axioms FrostP256.from_scalar

/-- info: rind.x86_64.witness.frostEdwards.ristrettoDealWith witnesses rind.x86_64.FrostRistretto.deal_with; outside facts: [((∃
       e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
       (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
         ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
   ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
       low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
         ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
           ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))) ∧
     low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness FrostRistretto.deal_with using witness.frostEdwards.ristrettoDealWith

/-- info: 'rind.x86_64.FrostRistretto.deal_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec,
 bignum_cmp_lt_spec,
 bignum_eq_spec,
 bignum_invsqrt_p25519_alt_spec,
 bignum_invsqrt_p25519_spec,
 bignum_madd_n25519_alt_spec,
 bignum_madd_n25519_spec,
 bignum_mod_n25519_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_mux_spec,
 bignum_neg_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 bignum_sub_p25519_spec,
 compress_avx_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec,
 edwards25519_scalarmulbase_alt_spec,
 edwards25519_scalarmulbase_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms FrostRistretto.deal_with

/-- info: rind.x86_64.witness.frostEdwards.ristrettoCommitWith witnesses rind.x86_64.FrostRistretto.commit_with; outside facts: [((∃
       e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
       (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
         ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
   ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
       low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
         ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
           ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))) ∧
     low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness FrostRistretto.commit_with using witness.frostEdwards.ristrettoCommitWith

/-- info: 'rind.x86_64.FrostRistretto.commit_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec,
 bignum_cmp_lt_spec,
 bignum_eq_spec,
 bignum_invsqrt_p25519_alt_spec,
 bignum_invsqrt_p25519_spec,
 bignum_madd_n25519_alt_spec,
 bignum_madd_n25519_spec,
 bignum_mod_n25519_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_mux_spec,
 bignum_neg_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 bignum_sub_p25519_spec,
 compress_avx_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec,
 edwards25519_scalarmulbase_alt_spec,
 edwards25519_scalarmulbase_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms FrostRistretto.commit_with

/-- info: rind.x86_64.witness.frostEdwards.ristrettoPackageNew witnesses rind.x86_64.FrostRistretto.package_new; outside facts: [((∃
       e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
       (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
         ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
   ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
       low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
         ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
           ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))) ∧
     low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness FrostRistretto.package_new using witness.frostEdwards.ristrettoPackageNew

/-- info: 'rind.x86_64.FrostRistretto.package_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec,
 bignum_cmp_lt_spec,
 bignum_eq_spec,
 bignum_invsqrt_p25519_alt_spec,
 bignum_invsqrt_p25519_spec,
 bignum_madd_n25519_alt_spec,
 bignum_madd_n25519_spec,
 bignum_mod_n25519_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_mux_spec,
 bignum_neg_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 bignum_sub_p25519_spec,
 compress_avx_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec,
 edwards25519_scalarmulbase_alt_spec,
 edwards25519_scalarmulbase_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms FrostRistretto.package_new

/-- info: 'rind.x86_64.FrostRistretto.sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec,
 bignum_cmp_lt_spec,
 bignum_eq_spec,
 bignum_invsqrt_p25519_alt_spec,
 bignum_invsqrt_p25519_spec,
 bignum_madd_n25519_alt_spec,
 bignum_madd_n25519_spec,
 bignum_mod_n25519_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_mux_spec,
 bignum_neg_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 bignum_sub_p25519_spec,
 compress_avx_spec,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec,
 edwards25519_scalarmulbase_alt_spec,
 edwards25519_scalarmulbase_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms FrostRistretto.sign

/-- info: 'rind.x86_64.FrostRistretto.verify_share' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec,
 bignum_cmp_lt_spec,
 bignum_eq_spec,
 bignum_invsqrt_p25519_alt_spec,
 bignum_invsqrt_p25519_spec,
 bignum_madd_n25519_alt_spec,
 bignum_madd_n25519_spec,
 bignum_mod_n25519_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_mux_spec,
 bignum_neg_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 bignum_sub_p25519_spec,
 compress_avx_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec,
 edwards25519_scalarmulbase_alt_spec,
 edwards25519_scalarmulbase_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms FrostRistretto.verify_share

/-- info: 'rind.x86_64.FrostRistretto.aggregate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec,
 bignum_cmp_lt_spec,
 bignum_eq_spec,
 bignum_invsqrt_p25519_alt_spec,
 bignum_invsqrt_p25519_spec,
 bignum_madd_n25519_alt_spec,
 bignum_madd_n25519_spec,
 bignum_mod_n25519_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_mux_spec,
 bignum_neg_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 bignum_sub_p25519_spec,
 compress_avx_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec,
 edwards25519_scalarmulbase_alt_spec,
 edwards25519_scalarmulbase_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms FrostRistretto.aggregate

/-- info: rind.x86_64.witness.frostEdwards.ristrettoVerify witnesses rind.x86_64.FrostRistretto.verify; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
       (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
         ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
   ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
       low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
         ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
           ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))) ∧
     low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness FrostRistretto.verify using witness.frostEdwards.ristrettoVerify

/-- info: 'rind.x86_64.FrostRistretto.verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec,
 bignum_cmp_lt_spec,
 bignum_eq_spec,
 bignum_invsqrt_p25519_alt_spec,
 bignum_invsqrt_p25519_spec,
 bignum_madd_n25519_alt_spec,
 bignum_madd_n25519_spec,
 bignum_mod_n25519_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_mux_spec,
 bignum_neg_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 bignum_sub_p25519_spec,
 compress_avx_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec,
 edwards25519_scalarmulbase_alt_spec,
 edwards25519_scalarmulbase_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms FrostRistretto.verify

/-- info: rind.x86_64.witness.frostEdwards.ristrettoPublicKeyNew witnesses rind.x86_64.FrostRistretto.public_key_new; outside facts: [((∃
       e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
       (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
         ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
   ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
       low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
         ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
           ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))) ∧
     low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness FrostRistretto.public_key_new using witness.frostEdwards.ristrettoPublicKeyNew

/-- info: 'rind.x86_64.FrostRistretto.public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec,
 bignum_cmp_lt_spec,
 bignum_eq_spec,
 bignum_invsqrt_p25519_alt_spec,
 bignum_invsqrt_p25519_spec,
 bignum_madd_n25519_alt_spec,
 bignum_madd_n25519_spec,
 bignum_mod_n25519_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_mux_spec,
 bignum_neg_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 bignum_sub_p25519_spec,
 compress_avx_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec,
 edwards25519_scalarmulbase_alt_spec,
 edwards25519_scalarmulbase_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms FrostRistretto.public_key_new

/-- info: rind.x86_64.witness.frostEdwards.ristrettoVssNew witnesses rind.x86_64.FrostRistretto.vss_new; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
       (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
         ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
   ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
       low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
         ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
           ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))) ∧
     low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness FrostRistretto.vss_new using witness.frostEdwards.ristrettoVssNew

/-- info: 'rind.x86_64.FrostRistretto.vss_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec,
 bignum_cmp_lt_spec,
 bignum_eq_spec,
 bignum_invsqrt_p25519_alt_spec,
 bignum_invsqrt_p25519_spec,
 bignum_madd_n25519_alt_spec,
 bignum_madd_n25519_spec,
 bignum_mod_n25519_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_mux_spec,
 bignum_neg_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 bignum_sub_p25519_spec,
 compress_avx_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec,
 edwards25519_scalarmulbase_alt_spec,
 edwards25519_scalarmulbase_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms FrostRistretto.vss_new

/-- info: rind.x86_64.witness.frostEdwards.ristrettoFromScalar witnesses rind.x86_64.FrostRistretto.from_scalar; outside facts: [((∃
       e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
       (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
         ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
   ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
       low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
         ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
           ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))) ∧
     low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness FrostRistretto.from_scalar using witness.frostEdwards.ristrettoFromScalar

/-- info: 'rind.x86_64.FrostRistretto.from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec,
 bignum_cmp_lt_spec,
 bignum_eq_spec,
 bignum_invsqrt_p25519_alt_spec,
 bignum_invsqrt_p25519_spec,
 bignum_madd_n25519_alt_spec,
 bignum_madd_n25519_spec,
 bignum_mod_n25519_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_mux_spec,
 bignum_neg_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 bignum_sub_p25519_spec,
 compress_avx_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec,
 edwards25519_scalarmulbase_alt_spec,
 edwards25519_scalarmulbase_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms FrostRistretto.from_scalar

/-- info: rind.x86_64.witness.frostEdwards.edDealWith witnesses rind.x86_64.FrostEd25519.deal_with; outside facts: [(((∃ e,
         low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
       (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
         (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
           ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
     ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
             ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))) ∧
       low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok none) ∧
   low.x86_64.cpu.HaveAvx2.check_edwards25519 = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness FrostEd25519.deal_with using witness.frostEdwards.edDealWith

/-- info: 'rind.x86_64.FrostEd25519.deal_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec,
 bignum_eq_spec,
 bignum_madd_n25519_alt_spec,
 bignum_madd_n25519_spec,
 bignum_mod_n25519_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_mux_spec,
 bignum_neg_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 compress_avx_spec,
 edwards25519_decode_alt_spec,
 edwards25519_decode_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec,
 edwards25519_scalarmulbase_alt_spec,
 edwards25519_scalarmulbase_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms FrostEd25519.deal_with

/-- info: rind.x86_64.witness.frostEdwards.edCommitWith witnesses rind.x86_64.FrostEd25519.commit_with; outside facts: [(((∃ e,
         low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
       (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
         (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
           ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
     ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
             ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))) ∧
       low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok none) ∧
   low.x86_64.cpu.HaveAvx2.check_edwards25519 = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness FrostEd25519.commit_with using witness.frostEdwards.edCommitWith

/-- info: 'rind.x86_64.FrostEd25519.commit_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec,
 bignum_eq_spec,
 bignum_madd_n25519_alt_spec,
 bignum_madd_n25519_spec,
 bignum_mod_n25519_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_mux_spec,
 bignum_neg_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 compress_avx_spec,
 edwards25519_decode_alt_spec,
 edwards25519_decode_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec,
 edwards25519_scalarmulbase_alt_spec,
 edwards25519_scalarmulbase_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms FrostEd25519.commit_with

/-- info: rind.x86_64.witness.frostEdwards.edPackageNew witnesses rind.x86_64.FrostEd25519.package_new; outside facts: [(((∃ e,
         low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
       (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
         (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
           ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
     ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
             ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))) ∧
       low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok none) ∧
   low.x86_64.cpu.HaveAvx2.check_edwards25519 = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness FrostEd25519.package_new using witness.frostEdwards.edPackageNew

/-- info: 'rind.x86_64.FrostEd25519.package_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec,
 bignum_eq_spec,
 bignum_madd_n25519_alt_spec,
 bignum_madd_n25519_spec,
 bignum_mod_n25519_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_mux_spec,
 bignum_neg_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 compress_avx_spec,
 edwards25519_decode_alt_spec,
 edwards25519_decode_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec,
 edwards25519_scalarmulbase_alt_spec,
 edwards25519_scalarmulbase_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms FrostEd25519.package_new

/-- info: rind.x86_64.witness.frostEdwards.edSign witnesses rind.x86_64.FrostEd25519.sign; outside facts: [(((∃ e,
         low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
       (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
         (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
           ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
     ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
             ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))) ∧
       low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok none) ∧
   low.x86_64.cpu.HaveAvx2.check_edwards25519 = Aeneas.Std.Result.ok none,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness FrostEd25519.sign using witness.frostEdwards.edSign

/-- info: 'rind.x86_64.FrostEd25519.sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec,
 bignum_eq_spec,
 bignum_madd_n25519_alt_spec,
 bignum_madd_n25519_spec,
 bignum_mod_n25519_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_mux_spec,
 bignum_neg_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 compress_avx_spec,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 edwards25519_decode_alt_spec,
 edwards25519_decode_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec,
 edwards25519_scalarmulbase_alt_spec,
 edwards25519_scalarmulbase_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms FrostEd25519.sign

/-- info: rind.x86_64.witness.frostEdwards.edVerifyShare witnesses rind.x86_64.FrostEd25519.verify_share; outside facts: [(((∃ e,
         low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
       (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
         (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
           ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
     ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
             ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))) ∧
       low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok none) ∧
   low.x86_64.cpu.HaveAvx2.check_edwards25519 = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness FrostEd25519.verify_share using witness.frostEdwards.edVerifyShare

/-- info: 'rind.x86_64.FrostEd25519.verify_share' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec,
 bignum_eq_spec,
 bignum_madd_n25519_alt_spec,
 bignum_madd_n25519_spec,
 bignum_mod_n25519_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_mux_spec,
 bignum_neg_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 compress_avx_spec,
 edwards25519_decode_alt_spec,
 edwards25519_decode_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec,
 edwards25519_scalarmulbase_alt_spec,
 edwards25519_scalarmulbase_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms FrostEd25519.verify_share

/-- info: rind.x86_64.witness.frostEdwards.edAggregate witnesses rind.x86_64.FrostEd25519.aggregate; outside facts: [(((∃ e,
         low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
       (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
         (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
           ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
     ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
             ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))) ∧
       low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok none) ∧
   low.x86_64.cpu.HaveAvx2.check_edwards25519 = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness FrostEd25519.aggregate using witness.frostEdwards.edAggregate

/-- info: 'rind.x86_64.FrostEd25519.aggregate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec,
 bignum_eq_spec,
 bignum_madd_n25519_alt_spec,
 bignum_madd_n25519_spec,
 bignum_mod_n25519_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_mux_spec,
 bignum_neg_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 compress_avx_spec,
 edwards25519_decode_alt_spec,
 edwards25519_decode_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec,
 edwards25519_scalarmulbase_alt_spec,
 edwards25519_scalarmulbase_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms FrostEd25519.aggregate

/-- info: rind.x86_64.witness.frostEdwards.edVerify witnesses rind.x86_64.FrostEd25519.verify; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
       (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
         ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
   ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
       low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
         ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
           ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))) ∧
     low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok none,
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness FrostEd25519.verify using witness.frostEdwards.edVerify

/-- info: 'rind.x86_64.FrostEd25519.verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec,
 bignum_eq_spec,
 bignum_madd_n25519_alt_spec,
 bignum_madd_n25519_spec,
 bignum_mod_n25519_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_neg_p25519_spec,
 compress_avx_spec,
 edwards25519_decode_alt_spec,
 edwards25519_decode_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms FrostEd25519.verify

/-- info: rind.x86_64.witness.frostEdwards.edPublicKeyNew witnesses rind.x86_64.FrostEd25519.public_key_new; outside facts: [(((∃
         e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
       (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
         (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
           ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
     ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
             ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))) ∧
       low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok none) ∧
   low.x86_64.cpu.HaveAvx2.check_edwards25519 = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness FrostEd25519.public_key_new using witness.frostEdwards.edPublicKeyNew

/-- info: 'rind.x86_64.FrostEd25519.public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec,
 bignum_eq_spec,
 bignum_madd_n25519_alt_spec,
 bignum_madd_n25519_spec,
 bignum_mod_n25519_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_mux_spec,
 bignum_neg_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 compress_avx_spec,
 edwards25519_decode_alt_spec,
 edwards25519_decode_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec,
 edwards25519_scalarmulbase_alt_spec,
 edwards25519_scalarmulbase_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms FrostEd25519.public_key_new

/-- info: rind.x86_64.witness.frostEdwards.edVssNew witnesses rind.x86_64.FrostEd25519.vss_new; outside facts: [(((∃ e,
         low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
       (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
         (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
           ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
     ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
             ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))) ∧
       low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok none) ∧
   low.x86_64.cpu.HaveAvx2.check_edwards25519 = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness FrostEd25519.vss_new using witness.frostEdwards.edVssNew

/-- info: 'rind.x86_64.FrostEd25519.vss_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec,
 bignum_eq_spec,
 bignum_madd_n25519_alt_spec,
 bignum_madd_n25519_spec,
 bignum_mod_n25519_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_mux_spec,
 bignum_neg_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 compress_avx_spec,
 edwards25519_decode_alt_spec,
 edwards25519_decode_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec,
 edwards25519_scalarmulbase_alt_spec,
 edwards25519_scalarmulbase_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms FrostEd25519.vss_new

/-- info: rind.x86_64.witness.frostEdwards.edFromScalar witnesses rind.x86_64.FrostEd25519.from_scalar; outside facts: [(((∃ e,
         low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
       (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
         (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
           ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
     ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
             ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))) ∧
       low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok none) ∧
   low.x86_64.cpu.HaveAvx2.check_edwards25519 = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness FrostEd25519.from_scalar using witness.frostEdwards.edFromScalar

/-- info: 'rind.x86_64.FrostEd25519.from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec,
 bignum_eq_spec,
 bignum_madd_n25519_alt_spec,
 bignum_madd_n25519_spec,
 bignum_mod_n25519_spec,
 bignum_modinv_spec,
 bignum_modsub_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_mux_spec,
 bignum_neg_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 compress_avx_spec,
 edwards25519_decode_alt_spec,
 edwards25519_decode_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec,
 edwards25519_scalarmulbase_alt_spec,
 edwards25519_scalarmulbase_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms FrostEd25519.from_scalar

/-- info: rind.x86_64.witness.sha256Compress witnesses rind.x86_64.sha256x8.compress_spec; outside facts: [] -/
#guard_msgs in
#check_witness rind.x86_64.sha256x8.compress_spec using witness.sha256Compress

/-- info: 'rind.x86_64.sha256x8.compress_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.majority_V._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.permutehi_V._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.permutelo_V._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.shuffle_spec._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpackhi32_V._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpackhi64_V._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpacklo32_V._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpacklo64_V._native.bv_decide.ax_1_6] -/
#guard_msgs in
#print axioms rind.x86_64.sha256x8.compress_spec

/-- info: rind.x86_64.witness.x25519Generate witnesses rind.x86_64.x25519_generate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 ∃ o, low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok o,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness x25519_generate using witness.x25519Generate

/-- info: 'rind.x86_64.x25519_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_alt_spec_generated,
 curve25519_x25519base_spec_generated,
 vg_x25519_base_spec] -/
#guard_msgs in
#print axioms x25519_generate

/-- info: rind.x86_64.witness.x25519FromScalar witnesses rind.x86_64.x25519_from_scalar; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness x25519_from_scalar using witness.x25519FromScalar

/-- info: 'rind.x86_64.x25519_from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_alt_spec_generated,
 curve25519_x25519base_spec_generated,
 vg_x25519_base_spec] -/
#guard_msgs in
#print axioms x25519_from_scalar

/-- info: rind.x86_64.witness.x25519Public witnesses rind.x86_64.x25519_public_key; outside facts: [∃ t,
   low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness x25519_public_key using witness.x25519Public

/-- info: 'rind.x86_64.x25519_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms x25519_public_key

/-- info: rind.x86_64.witness.x25519Agree witnesses rind.x86_64.x25519_agree; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness x25519_agree using witness.x25519Agree

/-- info: 'rind.x86_64.x25519_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx_ifma_x25519_spec,
 bignum_eq_spec,
 curve25519_x25519_alt_spec_generated,
 curve25519_x25519_spec_generated,
 vg_x25519_exchange_spec] -/
#guard_msgs in
#print axioms x25519_agree

/-- info: rind.x86_64.witness.bytes32 witnesses rind.x86_64.x25519_shared_secret; outside facts: [] -/
#guard_msgs in
#check_witness x25519_shared_secret using witness.bytes32

/-- info: 'rind.x86_64.x25519_shared_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms x25519_shared_secret

/-- info: rind.x86_64.witness.p256Generate witnesses rind.x86_64.p256_generate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 ∀ (i : ℕ), ∃ p, mid.p256.PrivateKey.draw i (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p256_generate using witness.p256Generate

/-- info: 'rind.x86_64.p256_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_eq_spec,
 bignum_inv_p256_spec,
 bignum_mod_n256_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 p256_point_add_affine_spec,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_generate

/-- info: rind.x86_64.witness.p256FromScalar witnesses rind.x86_64.p256_from_scalar; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p256_from_scalar using witness.p256FromScalar

/-- info: 'rind.x86_64.p256_from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_eq_spec,
 bignum_inv_p256_spec,
 bignum_mod_n256_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 p256_point_add_affine_spec,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_from_scalar

/-- info: rind.x86_64.witness.p256Public witnesses rind.x86_64.p256_public_key; outside facts: [] -/
#guard_msgs in
#check_witness p256_public_key using witness.p256Public

/-- info: 'rind.x86_64.p256_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_eq_spec,
 bignum_inv_p256_spec,
 bignum_mod_n256_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 p256_point_add_affine_spec,
 vg_p256_public_key_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms p256_from_pkcs8

/-- info: 'rind.x86_64.p256_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_eq_spec,
 bignum_inv_p256_spec,
 bignum_mod_n256_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 p256_point_add_affine_spec,
 vg_p256_public_key_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms p256_from_sec1

/-- info: 'rind.x86_64.p256_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p256_public_key

/-- info: rind.x86_64.witness.p256Agree witnesses rind.x86_64.p256_agree; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p256_agree using witness.p256Agree

/-- info: 'rind.x86_64.p256_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_eq_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 p256_scalarmul_alt_spec,
 p256_scalarmul_spec,
 vg_p256_ecdh_spec] -/
#guard_msgs in
#print axioms p256_agree

/-- info: rind.x86_64.witness.bytes32 witnesses rind.x86_64.p256_shared_secret; outside facts: [] -/
#guard_msgs in
#check_witness p256_shared_secret using witness.bytes32

/-- info: 'rind.x86_64.p256_shared_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p256_shared_secret

/-- info: rind.x86_64.witness.p384Generate witnesses rind.x86_64.p384_generate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 ∀ (i : ℕ), ∃ p, mid.p384.PrivateKey.draw i (Aeneas.Std.Array.repeat 48#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p384_generate using witness.p384Generate

/-- info: 'rind.x86_64.p384_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec,
 bignum_demont_p384_alt_spec,
 bignum_demont_p384_spec,
 bignum_eq_spec,
 bignum_inv_p384_spec,
 bignum_mod_n384_spec,
 bignum_montmul_p384_alt_spec,
 bignum_montmul_p384_spec,
 bignum_montsqr_p384_alt_spec,
 bignum_montsqr_p384_spec,
 bignum_mux_spec,
 bignum_neg_p384_spec,
 bignum_tomont_p384_alt_spec,
 bignum_tomont_p384_spec,
 p384_montjdouble_alt_spec,
 p384_montjdouble_spec,
 p384_montjmixadd_alt_spec,
 p384_montjmixadd_spec,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_generate

/-- info: rind.x86_64.witness.p384FromScalar witnesses rind.x86_64.p384_from_scalar; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p384_from_scalar using witness.p384FromScalar

/-- info: 'rind.x86_64.p384_from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec,
 bignum_demont_p384_alt_spec,
 bignum_demont_p384_spec,
 bignum_eq_spec,
 bignum_inv_p384_spec,
 bignum_mod_n384_spec,
 bignum_montmul_p384_alt_spec,
 bignum_montmul_p384_spec,
 bignum_montsqr_p384_alt_spec,
 bignum_montsqr_p384_spec,
 bignum_mux_spec,
 bignum_neg_p384_spec,
 bignum_tomont_p384_alt_spec,
 bignum_tomont_p384_spec,
 p384_montjdouble_alt_spec,
 p384_montjdouble_spec,
 p384_montjmixadd_alt_spec,
 p384_montjmixadd_spec,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_from_scalar

/-- info: rind.x86_64.witness.p384Public witnesses rind.x86_64.p384_public_key; outside facts: [] -/
#guard_msgs in
#check_witness p384_public_key using witness.p384Public

/-- info: 'rind.x86_64.p384_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec,
 bignum_demont_p384_alt_spec,
 bignum_demont_p384_spec,
 bignum_eq_spec,
 bignum_inv_p384_spec,
 bignum_mod_n384_spec,
 bignum_montmul_p384_alt_spec,
 bignum_montmul_p384_spec,
 bignum_montsqr_p384_alt_spec,
 bignum_montsqr_p384_spec,
 bignum_mux_spec,
 bignum_neg_p384_spec,
 bignum_tomont_p384_alt_spec,
 bignum_tomont_p384_spec,
 p384_montjdouble_alt_spec,
 p384_montjdouble_spec,
 p384_montjmixadd_alt_spec,
 p384_montjmixadd_spec,
 vg_p384_public_key_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms p384_from_pkcs8

/-- info: 'rind.x86_64.p384_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec,
 bignum_demont_p384_alt_spec,
 bignum_demont_p384_spec,
 bignum_eq_spec,
 bignum_inv_p384_spec,
 bignum_mod_n384_spec,
 bignum_montmul_p384_alt_spec,
 bignum_montmul_p384_spec,
 bignum_montsqr_p384_alt_spec,
 bignum_montsqr_p384_spec,
 bignum_mux_spec,
 bignum_neg_p384_spec,
 bignum_tomont_p384_alt_spec,
 bignum_tomont_p384_spec,
 p384_montjdouble_alt_spec,
 p384_montjdouble_spec,
 p384_montjmixadd_alt_spec,
 p384_montjmixadd_spec,
 vg_p384_public_key_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms p384_from_sec1

/-- info: 'rind.x86_64.p384_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p384_public_key

/-- info: rind.x86_64.witness.p384Agree witnesses rind.x86_64.p384_agree; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p384_agree using witness.p384Agree

/-- info: 'rind.x86_64.p384_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec,
 bignum_demont_p384_alt_spec,
 bignum_demont_p384_spec,
 bignum_eq_spec,
 bignum_inv_p384_spec,
 bignum_montmul_p384_alt_spec,
 bignum_montmul_p384_spec,
 bignum_montsqr_p384_alt_spec,
 bignum_montsqr_p384_spec,
 bignum_tomont_p384_alt_spec,
 bignum_tomont_p384_spec,
 p384_montjscalarmul_alt_spec,
 p384_montjscalarmul_spec] -/
#guard_msgs in
#print axioms p384_agree

/-- info: rind.x86_64.witness.bytes48 witnesses rind.x86_64.p384_shared_secret; outside facts: [] -/
#guard_msgs in
#check_witness p384_shared_secret using witness.bytes48

/-- info: 'rind.x86_64.p384_shared_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p384_shared_secret

/-- info: rind.x86_64.witness.digest witnesses rind.x86_64.sha512_family_digest; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness sha512_family_digest using witness.digest

/-- info: 'rind.x86_64.sha512_family_digest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms sha512_family_digest

/-- info: rind.x86_64.witness.digestContext witnesses rind.x86_64.sha512_family_context; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness sha512_family_context using witness.digestContext

/-- info: 'rind.x86_64.sha512_family_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms sha512_family_context

open Aeneas Aeneas.Std Result in
theorem rind.x86_64.witness.xmd256
    (he : ∃ e, low.entry.Entry.new_secret = ok e) (hh : low.entry.Entry.assert_held = ok ())
    (hc : ∃ t, low.x86_64.sha256_mux.path = ok (.Shaext t)) : hypotheses_of% expand_message_xmd_sha256 := by
  obtain ⟨t, ht⟩ := hc
  exact witness.xmd256Args ⟨he, hh, ⟨.Shaext t, ht, trivial⟩⟩

/-- info: rind.x86_64.witness.xmd256 witnesses rind.x86_64.expand_message_xmd_sha256; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t)] -/
#guard_msgs in
#check_witness expand_message_xmd_sha256 using witness.xmd256

/-- info: 'rind.x86_64.expand_message_xmd_sha256' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 finish_padded_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec] -/
#guard_msgs in
#print axioms expand_message_xmd_sha256

/-- info: rind.x86_64.witness.xmd384 witnesses rind.x86_64.expand_message_xmd_sha384; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness expand_message_xmd_sha384 using witness.xmd384

/-- info: 'rind.x86_64.expand_message_xmd_sha384' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms expand_message_xmd_sha384

/-- info: rind.x86_64.witness.xmd512 witnesses rind.x86_64.expand_message_xmd_sha512; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness expand_message_xmd_sha512 using witness.xmd512

/-- info: 'rind.x86_64.expand_message_xmd_sha512' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms expand_message_xmd_sha512

/-- info: rind.x86_64.witness.newKey witnesses rind.x86_64.key_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness key_new_spec using witness.newKey

/-- info: 'rind.x86_64.key_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 finish_padded_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec,
 sha512_block_data_order_avx2_spec,
 vg_hmac_sha384_init_avx512_spec,
 vg_hmac_sha512_init_avx512_spec] -/
#guard_msgs in
#print axioms key_new_spec

/-- info: rind.x86_64.witness.sign witnesses rind.x86_64.sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness sign_spec using witness.sign

/-- info: 'rind.x86_64.sign_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 finish_padded_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms sign_spec

/-- info: rind.x86_64.witness.verify witnesses rind.x86_64.verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness verify_spec using witness.verify

/-- info: 'rind.x86_64.verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 finish_padded_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms verify_spec

/-- info: rind.x86_64.witness.withKey witnesses rind.x86_64.context_with_key_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness context_with_key_spec using witness.withKey

/-- info: 'rind.x86_64.context_with_key_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 finish_padded_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms context_with_key_spec

/-- info: rind.x86_64.witness.update witnesses rind.x86_64.context_update_spec'; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness context_update_spec' using witness.update

/-- info: 'rind.x86_64.context_update_spec'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 finish_padded_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms context_update_spec'

/-- info: rind.x86_64.witness.finish witnesses rind.x86_64.context_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness context_sign_spec using witness.finish

/-- info: 'rind.x86_64.context_sign_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 finish_padded_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms context_sign_spec

/-- info: rind.x86_64.witness.sign witnesses rind.x86_64.kdf.salt_extract_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness kdf.salt_extract_spec using witness.sign

/-- info: 'rind.x86_64.kdf.salt_extract_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 finish_padded_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec,
 sha512_block_data_order_avx2_spec,
 vg_hmac_sha384_init_avx512_spec,
 vg_hmac_sha512_init_avx512_spec] -/
#guard_msgs in
#print axioms kdf.salt_extract_spec

/-- info: rind.x86_64.witness.prk witnesses rind.x86_64.kdf.prk_fill_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness kdf.prk_fill_spec using witness.prk

/-- info: 'rind.x86_64.kdf.prk_fill_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 finish_padded_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms kdf.prk_fill_spec

/-- info: rind.x86_64.witness.expand witnesses rind.x86_64.kdf.hkdf_fill; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness kdf.hkdf_fill using witness.expand

/-- info: 'rind.x86_64.kdf.hkdf_fill' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 finish_padded_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec,
 sha512_block_data_order_avx2_spec,
 vg_hmac_sha384_init_avx512_spec,
 vg_hmac_sha512_init_avx512_spec] -/
#guard_msgs in
#print axioms kdf.hkdf_fill

/-- info: rind.x86_64.witness.newPrk witnesses rind.x86_64.kdf.prk_new_fill; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness kdf.prk_new_fill using witness.newPrk

/-- info: 'rind.x86_64.kdf.prk_new_fill' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 finish_padded_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec,
 sha512_block_data_order_avx2_spec,
 vg_hmac_sha384_init_avx512_spec,
 vg_hmac_sha512_init_avx512_spec] -/
#guard_msgs in
#print axioms kdf.prk_new_fill

/-- info: rind.x86_64.witness.hkdfAesGcm witnesses rind.x86_64.kdf.aead_key_from_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t)),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness kdf.aead_key_from_spec using witness.hkdfAesGcm

/-- info: 'rind.x86_64.kdf.aead_key_from_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 finish_padded_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms kdf.aead_key_from_spec

/-- info: rind.x86_64.witness.hkdfChaCha witnesses rind.x86_64.kdf.aead_key_from_chacha20_poly1305_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness kdf.aead_key_from_chacha20_poly1305_spec using witness.hkdfChaCha

/-- info: 'rind.x86_64.kdf.aead_key_from_chacha20_poly1305_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 finish_padded_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms kdf.aead_key_from_chacha20_poly1305_spec

/-- info: rind.x86_64.witness.derive witnesses rind.x86_64.kdf.derive_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness kdf.derive_spec using witness.derive

/-- info: 'rind.x86_64.kdf.derive_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 finish_padded_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms kdf.derive_spec

/-- info: rind.x86_64.witness.derive witnesses rind.x86_64.kdf.verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness kdf.verify_spec using witness.derive

/-- info: 'rind.x86_64.kdf.verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 finish_padded_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms kdf.verify_spec

/-- info: rind.x86_64.witness.chachaKey witnesses rind.x86_64.chacha20_new; outside facts: [] -/
#guard_msgs in
#check_witness chacha20_new using witness.chachaKey

/-- info: 'rind.x86_64.chacha20_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_new

/-- info: rind.x86_64.witness.mask witnesses rind.x86_64.chacha20_mask; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness chacha20_mask using witness.mask

/-- info: 'rind.x86_64.chacha20_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_mask

/-- info: rind.x86_64.witness.chachaCipher witnesses rind.x86_64.chacha20_apply_keystream; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ s, low.x86_64.chacha20.VgState.uninit = Aeneas.Std.Result.ok s,
 ∃ a, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok a,
 ∃ b, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok b,
 low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness chacha20_apply_keystream using witness.chachaCipher

/-- info: 'rind.x86_64.chacha20_apply_keystream' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 chacha20_ctr32_ssse3_4x_spec,
 vg_chacha20_apply_avx2_spec,
 vg_chacha20_apply_avx512vl_spec,
 vg_chacha20_init_spec] -/
#guard_msgs in
#print axioms chacha20_apply_keystream

/-- info: rind.witness.noArguments witnesses rind.x86_64.avx2.kernel; outside facts: [] -/
#guard_msgs in
#check_witness avx2.kernel using rind.witness.noArguments

/-- info: 'rind.x86_64.avx2.kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms avx2.kernel

/-- info: rind.x86_64.witness.chachaGeneric witnesses rind.x86_64.generic.cipher_spec; outside facts: [] -/
#guard_msgs in
#check_witness generic.cipher_spec using witness.chachaGeneric

/-- info: 'rind.x86_64.generic.cipher_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms generic.cipher_spec

/-- info: rind.x86_64.witness.chachaKey witnesses rind.x86_64.chacha20_poly1305_new; outside facts: [] -/
#guard_msgs in
#check_witness chacha20_poly1305_new using witness.chachaKey

/-- info: 'rind.x86_64.chacha20_poly1305_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_new

/-- info: rind.x86_64.witness.chachaSeal witnesses rind.x86_64.chacha20_poly1305_seal; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ s, low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok s) ∧
       ∃ t,
         low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal 0#usize =
           Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.x86_64.vg_chacha20_poly1305_seal_ifma_spec] -/
#guard_msgs in
#check_witness chacha20_poly1305_seal using witness.chachaSeal
  with [vg_chacha20_poly1305_seal_ifma_spec]

/-- info: 'rind.x86_64.chacha20_poly1305_seal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_seal

/-- info: rind.x86_64.witness.chachaSealAppendTag witnesses rind.x86_64.chacha20_poly1305_seal_append_tag; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ s, low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok s) ∧
       ∃ t,
         low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal 0#usize =
           Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.x86_64.vg_chacha20_poly1305_seal_ifma_spec] -/
#guard_msgs in
#check_witness chacha20_poly1305_seal_append_tag using witness.chachaSealAppendTag
  with [vg_chacha20_poly1305_seal_ifma_spec]

/-- info: 'rind.x86_64.chacha20_poly1305_seal_append_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_seal_append_tag

/-- info: rind.x86_64.witness.chachaSealVec witnesses rind.x86_64.chacha20_poly1305_seal_append_tag_vec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ s, low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok s) ∧
       ∃ t,
         low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal 0#usize =
           Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.x86_64.vg_chacha20_poly1305_seal_ifma_spec] -/
#guard_msgs in
#check_witness chacha20_poly1305_seal_append_tag_vec using witness.chachaSealVec
  with [vg_chacha20_poly1305_seal_ifma_spec]

/-- info: 'rind.x86_64.chacha20_poly1305_seal_append_tag_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_seal_append_tag_vec

/-- info: rind.x86_64.witness.chachaOpenTag witnesses rind.x86_64.chacha20_poly1305_open_separate_tag; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ s, low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok s) ∧
       ∃ t,
         low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open 0#usize =
           Aeneas.Std.Result.ok
             (some
               t)]; additional axioms: [rind.x86_64.ct_compare_16_spec,
 rind.x86_64.ct_compare_bytes_spec,
 rind.x86_64.vg_chacha20_poly1305_open_ifma_spec] -/
#guard_msgs in
#check_witness chacha20_poly1305_open_separate_tag using witness.chachaOpenTag
  with [vg_chacha20_poly1305_open_ifma_spec, ct_compare_16_spec, ct_compare_bytes_spec]

/-- info: 'rind.x86_64.chacha20_poly1305_open_separate_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_open_separate_tag

/-- info: rind.x86_64.witness.chachaOpen witnesses rind.x86_64.chacha20_poly1305_open; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ s, low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok s) ∧
       ∃ t,
         low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open 0#usize =
           Aeneas.Std.Result.ok
             (some
               t)]; additional axioms: [rind.x86_64.ct_compare_16_spec,
 rind.x86_64.ct_compare_bytes_spec,
 rind.x86_64.vg_chacha20_poly1305_open_ifma_spec] -/
#guard_msgs in
#check_witness chacha20_poly1305_open using witness.chachaOpen
  with [vg_chacha20_poly1305_open_ifma_spec, ct_compare_16_spec, ct_compare_bytes_spec]

/-- info: 'rind.x86_64.chacha20_poly1305_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_open

/-- info: rind.x86_64.witness.bytes32 witnesses rind.x86_64.randomized_nonce_key_new; outside facts: [] -/
#guard_msgs in
#check_witness randomized_nonce_key_new using witness.bytes32

/-- info: 'rind.x86_64.randomized_nonce_key_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms randomized_nonce_key_new

open Aeneas Aeneas.Std Result in
theorem rind.x86_64.witness.randomNonceSeal
    (he : ∃ e, low.entry.Entry.new_secret = ok e) (hh : low.entry.Entry.assert_held = ok ())
    (hc : ∃ t, low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal 0#usize = ok (some t))
    (hs : ∃ s, low.x86_64.cpu.HaveSse41.check = ok s) (hf : getrandom.Returns 24#usize) :
    hypotheses_of% randomized_nonce_key_seal_append_tag_vec := by
  obtain ⟨t, ht⟩ := hc
  have h : Seals 0 := seals 0 ⟨he, hh, Or.inl ⟨⟨t, fun l hl => by
    have hl' : l = 0#usize := UScalar.val_eq_imp _ _ hl
    simpa [hl'] using ht⟩, hs⟩⟩
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  have room : 16 ≤ Usize.max := by
    rcases Usize.bounds_eq with w | w <;> simp [w, U32.max_eq, U64.max_eq]
  exact ⟨⟨⟨Array.repeat 32#usize 0#u8⟩⟩, witness.emptyBytes, ⟨witness.emptyBytes⟩, h,
    room, r, out, hr, trivial⟩

/-- info: rind.x86_64.witness.randomNonceSeal witnesses rind.x86_64.randomized_nonce_key_seal_append_tag_vec; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal 0#usize = Aeneas.Std.Result.ok (some t),
 ∃ s, low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok s,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 24#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok p]; additional axioms: [rind.x86_64.vg_chacha20_poly1305_seal_ifma_spec] -/
#guard_msgs in
#check_witness randomized_nonce_key_seal_append_tag_vec using witness.randomNonceSeal
  with [vg_chacha20_poly1305_seal_ifma_spec]

/-- info: 'rind.x86_64.randomized_nonce_key_seal_append_tag_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms randomized_nonce_key_seal_append_tag_vec

/-- info: rind.x86_64.witness.randomNonceOpen witnesses rind.x86_64.randomized_nonce_key_open; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ s, low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok s) ∧
       ∃ t,
         low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open 0#usize =
           Aeneas.Std.Result.ok
             (some
               t)]; additional axioms: [rind.x86_64.ct_compare_16_spec,
 rind.x86_64.ct_compare_bytes_spec,
 rind.x86_64.vg_chacha20_poly1305_open_ifma_spec] -/
#guard_msgs in
#check_witness randomized_nonce_key_open using witness.randomNonceOpen
  with [vg_chacha20_poly1305_open_ifma_spec, ct_compare_16_spec, ct_compare_bytes_spec]

/-- info: 'rind.x86_64.randomized_nonce_key_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms randomized_nonce_key_open

/-- info: rind.x86_64.witness.sealsDispatch witnesses rind.x86_64.seals; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ s, low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok s,
 ∃ t, low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal 0#usize = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness seals using witness.sealsDispatch

/-- info: 'rind.x86_64.seals' depends on axioms: [propext, Classical.choice, Quot.sound, vg_chacha20_poly1305_seal_ifma_spec] -/
#guard_msgs in
#print axioms seals

/-- info: rind.x86_64.witness.opensDispatch witnesses rind.x86_64.opens; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ s, low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok s,
 ∃ t, low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open 0#usize = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness opens using witness.opensDispatch

/-- info: 'rind.x86_64.opens' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 vg_chacha20_poly1305_open_ifma_spec] -/
#guard_msgs in
#print axioms opens

/-- info: rind.x86_64.witness.aesNew witnesses rind.x86_64.aes_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s] -/
#guard_msgs in
#check_witness aes_new using witness.aesNew

/-- info: 'rind.x86_64.seals_separate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 chacha20_ctr32_ssse3_4x_spec,
 vg_chacha20_apply_avx2_spec,
 vg_chacha20_apply_avx512vl_spec,
 vg_chacha20_init_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms seals_separate

/-- info: 'rind.x86_64.opens_separate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 chacha20_ctr32_ssse3_4x_spec,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 vg_chacha20_apply_avx2_spec,
 vg_chacha20_apply_avx512vl_spec,
 vg_chacha20_init_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms opens_separate

/-- info: 'rind.x86_64.aes_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_new

/-- info: rind.x86_64.witness.aesEncrypt witnesses rind.x86_64.aes_encrypt_block; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s] -/
#guard_msgs in
#check_witness aes_encrypt_block using witness.aesEncrypt

/-- info: 'rind.x86_64.aes_encrypt_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_encrypt_block

/-- info: rind.x86_64.witness.aesHeaderNew witnesses rind.x86_64.aes_header_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s] -/
#guard_msgs in
#check_witness aes_header_new using witness.aesHeaderNew

/-- info: 'rind.x86_64.aes_header_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_header_new

/-- info: rind.x86_64.witness.aesHeaderMask witnesses rind.x86_64.aes_header_mask; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s] -/
#guard_msgs in
#check_witness aes_header_mask using witness.aesHeaderMask

/-- info: 'rind.x86_64.aes_header_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_header_mask

/-- info: rind.x86_64.witness.aesGcmNew witnesses rind.x86_64.aes_gcm_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness aes_gcm_new using witness.aesGcmNew

/-- info: 'rind.x86_64.aes_gcm_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_gcm_new

/-- info: rind.x86_64.witness.aesGcmSeal witnesses rind.x86_64.aes_gcm_seal; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness aes_gcm_seal using witness.aesGcmSeal

/-- info: 'rind.x86_64.aes_gcm_seal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 counter_block_spec,
 gcm128_encrypt_opt_spec,
 gcm256_encrypt_opt_spec] -/
#guard_msgs in
#print axioms aes_gcm_seal

/-- info: rind.x86_64.witness.aesGcmAppend witnesses rind.x86_64.aes_gcm_seal_append_tag; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness aes_gcm_seal_append_tag using witness.aesGcmAppend

/-- info: 'rind.x86_64.aes_gcm_seal_append_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 counter_block_spec,
 gcm128_encrypt_opt_spec,
 gcm256_encrypt_opt_spec] -/
#guard_msgs in
#print axioms aes_gcm_seal_append_tag

/-- info: rind.x86_64.witness.aesGcmSealVec witnesses rind.x86_64.aes_gcm_seal_append_tag_vec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness aes_gcm_seal_append_tag_vec using witness.aesGcmSealVec

/-- info: 'rind.x86_64.aes_gcm_seal_append_tag_vec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 counter_block_spec,
 gcm128_encrypt_opt_spec,
 gcm256_encrypt_opt_spec] -/
#guard_msgs in
#print axioms aes_gcm_seal_append_tag_vec

/-- info: rind.x86_64.witness.aesGcmOpenTag witnesses rind.x86_64.aes_gcm_open_separate_tag; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness aes_gcm_open_separate_tag using witness.aesGcmOpenTag

/-- info: 'rind.x86_64.aes_gcm_open_separate_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 counter_block_spec,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 gcm128_decrypt_opt_spec,
 gcm256_decrypt_opt_spec] -/
#guard_msgs in
#print axioms aes_gcm_open_separate_tag

/-- info: rind.x86_64.witness.aesGcmOpen witnesses rind.x86_64.aes_gcm_open; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness aes_gcm_open using witness.aesGcmOpen

/-- info: 'rind.x86_64.aes_gcm_open' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 counter_block_spec,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 gcm128_decrypt_opt_spec,
 gcm256_decrypt_opt_spec] -/
#guard_msgs in
#print axioms aes_gcm_open

/-- info: rind.x86_64.witness.gcmNew witnesses rind.x86_64.gcm_key_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness gcm_key_new using witness.gcmNew

/-- info: 'rind.x86_64.gcm_key_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gcm_key_new

/-- info: rind.x86_64.witness.gcmSeal witnesses rind.x86_64.gcm_key_seal; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness gcm_key_seal using witness.gcmSeal

/-- info: 'rind.x86_64.gcm_key_seal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 counter_block_spec,
 gcm128_encrypt_opt_spec,
 gcm256_encrypt_opt_spec] -/
#guard_msgs in
#print axioms gcm_key_seal

/-- info: rind.x86_64.witness.gcmAppend witnesses rind.x86_64.gcm_key_seal_append_tag; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness gcm_key_seal_append_tag using witness.gcmAppend

/-- info: 'rind.x86_64.gcm_key_seal_append_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 counter_block_spec,
 gcm128_encrypt_opt_spec,
 gcm256_encrypt_opt_spec] -/
#guard_msgs in
#print axioms gcm_key_seal_append_tag

/-- info: rind.x86_64.witness.gcmOpenTag witnesses rind.x86_64.gcm_key_open_separate_tag; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness gcm_key_open_separate_tag using witness.gcmOpenTag

/-- info: 'rind.x86_64.gcm_key_open_separate_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 counter_block_spec,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 gcm128_decrypt_opt_spec,
 gcm256_decrypt_opt_spec] -/
#guard_msgs in
#print axioms gcm_key_open_separate_tag

/-- info: rind.x86_64.witness.gcmOpen witnesses rind.x86_64.gcm_key_open; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness gcm_key_open using witness.gcmOpen

/-- info: 'rind.x86_64.gcm_key_open' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 counter_block_spec,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 gcm128_decrypt_opt_spec,
 gcm256_decrypt_opt_spec] -/
#guard_msgs in
#print axioms gcm_key_open

/-- info: rind.x86_64.witness.ed25519Generate witnesses rind.x86_64.ed25519_generate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t)),
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness ed25519_generate using witness.ed25519Generate

/-- info: 'rind.x86_64.ed25519_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 edwards25519_scalarmulbase_alt_spec,
 edwards25519_scalarmulbase_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms ed25519_generate

/-- info: rind.x86_64.witness.ed25519Load witnesses rind.x86_64.ed25519_from_seed_and_public_key; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t)),
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness ed25519_from_seed_and_public_key using witness.ed25519Load

/-- info: 'rind.x86_64.ed25519_from_seed_and_public_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 edwards25519_scalarmulbase_alt_spec,
 edwards25519_scalarmulbase_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms ed25519_from_seed_and_public_key

/-- info: rind.x86_64.witness.edSign witnesses rind.x86_64.ed25519_sign; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness ed25519_sign using witness.edSign

/-- info: 'rind.x86_64.ed25519_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_madd_n25519_alt_spec,
 bignum_madd_n25519_spec,
 bignum_mod_n25519_spec,
 compress_avx_spec,
 edwards25519_scalarmulbase_alt_spec,
 edwards25519_scalarmulbase_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms ed25519_sign

/-- info: rind.x86_64.witness.edPublic witnesses rind.x86_64.ed25519_key_pair_public_key; outside facts: [] -/
#guard_msgs in
#check_witness ed25519_key_pair_public_key using witness.edPublic

/-- info: 'rind.x86_64.ed25519_key_pair_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ed25519_key_pair_public_key

/-- info: rind.x86_64.witness.edVerify witnesses rind.x86_64.ed25519_key_pair_verify; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok none,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness ed25519_key_pair_verify using witness.edVerify

/-- info: 'rind.x86_64.ed25519_key_pair_verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec,
 bignum_madd_n25519_alt_spec,
 bignum_madd_n25519_spec,
 bignum_mod_n25519_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_neg_p25519_spec,
 compress_avx_spec,
 edwards25519_decode_alt_spec,
 edwards25519_decode_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms ed25519_key_pair_verify

/-- info: rind.x86_64.witness.ed25519Parse witnesses rind.x86_64.ed25519_public_key_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok none,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t)),
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness ed25519_public_key_new using witness.ed25519Parse

/-- info: 'rind.x86_64.ed25519_public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec,
 bignum_eq_spec,
 bignum_madd_n25519_alt_spec,
 bignum_madd_n25519_spec,
 bignum_mod_n25519_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_neg_p25519_spec,
 compress_avx_spec,
 edwards25519_decode_alt_spec,
 edwards25519_decode_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms ed25519_public_key_new

open Aeneas Aeneas.Std in
theorem rind.x86_64.witness.ed25519GenerateIfma (h : Runs) (hc : ∃ t, CurveIfma (some t))
    (hf : getrandom.Returns 32#usize) : hypotheses_of% ed25519_generate_ifma := by
  obtain ⟨t, ht⟩ := hc
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨h, t, ht, r, out, hr, trivial⟩

/-- info: rind.x86_64.witness.ed25519GenerateIfma witnesses rind.x86_64.ed25519_generate_ifma; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 ∃ t, low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok (some t),
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness ed25519_generate_ifma using witness.ed25519GenerateIfma

/-- info: 'rind.x86_64.ed25519_generate_ifma' depends on axioms: [propext, Classical.choice, Quot.sound, vg_ed25519_key_pair_spec] -/
#guard_msgs in
#print axioms ed25519_generate_ifma

/-- info: rind.x86_64.witness.ed25519LoadIfma witnesses rind.x86_64.ed25519_from_seed_and_public_key_ifma; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 ∃ t, low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness ed25519_from_seed_and_public_key_ifma using witness.ed25519LoadIfma

/-- info: 'rind.x86_64.ed25519_from_seed_and_public_key_ifma' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_ed25519_key_pair_spec] -/
#guard_msgs in
#print axioms ed25519_from_seed_and_public_key_ifma

/-- info: rind.x86_64.witness.edSignIfma witnesses rind.x86_64.ed25519_sign_ifma; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 ∃ t, low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness ed25519_sign_ifma using witness.edSignIfma

/-- info: 'rind.x86_64.ed25519_sign_ifma' depends on axioms: [propext, Classical.choice, Quot.sound, vg_ed25519_sign_spec] -/
#guard_msgs in
#print axioms ed25519_sign_ifma

/-- info: rind.x86_64.witness.edPublicIfma witnesses rind.x86_64.ed25519_key_pair_public_key_ifma; outside facts: [∃ t,
   low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness ed25519_key_pair_public_key_ifma using witness.edPublicIfma

/-- info: 'rind.x86_64.ed25519_key_pair_public_key_ifma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ed25519_key_pair_public_key_ifma

/-- info: rind.x86_64.witness.edVerifyIfma witnesses rind.x86_64.ed25519_key_pair_verify_ifma; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 ∃ t, low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness ed25519_key_pair_verify_ifma using witness.edVerifyIfma

/-- info: 'rind.x86_64.ed25519_key_pair_verify_ifma' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_ed25519_verify_spec] -/
#guard_msgs in
#print axioms ed25519_key_pair_verify_ifma

/-- info: rind.x86_64.witness.ed25519ParseIfma witnesses rind.x86_64.ed25519_public_key_new_ifma; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness ed25519_public_key_new_ifma using witness.ed25519ParseIfma

/-- info: 'rind.x86_64.ed25519_public_key_new_ifma' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_eq_spec,
 edwards25519_decode_alt_spec,
 edwards25519_decode_spec,
 vg_ed25519_verify_spec] -/
#guard_msgs in
#print axioms ed25519_public_key_new_ifma

/-- info: rind.x86_64.witness.ed25519ParseAvxIfma witnesses rind.x86_64.ed25519_public_key_new_avx_ifma; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 ∃ t, low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness ed25519_public_key_new_avx_ifma using witness.ed25519ParseAvxIfma

/-- info: 'rind.x86_64.ed25519_public_key_new_avx_ifma' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx_ifma_ed25519_verify_spec,
 bignum_eq_spec,
 edwards25519_decode_alt_spec,
 edwards25519_decode_spec] -/
#guard_msgs in
#print axioms ed25519_public_key_new_avx_ifma

-- ECDSA still assumes universal cache, RNG, or DRBG behavior.
/-- info: 'rind.x86_64.p256_ecdsa_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_eq_spec,
 bignum_inv_p256_spec,
 bignum_mod_n256_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 p256_point_add_affine_spec,
 vg_p256_public_key_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms p256_ecdsa_generate

/-- info: 'rind.x86_64.p256_ecdsa_from_scalar_and_public_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_eq_spec,
 bignum_inv_p256_spec,
 bignum_mod_n256_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 p256_point_add_affine_spec,
 vg_p256_public_key_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms p256_ecdsa_from_scalar_and_public_key

/-- info: 'rind.x86_64.p256_ecdsa_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_eq_spec,
 bignum_inv_p256_spec,
 bignum_mod_n256_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 p256_point_add_affine_spec,
 vg_p256_public_key_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms p256_ecdsa_from_pkcs8

/-- info: 'rind.x86_64.p256_ecdsa_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_eq_spec,
 bignum_inv_p256_spec,
 bignum_mod_n256_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 p256_point_add_affine_spec,
 vg_p256_public_key_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms p256_ecdsa_from_sec1

/-- info: 'rind.x86_64.p256_ecdsa_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p256_spec,
 bignum_mod_n256_spec,
 bignum_modadd_spec,
 bignum_modinv_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_spec,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 finish_padded_spec,
 p256_point_add_affine_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec,
 vg_p256_public_key_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms p256_ecdsa_sign

/-- info: rind.x86_64.witness.p256EcdsaPublic witnesses rind.x86_64.p256_ecdsa_key_pair_public_key; outside facts: [∃ c,
   low.generic.reuse_cache.ReuseCache.new high.ecdsa.EncodedPoint.Insts.CoreDefaultDefault = Aeneas.Std.Result.ok c,
 ∃ c,
   low.generic.reuse_cache.ReuseCache.new
       (Aeneas.Std.core.default.DefaultArray 8#usize mid.p256.AffineMontPoint.Insts.CoreDefaultDefault) =
     Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness p256_ecdsa_key_pair_public_key using witness.p256EcdsaPublic

/-- info: 'rind.x86_64.p256_ecdsa_key_pair_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p256_ecdsa_key_pair_public_key

/-- info: rind.x86_64.witness.p256EcdsaVerify witnesses rind.x86_64.p256_ecdsa_key_pair_verify; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 ∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok (some t),
 ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ c, low.generic.reuse_cache.ReuseCache.new high.ecdsa.EncodedPoint.Insts.CoreDefaultDefault = Aeneas.Std.Result.ok c,
 ∃ c,
   low.generic.reuse_cache.ReuseCache.new
       (Aeneas.Std.core.default.DefaultArray 8#usize mid.p256.AffineMontPoint.Insts.CoreDefaultDefault) =
     Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness p256_ecdsa_key_pair_verify using witness.p256EcdsaVerify

/-- info: 'rind.x86_64.p256_ecdsa_key_pair_verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p256_spec,
 bignum_mod_n256_spec,
 bignum_modinv_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_spec,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 finish_padded_spec,
 p256_montjadd_alt_spec,
 p256_montjadd_spec,
 p256_montjdouble_alt_spec,
 p256_montjdouble_spec,
 p256_montjmixadd_alt_spec,
 p256_montjmixadd_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec,
 vg_p256_verify_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_key_pair_verify

/-- info: rind.x86_64.witness.p256EcdsaNew witnesses rind.x86_64.p256_ecdsa_public_key_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 ∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok (some t),
 ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ c,
   low.generic.reuse_cache.ReuseCache.new
       (Aeneas.Std.core.default.DefaultArray 8#usize mid.p256.AffineMontPoint.Insts.CoreDefaultDefault) =
     Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness p256_ecdsa_public_key_new using witness.p256EcdsaNew

/-- info: 'rind.x86_64.p256_ecdsa_public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p256_spec,
 bignum_mod_n256_spec,
 bignum_modinv_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_spec,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 finish_padded_spec,
 p256_montjadd_alt_spec,
 p256_montjadd_spec,
 p256_montjdouble_alt_spec,
 p256_montjdouble_spec,
 p256_montjmixadd_alt_spec,
 p256_montjmixadd_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec,
 vg_p256_verify_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_public_key_new

/-- info: rind.witness.derToFixed witnesses rind.der.der_to_fixed_correct; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.der_to_fixed_correct using rind.witness.derToFixed

/-- info: 'rind.der.der_to_fixed_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.der_to_fixed_correct

/-- info: rind.x86_64.witness.p256EcdsaNewAsn1 witnesses rind.x86_64.p256_ecdsa_public_key_new_asn1; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 ∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok (some t),
 ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ c,
   low.generic.reuse_cache.ReuseCache.new
       (Aeneas.Std.core.default.DefaultArray 8#usize mid.p256.AffineMontPoint.Insts.CoreDefaultDefault) =
     Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness p256_ecdsa_public_key_new_asn1 using witness.p256EcdsaNewAsn1

/-- info: rind.witness.derDecodeSec1 witnesses rind.der.decodeSec1_der; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.decodeSec1_der using rind.witness.derDecodeSec1

/-- info: 'rind.der.decodeSec1_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.decodeSec1_der

/-- info: 'rind.der.decodeSec1Pkcs8_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms rind.der.decodeSec1Pkcs8_der

/-- info: rind.witness.derPkcs1Components witnesses rind.der.pkcs1Components_der; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.pkcs1Components_der using rind.witness.derPkcs1Components

/-- info: 'rind.der.pkcs1Components_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.pkcs1Components_der

/-- info: rind.witness.derReadSpki witnesses rind.der.readSpki_der; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.readSpki_der using rind.witness.derReadSpki

/-- info: 'rind.der.readSpki_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.readSpki_der

/-- info: 'rind.x86_64.p256_ecdsa_public_key_new_asn1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p256_spec,
 bignum_mod_n256_spec,
 bignum_modinv_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_spec,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 finish_padded_spec,
 p256_montjadd_alt_spec,
 p256_montjadd_spec,
 p256_montjdouble_alt_spec,
 p256_montjdouble_spec,
 p256_montjmixadd_alt_spec,
 p256_montjmixadd_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec,
 vg_p256_verify_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_public_key_new_asn1

/-- info: 'rind.x86_64.p384_ecdsa_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec,
 bignum_demont_p384_alt_spec,
 bignum_demont_p384_spec,
 bignum_eq_spec,
 bignum_inv_p384_spec,
 bignum_mod_n384_spec,
 bignum_montmul_p384_alt_spec,
 bignum_montmul_p384_spec,
 bignum_montsqr_p384_alt_spec,
 bignum_montsqr_p384_spec,
 bignum_mux_spec,
 bignum_neg_p384_spec,
 bignum_tomont_p384_alt_spec,
 bignum_tomont_p384_spec,
 p384_montjdouble_alt_spec,
 p384_montjdouble_spec,
 p384_montjmixadd_alt_spec,
 p384_montjmixadd_spec,
 vg_p384_public_key_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms p384_ecdsa_generate

/-- info: 'rind.x86_64.p384_ecdsa_from_scalar_and_public_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec,
 bignum_demont_p384_alt_spec,
 bignum_demont_p384_spec,
 bignum_eq_spec,
 bignum_inv_p384_spec,
 bignum_mod_n384_spec,
 bignum_montmul_p384_alt_spec,
 bignum_montmul_p384_spec,
 bignum_montsqr_p384_alt_spec,
 bignum_montsqr_p384_spec,
 bignum_mux_spec,
 bignum_neg_p384_spec,
 bignum_tomont_p384_alt_spec,
 bignum_tomont_p384_spec,
 p384_montjdouble_alt_spec,
 p384_montjdouble_spec,
 p384_montjmixadd_alt_spec,
 p384_montjmixadd_spec,
 vg_p384_public_key_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms p384_ecdsa_from_scalar_and_public_key

/-- info: 'rind.x86_64.p384_ecdsa_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec,
 bignum_demont_p384_alt_spec,
 bignum_demont_p384_spec,
 bignum_eq_spec,
 bignum_inv_p384_spec,
 bignum_mod_n384_spec,
 bignum_montmul_p384_alt_spec,
 bignum_montmul_p384_spec,
 bignum_montsqr_p384_alt_spec,
 bignum_montsqr_p384_spec,
 bignum_mux_spec,
 bignum_neg_p384_spec,
 bignum_tomont_p384_alt_spec,
 bignum_tomont_p384_spec,
 p384_montjdouble_alt_spec,
 p384_montjdouble_spec,
 p384_montjmixadd_alt_spec,
 p384_montjmixadd_spec,
 vg_p384_public_key_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms p384_ecdsa_from_pkcs8

/-- info: 'rind.x86_64.p384_ecdsa_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec,
 bignum_demont_p384_alt_spec,
 bignum_demont_p384_spec,
 bignum_eq_spec,
 bignum_inv_p384_spec,
 bignum_mod_n384_spec,
 bignum_montmul_p384_alt_spec,
 bignum_montmul_p384_spec,
 bignum_montsqr_p384_alt_spec,
 bignum_montsqr_p384_spec,
 bignum_mux_spec,
 bignum_neg_p384_spec,
 bignum_tomont_p384_alt_spec,
 bignum_tomont_p384_spec,
 p384_montjdouble_alt_spec,
 p384_montjdouble_spec,
 p384_montjmixadd_alt_spec,
 p384_montjmixadd_spec,
 vg_p384_public_key_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms p384_ecdsa_from_sec1

/-- info: 'rind.x86_64.p384_ecdsa_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec,
 bignum_demont_p384_alt_spec,
 bignum_demont_p384_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p384_spec,
 bignum_mod_n384_spec,
 bignum_modadd_spec,
 bignum_modinv_spec,
 bignum_montmul_p384_alt_spec,
 bignum_montmul_p384_spec,
 bignum_montmul_spec,
 bignum_montsqr_p384_alt_spec,
 bignum_montsqr_p384_spec,
 bignum_mux_spec,
 bignum_neg_p384_spec,
 bignum_tomont_p384_alt_spec,
 bignum_tomont_p384_spec,
 compress_avx_spec,
 p384_montjdouble_alt_spec,
 p384_montjdouble_spec,
 p384_montjmixadd_alt_spec,
 p384_montjmixadd_spec,
 sha512_block_data_order_avx2_spec,
 vg_p384_public_key_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms p384_ecdsa_sign

/-- info: rind.x86_64.witness.p384EcdsaPublic witnesses rind.x86_64.p384_ecdsa_key_pair_public_key; outside facts: [∃ c,
   low.generic.reuse_cache.ReuseCache.new high.ecdsa.EncodedPoint.Insts.CoreDefaultDefault = Aeneas.Std.Result.ok c,
 ∃ c,
   low.generic.reuse_cache.ReuseCache.new
       (Aeneas.Std.core.default.DefaultArray 8#usize mid.p384.AffineMontPoint.Insts.CoreDefaultDefault) =
     Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness p384_ecdsa_key_pair_public_key using witness.p384EcdsaPublic

/-- info: 'rind.x86_64.p384_ecdsa_key_pair_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p384_ecdsa_key_pair_public_key

/-- info: rind.x86_64.witness.p384EcdsaVerify witnesses rind.x86_64.p384_ecdsa_key_pair_verify; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok (some t),
 ∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t)),
 ∃ c, low.generic.reuse_cache.ReuseCache.new high.ecdsa.EncodedPoint.Insts.CoreDefaultDefault = Aeneas.Std.Result.ok c,
 ∃ c,
   low.generic.reuse_cache.ReuseCache.new
       (Aeneas.Std.core.default.DefaultArray 8#usize mid.p384.AffineMontPoint.Insts.CoreDefaultDefault) =
     Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness p384_ecdsa_key_pair_verify using witness.p384EcdsaVerify

/-- info: 'rind.x86_64.p384_ecdsa_key_pair_verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_demont_p384_alt_spec,
 bignum_demont_p384_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p384_spec,
 bignum_mod_n384_spec,
 bignum_modinv_spec,
 bignum_montmul_p384_alt_spec,
 bignum_montmul_p384_spec,
 bignum_montmul_spec,
 bignum_montsqr_p384_alt_spec,
 bignum_montsqr_p384_spec,
 bignum_neg_p384_spec,
 bignum_tomont_p384_alt_spec,
 bignum_tomont_p384_spec,
 compress_avx_spec,
 p384_montjadd_alt_spec,
 p384_montjadd_spec,
 p384_montjdouble_alt_spec,
 p384_montjdouble_spec,
 p384_montjmixadd_alt_spec,
 p384_montjmixadd_spec,
 sha512_block_data_order_avx2_spec,
 vg_p384_verify_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_key_pair_verify

/-- info: rind.x86_64.witness.p384EcdsaNew witnesses rind.x86_64.p384_ecdsa_public_key_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok (some t),
 ∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t)),
 ∃ c,
   low.generic.reuse_cache.ReuseCache.new
       (Aeneas.Std.core.default.DefaultArray 8#usize mid.p384.AffineMontPoint.Insts.CoreDefaultDefault) =
     Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness p384_ecdsa_public_key_new using witness.p384EcdsaNew

/-- info: 'rind.x86_64.p384_ecdsa_public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec,
 bignum_demont_p384_alt_spec,
 bignum_demont_p384_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p384_spec,
 bignum_mod_n384_spec,
 bignum_modinv_spec,
 bignum_montmul_p384_alt_spec,
 bignum_montmul_p384_spec,
 bignum_montmul_spec,
 bignum_montsqr_p384_alt_spec,
 bignum_montsqr_p384_spec,
 bignum_neg_p384_spec,
 bignum_tomont_p384_alt_spec,
 bignum_tomont_p384_spec,
 compress_avx_spec,
 p384_montjadd_alt_spec,
 p384_montjadd_spec,
 p384_montjdouble_alt_spec,
 p384_montjdouble_spec,
 p384_montjmixadd_alt_spec,
 p384_montjmixadd_spec,
 sha512_block_data_order_avx2_spec,
 vg_p384_verify_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_public_key_new

/-- info: rind.x86_64.witness.p384EcdsaNewAsn1 witnesses rind.x86_64.p384_ecdsa_public_key_new_asn1; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok (some t),
 ∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t)),
 ∃ c,
   low.generic.reuse_cache.ReuseCache.new
       (Aeneas.Std.core.default.DefaultArray 8#usize mid.p384.AffineMontPoint.Insts.CoreDefaultDefault) =
     Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness p384_ecdsa_public_key_new_asn1 using witness.p384EcdsaNewAsn1

/-- info: 'rind.x86_64.p384_ecdsa_public_key_new_asn1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec,
 bignum_demont_p384_alt_spec,
 bignum_demont_p384_spec,
 bignum_demont_spec,
 bignum_eq_spec,
 bignum_inv_p384_spec,
 bignum_mod_n384_spec,
 bignum_modinv_spec,
 bignum_montmul_p384_alt_spec,
 bignum_montmul_p384_spec,
 bignum_montmul_spec,
 bignum_montsqr_p384_alt_spec,
 bignum_montsqr_p384_spec,
 bignum_neg_p384_spec,
 bignum_tomont_p384_alt_spec,
 bignum_tomont_p384_spec,
 compress_avx_spec,
 p384_montjadd_alt_spec,
 p384_montjadd_spec,
 p384_montjdouble_alt_spec,
 p384_montjdouble_spec,
 p384_montjmixadd_alt_spec,
 p384_montjmixadd_spec,
 sha512_block_data_order_avx2_spec,
 vg_p384_verify_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_public_key_new_asn1

-- The RSA loaders call opaque functions using earlier results.
/-- info: 'rind.x86_64.rsa_signature_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_spec,
 rsa_vg_precompute_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms rsa_signature_new_spec

/-- info: 'rind.x86_64.rsa_signature_from_spki_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_spec,
 rsa_vg_precompute_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms rsa_signature_from_spki_spec

/-- info: 'rind.x86_64.rsa_signature_from_components_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_spec,
 rsa_vg_precompute_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms rsa_signature_from_components_spec

/-- info: rind.x86_64.witness.rsaPkcs1 witnesses rind.x86_64.rsa_pkcs1_sha256_verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ t,
   low.x86_64.cpu.HaveAvx512ForRsa.check =
     Aeneas.Std.Result.ok
       t]; additional axioms: [rind.x86_64.bignum_emontredc_8n_spec,
 rind.x86_64.bignum_kmul_16_32_spec,
 rind.x86_64.bignum_kmul_32_64_spec,
 rind.x86_64.bignum_ksqr_16_32_spec,
 rind.x86_64.bignum_ksqr_32_64_spec,
 rind.x86_64.bignum_optsub_spec] -/
#guard_msgs in
#check_witness rsa_pkcs1_sha256_verify_spec using witness.rsaPkcs1
  with [bignum_emontredc_8n_spec, bignum_kmul_16_32_spec, bignum_kmul_32_64_spec,
    bignum_ksqr_16_32_spec, bignum_ksqr_32_64_spec, bignum_optsub_spec]

/-- info: 'rind.x86_64.rsa_pkcs1_sha256_verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec,
 bignum_negmodinv_spec,
 finish_padded_spec,
 rsa_ifma_public_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec] -/
#guard_msgs in
#print axioms rsa_pkcs1_sha256_verify_spec

/-- info: rind.x86_64.witness.rsaPss witnesses rind.x86_64.rsa_pss_sha256_verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ t,
   low.x86_64.cpu.HaveAvx512ForRsa.check =
     Aeneas.Std.Result.ok
       t]; additional axioms: [rind.x86_64.bignum_emontredc_8n_spec,
 rind.x86_64.bignum_kmul_16_32_spec,
 rind.x86_64.bignum_kmul_32_64_spec,
 rind.x86_64.bignum_ksqr_16_32_spec,
 rind.x86_64.bignum_ksqr_32_64_spec,
 rind.x86_64.bignum_optsub_spec] -/
#guard_msgs in
#check_witness rsa_pss_sha256_verify_spec using witness.rsaPss
  with [bignum_emontredc_8n_spec, bignum_kmul_16_32_spec, bignum_kmul_32_64_spec,
    bignum_ksqr_16_32_spec, bignum_ksqr_32_64_spec, bignum_optsub_spec]

/-- info: 'rind.x86_64.rsa_pss_sha256_verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec,
 bignum_negmodinv_spec,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 finish_padded_spec,
 rsa_ifma_public_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec] -/
#guard_msgs in
#print axioms rsa_pss_sha256_verify_spec

/-- info: rind.x86_64.witness.rsa2048Mont witnesses rind.x86_64.rsa2048_mont_products; outside facts: [∃ t,
   low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness rsa2048_mont_products using witness.rsa2048Mont

/-- info: 'rind.x86_64.rsa2048_mont_products' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec,
 bignum_emontredc_8n_spec,
 bignum_kmul_16_32_spec,
 bignum_kmul_32_64_spec,
 bignum_ksqr_16_32_spec,
 bignum_ksqr_32_64_spec,
 bignum_optsub_spec] -/
#guard_msgs in
#print axioms rsa2048_mont_products

/-- info: rind.x86_64.witness.mont witnesses rind.x86_64.mont_products; outside facts: [∃ o,
   low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness mont_products using witness.mont

/-- info: 'rind.x86_64.mont_products' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec,
 bignum_emontredc_8n_spec,
 bignum_kmul_16_32_spec,
 bignum_kmul_32_64_spec,
 bignum_ksqr_16_32_spec,
 bignum_ksqr_32_64_spec,
 bignum_optsub_spec,
 mul4x_spec,
 mulx4x_spec,
 nohw_spec,
 sqr8x_spec,
 sqrx8x_spec] -/
#guard_msgs in
#print axioms mont_products

/-- info: rind.x86_64.witness.rsa2048Private witnesses rind.x86_64.private_op_rsa2048_spec; outside facts: [∃ o,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok o,
 ∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness private_op_rsa2048_spec using witness.rsa2048Private

/-- info: 'rind.x86_64.private_op_rsa2048_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_spec,
 bignum_cmp_lt_spec,
 bignum_copy_row_from_table_spec,
 bignum_digitsize_spec,
 bignum_emontredc_8n_spec,
 bignum_eq_spec,
 bignum_kmul_16_32_spec,
 bignum_kmul_32_64_spec,
 bignum_ksqr_16_32_spec,
 bignum_ksqr_32_64_spec,
 bignum_modsub_spec,
 bignum_montredc_spec,
 bignum_mul_spec,
 bignum_negmodinv_spec,
 bignum_optsub_spec,
 ifma_crt_spec,
 rsa_ifma_public_spec] -/
#guard_msgs in
#print axioms private_op_rsa2048_spec

/-- info: rind.x86_64.witness.rsaPrivateNew witnesses rind.x86_64.rsa_private_key_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 low.x86_64.cpu.HaveAvx512ForRsa.check =
   Aeneas.Std.Result.ok
     none]; additional axioms: [rind.x86_64.bignum_emontredc_8n_spec,
 rind.x86_64.bignum_kmul_16_32_spec,
 rind.x86_64.bignum_kmul_32_64_spec,
 rind.x86_64.bignum_ksqr_16_32_spec,
 rind.x86_64.bignum_ksqr_32_64_spec,
 rind.x86_64.mul4x_spec,
 rind.x86_64.mulx4x_spec,
 rind.x86_64.nohw_spec,
 rind.x86_64.sqr8x_spec,
 rind.x86_64.sqrx8x_spec] -/
#guard_msgs in
#check_witness rsa_private_key_new_spec using witness.rsaPrivateNew with [
  bignum_emontredc_8n_spec, bignum_kmul_16_32_spec, bignum_kmul_32_64_spec,
  bignum_ksqr_16_32_spec, bignum_ksqr_32_64_spec, mul4x_spec, mulx4x_spec,
  nohw_spec, sqr8x_spec, sqrx8x_spec]

/-- info: 'rind.x86_64.rsa_private_key_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_bitsize_spec,
 bignum_cmp_lt_spec,
 bignum_eq_spec,
 bignum_montifier_spec,
 bignum_montredc_spec,
 bignum_mul_spec,
 bignum_negmodinv_spec,
 bignum_optsub_spec,
 rsa_vg_precompute_spec,
 word_recip_spec] -/
#guard_msgs in
#print axioms rsa_private_key_new_spec

/-- info: rind.x86_64.witness.sha3Digest witnesses rind.x86_64.sha3_family_digest; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness sha3_family_digest using witness.sha3Digest

/-- info: 'rind.x86_64.sha3_family_digest' depends on axioms: [propext, Classical.choice, Quot.sound, sha3_keccak_f1600_spec] -/
#guard_msgs in
#print axioms sha3_family_digest

/-- info: rind.x86_64.witness.sha3Context witnesses rind.x86_64.sha3_family_context; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness sha3_family_context using witness.sha3Context

/-- info: 'rind.x86_64.sha3_family_context' depends on axioms: [propext, Classical.choice, Quot.sound, sha3_keccak_f1600_spec] -/
#guard_msgs in
#print axioms sha3_family_context

/-- info: rind.witness.noArguments witnesses rind.x86_64.sha3Family_fips202; outside facts: [] -/
#guard_msgs in
#check_witness sha3Family_fips202 using rind.witness.noArguments

/-- info: 'rind.x86_64.sha3Family_fips202' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha3Family_fips202

/-- info: rind.x86_64.witness.spongeNew witnesses rind.x86_64.sponge_new_spec; outside facts: [] -/
#guard_msgs in
#check_witness sponge_new_spec using witness.spongeNew

/-- info: 'rind.x86_64.sponge_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sponge_new_spec

/-- info: rind.x86_64.witness.absorb witnesses rind.x86_64.sponge_absorb_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness sponge_absorb_spec using witness.absorb

/-- info: 'rind.x86_64.sponge_absorb_spec' depends on axioms: [propext, Classical.choice, Quot.sound, sha3_keccak_f1600_spec] -/
#guard_msgs in
#print axioms sponge_absorb_spec

/-- info: rind.x86_64.witness.spongeFinish witnesses rind.x86_64.sponge_finish_spec; outside facts: [] -/
#guard_msgs in
#check_witness sponge_finish_spec using witness.spongeFinish

/-- info: 'rind.x86_64.sponge_finish_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sponge_finish_spec

/-- info: rind.x86_64.witness.squeeze witnesses rind.x86_64.squeezing_squeeze_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness squeezing_squeeze_spec using witness.squeeze

/-- info: 'rind.x86_64.squeezing_squeeze_spec' depends on axioms: [propext, Classical.choice, Quot.sound, sha3_keccak_f1600_spec] -/
#guard_msgs in
#print axioms squeezing_squeeze_spec

/-- info: rind.x86_64.witness.shake128New witnesses rind.x86_64.shake128x4_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness shake128x4_new_spec using witness.shake128New

/-- info: 'rind.x86_64.shake128x4_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec] -/
#guard_msgs in
#print axioms shake128x4_new_spec

/-- info: rind.x86_64.witness.shake128Squeeze witnesses rind.x86_64.shake128x4_squeeze_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness shake128x4_squeeze_spec using witness.shake128Squeeze

/-- info: 'rind.x86_64.shake128x4_squeeze_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec] -/
#guard_msgs in
#print axioms shake128x4_squeeze_spec

/-- info: rind.x86_64.witness.shake256Batch witnesses rind.x86_64.shake256_batch_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness shake256_batch_spec using witness.shake256Batch

/-- info: 'rind.x86_64.shake256_batch_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec] -/
#guard_msgs in
#print axioms shake256_batch_spec

/-- info: rind.x86_64.witness.shake256x4 witnesses rind.x86_64.keccak4x.shake256_spec; outside facts: [] -/
#guard_msgs in
#check_witness keccak4x.shake256_spec using witness.shake256x4

/-- info: 'rind.x86_64.keccak4x.shake256_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms keccak4x.shake256_spec

/-- info: rind.x86_64.witness.shake256x4Vl witnesses rind.x86_64.keccak4x.shake256_vl_spec; outside facts: [] -/
#guard_msgs in
#check_witness keccak4x.shake256_vl_spec using witness.shake256x4Vl

/-- info: 'rind.x86_64.keccak4x.shake256_vl_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms keccak4x.shake256_vl_spec

/-- info: rind.x86_64.witness.shake256x8 witnesses rind.x86_64.keccak8.shake256_spec; outside facts: [] -/
#guard_msgs in
#check_witness keccak8.shake256_spec using witness.shake256x8

/-- info: 'rind.x86_64.keccak8.shake256_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms keccak8.shake256_spec

/-- info: rind.x86_64.witness.kekNew witnesses rind.x86_64.kek_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s] -/
#guard_msgs in
#check_witness kek_new_spec using witness.kekNew

/-- info: 'rind.x86_64.kek_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kek_new_spec

/-- info: rind.x86_64.witness.kekWrap witnesses rind.x86_64.kek_wrap_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s] -/
#guard_msgs in
#check_witness kek_wrap_spec using witness.kekWrap

/-- info: 'rind.x86_64.kek_wrap_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kek_wrap_spec

/-- info: rind.x86_64.witness.kekUnwrap witnesses rind.x86_64.kek_unwrap_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness kek_unwrap_spec using witness.kekUnwrap

/-- info: 'rind.x86_64.kek_unwrap_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec,
 ct_compare_bytes_spec] -/
#guard_msgs in
#print axioms kek_unwrap_spec

/-- info: rind.x86_64.witness.kekWrapPadded witnesses rind.x86_64.kek_wrap_padded_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s] -/
#guard_msgs in
#check_witness kek_wrap_padded_spec using witness.kekWrapPadded

/-- info: 'rind.x86_64.kek_wrap_padded_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kek_wrap_padded_spec

/-- info: rind.x86_64.witness.kekUnwrapPadded witnesses rind.x86_64.kek_unwrap_padded_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness kek_unwrap_padded_spec using witness.kekUnwrapPadded

/-- info: 'rind.x86_64.kek_unwrap_padded_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec,
 ct_compare_bytes_spec] -/
#guard_msgs in
#print axioms kek_unwrap_padded_spec

/-- info: rind.x86_64.witness.kekWrapKey witnesses rind.x86_64.kek_wrap_key_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s] -/
#guard_msgs in
#check_witness kek_wrap_key_spec using witness.kekWrapKey

/-- info: 'rind.x86_64.kek_wrap_key_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kek_wrap_key_spec

/-- info: rind.x86_64.witness.kekUnwrapKey witnesses rind.x86_64.kek_unwrap_key_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness kek_unwrap_key_spec using witness.kekUnwrapKey

/-- info: 'rind.x86_64.kek_unwrap_key_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec,
 ct_compare_bytes_spec] -/
#guard_msgs in
#print axioms kek_unwrap_key_spec

/-- info: rind.x86_64.witness.aesModeNew witnesses rind.x86_64.expand_key_mode_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s] -/
#guard_msgs in
#check_witness expand_key_mode_spec using witness.aesModeNew

/-- info: 'rind.x86_64.expand_key_mode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms expand_key_mode_spec

/-- info: rind.x86_64.witness.aesModeDecNew witnesses rind.x86_64.dec_key_new_mode_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s] -/
#guard_msgs in
#check_witness dec_key_new_mode_spec using witness.aesModeDecNew

/-- info: 'rind.x86_64.dec_key_new_mode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dec_key_new_mode_spec

/-- info: rind.x86_64.witness.aesCtr witnesses rind.x86_64.aes_ctr_apply_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s,
 build.isLinuxGnu = Aeneas.Std.Result.ok true,
 low.x86_64.cpu.HaveVaesForVgAesCtr.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness aes_ctr_apply_spec using witness.aesCtr

/-- info: 'rind.x86_64.aes_ctr_apply_spec' depends on axioms: [propext, Classical.choice, Quot.sound, hw_ctr32_spec] -/
#guard_msgs in
#print axioms aes_ctr_apply_spec

/-- info: rind.x86_64.witness.aesCbcEncrypt witnesses rind.x86_64.aes_cbc_encrypt_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s,
 build.isLinuxGnu = Aeneas.Std.Result.ok true] -/
#guard_msgs in
#check_witness aes_cbc_encrypt_spec using witness.aesCbcEncrypt

/-- info: 'rind.x86_64.aes_cbc_encrypt_spec' depends on axioms: [propext, Classical.choice, Quot.sound, hw_cbc_encrypt_spec] -/
#guard_msgs in
#print axioms aes_cbc_encrypt_spec

/-- info: rind.x86_64.witness.aesCbcDecrypt witnesses rind.x86_64.aes_cbc_decrypt_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s,
 build.isLinuxGnu = Aeneas.Std.Result.ok true,
 low.x86_64.cpu.HaveVaesForAesCbc.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness aes_cbc_decrypt_spec using witness.aesCbcDecrypt

/-- info: 'rind.x86_64.aes_cbc_decrypt_spec' depends on axioms: [propext, Classical.choice, Quot.sound, hw_cbc_decrypt_spec] -/
#guard_msgs in
#print axioms aes_cbc_decrypt_spec

/-- info: rind.x86_64.witness.aesCtrNew witnesses rind.x86_64.aes_ctr_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s] -/
#guard_msgs in
#check_witness aes_ctr_new_spec using witness.aesCtrNew

/-- info: 'rind.x86_64.aes_ctr_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_ctr_new_spec

/-- info: rind.x86_64.witness.aesCtrApi witnesses rind.x86_64.aes_ctr_apply_keystream_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s,
 build.isLinuxGnu = Aeneas.Std.Result.ok true,
 low.x86_64.cpu.HaveVaesForVgAesCtr.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness aes_ctr_apply_keystream_spec using witness.aesCtrApi

/-- info: 'rind.x86_64.aes_ctr_apply_keystream_spec' depends on axioms: [propext, Classical.choice, Quot.sound, hw_ctr32_spec] -/
#guard_msgs in
#print axioms aes_ctr_apply_keystream_spec

/-- info: rind.x86_64.witness.aesCbcNew witnesses rind.x86_64.aes_cbc_encrypting_key_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s] -/
#guard_msgs in
#check_witness aes_cbc_encrypting_key_new_spec using witness.aesCbcNew

/-- info: 'rind.x86_64.aes_cbc_encrypting_key_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_cbc_encrypting_key_new_spec

/-- info: rind.x86_64.witness.aesCbcDecNew witnesses rind.x86_64.aes_cbc_decrypting_key_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s] -/
#guard_msgs in
#check_witness aes_cbc_decrypting_key_new_spec using witness.aesCbcDecNew

/-- info: 'rind.x86_64.aes_cbc_decrypting_key_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_cbc_decrypting_key_new_spec

/-- info: rind.x86_64.witness.aesCbcEncryptBlocks witnesses rind.x86_64.aes_cbc_encrypt_blocks_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s,
 build.isLinuxGnu = Aeneas.Std.Result.ok true] -/
#guard_msgs in
#check_witness aes_cbc_encrypt_blocks_spec using witness.aesCbcEncryptBlocks

/-- info: 'rind.x86_64.aes_cbc_encrypt_blocks_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 hw_cbc_encrypt_spec] -/
#guard_msgs in
#print axioms aes_cbc_encrypt_blocks_spec

/-- info: rind.x86_64.witness.aesCbcDecryptBlocks witnesses rind.x86_64.aes_cbc_decrypt_blocks_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s,
 build.isLinuxGnu = Aeneas.Std.Result.ok true,
 low.x86_64.cpu.HaveVaesForAesCbc.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness aes_cbc_decrypt_blocks_spec using witness.aesCbcDecryptBlocks

/-- info: 'rind.x86_64.aes_cbc_decrypt_blocks_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 hw_cbc_decrypt_spec] -/
#guard_msgs in
#print axioms aes_cbc_decrypt_blocks_spec

/-- info: rind.x86_64.witness.aesCbcEncryptVec witnesses rind.x86_64.aes_cbc_encrypt_vec_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s,
 build.isLinuxGnu = Aeneas.Std.Result.ok true] -/
#guard_msgs in
#check_witness aes_cbc_encrypt_vec_spec using witness.aesCbcEncryptVec

/-- info: 'rind.x86_64.aes_cbc_encrypt_vec_spec' depends on axioms: [propext, Classical.choice, Quot.sound, hw_cbc_encrypt_spec] -/
#guard_msgs in
#print axioms aes_cbc_encrypt_vec_spec

/-- info: rind.x86_64.witness.aesCbcDecryptApi witnesses rind.x86_64.aes_cbc_decrypting_key_decrypt_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s,
 build.isLinuxGnu = Aeneas.Std.Result.ok true,
 low.x86_64.cpu.HaveVaesForAesCbc.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness aes_cbc_decrypting_key_decrypt_spec using witness.aesCbcDecryptApi

/-- info: 'rind.x86_64.aes_cbc_decrypting_key_decrypt_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 hw_cbc_decrypt_spec] -/
#guard_msgs in
#print axioms aes_cbc_decrypting_key_decrypt_spec

/-- info: rind.x86_64.witness.p256Select witnesses rind.x86_64.bignum_aff_point_select_p256_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness bignum_aff_point_select_p256_spec using witness.p256Select

/-- info: 'rind.x86_64.bignum_aff_point_select_p256_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignum_aff_point_select_p256_spec

/-- info: rind.x86_64.witness.p384Select witnesses rind.x86_64.bignum_aff_point_select_p384_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness bignum_aff_point_select_p384_spec using witness.p384Select

/-- info: 'rind.x86_64.bignum_aff_point_select_p384_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignum_aff_point_select_p384_spec

/-- info: rind.x86_64.witness.p521Select witnesses rind.x86_64.bignum_aff_point_select_p521_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness bignum_aff_point_select_p521_spec using witness.p521Select

/-- info: 'rind.x86_64.bignum_aff_point_select_p521_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignum_aff_point_select_p521_spec

/-- info: rind.x86_64.witness.p384Select16 witnesses rind.x86_64.bignum_aff_point_select_p384_rows16; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness bignum_aff_point_select_p384_rows16 using witness.p384Select16

/-- info: 'rind.x86_64.bignum_aff_point_select_p384_rows16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignum_aff_point_select_p384_rows16

/-- info: rind.witness.noArguments witnesses rind.x86_64.P256Base.tabulated; outside facts: [] -/
#guard_msgs in
#check_witness P256Base.tabulated using rind.witness.noArguments

/-- info: 'rind.x86_64.P256Base.tabulated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms P256Base.tabulated

/-- info: rind.x86_64.witness.p256FirstRow witnesses rind.x86_64.P256Base.first_row; outside facts: [] -/
#guard_msgs in
#check_witness P256Base.first_row using witness.p256FirstRow

/-- info: 'rind.x86_64.P256Base.first_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms P256Base.first_row

/-- info: rind.x86_64.witness.p256JacBase witnesses rind.x86_64.P256Base.jac_base_multiply_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness P256Base.jac_base_multiply_spec using witness.p256JacBase

/-- info: 'rind.x86_64.P256Base.jac_base_multiply_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 p256_point_add_affine_spec] -/
#guard_msgs in
#print axioms P256Base.jac_base_multiply_spec

/-- info: rind.x86_64.witness.p256Base witnesses rind.x86_64.P256Base.base_multiply_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness P256Base.base_multiply_spec using witness.p256Base

/-- info: 'rind.x86_64.P256Base.base_multiply_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_inv_p256_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 p256_point_add_affine_spec] -/
#guard_msgs in
#print axioms P256Base.base_multiply_spec

/-- info: rind.x86_64.witness.mlkemDecompress witnesses rind.x86_64.MlKemCoding.decompress_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemCoding.decompress_spec using witness.mlkemDecompress

/-- info: 'rind.x86_64.MlKemCoding.decompress_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCoding.decompress_spec

/-- info: rind.x86_64.witness.bytes32 witnesses rind.x86_64.MlKemCoding.from_message_bits_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemCoding.from_message_bits_spec using witness.bytes32

/-- info: 'rind.x86_64.MlKemCoding.from_message_bits_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCoding.from_message_bits_spec

/-- info: rind.x86_64.witness.mlkemToMessage witnesses rind.x86_64.MlKemCoding.to_message_bits_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemCoding.to_message_bits_spec using witness.mlkemToMessage

/-- info: 'rind.x86_64.MlKemCoding.to_message_bits_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCoding.to_message_bits_spec

/-- info: rind.x86_64.witness.mlkemCbd2 witnesses rind.x86_64.MlKemCoding.sample_cbd2_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemCoding.sample_cbd2_spec using witness.mlkemCbd2

/-- info: 'rind.x86_64.MlKemCoding.sample_cbd2_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCoding.sample_cbd2_spec

/-- info: rind.x86_64.witness.mlkemCbd3 witnesses rind.x86_64.MlKemCoding.sample_cbd3_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemCoding.sample_cbd3_spec using witness.mlkemCbd3

/-- info: 'rind.x86_64.MlKemCoding.sample_cbd3_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCoding.sample_cbd3_spec

/-- info: rind.x86_64.witness.mlkemCompress witnesses rind.x86_64.MlKemGeneric.compress_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemGeneric.compress_spec using witness.mlkemCompress

/-- info: 'rind.x86_64.MlKemGeneric.compress_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemGeneric.compress_spec

/-- info: rind.x86_64.witness.mlkemCompress4 witnesses rind.x86_64.MlKemGeneric.mlkem_compress_d4_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemGeneric.mlkem_compress_d4_spec using witness.mlkemCompress4

/-- info: 'rind.x86_64.MlKemGeneric.mlkem_compress_d4_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemGeneric.mlkem_compress_d4_spec

/-- info: rind.x86_64.witness.mlkemCompress5 witnesses rind.x86_64.MlKemGeneric.mlkem_compress_d5_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemGeneric.mlkem_compress_d5_spec using witness.mlkemCompress5

/-- info: 'rind.x86_64.MlKemGeneric.mlkem_compress_d5_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemGeneric.mlkem_compress_d5_spec

/-- info: rind.x86_64.witness.mlkemCompress10 witnesses rind.x86_64.MlKemGeneric.mlkem_compress_d10_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemGeneric.mlkem_compress_d10_spec using witness.mlkemCompress10

/-- info: 'rind.x86_64.MlKemGeneric.mlkem_compress_d10_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemGeneric.mlkem_compress_d10_spec

/-- info: rind.x86_64.witness.mlkemCompress11 witnesses rind.x86_64.MlKemGeneric.mlkem_compress_d11_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemGeneric.mlkem_compress_d11_spec using witness.mlkemCompress11

/-- info: 'rind.x86_64.MlKemGeneric.mlkem_compress_d11_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemGeneric.mlkem_compress_d11_spec

/-- info: rind.x86_64.witness.mlKemAvx2.reduceFallback witnesses rind.x86_64.MlKemPortable.mlkem_reduce_fallback_spec; outside facts: [low.x86_64.cpu.HaveAvx2.check =
   Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness MlKemPortable.mlkem_reduce_fallback_spec using witness.mlKemAvx2.reduceFallback

/-- info: 'rind.x86_64.MlKemPortable.mlkem_reduce_fallback_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemPortable.mlkem_reduce_fallback_spec

/-- info: rind.x86_64.witness.mlKemAvx2.tomontFallback witnesses rind.x86_64.MlKemPortable.mlkem_tomont_fallback_spec; outside facts: [low.x86_64.cpu.HaveAvx2.check =
   Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness MlKemPortable.mlkem_tomont_fallback_spec using witness.mlKemAvx2.tomontFallback

/-- info: 'rind.x86_64.MlKemPortable.mlkem_tomont_fallback_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemPortable.mlkem_tomont_fallback_spec

-- The leakage contracts below are direct axiom declarations.
/-- info: 'rind.x86_64.vg_mlkem768_keygen_avx512_ct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_mlkem768_keygen_avx512_ct] -/
#guard_msgs in
#print axioms vg_mlkem768_keygen_avx512_ct

/-- info: 'rind.x86_64.vg_mlkem768_encaps_h_avx512_ct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_mlkem768_encaps_h_avx512_ct] -/
#guard_msgs in
#print axioms vg_mlkem768_encaps_h_avx512_ct

/-- info: 'rind.x86_64.vg_mlkem768_encaps_avx512_ct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_mlkem768_encaps_avx512_ct] -/
#guard_msgs in
#print axioms vg_mlkem768_encaps_avx512_ct

/-- info: 'rind.x86_64.vg_mlkem768_decaps_avx512_ct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_mlkem768_decaps_avx512_ct] -/
#guard_msgs in
#print axioms vg_mlkem768_decaps_avx512_ct

/-- info: 'rind.x86_64.vg_mlkem768_encaps_h_avx2_ct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_mlkem768_encaps_h_avx2_ct] -/
#guard_msgs in
#print axioms vg_mlkem768_encaps_h_avx2_ct

/-- info: 'rind.x86_64.vg_mlkem768_encaps_avx2_ct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_mlkem768_encaps_avx2_ct] -/
#guard_msgs in
#print axioms vg_mlkem768_encaps_avx2_ct

/-- info: 'rind.x86_64.vg_mlkem768_encaps_h_avx_ct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_mlkem768_encaps_h_avx_ct] -/
#guard_msgs in
#print axioms vg_mlkem768_encaps_h_avx_ct

/-- info: 'rind.x86_64.vg_mlkem768_encaps_avx_ct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_mlkem768_encaps_avx_ct] -/
#guard_msgs in
#print axioms vg_mlkem768_encaps_avx_ct

/-- info: 'rind.x86_64.vg_mlkem768_encaps_h_ct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_mlkem768_encaps_h_ct] -/
#guard_msgs in
#print axioms vg_mlkem768_encaps_h_ct

/-- info: 'rind.x86_64.vg_mlkem768_encaps_ct' depends on axioms: [propext, Classical.choice, Quot.sound, vg_mlkem768_encaps_ct] -/
#guard_msgs in
#print axioms vg_mlkem768_encaps_ct

/-- info: rind.x86_64.witness.mlkemSample witnesses rind.x86_64.MlKemCbd.sample_poly_cbd_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemCbd.sample_poly_cbd_spec using witness.mlkemSample

/-- info: 'rind.x86_64.MlKemCbd.sample_poly_cbd_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec] -/
#guard_msgs in
#print axioms MlKemCbd.sample_poly_cbd_spec

/-- info: rind.witness.ristrettoDecode witnesses rind.spec.ristretto255.decode_with_invsqrt; outside facts: [] -/
#guard_msgs in
#check_witness rind.spec.ristretto255.decode_with_invsqrt using rind.witness.ristrettoDecode

/-- info: rind.x86_64.witness.mlKemAvx2.qData witnesses rind.x86_64.MlKemRoutines.q_data_eq; outside facts: [] -/
#guard_msgs in
#check_witness MlKemRoutines.q_data_eq using witness.mlKemAvx2.qData

/-- info: 'rind.x86_64.MlKemRoutines.q_data_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemRoutines.q_data_eq

/-- info: rind.x86_64.witness.mlKemAvx2.ntt witnesses rind.x86_64.MlKemRoutines.mlkem_ntt_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_ntt_spec using witness.mlKemAvx2.ntt

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_ntt_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 MlKemRoutines.mlkem_ntt_axiom] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_ntt_spec

/-- info: rind.x86_64.witness.mlKemAvx2.intt witnesses rind.x86_64.MlKemRoutines.mlkem_intt_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_intt_spec using witness.mlKemAvx2.intt

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_intt_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 MlKemRoutines.mlkem_intt_axiom] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_intt_spec

/-- info: rind.x86_64.witness.mlKemAvx2.mulcacheCompute witnesses rind.x86_64.MlKemRoutines.mlkem_mulcache_compute_spec; outside facts: [∃
   t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_mulcache_compute_spec using witness.mlKemAvx2.mulcacheCompute

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_mulcache_compute_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 MlKemRoutines.mlkem_mulcache_compute_axiom] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_mulcache_compute_spec

/-- info: rind.x86_64.witness.mlKemAvx2.basemulK3 witnesses rind.x86_64.MlKemRoutines.mlkem_basemul_k3_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_basemul_k3_spec using witness.mlKemAvx2.basemulK3

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_basemul_k3_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 MlKemRoutines.mlkem_basemul_k3_axiom] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_basemul_k3_spec

/-- info: rind.x86_64.witness.mlKemAvx2.reduce witnesses rind.x86_64.MlKemRoutines.mlkem_reduce_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_reduce_spec using witness.mlKemAvx2.reduce

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_reduce_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 MlKemRoutines.mlkem_reduce_axiom] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_reduce_spec

/-- info: rind.x86_64.witness.mlKemAvx2.unpack witnesses rind.x86_64.MlKemRoutines.mlkem_unpack_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_unpack_spec using witness.mlKemAvx2.unpack

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_unpack_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 MlKemRoutines.mlkem_unpack_axiom] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_unpack_spec

/-- info: rind.x86_64.witness.mlKemAvx2.frombytes witnesses rind.x86_64.MlKemRoutines.mlkem_frombytes_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_frombytes_spec using witness.mlKemAvx2.frombytes

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_frombytes_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 MlKemRoutines.mlkem_frombytes_axiom] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_frombytes_spec

/-- info: rind.x86_64.witness.mlKemAvx2.tobytes witnesses rind.x86_64.MlKemRoutines.mlkem_tobytes_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_tobytes_spec using witness.mlKemAvx2.tobytes

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_tobytes_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 MlKemRoutines.mlkem_tobytes_axiom] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_tobytes_spec

/-- info: rind.x86_64.witness.mlKemAvx2.compressD10 witnesses rind.x86_64.MlKemRoutines.mlkem_compress_d10_spec; outside facts: [∃
   t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_compress_d10_spec using witness.mlKemAvx2.compressD10

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_compress_d10_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 MlKemRoutines.mlkem_compress_d10_axiom] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_compress_d10_spec

/-- info: rind.x86_64.witness.mlKemAvx2.compressD4 witnesses rind.x86_64.MlKemRoutines.mlkem_compress_d4_spec; outside facts: [∃
   t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_compress_d4_spec using witness.mlKemAvx2.compressD4

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_compress_d4_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 MlKemRoutines.mlkem_compress_d4_axiom] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_compress_d4_spec

/-- info: rind.x86_64.witness.mlKemAvx2.tomont witnesses rind.x86_64.MlKemRoutines.mlkem_tomont_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_tomont_spec using witness.mlKemAvx2.tomont

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_tomont_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 MlKemRoutines.mlkem_tomont_axiom] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_tomont_spec

/-- info: 'rind.x86_64.MlKemPke.kpke_decrypt_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 MlKemRoutines.mlkem_basemul_k2_axiom,
 MlKemRoutines.mlkem_basemul_k3_axiom,
 MlKemRoutines.mlkem_basemul_k4_axiom,
 MlKemRoutines.mlkem_frombytes_axiom,
 MlKemRoutines.mlkem_intt_axiom,
 MlKemRoutines.mlkem_mulcache_compute_axiom,
 MlKemRoutines.mlkem_ntt_axiom,
 MlKemRoutines.mlkem_reduce_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlKemPke.kpke_decrypt_fips

/-- info: 'rind.x86_64.MlKemEncrypt.kpke_encrypt_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_basemul_k2_axiom,
 MlKemRoutines.mlkem_basemul_k3_axiom,
 MlKemRoutines.mlkem_basemul_k4_axiom,
 MlKemRoutines.mlkem_compress_d10_axiom,
 MlKemRoutines.mlkem_compress_d11_axiom,
 MlKemRoutines.mlkem_compress_d4_axiom,
 MlKemRoutines.mlkem_compress_d5_axiom,
 MlKemRoutines.mlkem_intt_axiom,
 MlKemRoutines.mlkem_mulcache_compute_axiom,
 MlKemRoutines.mlkem_ntt_axiom,
 MlKemRoutines.mlkem_reduce_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlKemEncrypt.kpke_encrypt_fips

/-- info: 'rind.x86_64.MlKemSample.decoded_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_frombytes_axiom,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom,
 MlKemRoutines.mlkem_unpack_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlKemSample.decoded_new_spec

/-- info: 'rind.x86_64.MlKemKeygen.kpke_keygen_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_basemul_k2_axiom,
 MlKemRoutines.mlkem_basemul_k3_axiom,
 MlKemRoutines.mlkem_basemul_k4_axiom,
 MlKemRoutines.mlkem_mulcache_compute_axiom,
 MlKemRoutines.mlkem_ntt_axiom,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom,
 MlKemRoutines.mlkem_tobytes_axiom,
 MlKemRoutines.mlkem_tomont_axiom,
 MlKemRoutines.mlkem_unpack_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlKemKeygen.kpke_keygen_fips

/-- info: 'rind.x86_64.MlKemKem.encaps_rind_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_basemul_k2_axiom,
 MlKemRoutines.mlkem_basemul_k3_axiom,
 MlKemRoutines.mlkem_basemul_k4_axiom,
 MlKemRoutines.mlkem_compress_d10_axiom,
 MlKemRoutines.mlkem_compress_d11_axiom,
 MlKemRoutines.mlkem_compress_d4_axiom,
 MlKemRoutines.mlkem_compress_d5_axiom,
 MlKemRoutines.mlkem_intt_axiom,
 MlKemRoutines.mlkem_mulcache_compute_axiom,
 MlKemRoutines.mlkem_ntt_axiom,
 MlKemRoutines.mlkem_reduce_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlKemKem.encaps_rind_fips

/-- info: 'rind.x86_64.MlKemKem.decaps_rind_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_basemul_k2_axiom,
 MlKemRoutines.mlkem_basemul_k3_axiom,
 MlKemRoutines.mlkem_basemul_k4_axiom,
 MlKemRoutines.mlkem_compress_d10_axiom,
 MlKemRoutines.mlkem_compress_d11_axiom,
 MlKemRoutines.mlkem_compress_d4_axiom,
 MlKemRoutines.mlkem_compress_d5_axiom,
 MlKemRoutines.mlkem_frombytes_axiom,
 MlKemRoutines.mlkem_intt_axiom,
 MlKemRoutines.mlkem_mulcache_compute_axiom,
 MlKemRoutines.mlkem_ntt_axiom,
 MlKemRoutines.mlkem_reduce_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlKemKem.decaps_rind_fips

/-- info: 'rind.x86_64.MlKemKem.keygen_mitigated_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_basemul_k2_axiom,
 MlKemRoutines.mlkem_basemul_k3_axiom,
 MlKemRoutines.mlkem_basemul_k4_axiom,
 MlKemRoutines.mlkem_mulcache_compute_axiom,
 MlKemRoutines.mlkem_ntt_axiom,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom,
 MlKemRoutines.mlkem_tobytes_axiom,
 MlKemRoutines.mlkem_tomont_axiom,
 MlKemRoutines.mlkem_unpack_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlKemKem.keygen_mitigated_fips

/-- info: 'rind.x86_64.MlKemKem.decaps_mitigated_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_basemul_k2_axiom,
 MlKemRoutines.mlkem_basemul_k3_axiom,
 MlKemRoutines.mlkem_basemul_k4_axiom,
 MlKemRoutines.mlkem_compress_d10_axiom,
 MlKemRoutines.mlkem_compress_d11_axiom,
 MlKemRoutines.mlkem_compress_d4_axiom,
 MlKemRoutines.mlkem_compress_d5_axiom,
 MlKemRoutines.mlkem_frombytes_axiom,
 MlKemRoutines.mlkem_intt_axiom,
 MlKemRoutines.mlkem_mulcache_compute_axiom,
 MlKemRoutines.mlkem_ntt_axiom,
 MlKemRoutines.mlkem_reduce_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlKemKem.decaps_mitigated_fips

/-- info: 'rind.x86_64.MlKemKem.encaps_mitigated_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_basemul_k2_axiom,
 MlKemRoutines.mlkem_basemul_k3_axiom,
 MlKemRoutines.mlkem_basemul_k4_axiom,
 MlKemRoutines.mlkem_compress_d10_axiom,
 MlKemRoutines.mlkem_compress_d11_axiom,
 MlKemRoutines.mlkem_compress_d4_axiom,
 MlKemRoutines.mlkem_compress_d5_axiom,
 MlKemRoutines.mlkem_frombytes_axiom,
 MlKemRoutines.mlkem_intt_axiom,
 MlKemRoutines.mlkem_mulcache_compute_axiom,
 MlKemRoutines.mlkem_ntt_axiom,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom,
 MlKemRoutines.mlkem_unpack_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlKemKem.encaps_mitigated_fips

/-- info: 'rind.x86_64.MlKemKem.parse_mitigated_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_frombytes_axiom,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom,
 MlKemRoutines.mlkem_tobytes_axiom,
 MlKemRoutines.mlkem_unpack_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlKemKem.parse_mitigated_fips

/-- info: 'rind.x86_64.MlKemDecapKey.from_bytes_mitigated_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_frombytes_axiom,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom,
 MlKemRoutines.mlkem_unpack_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlKemDecapKey.from_bytes_mitigated_fips

/-- info: 'rind.x86_64.MlKemDecapKey.parse_mitigated_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_frombytes_axiom,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom,
 MlKemRoutines.mlkem_tobytes_axiom,
 MlKemRoutines.mlkem_unpack_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlKemDecapKey.parse_mitigated_fips

/-- info: 'rind.x86_64.MlKemDecapKey.decaps_parsed_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_basemul_k2_axiom,
 MlKemRoutines.mlkem_basemul_k3_axiom,
 MlKemRoutines.mlkem_basemul_k4_axiom,
 MlKemRoutines.mlkem_compress_d10_axiom,
 MlKemRoutines.mlkem_compress_d11_axiom,
 MlKemRoutines.mlkem_compress_d4_axiom,
 MlKemRoutines.mlkem_compress_d5_axiom,
 MlKemRoutines.mlkem_frombytes_axiom,
 MlKemRoutines.mlkem_intt_axiom,
 MlKemRoutines.mlkem_mulcache_compute_axiom,
 MlKemRoutines.mlkem_ntt_axiom,
 MlKemRoutines.mlkem_reduce_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlKemDecapKey.decaps_parsed_fips

/-- info: 'rind.x86_64.MlKemDecapKey.encode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlKemDecapKey.encode_spec

/-- info: 'rind.x86_64.MlKemApi.from_seed_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_basemul_k2_axiom,
 MlKemRoutines.mlkem_basemul_k3_axiom,
 MlKemRoutines.mlkem_basemul_k4_axiom,
 MlKemRoutines.mlkem_mulcache_compute_axiom,
 MlKemRoutines.mlkem_ntt_axiom,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom,
 MlKemRoutines.mlkem_tobytes_axiom,
 MlKemRoutines.mlkem_tomont_axiom,
 MlKemRoutines.mlkem_unpack_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlKemApi.from_seed_fips

/-- info: 'rind.x86_64.MlKemApi.generate_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_basemul_k2_axiom,
 MlKemRoutines.mlkem_basemul_k3_axiom,
 MlKemRoutines.mlkem_basemul_k4_axiom,
 MlKemRoutines.mlkem_mulcache_compute_axiom,
 MlKemRoutines.mlkem_ntt_axiom,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom,
 MlKemRoutines.mlkem_tobytes_axiom,
 MlKemRoutines.mlkem_tomont_axiom,
 MlKemRoutines.mlkem_unpack_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlKemApi.generate_fips

/-- info: 'rind.x86_64.MlKemApi.decapsulate_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_basemul_k2_axiom,
 MlKemRoutines.mlkem_basemul_k3_axiom,
 MlKemRoutines.mlkem_basemul_k4_axiom,
 MlKemRoutines.mlkem_compress_d10_axiom,
 MlKemRoutines.mlkem_compress_d11_axiom,
 MlKemRoutines.mlkem_compress_d4_axiom,
 MlKemRoutines.mlkem_compress_d5_axiom,
 MlKemRoutines.mlkem_frombytes_axiom,
 MlKemRoutines.mlkem_intt_axiom,
 MlKemRoutines.mlkem_mulcache_compute_axiom,
 MlKemRoutines.mlkem_ntt_axiom,
 MlKemRoutines.mlkem_reduce_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlKemApi.decapsulate_fips

/-- info: 'rind.x86_64.MlKemApi.new_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_frombytes_axiom,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom,
 MlKemRoutines.mlkem_tobytes_axiom,
 MlKemRoutines.mlkem_unpack_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlKemApi.new_fips

/-- info: 'rind.x86_64.MlKemApi.encapsulation_key_new_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_frombytes_axiom,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom,
 MlKemRoutines.mlkem_tobytes_axiom,
 MlKemRoutines.mlkem_unpack_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlKemApi.encapsulation_key_new_fips

/-- info: 'rind.x86_64.MlKemApi.encapsulate_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_basemul_k2_axiom,
 MlKemRoutines.mlkem_basemul_k3_axiom,
 MlKemRoutines.mlkem_basemul_k4_axiom,
 MlKemRoutines.mlkem_compress_d10_axiom,
 MlKemRoutines.mlkem_compress_d11_axiom,
 MlKemRoutines.mlkem_compress_d4_axiom,
 MlKemRoutines.mlkem_compress_d5_axiom,
 MlKemRoutines.mlkem_frombytes_axiom,
 MlKemRoutines.mlkem_intt_axiom,
 MlKemRoutines.mlkem_mulcache_compute_axiom,
 MlKemRoutines.mlkem_ntt_axiom,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom,
 MlKemRoutines.mlkem_unpack_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlKemApi.encapsulate_fips

/-- info: 'rind.x86_64.MlKemApi.message_encapsulate_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlKemRoutines.mlkem_basemul_k2_axiom,
 MlKemRoutines.mlkem_basemul_k3_axiom,
 MlKemRoutines.mlkem_basemul_k4_axiom,
 MlKemRoutines.mlkem_compress_d10_axiom,
 MlKemRoutines.mlkem_compress_d11_axiom,
 MlKemRoutines.mlkem_compress_d4_axiom,
 MlKemRoutines.mlkem_compress_d5_axiom,
 MlKemRoutines.mlkem_frombytes_axiom,
 MlKemRoutines.mlkem_intt_axiom,
 MlKemRoutines.mlkem_mulcache_compute_axiom,
 MlKemRoutines.mlkem_ntt_axiom,
 MlKemRoutines.mlkem_reduce_axiom,
 MlKemRoutines.mlkem_rej_uniform_vartime_axiom,
 MlKemRoutines.mlkem_unpack_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlKemApi.message_encapsulate_fips

/-- info: 'rind.x86_64.MlKemSample8x.sample_ntt_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlKemSample8x.sample_ntt_fips

/-- info: 'rind.spec.ristretto255.decode_with_invsqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.spec.ristretto255.decode_with_invsqrt

/-- info: rind.witness.ristrettoEncode witnesses rind.spec.ristretto255.encode_even; outside facts: [] -/
#guard_msgs in
#check_witness rind.spec.ristretto255.encode_even using rind.witness.ristrettoEncode

/-- info: 'rind.spec.ristretto255.encode_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.spec.ristretto255.encode_even

/-- info: rind.witness.ristrettoSqrtRatio witnesses rind.spec.ristretto255.sqrt_ratio_m1; outside facts: [] -/
#guard_msgs in
#check_witness rind.spec.ristretto255.sqrt_ratio_m1 using rind.witness.ristrettoSqrtRatio

/-- info: 'rind.spec.ristretto255.sqrt_ratio_m1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.spec.ristretto255.sqrt_ratio_m1

/-- info: rind.witness.ristrettoMap witnesses rind.spec.ristretto255.map_extended; outside facts: [] -/
#guard_msgs in
#check_witness rind.spec.ristretto255.map_extended using rind.witness.ristrettoMap

/-- info: 'rind.spec.ristretto255.map_extended' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.spec.ristretto255.map_extended

/-- info: rind.x86_64.witness.ristrettoEqual witnesses rind.spec.ristretto255.equal_iff; outside facts: [] -/
#guard_msgs in
#check_witness rind.spec.ristretto255.equal_iff using witness.ristrettoEqual

/-- info: 'rind.spec.ristretto255.equal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.spec.ristretto255.equal_iff

/-- info: rind.x86_64.witness.ristrettoRadix witnesses rind.x86_64.Radix16.recode; outside facts: [] -/
#guard_msgs in
#check_witness Radix16.recode using witness.ristrettoRadix

/-- info: 'rind.x86_64.Radix16.recode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Radix16.recode

/-- info: rind.x86_64.witness.ristrettoMulS2n witnesses rind.x86_64.RistrettoMul.mul_s2n; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness RistrettoMul.mul_s2n using witness.ristrettoMulS2n

/-- info: 'rind.x86_64.RistrettoMul.mul_s2n' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mux_spec,
 bignum_neg_p25519_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec] -/
#guard_msgs in
#print axioms RistrettoMul.mul_s2n

/-- info: rind.x86_64.witness.ristrettoMul witnesses rind.x86_64.RistrettoMul.mul; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 low.x86_64.cpu.HaveAvx2.check_edwards25519 = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness RistrettoMul.mul using witness.ristrettoMul

/-- info: 'rind.x86_64.RistrettoMul.mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mux_spec,
 bignum_neg_p25519_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec,
 edwards25519_epdouble_alt_spec,
 edwards25519_epdouble_spec,
 edwards25519_pdouble_alt_spec,
 edwards25519_pdouble_spec] -/
#guard_msgs in
#print axioms RistrettoMul.mul

/-- info: rind.x86_64.witness.p256HashKey witnesses rind.x86_64.P256.Swu.hash_to_key; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t)] -/
#guard_msgs in
#check_witness P256.Swu.hash_to_key using witness.p256HashKey

/-- info: 'rind.x86_64.P256.Swu.hash_to_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_eq_spec,
 bignum_inv_p256_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 finish_padded_spec,
 p256_montjadd_alt_spec,
 p256_montjadd_spec,
 p256_montjdouble_alt_spec,
 p256_montjdouble_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec] -/
#guard_msgs in
#print axioms P256.Swu.hash_to_key

/-- info: rind.x86_64.witness.p384HashKey witnesses rind.x86_64.P384.Swu.hash_to_key; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness P384.Swu.hash_to_key using witness.p384HashKey

/-- info: 'rind.x86_64.P384.Swu.hash_to_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec,
 bignum_demont_p384_alt_spec,
 bignum_demont_p384_spec,
 bignum_eq_spec,
 bignum_inv_p384_spec,
 bignum_montmul_p384_alt_spec,
 bignum_montmul_p384_spec,
 bignum_montsqr_p384_alt_spec,
 bignum_montsqr_p384_spec,
 bignum_mux_spec,
 bignum_neg_p384_spec,
 bignum_tomont_p384_alt_spec,
 bignum_tomont_p384_spec,
 compress_avx_spec,
 p384_montjadd_alt_spec,
 p384_montjadd_spec,
 p384_montjdouble_alt_spec,
 p384_montjdouble_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms P384.Swu.hash_to_key

/-- info: rind.x86_64.witness.p521HashKey witnesses rind.x86_64.P521.Swu.hash_to_key; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness P521.Swu.hash_to_key using witness.p521HashKey

/-- info: 'rind.x86_64.P521.Swu.hash_to_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec,
 bignum_eq_spec,
 bignum_inv_p521_spec,
 bignum_mul_p521_alt_spec,
 bignum_mul_p521_spec,
 bignum_mux_spec,
 bignum_neg_p521_spec,
 bignum_sqr_p521_alt_spec,
 bignum_sqr_p521_spec,
 compress_avx_spec,
 p521_jadd_alt_spec,
 p521_jadd_spec,
 p521_jdouble_alt_spec,
 p521_jdouble_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms P521.Swu.hash_to_key

/-- info: rind.x86_64.witness.ristrettoDecode witnesses rind.x86_64.ristretto255_from_bytes; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness ristretto255_from_bytes using witness.ristrettoDecode

/-- info: 'rind.x86_64.ristretto255_from_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec,
 bignum_cmp_lt_spec,
 bignum_eq_spec,
 bignum_invsqrt_p25519_alt_spec,
 bignum_invsqrt_p25519_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_mux_spec,
 bignum_neg_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 bignum_sub_p25519_spec] -/
#guard_msgs in
#print axioms ristretto255_from_bytes

/-- info: rind.x86_64.witness.ristrettoEncode witnesses rind.x86_64.ristretto255_to_bytes; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness ristretto255_to_bytes using witness.ristrettoEncode

/-- info: 'rind.x86_64.ristretto255_to_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec,
 bignum_invsqrt_p25519_alt_spec,
 bignum_invsqrt_p25519_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_mux_spec,
 bignum_neg_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 bignum_sub_p25519_spec] -/
#guard_msgs in
#print axioms ristretto255_to_bytes

/-- info: rind.x86_64.witness.ristrettoMulBase witnesses rind.x86_64.ristretto255_mul_base; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness ristretto255_mul_base using witness.ristrettoMulBase

/-- info: 'rind.x86_64.ristretto255_mul_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 edwards25519_scalarmulbase_alt_spec,
 edwards25519_scalarmulbase_spec] -/
#guard_msgs in
#print axioms ristretto255_mul_base

/-- info: rind.x86_64.witness.ristrettoFromUniform witnesses rind.x86_64.ristretto255_from_uniform_bytes; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness ristretto255_from_uniform_bytes using witness.ristrettoFromUniform

/-- info: 'rind.x86_64.ristretto255_from_uniform_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec,
 bignum_cmp_lt_spec,
 bignum_eq_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_mux_spec,
 bignum_neg_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 bignum_sub_p25519_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec] -/
#guard_msgs in
#print axioms ristretto255_from_uniform_bytes

/-- info: rind.x86_64.witness.ristrettoHashScalar witnesses rind.x86_64.ristretto255_hash_to_scalar; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness ristretto255_hash_to_scalar using witness.ristrettoHashScalar

/-- info: 'rind.x86_64.ristretto255_hash_to_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mod_n25519_spec,
 compress_avx_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms ristretto255_hash_to_scalar

/-- info: rind.x86_64.witness.ristrettoHashGroup witnesses rind.x86_64.ristretto255_hash_to_group; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness ristretto255_hash_to_group using witness.ristrettoHashGroup

/-- info: 'rind.x86_64.ristretto255_hash_to_group' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec,
 bignum_cmp_lt_spec,
 bignum_eq_spec,
 bignum_invsqrt_p25519_alt_spec,
 bignum_invsqrt_p25519_spec,
 bignum_mul_p25519_alt_spec,
 bignum_mul_p25519_spec,
 bignum_mux_spec,
 bignum_neg_p25519_spec,
 bignum_sqr_p25519_alt_spec,
 bignum_sqr_p25519_spec,
 bignum_sub_p25519_spec,
 compress_avx_spec,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 edwards25519_epadd_alt_spec,
 edwards25519_epadd_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms ristretto255_hash_to_group

/-- info: rind.x86_64.witness.p256HashCurve witnesses rind.x86_64.P256.Swu.hash_to_curve; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t)] -/
#guard_msgs in
#check_witness P256.Swu.hash_to_curve using witness.p256HashCurve

/-- info: 'rind.x86_64.P256.Swu.hash_to_curve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec,
 bignum_demont_p256_alt_spec,
 bignum_demont_p256_spec,
 bignum_eq_spec,
 bignum_montmul_p256_alt_spec,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec,
 bignum_montsqr_p256_spec,
 bignum_mux_spec,
 bignum_neg_p256_spec,
 bignum_tomont_p256_alt_spec,
 bignum_tomont_p256_spec,
 finish_padded_spec,
 p256_montjadd_alt_spec,
 p256_montjadd_spec,
 p256_montjdouble_alt_spec,
 p256_montjdouble_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec] -/
#guard_msgs in
#print axioms P256.Swu.hash_to_curve

/-- info: rind.x86_64.witness.p256HashScalar witnesses rind.x86_64.P256.hash_to_scalar; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t)] -/
#guard_msgs in
#check_witness P256.hash_to_scalar using witness.p256HashScalar

/-- info: 'rind.x86_64.P256.hash_to_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mod_n256_spec,
 bignum_modadd_spec,
 bignum_montmul_spec,
 finish_padded_spec,
 sha256_compress_blocks_avx2_spec,
 sha256_compress_blocks_shaext_spec] -/
#guard_msgs in
#print axioms P256.hash_to_scalar

/-- info: rind.x86_64.witness.p384HashCurve witnesses rind.x86_64.P384.Swu.hash_to_curve; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness P384.Swu.hash_to_curve using witness.p384HashCurve

/-- info: 'rind.x86_64.P384.Swu.hash_to_curve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec,
 bignum_demont_p384_alt_spec,
 bignum_demont_p384_spec,
 bignum_eq_spec,
 bignum_montmul_p384_alt_spec,
 bignum_montmul_p384_spec,
 bignum_montsqr_p384_alt_spec,
 bignum_montsqr_p384_spec,
 bignum_mux_spec,
 bignum_neg_p384_spec,
 bignum_tomont_p384_alt_spec,
 bignum_tomont_p384_spec,
 compress_avx_spec,
 p384_montjadd_alt_spec,
 p384_montjadd_spec,
 p384_montjdouble_alt_spec,
 p384_montjdouble_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms P384.Swu.hash_to_curve

/-- info: rind.x86_64.witness.p384HashScalar witnesses rind.x86_64.P384.hash_to_scalar; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness P384.hash_to_scalar using witness.p384HashScalar

/-- info: 'rind.x86_64.P384.hash_to_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mod_n384_spec,
 bignum_modadd_spec,
 bignum_montmul_spec,
 compress_avx_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms P384.hash_to_scalar

/-- info: rind.x86_64.witness.p521HashCurve witnesses rind.x86_64.P521.Swu.hash_to_curve; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness P521.Swu.hash_to_curve using witness.p521HashCurve

/-- info: 'rind.x86_64.P521.Swu.hash_to_curve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec,
 bignum_eq_spec,
 bignum_mul_p521_alt_spec,
 bignum_mul_p521_spec,
 bignum_mux_spec,
 bignum_neg_p521_spec,
 bignum_sqr_p521_alt_spec,
 bignum_sqr_p521_spec,
 compress_avx_spec,
 p521_jadd_alt_spec,
 p521_jadd_spec,
 p521_jdouble_alt_spec,
 p521_jdouble_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms P521.Swu.hash_to_curve

/-- info: rind.x86_64.witness.p521HashScalar witnesses rind.x86_64.P521.hash_to_scalar; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness P521.hash_to_scalar using witness.p521HashScalar

/-- info: 'rind.x86_64.P521.hash_to_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mod_n521_alt_spec,
 bignum_mod_n521_spec,
 bignum_modadd_spec,
 bignum_montmul_spec,
 compress_avx_spec,
 sha512_block_data_order_avx2_spec] -/
#guard_msgs in
#print axioms P521.hash_to_scalar

/-- info: rind.witness.noArguments witnesses rind.x86_64.ristretto255_constants; outside facts: [] -/
#guard_msgs in
#check_witness ristretto255_constants using rind.witness.noArguments

/-- info: 'rind.x86_64.ristretto255_constants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ristretto255_constants

/-- info: rind.x86_64.witness.swuSqrtRatio witnesses rind.x86_64.sqrt_ratio_spec; outside facts: [] -/
#guard_msgs in
#check_witness sqrt_ratio_spec using witness.swuSqrtRatio

/-- info: 'rind.x86_64.sqrt_ratio_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sqrt_ratio_spec

/-- info: rind.x86_64.witness.swuMap witnesses rind.x86_64.map_to_curve_spec; outside facts: [] -/
#guard_msgs in
#check_witness map_to_curve_spec using witness.swuMap

/-- info: 'rind.x86_64.map_to_curve_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms map_to_curve_spec

/-- info: rind.x86_64.witness.swuSum witnesses rind.x86_64.sum_spec; outside facts: [] -/
#guard_msgs in
#check_witness sum_spec using witness.swuSum

/-- info: 'rind.x86_64.sum_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_spec

/-- info: rind.x86_64.witness.swuAffine witnesses rind.x86_64.affine_or_small_order_spec; outside facts: [] -/
#guard_msgs in
#check_witness affine_or_small_order_spec using witness.swuAffine

/-- info: 'rind.x86_64.affine_or_small_order_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affine_or_small_order_spec

/-- info: rind.x86_64.witness.xwingCombiner witnesses rind.x86_64.XWing.combiner_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness XWing.combiner_spec using witness.xwingCombiner

/-- info: 'rind.x86_64.XWing.combiner_spec' depends on axioms: [propext, Classical.choice, Quot.sound, sha3_keccak_f1600_spec] -/
#guard_msgs in
#print axioms XWing.combiner_spec

/-- info: rind.x86_64.witness.xwingExpand witnesses rind.x86_64.XWing.expand_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness XWing.expand_spec using witness.xwingExpand

/-- info: 'rind.x86_64.XWing.expand_spec' depends on axioms: [propext, Classical.choice, Quot.sound, sha3_keccak_f1600_spec] -/
#guard_msgs in
#print axioms XWing.expand_spec

/-- info: rind.x86_64.witness.xwingGenerate witnesses rind.x86_64.XWing.xwing_generate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ o, low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok o,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness XWing.xwing_generate using witness.xwingGenerate

/-- info: 'rind.x86_64.XWing.xwing_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_alt_spec_generated,
 curve25519_x25519base_spec_generated,
 sha3_keccak_f1600_spec,
 vg_x25519_base_spec] -/
#guard_msgs in
#print axioms XWing.xwing_generate

/-- info: rind.x86_64.witness.xwingFromSeed witnesses rind.x86_64.XWing.xwing_from_seed; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ o, low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness XWing.xwing_from_seed using witness.xwingFromSeed

/-- info: 'rind.x86_64.XWing.xwing_from_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_alt_spec_generated,
 curve25519_x25519base_spec_generated,
 sha3_keccak_f1600_spec,
 vg_x25519_base_spec] -/
#guard_msgs in
#print axioms XWing.xwing_from_seed

/-- info: rind.x86_64.witness.xwingPublicKey witnesses rind.x86_64.XWing.xwing_public_key; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness XWing.xwing_public_key using witness.xwingPublicKey

/-- info: 'rind.x86_64.XWing.xwing_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XWing.xwing_public_key

/-- info: rind.x86_64.witness.xwingKeyBytes witnesses rind.x86_64.XWing.xwing_encapsulation_key_bytes; outside facts: [] -/
#guard_msgs in
#check_witness XWing.xwing_encapsulation_key_bytes using witness.xwingKeyBytes

/-- info: 'rind.x86_64.XWing.xwing_encapsulation_key_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XWing.xwing_encapsulation_key_bytes

/-- info: rind.x86_64.witness.xwingParseKey witnesses rind.x86_64.XWing.xwing_parse_encapsulation_key; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness XWing.xwing_parse_encapsulation_key using witness.xwingParseKey

/-- info: 'rind.x86_64.XWing.xwing_parse_encapsulation_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XWing.xwing_parse_encapsulation_key

theorem rind.x86_64.witness.xwingEncapsulate (h : Runs) (h3 : RunsSha3)
    (hc : NoCurveIfma) (ha : NoAvxIfma) (hf : getrandom.Returns 64#usize) :
    hypotheses_of% XWing.xwing_encapsulate :=
  xwingEncapsulateOf (o := none) h h3 hc ⟨hc, fun _ => ⟨none, ha⟩⟩ hf

/-- info: rind.x86_64.witness.xwingEncapsulate witnesses rind.x86_64.XWing.xwing_encapsulate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check = Aeneas.Std.Result.ok none,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 64#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness XWing.xwing_encapsulate using witness.xwingEncapsulate

/-- info: 'rind.x86_64.XWing.xwing_encapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx_ifma_x25519_spec,
 curve25519_x25519_alt_spec_generated,
 curve25519_x25519_spec_generated,
 curve25519_x25519base_alt_spec_generated,
 curve25519_x25519base_spec_generated,
 sha3_keccak_f1600_spec,
 vg_x25519_base_spec,
 vg_x25519_exchange_spec] -/
#guard_msgs in
#print axioms XWing.xwing_encapsulate

/-- info: rind.x86_64.witness.chachaKey witnesses rind.x86_64.XWing.xwing_parse_ciphertext; outside facts: [] -/
#guard_msgs in
#check_witness XWing.xwing_parse_ciphertext using witness.chachaKey

/-- info: 'rind.x86_64.XWing.xwing_parse_ciphertext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XWing.xwing_parse_ciphertext

/-- info: rind.x86_64.witness.xwingDecapsulate witnesses rind.x86_64.XWing.xwing_decapsulate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness XWing.xwing_decapsulate using witness.xwingDecapsulate

/-- info: 'rind.x86_64.XWing.xwing_decapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx_ifma_x25519_spec,
 curve25519_x25519_alt_spec_generated,
 curve25519_x25519_spec_generated,
 sha3_keccak_f1600_spec,
 vg_x25519_exchange_spec] -/
#guard_msgs in
#print axioms XWing.xwing_decapsulate

/-- info: rind.x86_64.witness.mlDsa.decompose32 witnesses rind.x86_64.MlDsaRoutines.decompose32_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlDsaRoutines.decompose32_spec using witness.mlDsa.decompose32

/-- info: 'rind.x86_64.MlDsaRoutines.decompose32_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 MlDsaRoutines.decompose32_axiom] -/
#guard_msgs in
#print axioms MlDsaRoutines.decompose32_spec

/-- info: rind.x86_64.witness.mlDsa.decompose88 witnesses rind.x86_64.MlDsaRoutines.decompose88_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlDsaRoutines.decompose88_spec using witness.mlDsa.decompose88

/-- info: 'rind.x86_64.MlDsaRoutines.decompose88_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 MlDsaRoutines.decompose88_axiom] -/
#guard_msgs in
#print axioms MlDsaRoutines.decompose88_spec

/-- info: rind.x86_64.witness.mlDsa.useHint32 witnesses rind.x86_64.MlDsaRoutines.useHint32_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlDsaRoutines.useHint32_spec using witness.mlDsa.useHint32

/-- info: 'rind.x86_64.MlDsaRoutines.useHint32_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 MlDsaRoutines.useHint32_axiom] -/
#guard_msgs in
#print axioms MlDsaRoutines.useHint32_spec

/-- info: rind.x86_64.witness.mlDsa.useHint88 witnesses rind.x86_64.MlDsaRoutines.useHint88_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlDsaRoutines.useHint88_spec using witness.mlDsa.useHint88

/-- info: 'rind.x86_64.MlDsaRoutines.useHint88_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 MlDsaRoutines.useHint88_axiom] -/
#guard_msgs in
#print axioms MlDsaRoutines.useHint88_spec

/-- info: rind.x86_64.witness.mlDsa.pointwiseAcc witnesses rind.x86_64.MlDsaRoutines.pointwiseAcc_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlDsaRoutines.pointwiseAcc_spec using witness.mlDsa.pointwiseAcc

/-- info: 'rind.x86_64.MlDsaRoutines.pointwiseAcc_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom] -/
#guard_msgs in
#print axioms MlDsaRoutines.pointwiseAcc_spec

/-- info: rind.x86_64.witness.mlDsa.rejUniformTable witnesses rind.x86_64.MlDsaRoutines.rej_uniform_table_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaRoutines.rej_uniform_table_spec using witness.mlDsa.rejUniformTable

/-- info: 'rind.x86_64.MlDsaRoutines.rej_uniform_table_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaRoutines.rej_uniform_table_spec

/-- info: 'rind.x86_64.MlDsaKeygen.keygen_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.nttunpack_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.reduce_axiom,
 MlDsaRoutines.rejEta2_axiom,
 MlDsaRoutines.rejEta4_axiom,
 MlDsaRoutines.rejUniform_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaKeygen.keygen_44

/-- info: 'rind.x86_64.MlDsaKeygen.keygen_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.nttunpack_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.reduce_axiom,
 MlDsaRoutines.rejEta2_axiom,
 MlDsaRoutines.rejEta4_axiom,
 MlDsaRoutines.rejUniform_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaKeygen.keygen_65

/-- info: 'rind.x86_64.MlDsaKeygen.keygen_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.nttunpack_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.reduce_axiom,
 MlDsaRoutines.rejEta2_axiom,
 MlDsaRoutines.rejEta4_axiom,
 MlDsaRoutines.rejUniform_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaKeygen.keygen_87

/-- info: 'rind.x86_64.MlDsaKeyPair.from_seed_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.nttunpack_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.reduce_axiom,
 MlDsaRoutines.rejEta2_axiom,
 MlDsaRoutines.rejEta4_axiom,
 MlDsaRoutines.rejUniform_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaKeyPair.from_seed_44

/-- info: 'rind.x86_64.MlDsaKeyPair.from_seed_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.nttunpack_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.reduce_axiom,
 MlDsaRoutines.rejEta2_axiom,
 MlDsaRoutines.rejEta4_axiom,
 MlDsaRoutines.rejUniform_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaKeyPair.from_seed_65

/-- info: 'rind.x86_64.MlDsaKeyPair.from_seed_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.nttunpack_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.reduce_axiom,
 MlDsaRoutines.rejEta2_axiom,
 MlDsaRoutines.rejEta4_axiom,
 MlDsaRoutines.rejUniform_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaKeyPair.from_seed_87

/-- info: 'rind.x86_64.MlDsaKeyPair.generate_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.nttunpack_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.reduce_axiom,
 MlDsaRoutines.rejEta2_axiom,
 MlDsaRoutines.rejEta4_axiom,
 MlDsaRoutines.rejUniform_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaKeyPair.generate_44

/-- info: 'rind.x86_64.MlDsaKeyPair.generate_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.nttunpack_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.reduce_axiom,
 MlDsaRoutines.rejEta2_axiom,
 MlDsaRoutines.rejEta4_axiom,
 MlDsaRoutines.rejUniform_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaKeyPair.generate_65

/-- info: 'rind.x86_64.MlDsaKeyPair.generate_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.nttunpack_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.reduce_axiom,
 MlDsaRoutines.rejEta2_axiom,
 MlDsaRoutines.rejEta4_axiom,
 MlDsaRoutines.rejUniform_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaKeyPair.generate_87

/-- info: 'rind.x86_64.MlDsaKeyPair.from_seed_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.nttunpack_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.reduce_axiom,
 MlDsaRoutines.rejEta2_axiom,
 MlDsaRoutines.rejEta4_axiom,
 MlDsaRoutines.rejUniform_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaKeyPair.from_seed_44_returns

/-- info: 'rind.x86_64.MlDsaKeyPair.from_seed_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.nttunpack_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.reduce_axiom,
 MlDsaRoutines.rejEta2_axiom,
 MlDsaRoutines.rejEta4_axiom,
 MlDsaRoutines.rejUniform_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaKeyPair.from_seed_65_returns

/-- info: 'rind.x86_64.MlDsaKeyPair.from_seed_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.nttunpack_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.reduce_axiom,
 MlDsaRoutines.rejEta2_axiom,
 MlDsaRoutines.rejEta4_axiom,
 MlDsaRoutines.rejUniform_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaKeyPair.from_seed_87_returns

/-- info: 'rind.x86_64.MlDsaKeyPair.generate_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.nttunpack_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.reduce_axiom,
 MlDsaRoutines.rejEta2_axiom,
 MlDsaRoutines.rejEta4_axiom,
 MlDsaRoutines.rejUniform_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaKeyPair.generate_44_returns

/-- info: 'rind.x86_64.MlDsaKeyPair.generate_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.nttunpack_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.reduce_axiom,
 MlDsaRoutines.rejEta2_axiom,
 MlDsaRoutines.rejEta4_axiom,
 MlDsaRoutines.rejUniform_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaKeyPair.generate_65_returns

/-- info: 'rind.x86_64.MlDsaKeyPair.generate_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.nttunpack_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.reduce_axiom,
 MlDsaRoutines.rejEta2_axiom,
 MlDsaRoutines.rejEta4_axiom,
 MlDsaRoutines.rejUniform_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaKeyPair.generate_87_returns

/-- info: 'rind.x86_64.MlDsaLoad.from_secret_key_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.nttunpack_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.reduce_axiom,
 MlDsaRoutines.rejUniform_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaLoad.from_secret_key_44

/-- info: 'rind.x86_64.MlDsaLoad.from_secret_key_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.nttunpack_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.reduce_axiom,
 MlDsaRoutines.rejUniform_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaLoad.from_secret_key_65

/-- info: 'rind.x86_64.MlDsaLoad.from_secret_key_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.nttunpack_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.reduce_axiom,
 MlDsaRoutines.rejUniform_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaLoad.from_secret_key_87

/-- info: 'rind.x86_64.MlDsaLoad.from_secret_key_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.nttunpack_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.reduce_axiom,
 MlDsaRoutines.rejUniform_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaLoad.from_secret_key_44_returns

/-- info: 'rind.x86_64.MlDsaLoad.from_secret_key_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.nttunpack_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.reduce_axiom,
 MlDsaRoutines.rejUniform_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaLoad.from_secret_key_65_returns

/-- info: 'rind.x86_64.MlDsaLoad.from_secret_key_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.nttunpack_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.reduce_axiom,
 MlDsaRoutines.rejUniform_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaLoad.from_secret_key_87_returns

/-- info: 'rind.x86_64.MlDsaLoad.keyGen_loads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaLoad.keyGen_loads

/-- info: 'rind.x86_64.MlDsaSignFips.sign_mu_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.decompose32_axiom,
 MlDsaRoutines.decompose88_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom,
 MlDsaRoutines.reduce_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaSignFips.sign_mu_44

/-- info: 'rind.x86_64.MlDsaSignFips.sign_mu_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.decompose32_axiom,
 MlDsaRoutines.decompose88_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom,
 MlDsaRoutines.reduce_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaSignFips.sign_mu_65

/-- info: 'rind.x86_64.MlDsaSignFips.sign_mu_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.decompose32_axiom,
 MlDsaRoutines.decompose88_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom,
 MlDsaRoutines.reduce_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaSignFips.sign_mu_87

/-- info: 'rind.x86_64.MlDsaSignFips.sign_mu_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.decompose32_axiom,
 MlDsaRoutines.decompose88_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom,
 MlDsaRoutines.reduce_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaSignFips.sign_mu_44_returns

/-- info: 'rind.x86_64.MlDsaSignFips.sign_mu_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.decompose32_axiom,
 MlDsaRoutines.decompose88_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom,
 MlDsaRoutines.reduce_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaSignFips.sign_mu_65_returns

/-- info: 'rind.x86_64.MlDsaSignFips.sign_mu_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.decompose32_axiom,
 MlDsaRoutines.decompose88_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom,
 MlDsaRoutines.reduce_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaSignFips.sign_mu_87_returns

/-- info: 'rind.x86_64.MlDsaSignApi.sign_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.decompose32_axiom,
 MlDsaRoutines.decompose88_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom,
 MlDsaRoutines.reduce_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaSignApi.sign_44

/-- info: 'rind.x86_64.MlDsaSignApi.sign_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.decompose32_axiom,
 MlDsaRoutines.decompose88_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom,
 MlDsaRoutines.reduce_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaSignApi.sign_65

/-- info: 'rind.x86_64.MlDsaSignApi.sign_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.decompose32_axiom,
 MlDsaRoutines.decompose88_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom,
 MlDsaRoutines.reduce_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaSignApi.sign_87

/-- info: 'rind.x86_64.MlDsaSignApi.sign_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.decompose32_axiom,
 MlDsaRoutines.decompose88_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom,
 MlDsaRoutines.reduce_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaSignApi.sign_44_returns

/-- info: 'rind.x86_64.MlDsaSignApi.sign_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.decompose32_axiom,
 MlDsaRoutines.decompose88_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom,
 MlDsaRoutines.reduce_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaSignApi.sign_65_returns

/-- info: 'rind.x86_64.MlDsaSignApi.sign_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.decompose32_axiom,
 MlDsaRoutines.decompose88_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom,
 MlDsaRoutines.reduce_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaSignApi.sign_87_returns

/-- info: 'rind.x86_64.MlDsaVerifyFips.verify_mu_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.nttunpack_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom,
 MlDsaRoutines.reduce_axiom,
 MlDsaRoutines.rejUniform_axiom,
 MlDsaRoutines.useHint32_axiom,
 MlDsaRoutines.useHint88_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaVerifyFips.verify_mu_44

/-- info: 'rind.x86_64.MlDsaVerifyFips.verify_mu_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.nttunpack_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom,
 MlDsaRoutines.reduce_axiom,
 MlDsaRoutines.rejUniform_axiom,
 MlDsaRoutines.useHint32_axiom,
 MlDsaRoutines.useHint88_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaVerifyFips.verify_mu_65

/-- info: 'rind.x86_64.MlDsaVerifyFips.verify_mu_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.nttunpack_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom,
 MlDsaRoutines.reduce_axiom,
 MlDsaRoutines.rejUniform_axiom,
 MlDsaRoutines.useHint32_axiom,
 MlDsaRoutines.useHint88_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaVerifyFips.verify_mu_87

/-- info: 'rind.x86_64.MlDsaVerifyFips.verify_internal_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.nttunpack_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom,
 MlDsaRoutines.reduce_axiom,
 MlDsaRoutines.rejUniform_axiom,
 MlDsaRoutines.useHint32_axiom,
 MlDsaRoutines.useHint88_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaVerifyFips.verify_internal_44

/-- info: 'rind.x86_64.MlDsaVerifyFips.verify_internal_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.nttunpack_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom,
 MlDsaRoutines.reduce_axiom,
 MlDsaRoutines.rejUniform_axiom,
 MlDsaRoutines.useHint32_axiom,
 MlDsaRoutines.useHint88_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaVerifyFips.verify_internal_65

/-- info: 'rind.x86_64.MlDsaVerifyFips.verify_internal_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.nttunpack_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom,
 MlDsaRoutines.reduce_axiom,
 MlDsaRoutines.rejUniform_axiom,
 MlDsaRoutines.useHint32_axiom,
 MlDsaRoutines.useHint88_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaVerifyFips.verify_internal_87

/-- info: 'rind.x86_64.MlDsaApi.verify_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.nttunpack_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom,
 MlDsaRoutines.reduce_axiom,
 MlDsaRoutines.rejUniform_axiom,
 MlDsaRoutines.useHint32_axiom,
 MlDsaRoutines.useHint88_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaApi.verify_44

/-- info: 'rind.x86_64.MlDsaApi.verify_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.nttunpack_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom,
 MlDsaRoutines.reduce_axiom,
 MlDsaRoutines.rejUniform_axiom,
 MlDsaRoutines.useHint32_axiom,
 MlDsaRoutines.useHint88_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaApi.verify_65

/-- info: 'rind.x86_64.MlDsaApi.verify_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec,
 ct_compare_bytes_spec,
 sha3_keccak4_f1600_alt_spec,
 sha3_keccak_f1600_spec,
 MlDsaRoutines.caddq_axiom,
 MlDsaRoutines.chknorm_axiom,
 MlDsaRoutines.intt_axiom,
 MlDsaRoutines.ntt_axiom,
 MlDsaRoutines.nttunpack_axiom,
 MlDsaRoutines.pointwiseAccL4_axiom,
 MlDsaRoutines.pointwiseAccL5_axiom,
 MlDsaRoutines.pointwiseAccL7_axiom,
 MlDsaRoutines.pointwise_axiom,
 MlDsaRoutines.polyzUnpack17_axiom,
 MlDsaRoutines.polyzUnpack19_axiom,
 MlDsaRoutines.reduce_axiom,
 MlDsaRoutines.rejUniform_axiom,
 MlDsaRoutines.useHint32_axiom,
 MlDsaRoutines.useHint88_axiom] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaApi.verify_87

/-- info: 'rind.x86_64.MlDsaApi.new_spec' depends on axioms: [propext, Classical.choice, Quot.sound, sha3_keccak_f1600_spec] -/
#guard_msgs in
set_option rind.requireWitness false in
#print axioms MlDsaApi.new_spec
