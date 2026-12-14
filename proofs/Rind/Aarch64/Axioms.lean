module
import all Rind.FunsExternal
import all Rind.Aarch64.FunsExternal
public import Rind.Aarch64.AssemblyWitnesses
public import Rind.Aarch64.ChaChaApiWitnesses
public import Rind.Aarch64.VrfWitnesses
public import Rind.Aarch64.FrostWitnesses
public import Rind.Aarch64.OprfWitnesses
public import Rind.Aarch64.EcdsaPublicWitnesses
public import Rind.Aarch64.GcmWitnesses
public import Rind.Aarch64.SwuWitnesses
public import Rind.Aarch64.AgreementWitnesses
public import Rind.Aarch64.ChaChaDispatchWitnesses
public import Rind.Aarch64.Ed25519Witnesses
public import Rind.Aarch64.KwWitnesses
public import Rind.Aarch64.Pbkdf2Witnesses
public import Rind.Aarch64.MlKemPolyWitnesses
public import Rind.Aarch64.MlDsaWitnesses
public import Rind.Aarch64.MlDsaApiWitnesses
public import Rind.Aarch64.SlhDsaWitnesses
public import Rind.Aarch64.CurveWitnesses
public import Rind.Aarch64.AesWitnesses
public import Rind.Aarch64.DispatchWitnesses
public import Rind.Aarch64.MlKemWitnesses
public import Rind.SpecWitnesses
public import Rind.Aarch64.RsaWitnesses
public import Rind.Aarch64.RngWitnesses
public import Rind.Aarch64.ChaChaWitnesses
public import Rind.Aarch64.HashWitnesses
public import Rind.Aarch64.KdfWitnesses
public import Rind.Aarch64.HpkeWitnesses
public import Rind.Aarch64.MlKemApiWitnesses
public import Rind.Aarch64.Sha3Witnesses
public import Rind.Aarch64.XWingWitnesses
import all Rind.Aarch64.Symmetric.FunsExternal
public import Rind.Aarch64.Argon2
public import Rind.Aarch64.Md5
public import Rind.Aarch64.PanicFree
public import Rind.Aarch64.RistrettoMul
import Rind.Aarch64.Generated.CompareBytes
import Rind.Aarch64.Generated.CompareFixed
public import Rind.Aarch64.Generated.S2nBignum
public import Rind.Aarch64.Generated.S2nCurve25519
public import Rind.Aarch64.Generated.S2nNist
public import Rind.Aarch64.NistKeys
public import Rind.Aarch64.NistSuites
public import Rind.Aarch64.NistScalars
public import Rind.Aarch64.RistrettoHash
public import Rind.Aarch64.Xmd
public import Rind.Aarch64.X25519
public import Rind.Aarch64.HashToCurve
public import Rind.Aarch64.Ristretto255
public import Rind.Ristretto255
public import Rind.Aarch64.P384
public import Rind.Aarch64.P384Keygen
public import Rind.Aarch64.P521
public import Rind.Aarch64.P521Keygen
public import Rind.Aarch64.P521KeyLoad
public import Rind.Aarch64.Sha512
public import Rind.Aarch64.Pbkdf2
public import Rind.Aarch64.Pbkdf2Vg
public import Rind.Aarch64.P256
public import Rind.Aarch64.ChaCha20
public import Rind.Aarch64.Ed25519
public import Rind.Aarch64.Ed25519Verify
public import Rind.Aarch64.Vrf
public import Rind.Aarch64.VrfEdwards
public import Rind.Aarch64.VrfP256
public import Rind.Aarch64.OprfRistretto
public import Rind.Aarch64.OprfP384
public import Rind.Aarch64.OprfP256
public import Rind.Aarch64.FrostP256
public import Rind.Aarch64.FrostEd25519
public import Rind.Aarch64.FrostRistretto
public import Rind.Aarch64.Sha3
public import Rind.Aarch64.P256Signature
public import Rind.Aarch64.P384Signature
public import Rind.Aarch64.P521Signature
public import Rind.Aarch64.KeyLoad
public import Rind.Aarch64.EcdsaPublicKey
public import Rind.Aarch64.AesModesLow
public import Rind.Aarch64.AesKw
public import Rind.Aarch64.AesModesApi
public import Rind.Aarch64.MlKemCoding
public import Rind.Aarch64.MlKemCompressCt
public import Rind.Aarch64.MlDsaCt
public import Rind.Aarch64.MlDsaRoutines
public import Rind.Aarch64.MlDsaVerifyFips
public import Rind.Aarch64.MlDsaApi
public import Rind.Aarch64.MlDsaKeygen
public import Rind.Aarch64.MlDsaKeyPair
public import Rind.Aarch64.MlDsaSignApi
public import Rind.Aarch64.MlDsaLoad
public import Rind.Aarch64.MlDsaPkcs8
public import Rind.Aarch64.MlDsaSpki
public import Rind.Aarch64.MlKemGeneric
public import Rind.Aarch64.MlKemPke
public import Rind.Aarch64.MlKemEncrypt
public import Rind.Aarch64.MlKemSample
public import Rind.Aarch64.MlKemKem
public import Rind.Aarch64.MlKemDecapKey
public import Rind.Aarch64.MlKemApi
public import Rind.Aarch64.GhashPmull
public import Rind.Aarch64.AesGcm
public import Rind.Aarch64.AesGcmLong
public import Rind.Aarch64.GcmKey
public import Rind.Aarch64.HkdfAead
public import Rind.Aarch64.Hpke
public import Rind.Aarch64.ChaCha20Poly1305
public import Rind.Aarch64.VgChaCha20Poly1305
public import Rind.Aarch64.ChaCha20Neon
public import Rind.Aarch64.RsaMont
public import Rind.Aarch64.VgChaCha20Poly1305Ct
public import Rind.Aarch64.VgAesGcmCt
public import Rind.Aarch64.VgAesGcm
public import Rind.Aarch64.XWingDispatch
public import Rind.Aarch64.Sha256x4
public import Rind.Aarch64.SlhDsaSign
@[expose] public section
set_option rind.requireWitness true
open rind.aarch64

/-!
The axioms each theorem rests on, beyond Lean's own: s2n-bignum's contracts
in `Rind.Aarch64.S2nBignum` for X25519, P-256, P-384, Ed25519, the
Keccak-f of SHA-3 and ML-KEM's SHAKE, and AES-GCM with AES-128 and AES-256
keys past the short path; in `Rind.Aarch64.MlDsaRoutines` for ML-DSA's
NTTs, decomposition, hint use, norm check, `z` unpacking, and uniform
sampling, plus the generated contracts of rind's Lean multiply-accumulate
proofs in `Rind.Aarch64.MlDsaAccAsm`; for the SHA-512 family, for HMAC,
HKDF, and PBKDF2, which cover SHA-384 and SHA-512, and for Ed25519's hashes,
aws-lc's scalar routine's in `Rind.Aarch64.AwsLc` and, on the SHA-512
instructions, pyca/verified-garbage's Lean proof of its block function,
which `Rind.Aarch64.VgSha512` restates; the generated axiom in `Rind.Aarch64.Generated.Sha256Hw`
for SHA-256 with the crypto extension, which `admin/prove lean` derives from
`sha256_block_data_order_hw_correct`, for the theorems over every HMAC
algorithm; the generated contracts of the Lean comparison proofs
in `Rind.Aarch64.CompareAsm`, used by `Rind.Aarch64.CtEqualBindings` for HMAC's and PBKDF2's
`verify`, key wrap's `unwrap` and `unwrap_padded`, AES-GCM's open, ML-KEM-768's
decapsulation and decapsulation key parsing, and ML-DSA's verification; for P-256's public
key, ECDH, and ECDSA verification, pyca/verified-garbage's Lean proofs of its
routines, which `Rind.Aarch64.VgP256` restates; for P-384's `d·G`, which
key generation and each ECDSA signature's nonce point take, and its ECDSA
verification, pyca/verified-garbage's Lean proofs of its routines, which
`Rind.Aarch64.VgP384` restates; for PBKDF2 on
pyca/verified-garbage's routines, its contracts in `Rind.Aarch64.VgPbkdf2`;
for ML-KEM-768, s2n-bignum's and mlkem-native's contracts for its routines in
`Rind.Aarch64.MlKemRoutines`, SHA-3's for its hashes, and VG's contracts in
`Rind.Aarch64.VgMlKem` for the key check and encapsulation with SHA-3
instructions. `Rind.VgMlKemSpec` proves that a successful matrix sample
witnesses termination on every entry, so the fallback needs no termination
assumption.
P-384's comb table select rests on no axiom, only on the hand model in
`Rind.Aarch64.PointSelectModel`. The PMULL GHASH's table and `Ghash::add`, and
AES-GCM's counter blocks and its `tagged_from` and `tagged` on short messages
with the crypto extension's key, rest on no axiom, only on the hand model in
`Rind.Aarch64.AesGcmModel`. The all-length `tagged_from` and `tagged` proofs,
and the AEAD API and `gcm::Key` above them, rest also on s2n-bignum's
stitched kernels' contracts for AES-128 and AES-256 keys, the `_alt` ones'
taking their address bound from the compare `stitched` makes before running
one, `KernelBuffersLow` in the hand model, and on the two axioms in
`Rind.Aarch64.AesGcm192` restating rind's Lean proofs of its copies of
aws-lc's eight-way AES-192 kernels, which `stitched` runs on cores with SHA3.
AES-192 past the short path on cores without SHA3 runs pyca/verified-garbage's
routines, whose three axioms in `Rind.Aarch64.VgAesGcm` the `seal` and `open`
proofs, and the AEAD API above them, rest on; `composed`, the AES-CTR and
GHASH it replaced there, rests on no axiom. Those three axioms state VG's
contracts over VG's own spec, which `Rind.VgGcm` proves is `Rind.Vale`'s `gcmEncrypt` and `gcmDecrypt`
for AES-192. Beyond VG's proofs they trust a hand model of `VgKey::new`
(`VgCtxOf`), from which the key context's `KeyRepr` is proven, and that
`LazyVgKey::get` returns that context on a cell empty or holding that key's
(`VgCellFor`). The quote-checked constructor leaves the cell empty.
`aes_gcm_clone_spec` assumes cloning preserves that invariant.
ML-KEM's decompression, message coding, CBD sampling, and 12-bit unpacking
rest on no axiom; its noise sampling, `sample_poly_cbd`, rests on SHAKE256's.
ChaCha20-Poly1305's one pass on pyca/verified-garbage's SVE2 and NEON
routines rests on the axioms restating its theorems for them in
`Rind.Aarch64.VgChaCha20Poly1305`, and its open on rind's Lean proofs
of its constant-time compares where aws-lc's runs; at the lengths rind's
copy of aws-lc's routines runs, it rests on the restatement in
`Rind.Aarch64.ChaCha20Poly1305` of rind's Lean proofs of that copy, a
trusted axiom each for seal and open, whose bytes `admin/prove lean` checks
in the Linux build and `admin/apple-bytes` in Apple's: the kernel checks the proofs,
`seal_correct` and `open_correct`, but not the restatement, since Aeneas
cannot reach the routines through their opaque wrappers. The AEAD API above
it rests on none, taking the one pass as the hypotheses `Seals` and `Opens`.
Its two axioms that VG's SVE2 routines are constant time under their contracts,
in `Rind.Aarch64.VgChaCha20Poly1305Ct`, are used by no theorem about rind's
wrappers.
So are the three that VG's AES-GCM routines for AES-192 are, in
`Rind.Aarch64.VgAesGcmCt`.
X-Wing's construction rests on X25519's and SHA-3's axioms and the hand
model in `Rind.Aarch64.XWingModel`; it takes ML-KEM-768's operations as
contracts, hypotheses no axiom states. `XWingApi` discharges them with
the ML-KEM proofs above, including VG on cores with SHA3.
ML-DSA's key generation rests on SHA-3's axioms and s2n-bignum's ML-DSA
routines' in `Rind.Aarch64.MlDsaRoutines`, `Mcdt::enter` returning, and
`IsSet`; its key pair API also on the entry guard returning, on
`Rind.ReuseCache`'s hand model of the expansion cache, and the
`Params` impl's `keygen` (`IsKeygen`), which the macro `Rind.Aarch64.MlDsaApi`
quotes writes. The random draw `KeyPair::generate` expands is a hypothesis,
outside the functional spec.
ML-DSA's verification rests also on SHA-3's axioms and on `Rind.ReuseCache`'s
hand model of the key's expansion cache, requires any cached expansion
to match the key (`Owned`), which loading the key establishes, and takes as hypotheses,
which no axiom states, that the entry guard and
`Mcdt::enter`, which does nothing on aarch64, return, and, since Aeneas cannot
translate a parameter set's `Params` impl, what the impl is (`IsSet`,
`IsImpl`), a hand model of the macro `Rind.Aarch64.MlDsaApi` quotes, which
`admin/prove` fails on when the macro changes.
ChaCha20's `apply_keystream` rests on the axioms restating
pyca/verified-garbage's theorems for its routines in `Rind.Aarch64.VgChaCha20`.
`Rind.Aarch64.ChaCha20Neon` proves rind's NEON code's contract, `Neon`, over
`Rind.Aarch64.Neon`'s models of the NEON intrinsics, which
`admin/neon-vectors.rs` tests against the CPU, and the hand models of its three
transmutes in `Rind.Aarch64.ChaCha20NeonModel`, which nothing runs.
Four-way SHA-256 compression also uses those intrinsic models and the
quote-checked block model in `Rind.Aarch64.Sha256x4Model`.
RSA's Montgomery products rest on the axiom in `Rind.Aarch64.RsaMont` that
restates rind's HOL Light proof of aws-lc's `bn_mul_mont`. `admin/apple-bytes`
checks that Apple's build holds the same bytes. The axiom trusts that Linux
and macOS user-space addresses leave room for the 4x path's `x + 32` and
`m + 32` additions.
SLH-DSA's key generation, signing, private key loading, and verification,
for every parameter set, rest on SHA-256's, the SHA-512 family's, and SHA-3's
axioms above. They take as hypotheses, which no axiom states, that each
hash's dispatch runs those routines (`Sha256Blocks`, `RunsSha512`,
`RunsSha3`), that the entry guard returns, what the parameter set's `Params`
impl is (`Consts`, `IsBytes`), since Aeneas cannot translate it. The translation installs
the multilane hash models directly, even on unequal lanes. `admin/prove`
checks the quotes in `Rind.Aarch64.SlhDsaGlue` against Rust. Callers
prove `PartsAgree` to apply the SHAKE256 specification. The random draws `KeyPair::generate` and `KeyPair::sign` take are
hypotheses, outside the functional spec.
MD5's digest API rests on no axiom, only on `Rind.Hide`'s hand model of
the optimiser barrier its steps run; `RunsMd5`, its hypothesis, states only
its entry checks.
A change here is a change to the trust base.
-/

/-- info: rind.aarch64.witness.vrfSplitProof witnesses rind.aarch64.vrf_split_proof; outside facts: [] -/
#guard_msgs in
#check_witness vrf_split_proof using witness.vrfSplitProof

/-- info: 'rind.aarch64.vrf_split_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vrf_split_proof

/-- info: rind.aarch64.witness.vrfEdwardsResponse witnesses rind.aarch64.vrf_edwards_response; outside facts: [] -/
#guard_msgs in
#check_witness vrf_edwards_response using witness.vrfEdwardsResponse

/-- info: 'rind.aarch64.vrf_edwards_response' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated] -/
#guard_msgs in
#print axioms vrf_edwards_response

/-- info: rind.aarch64.witness.vrfEdwardsChallenge witnesses rind.aarch64.vrf_edwards_challenge; outside facts: [] -/
#guard_msgs in
#check_witness vrf_edwards_challenge using witness.vrfEdwardsChallenge

/-- info: 'rind.aarch64.vrf_edwards_challenge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated] -/
#guard_msgs in
#print axioms vrf_edwards_challenge

/-- info: rind.aarch64.witness.vrfP256Response witnesses rind.aarch64.vrf_p256_response; outside facts: [] -/
#guard_msgs in
#check_witness vrf_p256_response using witness.vrfP256Response

/-- info: 'rind.aarch64.vrf_p256_response' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated] -/
#guard_msgs in
#print axioms vrf_p256_response

/-- info: rind.aarch64.witness.vrfEdwards.encodeToCurve witnesses rind.aarch64.Edwards25519.encode_to_curve_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness Edwards25519.encode_to_curve_spec using witness.vrfEdwards.encodeToCurve

/-- info: 'rind.aarch64.Edwards25519.encode_to_curve_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mul_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_decode_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms Edwards25519.encode_to_curve_spec

/-- info: rind.aarch64.witness.vrfEdwards.proofToHash witnesses rind.aarch64.Edwards25519.proof_to_hash_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness Edwards25519.proof_to_hash_spec using witness.vrfEdwards.proofToHash

/-- info: 'rind.aarch64.Edwards25519.proof_to_hash_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mul_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms Edwards25519.proof_to_hash_spec

/-- info: rind.aarch64.witness.vrfEdwards.fromSeed witnesses rind.aarch64.Edwards25519.from_seed_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness Edwards25519.from_seed_spec using witness.vrfEdwards.fromSeed

/-- info: 'rind.aarch64.Edwards25519.from_seed_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mod_n25519_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_decode_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms Edwards25519.from_seed_spec

/-- info: rind.aarch64.witness.vrfEdwards.publicKeyNew witnesses rind.aarch64.Edwards25519.public_key_new_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness Edwards25519.public_key_new_spec using witness.vrfEdwards.publicKeyNew

/-- info: 'rind.aarch64.Edwards25519.public_key_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_eq_spec_generated,
 bignum_mul_p25519_spec_generated,
 edwards25519_decode_spec_generated] -/
#guard_msgs in
#print axioms Edwards25519.public_key_new_spec

/-- info: rind.aarch64.witness.vrfEdwards.prove witnesses rind.aarch64.Edwards25519.prove_spec; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
       ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness Edwards25519.prove_spec using witness.vrfEdwards.prove

/-- info: 'rind.aarch64.Edwards25519.prove_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms Edwards25519.prove_spec

/-- info: rind.aarch64.witness.vrfEdwards.verify witnesses rind.aarch64.Edwards25519.verify_spec; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
       ∃ c,
         low.aarch64.cpu.HaveSha3.check =
           Aeneas.Std.Result.ok c]; additional axioms: [rind.aarch64.bignum_eq_spec_generated] -/
#guard_msgs in
#check_witness Edwards25519.verify_spec using witness.vrfEdwards.verify with [rind.aarch64.bignum_eq_spec_generated]

/-- info: 'rind.aarch64.Edwards25519.verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms Edwards25519.verify_spec

/-- info: rind.aarch64.witness.vrfP256.encodeToCurve witnesses rind.aarch64.VrfP256.encode_to_curve_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness VrfP256.encode_to_curve_spec using witness.vrfP256.encodeToCurve

/-- info: 'rind.aarch64.VrfP256.encode_to_curve_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms VrfP256.encode_to_curve_spec

/-- info: rind.aarch64.witness.vrfP256.proofToHash witnesses rind.aarch64.VrfP256.proof_to_hash_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness VrfP256.proof_to_hash_spec using witness.vrfP256.proofToHash

/-- info: 'rind.aarch64.VrfP256.proof_to_hash_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms VrfP256.proof_to_hash_spec

/-- info: rind.aarch64.witness.vrfP256.fromSeed witnesses rind.aarch64.VrfP256.from_seed_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness VrfP256.from_seed_spec using witness.vrfP256.fromSeed

/-- info: 'rind.aarch64.VrfP256.from_seed_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmulbase_spec_generated] -/
#guard_msgs in
#print axioms VrfP256.from_seed_spec

/-- info: rind.aarch64.witness.vrfP256.publicKeyNew witnesses rind.aarch64.VrfP256.public_key_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness VrfP256.public_key_new_spec using witness.vrfP256.publicKeyNew

/-- info: 'rind.aarch64.VrfP256.public_key_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated] -/
#guard_msgs in
#print axioms VrfP256.public_key_new_spec

/-- info: rind.aarch64.witness.vrfP256.prove witnesses rind.aarch64.VrfP256.prove_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness VrfP256.prove_spec using witness.vrfP256.prove

/-- info: 'rind.aarch64.VrfP256.prove_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmul_spec_generated,
 p256_scalarmulbase_spec_generated,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms VrfP256.prove_spec

/-- info: rind.aarch64.witness.vrfP256.verify witnesses rind.aarch64.VrfP256.verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness VrfP256.verify_spec using witness.vrfP256.verify

/-- info: 'rind.aarch64.VrfP256.verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms VrfP256.verify_spec

/-- info: rind.aarch64.witness.oprf.ristrettoServerDerive witnesses rind.aarch64.OprfRistretto.server_derive; outside facts: [((∃
       e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
       ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness OprfRistretto.server_derive using witness.oprf.ristrettoServerDerive

/-- info: 'rind.aarch64.OprfRistretto.server_derive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfRistretto.server_derive

/-- info: rind.aarch64.witness.oprf.ristrettoServerBlindEvaluate witnesses rind.aarch64.OprfRistretto.server_blind_evaluate; outside facts: [((∃
       e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
       ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness OprfRistretto.server_blind_evaluate using witness.oprf.ristrettoServerBlindEvaluate

/-- info: 'rind.aarch64.OprfRistretto.server_blind_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfRistretto.server_blind_evaluate

/-- info: rind.aarch64.witness.oprf.ristrettoServerEvaluate witnesses rind.aarch64.OprfRistretto.server_evaluate; outside facts: [((∃
       e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
       ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness OprfRistretto.server_evaluate using witness.oprf.ristrettoServerEvaluate

/-- info: 'rind.aarch64.OprfRistretto.server_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfRistretto.server_evaluate

/-- info: rind.aarch64.witness.oprf.ristrettoBlindFinalize witnesses rind.aarch64.OprfRistretto.blind_finalize; outside facts: [((∃
       e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
       ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness OprfRistretto.blind_finalize using witness.oprf.ristrettoBlindFinalize

/-- info: 'rind.aarch64.OprfRistretto.blind_finalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfRistretto.blind_finalize

/-- info: rind.aarch64.witness.oprf.ristrettoBlindNew witnesses rind.aarch64.OprfRistretto.blind_new; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
       ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 64#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness OprfRistretto.blind_new using witness.oprf.ristrettoBlindNew

/-- info: 'rind.aarch64.OprfRistretto.blind_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfRistretto.blind_new

/-- info: rind.aarch64.witness.oprf.ristrettoVoprfServerDerive witnesses rind.aarch64.OprfRistretto.voprf_server_derive; outside facts: [((∃
       e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
       ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness OprfRistretto.voprf_server_derive using witness.oprf.ristrettoVoprfServerDerive

/-- info: 'rind.aarch64.OprfRistretto.voprf_server_derive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfRistretto.voprf_server_derive

/-- info: rind.aarch64.witness.oprf.ristrettoVBlindEvaluate witnesses rind.aarch64.OprfRistretto.voprf_server_blind_evaluate; outside facts: [((∃
       e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
       ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 64#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness OprfRistretto.voprf_server_blind_evaluate using witness.oprf.ristrettoVBlindEvaluate

/-- info: 'rind.aarch64.OprfRistretto.voprf_server_blind_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfRistretto.voprf_server_blind_evaluate

/-- info: rind.aarch64.witness.oprf.ristrettoVEvaluate witnesses rind.aarch64.OprfRistretto.voprf_server_evaluate; outside facts: [((∃
       e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
       ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness OprfRistretto.voprf_server_evaluate using witness.oprf.ristrettoVEvaluate

/-- info: 'rind.aarch64.OprfRistretto.voprf_server_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfRistretto.voprf_server_evaluate

/-- info: rind.aarch64.witness.oprf.ristrettoPublicKeyNew witnesses rind.aarch64.OprfRistretto.public_key_new; outside facts: [((∃
       e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
       ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness OprfRistretto.public_key_new using witness.oprf.ristrettoPublicKeyNew

/-- info: 'rind.aarch64.OprfRistretto.public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfRistretto.public_key_new

/-- info: rind.aarch64.witness.oprf.ristrettoBlindNew witnesses rind.aarch64.OprfRistretto.voprf_blind_new; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
       ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 64#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness OprfRistretto.voprf_blind_new using witness.oprf.ristrettoBlindNew

/-- info: 'rind.aarch64.OprfRistretto.voprf_blind_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfRistretto.voprf_blind_new

/-- info: rind.aarch64.witness.oprf.ristrettoVBatch witnesses rind.aarch64.OprfRistretto.voprf_blind_finalize_batch; outside facts: [((∃
       e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
       ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness OprfRistretto.voprf_blind_finalize_batch using witness.oprf.ristrettoVBatch

/-- info: 'rind.aarch64.OprfRistretto.voprf_blind_finalize_batch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfRistretto.voprf_blind_finalize_batch

/-- info: rind.aarch64.witness.oprf.ristrettoVFinalize witnesses rind.aarch64.OprfRistretto.voprf_blind_finalize; outside facts: [((∃
       e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
       ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness OprfRistretto.voprf_blind_finalize using witness.oprf.ristrettoVFinalize

/-- info: 'rind.aarch64.OprfRistretto.voprf_blind_finalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfRistretto.voprf_blind_finalize

/-- info: rind.aarch64.witness.oprf.p384ServerDerive witnesses rind.aarch64.OprfP384.server_derive; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness OprfP384.server_derive using witness.oprf.p384ServerDerive

/-- info: 'rind.aarch64.OprfP384.server_derive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 p384_montjscalarmul_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfP384.server_derive

/-- info: rind.aarch64.witness.oprf.p384ServerBlindEvaluate witnesses rind.aarch64.OprfP384.server_blind_evaluate; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness OprfP384.server_blind_evaluate using witness.oprf.p384ServerBlindEvaluate

/-- info: 'rind.aarch64.OprfP384.server_blind_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 p384_montjscalarmul_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfP384.server_blind_evaluate

/-- info: rind.aarch64.witness.oprf.p384ServerEvaluate witnesses rind.aarch64.OprfP384.server_evaluate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness OprfP384.server_evaluate using witness.oprf.p384ServerEvaluate

/-- info: 'rind.aarch64.OprfP384.server_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 p384_montjscalarmul_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfP384.server_evaluate

/-- info: rind.aarch64.witness.oprf.p384BlindFinalize witnesses rind.aarch64.OprfP384.blind_finalize; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness OprfP384.blind_finalize using witness.oprf.p384BlindFinalize

/-- info: 'rind.aarch64.OprfP384.blind_finalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 p384_montjscalarmul_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfP384.blind_finalize

/-- info: rind.aarch64.witness.oprf.p384BlindNew witnesses rind.aarch64.OprfP384.blind_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 48#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness OprfP384.blind_new using witness.oprf.p384BlindNew

/-- info: 'rind.aarch64.OprfP384.blind_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 p384_montjscalarmul_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfP384.blind_new

/-- info: rind.aarch64.witness.oprf.p384VoprfServerDerive witnesses rind.aarch64.OprfP384.voprf_server_derive; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness OprfP384.voprf_server_derive using witness.oprf.p384VoprfServerDerive

/-- info: 'rind.aarch64.OprfP384.voprf_server_derive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 p384_montjscalarmul_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfP384.voprf_server_derive

/-- info: rind.aarch64.witness.oprf.p384VoprfBlindEvaluate witnesses rind.aarch64.OprfP384.voprf_server_blind_evaluate; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 48#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness OprfP384.voprf_server_blind_evaluate using witness.oprf.p384VoprfBlindEvaluate

/-- info: 'rind.aarch64.OprfP384.voprf_server_blind_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 p384_montjscalarmul_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfP384.voprf_server_blind_evaluate

/-- info: rind.aarch64.witness.oprf.p384VoprfServerEvaluate witnesses rind.aarch64.OprfP384.voprf_server_evaluate; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness OprfP384.voprf_server_evaluate using witness.oprf.p384VoprfServerEvaluate

/-- info: 'rind.aarch64.OprfP384.voprf_server_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 p384_montjscalarmul_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfP384.voprf_server_evaluate

/-- info: rind.aarch64.witness.oprf.p384PublicKeyNew witnesses rind.aarch64.OprfP384.public_key_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness OprfP384.public_key_new using witness.oprf.p384PublicKeyNew

/-- info: 'rind.aarch64.OprfP384.public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 p384_montjscalarmul_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfP384.public_key_new

/-- info: rind.aarch64.witness.oprf.p384BlindNew witnesses rind.aarch64.OprfP384.voprf_blind_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 48#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness OprfP384.voprf_blind_new using witness.oprf.p384BlindNew

/-- info: 'rind.aarch64.OprfP384.voprf_blind_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 p384_montjscalarmul_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfP384.voprf_blind_new

/-- info: rind.aarch64.witness.oprf.p384VBatch witnesses rind.aarch64.OprfP384.voprf_blind_finalize_batch; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness OprfP384.voprf_blind_finalize_batch using witness.oprf.p384VBatch

/-- info: 'rind.aarch64.OprfP384.voprf_blind_finalize_batch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 p384_montjscalarmul_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfP384.voprf_blind_finalize_batch

/-- info: rind.aarch64.witness.oprf.p384VFinalize witnesses rind.aarch64.OprfP384.voprf_blind_finalize; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness OprfP384.voprf_blind_finalize using witness.oprf.p384VFinalize

/-- info: 'rind.aarch64.OprfP384.voprf_blind_finalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 p384_montjscalarmul_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms OprfP384.voprf_blind_finalize

/-- info: rind.aarch64.witness.oprf.p256ServerDerive witnesses rind.aarch64.OprfP256.server_derive; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness OprfP256.server_derive using witness.oprf.p256ServerDerive

/-- info: 'rind.aarch64.OprfP256.server_derive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmul_spec_generated,
 p256_scalarmulbase_spec_generated,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms OprfP256.server_derive

/-- info: rind.aarch64.witness.oprf.p256ServerBlindEvaluate witnesses rind.aarch64.OprfP256.server_blind_evaluate; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness OprfP256.server_blind_evaluate using witness.oprf.p256ServerBlindEvaluate

/-- info: 'rind.aarch64.OprfP256.server_blind_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmul_spec_generated,
 p256_scalarmulbase_spec_generated,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms OprfP256.server_blind_evaluate

/-- info: rind.aarch64.witness.oprf.p256ServerEvaluate witnesses rind.aarch64.OprfP256.server_evaluate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness OprfP256.server_evaluate using witness.oprf.p256ServerEvaluate

/-- info: 'rind.aarch64.OprfP256.server_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmul_spec_generated,
 p256_scalarmulbase_spec_generated,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms OprfP256.server_evaluate

/-- info: rind.aarch64.witness.oprf.p256BlindFinalize witnesses rind.aarch64.OprfP256.blind_finalize; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness OprfP256.blind_finalize using witness.oprf.p256BlindFinalize

/-- info: 'rind.aarch64.OprfP256.blind_finalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmul_spec_generated,
 p256_scalarmulbase_spec_generated,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms OprfP256.blind_finalize

/-- info: rind.aarch64.witness.oprf.p256BlindNew witnesses rind.aarch64.OprfP256.blind_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t),
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness OprfP256.blind_new using witness.oprf.p256BlindNew

/-- info: 'rind.aarch64.OprfP256.blind_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmul_spec_generated,
 p256_scalarmulbase_spec_generated,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms OprfP256.blind_new

/-- info: rind.aarch64.witness.oprf.p256VoprfServerDerive witnesses rind.aarch64.OprfP256.voprf_server_derive; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness OprfP256.voprf_server_derive using witness.oprf.p256VoprfServerDerive

/-- info: 'rind.aarch64.OprfP256.voprf_server_derive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmul_spec_generated,
 p256_scalarmulbase_spec_generated,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms OprfP256.voprf_server_derive

/-- info: rind.aarch64.witness.oprf.p256VoprfBlindEvaluate witnesses rind.aarch64.OprfP256.voprf_server_blind_evaluate; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t),
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness OprfP256.voprf_server_blind_evaluate using witness.oprf.p256VoprfBlindEvaluate

/-- info: 'rind.aarch64.OprfP256.voprf_server_blind_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmul_spec_generated,
 p256_scalarmulbase_spec_generated,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms OprfP256.voprf_server_blind_evaluate

/-- info: rind.aarch64.witness.oprf.p256VoprfServerEvaluate witnesses rind.aarch64.OprfP256.voprf_server_evaluate; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness OprfP256.voprf_server_evaluate using witness.oprf.p256VoprfServerEvaluate

/-- info: 'rind.aarch64.OprfP256.voprf_server_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmul_spec_generated,
 p256_scalarmulbase_spec_generated,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms OprfP256.voprf_server_evaluate

/-- info: rind.aarch64.witness.oprf.p256PublicKeyNew witnesses rind.aarch64.OprfP256.public_key_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness OprfP256.public_key_new using witness.oprf.p256PublicKeyNew

/-- info: 'rind.aarch64.OprfP256.public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmul_spec_generated,
 p256_scalarmulbase_spec_generated,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms OprfP256.public_key_new

/-- info: rind.aarch64.witness.oprf.p256BlindNew witnesses rind.aarch64.OprfP256.voprf_blind_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t),
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness OprfP256.voprf_blind_new using witness.oprf.p256BlindNew

/-- info: 'rind.aarch64.OprfP256.voprf_blind_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmul_spec_generated,
 p256_scalarmulbase_spec_generated,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms OprfP256.voprf_blind_new

/-- info: rind.aarch64.witness.oprf.p256VBatch witnesses rind.aarch64.OprfP256.voprf_blind_finalize_batch; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness OprfP256.voprf_blind_finalize_batch using witness.oprf.p256VBatch

/-- info: 'rind.aarch64.OprfP256.voprf_blind_finalize_batch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmul_spec_generated,
 p256_scalarmulbase_spec_generated,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms OprfP256.voprf_blind_finalize_batch

/-- info: rind.aarch64.witness.oprf.p256VFinalize witnesses rind.aarch64.OprfP256.voprf_blind_finalize; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness OprfP256.voprf_blind_finalize using witness.oprf.p256VFinalize

/-- info: 'rind.aarch64.OprfP256.voprf_blind_finalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmul_spec_generated,
 p256_scalarmulbase_spec_generated,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms OprfP256.voprf_blind_finalize

/-- info: rind.aarch64.witness.frostP256.dealWith witnesses rind.aarch64.FrostP256.deal_with; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness FrostP256.deal_with using witness.frostP256.dealWith

/-- info: 'rind.aarch64.FrostP256.deal_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmulbase_spec_generated,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms FrostP256.deal_with

/-- info: rind.aarch64.witness.frostP256.commitWith witnesses rind.aarch64.FrostP256.commit_with; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness FrostP256.commit_with using witness.frostP256.commitWith

/-- info: 'rind.aarch64.FrostP256.commit_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmulbase_spec_generated,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms FrostP256.commit_with

/-- info: rind.aarch64.witness.frostP256.packageNew witnesses rind.aarch64.FrostP256.package_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness FrostP256.package_new using witness.frostP256.packageNew

/-- info: 'rind.aarch64.FrostP256.package_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmulbase_spec_generated,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms FrostP256.package_new

/-- info: rind.aarch64.witness.frostP256.sign witnesses rind.aarch64.FrostP256.sign; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t),
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness FrostP256.sign using witness.frostP256.sign

/-- info: 'rind.aarch64.FrostP256.sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmulbase_spec_generated,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms FrostP256.sign

/-- info: rind.aarch64.witness.frostP256.verifyShare witnesses rind.aarch64.FrostP256.verify_share; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness FrostP256.verify_share using witness.frostP256.verifyShare

/-- info: 'rind.aarch64.FrostP256.verify_share' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmulbase_spec_generated,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms FrostP256.verify_share

/-- info: rind.aarch64.witness.frostP256.aggregate witnesses rind.aarch64.FrostP256.aggregate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness FrostP256.aggregate using witness.frostP256.aggregate

/-- info: 'rind.aarch64.FrostP256.aggregate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmulbase_spec_generated,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms FrostP256.aggregate

/-- info: rind.aarch64.witness.frostP256.verify witnesses rind.aarch64.FrostP256.verify; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness FrostP256.verify using witness.frostP256.verify

/-- info: 'rind.aarch64.FrostP256.verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmulbase_spec_generated,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms FrostP256.verify

/-- info: rind.aarch64.witness.frostP256.publicKeyNew witnesses rind.aarch64.FrostP256.public_key_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness FrostP256.public_key_new using witness.frostP256.publicKeyNew

/-- info: 'rind.aarch64.FrostP256.public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated] -/
#guard_msgs in
#print axioms FrostP256.public_key_new

/-- info: rind.aarch64.witness.frostP256.vssNew witnesses rind.aarch64.FrostP256.vss_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness FrostP256.vss_new using witness.frostP256.vssNew

/-- info: 'rind.aarch64.FrostP256.vss_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated] -/
#guard_msgs in
#print axioms FrostP256.vss_new

/-- info: rind.aarch64.witness.frostP256.fromScalar witnesses rind.aarch64.FrostP256.from_scalar; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness FrostP256.from_scalar using witness.frostP256.fromScalar

/-- info: 'rind.aarch64.FrostP256.from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 p256_scalarmulbase_spec_generated] -/
#guard_msgs in
#print axioms FrostP256.from_scalar

/-- info: rind.aarch64.witness.frostP256.publicKeyNew witnesses rind.aarch64.FrostP256.commitments_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness FrostP256.commitments_new using witness.frostP256.publicKeyNew

/-- info: 'rind.aarch64.FrostP256.commitments_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated] -/
#guard_msgs in
#print axioms FrostP256.commitments_new

/-- info: rind.aarch64.witness.frostP256.publicKeyNew witnesses rind.aarch64.FrostP256.share_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness FrostP256.share_new using witness.frostP256.publicKeyNew

/-- info: 'rind.aarch64.FrostP256.share_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated] -/
#guard_msgs in
#print axioms FrostP256.share_new

/-- info: rind.aarch64.witness.frostEdwards.ristrettoDealWith witnesses rind.aarch64.FrostRistretto.deal_with; outside facts: [((∃
       e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
       ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness FrostRistretto.deal_with using witness.frostEdwards.ristrettoDealWith

/-- info: 'rind.aarch64.FrostRistretto.deal_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms FrostRistretto.deal_with

/-- info: rind.aarch64.witness.frostEdwards.ristrettoCommitWith witnesses rind.aarch64.FrostRistretto.commit_with; outside facts: [((∃
       e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
       ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness FrostRistretto.commit_with using witness.frostEdwards.ristrettoCommitWith

/-- info: 'rind.aarch64.FrostRistretto.commit_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms FrostRistretto.commit_with

/-- info: rind.aarch64.witness.frostEdwards.ristrettoPackageNew witnesses rind.aarch64.FrostRistretto.package_new; outside facts: [((∃
       e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
       ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness FrostRistretto.package_new using witness.frostEdwards.ristrettoPackageNew

/-- info: 'rind.aarch64.FrostRistretto.package_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms FrostRistretto.package_new

/-- info: rind.aarch64.witness.frostEdwards.ristrettoPackage.ristrettoSign witnesses rind.aarch64.FrostRistretto.sign; outside facts: [((∃
       e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
       ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness FrostRistretto.sign using witness.frostEdwards.ristrettoPackage.ristrettoSign

/-- info: 'rind.aarch64.FrostRistretto.sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms FrostRistretto.sign

/-- info: rind.aarch64.witness.frostEdwards.ristrettoPackage.ristrettoVerifyShare witnesses rind.aarch64.FrostRistretto.verify_share; outside facts: [((∃
       e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
       ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness FrostRistretto.verify_share using witness.frostEdwards.ristrettoPackage.ristrettoVerifyShare

/-- info: 'rind.aarch64.FrostRistretto.verify_share' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms FrostRistretto.verify_share

/-- info: rind.aarch64.witness.frostEdwards.ristrettoPackage.ristrettoAggregate witnesses rind.aarch64.FrostRistretto.aggregate; outside facts: [((∃
       e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
       ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness FrostRistretto.aggregate using witness.frostEdwards.ristrettoPackage.ristrettoAggregate

/-- info: 'rind.aarch64.FrostRistretto.aggregate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms FrostRistretto.aggregate

/-- info: rind.aarch64.witness.frostEdwards.ristrettoVerify witnesses rind.aarch64.FrostRistretto.verify; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
       ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness FrostRistretto.verify using witness.frostEdwards.ristrettoVerify

/-- info: 'rind.aarch64.FrostRistretto.verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms FrostRistretto.verify

/-- info: rind.aarch64.witness.frostEdwards.ristrettoPublicKeyNew witnesses rind.aarch64.FrostRistretto.public_key_new; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness FrostRistretto.public_key_new using witness.frostEdwards.ristrettoPublicKeyNew

/-- info: 'rind.aarch64.FrostRistretto.public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated] -/
#guard_msgs in
#print axioms FrostRistretto.public_key_new

/-- info: rind.aarch64.witness.frostEdwards.ristrettoVssNew witnesses rind.aarch64.FrostRistretto.vss_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness FrostRistretto.vss_new using witness.frostEdwards.ristrettoVssNew

/-- info: 'rind.aarch64.FrostRistretto.vss_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated] -/
#guard_msgs in
#print axioms FrostRistretto.vss_new

/-- info: rind.aarch64.witness.frostEdwards.ristrettoFromScalar witnesses rind.aarch64.FrostRistretto.from_scalar; outside facts: [((∃
       e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
       ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness FrostRistretto.from_scalar using witness.frostEdwards.ristrettoFromScalar

/-- info: 'rind.aarch64.FrostRistretto.from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated] -/
#guard_msgs in
#print axioms FrostRistretto.from_scalar

/-- info: rind.aarch64.witness.frostEdwards.ristrettoPublicKeyNew witnesses rind.aarch64.FrostRistretto.commitments_new; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness FrostRistretto.commitments_new using witness.frostEdwards.ristrettoPublicKeyNew

/-- info: 'rind.aarch64.FrostRistretto.commitments_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated] -/
#guard_msgs in
#print axioms FrostRistretto.commitments_new

/-- info: rind.aarch64.witness.frostEdwards.ristrettoPublicKeyNew witnesses rind.aarch64.FrostRistretto.share_new; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness FrostRistretto.share_new using witness.frostEdwards.ristrettoPublicKeyNew

/-- info: 'rind.aarch64.FrostRistretto.share_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated] -/
#guard_msgs in
#print axioms FrostRistretto.share_new

/-- info: rind.aarch64.witness.frostEdwards.edDealWith witnesses rind.aarch64.FrostEd25519.deal_with; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
       ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness FrostEd25519.deal_with using witness.frostEdwards.edDealWith

/-- info: 'rind.aarch64.FrostEd25519.deal_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms FrostEd25519.deal_with

/-- info: rind.aarch64.witness.frostEdwards.edCommitWith witnesses rind.aarch64.FrostEd25519.commit_with; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
       ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness FrostEd25519.commit_with using witness.frostEdwards.edCommitWith

/-- info: 'rind.aarch64.FrostEd25519.commit_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms FrostEd25519.commit_with

/-- info: rind.aarch64.witness.frostEdwards.edPackageNew witnesses rind.aarch64.FrostEd25519.package_new; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
       ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness FrostEd25519.package_new using witness.frostEdwards.edPackageNew

/-- info: 'rind.aarch64.FrostEd25519.package_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms FrostEd25519.package_new

/-- info: rind.aarch64.witness.frostEdwards.edSign witnesses rind.aarch64.FrostEd25519.sign; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
       ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness FrostEd25519.sign using witness.frostEdwards.edSign

/-- info: 'rind.aarch64.FrostEd25519.sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_aligned_spec,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms FrostEd25519.sign

/-- info: rind.aarch64.witness.frostEdwards.edVerifyShare witnesses rind.aarch64.FrostEd25519.verify_share; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
       ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness FrostEd25519.verify_share using witness.frostEdwards.edVerifyShare

/-- info: 'rind.aarch64.FrostEd25519.verify_share' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms FrostEd25519.verify_share

/-- info: rind.aarch64.witness.frostEdwards.edAggregate witnesses rind.aarch64.FrostEd25519.aggregate; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
       ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness FrostEd25519.aggregate using witness.frostEdwards.edAggregate

/-- info: 'rind.aarch64.FrostEd25519.aggregate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms FrostEd25519.aggregate

/-- info: rind.aarch64.witness.frostEdwards.edVerify witnesses rind.aarch64.FrostEd25519.verify; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
       ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 low.aarch64.curve25519_avx_ifma.Curve25519AvxIfma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness FrostEd25519.verify using witness.frostEdwards.edVerify

/-- info: 'rind.aarch64.FrostEd25519.verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_neg_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms FrostEd25519.verify

/-- info: rind.aarch64.witness.frostEdwards.edPublicKeyNew witnesses rind.aarch64.FrostEd25519.public_key_new; outside facts: [((∃
       e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
       ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness FrostEd25519.public_key_new using witness.frostEdwards.edPublicKeyNew

/-- info: 'rind.aarch64.FrostEd25519.public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated] -/
#guard_msgs in
#print axioms FrostEd25519.public_key_new

/-- info: rind.aarch64.witness.frostEdwards.edVssNew witnesses rind.aarch64.FrostEd25519.vss_new; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
       ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness FrostEd25519.vss_new using witness.frostEdwards.edVssNew

/-- info: 'rind.aarch64.FrostEd25519.vss_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated] -/
#guard_msgs in
#print axioms FrostEd25519.vss_new

/-- info: rind.aarch64.witness.frostEdwards.edFromScalar witnesses rind.aarch64.FrostEd25519.from_scalar; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
       ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness FrostEd25519.from_scalar using witness.frostEdwards.edFromScalar

/-- info: 'rind.aarch64.FrostEd25519.from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_spec_generated] -/
#guard_msgs in
#print axioms FrostEd25519.from_scalar

/-- info: rind.aarch64.witness.frostEdwards.edPublicKeyNew witnesses rind.aarch64.FrostEd25519.commitments_new; outside facts: [((∃
       e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
       ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness FrostEd25519.commitments_new using witness.frostEdwards.edPublicKeyNew

/-- info: 'rind.aarch64.FrostEd25519.commitments_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated] -/
#guard_msgs in
#print axioms FrostEd25519.commitments_new

/-- info: rind.aarch64.witness.frostEdwards.edPublicKeyNew witnesses rind.aarch64.FrostEd25519.share_new; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
       ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness FrostEd25519.share_new using witness.frostEdwards.edPublicKeyNew

/-- info: 'rind.aarch64.FrostEd25519.share_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated] -/
#guard_msgs in
#print axioms FrostEd25519.share_new

/-- info: rind.aarch64.witness.sha256Compress witnesses rind.aarch64.sha256x4.block_spec; outside facts: [] -/
#guard_msgs in
#check_witness rind.aarch64.sha256x4.block_spec using witness.sha256Compress

/-- info: 'rind.aarch64.sha256x4.block_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.sha256x4.block_spec

/-- info: rind.aarch64.witness.x25519Generate witnesses rind.aarch64.x25519_generate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 ∃ o, low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok o,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness x25519_generate using witness.x25519Generate

/-- info: 'rind.aarch64.x25519_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_spec_generated] -/
#guard_msgs in
#print axioms x25519_generate

/-- info: rind.aarch64.witness.x25519FromScalar witnesses rind.aarch64.x25519_from_scalar; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness x25519_from_scalar using witness.x25519FromScalar

/-- info: 'rind.aarch64.x25519_from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_spec_generated] -/
#guard_msgs in
#print axioms x25519_from_scalar

/-- info: rind.aarch64.witness.x25519Public witnesses rind.aarch64.x25519_public_key; outside facts: []; additional axioms: [rind.aarch64.curve25519_x25519base_spec_generated] -/
#guard_msgs in
#check_witness x25519_public_key using witness.x25519Public
  with [curve25519_x25519base_spec_generated]

/-- info: 'rind.aarch64.x25519_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms x25519_public_key

/-- info: rind.aarch64.witness.x25519Agree witnesses rind.aarch64.x25519_agree; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness x25519_agree using witness.x25519Agree

/-- info: 'rind.aarch64.x25519_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_eq_spec_generated,
 curve25519_x25519_spec_generated] -/
#guard_msgs in
#print axioms x25519_agree

/-- info: rind.aarch64.witness.bytes32 witnesses rind.aarch64.x25519_shared_secret; outside facts: [] -/
#guard_msgs in
#check_witness x25519_shared_secret using witness.bytes32

/-- info: 'rind.aarch64.x25519_shared_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms x25519_shared_secret

/-- info: rind.aarch64.witness.p256Generate witnesses rind.aarch64.p256_generate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 ∀ (i : ℕ), ∃ p, mid.p256.PrivateKey.draw i (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p256_generate using witness.p256Generate

/-- info: 'rind.aarch64.p256_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmulbase_spec_generated,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_generate

/-- info: rind.aarch64.witness.p256FromScalar witnesses rind.aarch64.p256_from_scalar; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p256_from_scalar using witness.p256FromScalar

/-- info: 'rind.aarch64.p256_from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmulbase_spec_generated,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_from_scalar

/-- info: rind.aarch64.witness.p256FromScalar witnesses rind.aarch64.p256_from_pkcs8; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p256_from_pkcs8 using witness.p256FromScalar

/-- info: 'rind.aarch64.p256_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmulbase_spec_generated,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_from_pkcs8

/-- info: rind.aarch64.witness.p256FromScalar witnesses rind.aarch64.p256_from_sec1; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p256_from_sec1 using witness.p256FromScalar

/-- info: 'rind.aarch64.p256_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmulbase_spec_generated,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_from_sec1

/-- info: rind.aarch64.witness.p256Public witnesses rind.aarch64.p256_public_key; outside facts: [] -/
#guard_msgs in
#check_witness p256_public_key using witness.p256Public

/-- info: 'rind.aarch64.p256_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p256_public_key

/-- info: rind.aarch64.witness.p256Agree witnesses rind.aarch64.p256_agree; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p256_agree using witness.p256Agree

/-- info: 'rind.aarch64.p256_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmul_spec_generated,
 vg_p256_ecdh_spec] -/
#guard_msgs in
#print axioms p256_agree

/-- info: rind.aarch64.witness.bytes32 witnesses rind.aarch64.p256_shared_secret; outside facts: [] -/
#guard_msgs in
#check_witness p256_shared_secret using witness.bytes32

/-- info: 'rind.aarch64.p256_shared_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p256_shared_secret

/-- info: rind.aarch64.witness.p384Generate witnesses rind.aarch64.p384_generate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 ∀ (i : ℕ), ∃ p, mid.p384.PrivateKey.draw i (Aeneas.Std.Array.repeat 48#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p384_generate using witness.p384Generate

/-- info: 'rind.aarch64.p384_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_generate

/-- info: rind.aarch64.witness.p384FromScalar witnesses rind.aarch64.p384_from_scalar; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p384_from_scalar using witness.p384FromScalar

/-- info: 'rind.aarch64.p384_from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_from_scalar

/-- info: rind.aarch64.witness.p384FromScalar witnesses rind.aarch64.p384_from_pkcs8; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p384_from_pkcs8 using witness.p384FromScalar

/-- info: 'rind.aarch64.p384_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_from_pkcs8

/-- info: rind.aarch64.witness.p384FromScalar witnesses rind.aarch64.p384_from_sec1; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p384_from_sec1 using witness.p384FromScalar

/-- info: 'rind.aarch64.p384_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_from_sec1

/-- info: rind.aarch64.witness.p384Public witnesses rind.aarch64.p384_public_key; outside facts: [] -/
#guard_msgs in
#check_witness p384_public_key using witness.p384Public

/-- info: 'rind.aarch64.p384_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p384_public_key

/-- info: rind.aarch64.witness.p384Agree witnesses rind.aarch64.p384_agree; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness p384_agree using witness.p384Agree

/-- info: 'rind.aarch64.p384_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjscalarmul_spec_generated] -/
#guard_msgs in
#print axioms p384_agree

/-- info: rind.aarch64.witness.bytes48 witnesses rind.aarch64.p384_shared_secret; outside facts: [] -/
#guard_msgs in
#check_witness p384_shared_secret using witness.bytes48

/-- info: 'rind.aarch64.p384_shared_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p384_shared_secret

/-- info: rind.aarch64.witness.p384Select witnesses rind.aarch64.bignum_aff_point_select_p384_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_aff_point_select_p384_spec using witness.p384Select

/-- info: 'rind.aarch64.bignum_aff_point_select_p384_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignum_aff_point_select_p384_spec

/-- info: rind.aarch64.witness.digest witnesses rind.aarch64.sha512_family_digest; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness sha512_family_digest using witness.digest

/-- info: 'rind.aarch64.sha512_family_digest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms sha512_family_digest

/-- info: rind.aarch64.witness.digestContext witnesses rind.aarch64.sha512_family_context; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness sha512_family_context using witness.digestContext

/-- info: 'rind.aarch64.sha512_family_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms sha512_family_context

open Aeneas Aeneas.Std Result in
theorem rind.aarch64.witness.xmd256
    (he : ∃ e, low.entry.Entry.new_secret = ok e) (hh : low.entry.Entry.assert_held = ok ())
    (hc : ∃ c, low.aarch64.cpu.HaveCryptoExt.check = ok (some c)) : hypotheses_of% expand_message_xmd_sha256 :=
  witness.xmd256Args ⟨he, hh, hc⟩

/-- info: rind.aarch64.witness.xmd256 witnesses rind.aarch64.expand_message_xmd_sha256; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ c, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some c)] -/
#guard_msgs in
#check_witness expand_message_xmd_sha256 using witness.xmd256

/-- info: 'rind.aarch64.expand_message_xmd_sha256' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms expand_message_xmd_sha256

/-- info: rind.aarch64.witness.xmd384 witnesses rind.aarch64.expand_message_xmd_sha384; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness expand_message_xmd_sha384 using witness.xmd384

/-- info: 'rind.aarch64.expand_message_xmd_sha384' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms expand_message_xmd_sha384

/-- info: rind.aarch64.witness.xmd512 witnesses rind.aarch64.expand_message_xmd_sha512; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness expand_message_xmd_sha512 using witness.xmd512

/-- info: 'rind.aarch64.expand_message_xmd_sha512' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms expand_message_xmd_sha512

/-- info: rind.aarch64.witness.newKey witnesses rind.aarch64.key_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness key_new_spec using witness.newKey

/-- info: 'rind.aarch64.key_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms key_new_spec

/-- info: rind.aarch64.witness.sign witnesses rind.aarch64.sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness sign_spec using witness.sign

/-- info: 'rind.aarch64.sign_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms sign_spec

/-- info: rind.aarch64.witness.verify witnesses rind.aarch64.verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness verify_spec using witness.verify

/-- info: 'rind.aarch64.verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms verify_spec

/-- info: rind.aarch64.witness.withKey witnesses rind.aarch64.context_with_key_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness context_with_key_spec using witness.withKey

/-- info: 'rind.aarch64.context_with_key_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms context_with_key_spec

/-- info: rind.aarch64.witness.update witnesses rind.aarch64.context_update_spec'; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness context_update_spec' using witness.update

/-- info: 'rind.aarch64.context_update_spec'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms context_update_spec'

/-- info: rind.aarch64.witness.finish witnesses rind.aarch64.context_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness context_sign_spec using witness.finish

/-- info: 'rind.aarch64.context_sign_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms context_sign_spec

/-- info: rind.aarch64.witness.sign witnesses rind.aarch64.kdf.salt_extract_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness kdf.salt_extract_spec using witness.sign

/-- info: 'rind.aarch64.kdf.salt_extract_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms kdf.salt_extract_spec

/-- info: rind.aarch64.witness.prk witnesses rind.aarch64.kdf.prk_fill_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness kdf.prk_fill_spec using witness.prk

/-- info: 'rind.aarch64.kdf.prk_fill_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms kdf.prk_fill_spec

/-- info: rind.aarch64.witness.expand witnesses rind.aarch64.kdf.hkdf_fill; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness kdf.hkdf_fill using witness.expand

/-- info: 'rind.aarch64.kdf.hkdf_fill' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms kdf.hkdf_fill

/-- info: rind.aarch64.witness.newPrk witnesses rind.aarch64.kdf.prk_new_fill; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness kdf.prk_new_fill using witness.newPrk

/-- info: 'rind.aarch64.kdf.prk_new_fill' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms kdf.prk_new_fill

/-- info: rind.aarch64.witness.hkdfAesGcm witnesses rind.aarch64.kdf.aead_key_from_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness kdf.aead_key_from_spec using witness.hkdfAesGcm

/-- info: 'rind.aarch64.kdf.aead_key_from_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms kdf.aead_key_from_spec

/-- info: rind.aarch64.witness.hkdfChaCha witnesses rind.aarch64.kdf.aead_key_from_chacha20_poly1305_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness kdf.aead_key_from_chacha20_poly1305_spec using witness.hkdfChaCha

/-- info: 'rind.aarch64.kdf.aead_key_from_chacha20_poly1305_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms kdf.aead_key_from_chacha20_poly1305_spec

/-- info: rind.aarch64.witness.derive witnesses rind.aarch64.kdf.derive_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness kdf.derive_spec using witness.derive

/-- info: 'rind.aarch64.kdf.derive_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms kdf.derive_spec

/-- info: rind.aarch64.witness.derive witnesses rind.aarch64.kdf.verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness kdf.verify_spec using witness.derive

/-- info: 'rind.aarch64.kdf.verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms kdf.verify_spec

/-- info: rind.aarch64.witness.hpkeDh witnesses rind.aarch64.kdf.shared_secret_dh_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness kdf.shared_secret_dh_spec using witness.hpkeDh

/-- info: 'rind.aarch64.kdf.shared_secret_dh_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms kdf.shared_secret_dh_spec

/-- info: rind.aarch64.witness.hpkeKem witnesses rind.aarch64.kdf.shared_secret_kem_spec; outside facts: [] -/
#guard_msgs in
#check_witness kdf.shared_secret_kem_spec using witness.hpkeKem

/-- info: 'rind.aarch64.kdf.shared_secret_kem_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kdf.shared_secret_kem_spec

/-- info: rind.aarch64.witness.hpkeExport witnesses rind.aarch64.kdf.exporter_export_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness kdf.exporter_export_spec using witness.hpkeExport

/-- info: 'rind.aarch64.kdf.exporter_export_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms kdf.exporter_export_spec

/-- info: rind.aarch64.witness.hpkeExporterSchedule witnesses rind.aarch64.kdf.exporter_schedule_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness kdf.exporter_schedule_spec using witness.hpkeExporterSchedule

/-- info: 'rind.aarch64.kdf.exporter_schedule_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms kdf.exporter_schedule_spec

/-- info: rind.aarch64.witness.hpkeSchedule witnesses rind.aarch64.kdf.schedule_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness kdf.schedule_spec using witness.hpkeSchedule

/-- info: 'rind.aarch64.kdf.schedule_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms kdf.schedule_spec

/-- info: rind.aarch64.witness.pbkdf2SecretNew witnesses rind.aarch64.kdf.secret_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 ∃ o, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness kdf.secret_new_spec using witness.pbkdf2SecretNew

/-- info: 'rind.aarch64.kdf.secret_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms kdf.secret_new_spec

/-- info: rind.aarch64.witness.pbkdf2SecretDerive witnesses rind.aarch64.kdf.secret_derive_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness kdf.secret_derive_spec using witness.pbkdf2SecretDerive

/-- info: 'rind.aarch64.kdf.secret_derive_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 vg_pbkdf2_hmac_sha1_sha2_spec,
 vg_pbkdf2_hmac_sha256_sha2_spec,
 vg_pbkdf2_hmac_sha384_sha512_spec,
 vg_pbkdf2_hmac_sha512_sha512_spec,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms kdf.secret_derive_spec

/-- info: rind.aarch64.witness.pbkdf2SecretVerify witnesses rind.aarch64.kdf.secret_verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness kdf.secret_verify_spec using witness.pbkdf2SecretVerify

/-- info: 'rind.aarch64.kdf.secret_verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 vg_pbkdf2_hmac_sha1_sha2_spec,
 vg_pbkdf2_hmac_sha256_sha2_spec,
 vg_pbkdf2_hmac_sha384_sha512_spec,
 vg_pbkdf2_hmac_sha512_sha512_spec,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms kdf.secret_verify_spec

/-- info: rind.aarch64.witness.chachaKey witnesses rind.aarch64.chacha20_new; outside facts: [] -/
#guard_msgs in
#check_witness chacha20_new using witness.chachaKey

/-- info: 'rind.aarch64.chacha20_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_new

/-- info: rind.aarch64.witness.mask witnesses rind.aarch64.chacha20_mask; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness chacha20_mask using witness.mask

/-- info: 'rind.aarch64.chacha20_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_mask

/-- info: rind.aarch64.witness.ed25519Generate witnesses rind.aarch64.ed25519_generate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness ed25519_generate using witness.ed25519Generate

/-- info: 'rind.aarch64.ed25519_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms ed25519_generate

/-- info: rind.aarch64.witness.ed25519Load witnesses rind.aarch64.ed25519_from_seed_and_public_key; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness ed25519_from_seed_and_public_key using witness.ed25519Load

/-- info: 'rind.aarch64.ed25519_from_seed_and_public_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms ed25519_from_seed_and_public_key

/-- info: rind.aarch64.witness.edSign witnesses rind.aarch64.ed25519_sign; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness ed25519_sign using witness.edSign

/-- info: 'rind.aarch64.ed25519_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 compress_aligned_spec,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms ed25519_sign

/-- info: rind.aarch64.witness.edPublic witnesses rind.aarch64.ed25519_key_pair_public_key; outside facts: [] -/
#guard_msgs in
#check_witness ed25519_key_pair_public_key using witness.edPublic

/-- info: 'rind.aarch64.ed25519_key_pair_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ed25519_key_pair_public_key

/-- info: rind.aarch64.witness.edVerify witnesses rind.aarch64.ed25519_key_pair_verify; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness ed25519_key_pair_verify using witness.edVerify

/-- info: 'rind.aarch64.ed25519_key_pair_verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_neg_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms ed25519_key_pair_verify

/-- info: rind.aarch64.witness.ed25519Parse witnesses rind.aarch64.ed25519_public_key_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 low.aarch64.curve25519_avx_ifma.Curve25519AvxIfma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness ed25519_public_key_new using witness.ed25519Parse

/-- info: 'rind.aarch64.ed25519_public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_neg_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms ed25519_public_key_new

/-- info: rind.aarch64.witness.p256EcdsaGenerate witnesses rind.aarch64.p256_ecdsa_generate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p256_ecdsa_generate using witness.p256EcdsaGenerate

/-- info: 'rind.aarch64.p256_ecdsa_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmulbase_spec_generated,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_generate

/-- info: rind.aarch64.witness.p256EcdsaFromScalar witnesses rind.aarch64.p256_ecdsa_from_scalar_and_public_key; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p256_ecdsa_from_scalar_and_public_key using witness.p256EcdsaFromScalar

/-- info: 'rind.aarch64.p256_ecdsa_from_scalar_and_public_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmulbase_spec_generated,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_from_scalar_and_public_key

/-- info: rind.aarch64.witness.p256EcdsaLoad witnesses rind.aarch64.p256_ecdsa_from_pkcs8; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p256_ecdsa_from_pkcs8 using witness.p256EcdsaLoad

/-- info: 'rind.aarch64.p256_ecdsa_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmulbase_spec_generated,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_from_pkcs8

/-- info: rind.aarch64.witness.p256EcdsaLoad witnesses rind.aarch64.p256_ecdsa_from_sec1; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p256_ecdsa_from_sec1 using witness.p256EcdsaLoad

/-- info: 'rind.aarch64.p256_ecdsa_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmulbase_spec_generated,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_from_sec1

/-- info: rind.aarch64.witness.p256EcdsaSign witnesses rind.aarch64.p256_ecdsa_sign; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t),
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 16#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p256_ecdsa_sign using witness.p256EcdsaSign

/-- info: 'rind.aarch64.p256_ecdsa_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmulbase_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_sign

/-- info: rind.aarch64.witness.p256EcdsaPublic witnesses rind.aarch64.p256_ecdsa_key_pair_public_key; outside facts: [] -/
#guard_msgs in
#check_witness p256_ecdsa_key_pair_public_key using witness.p256EcdsaPublic

/-- info: 'rind.aarch64.p256_ecdsa_key_pair_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p256_ecdsa_key_pair_public_key

/-- info: rind.aarch64.witness.p256EcdsaVerify witnesses rind.aarch64.p256_ecdsa_key_pair_verify; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness p256_ecdsa_key_pair_verify using witness.p256EcdsaVerify

/-- info: 'rind.aarch64.p256_ecdsa_key_pair_verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 vg_p256_verify_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_key_pair_verify

/-- info: rind.aarch64.witness.p256EcdsaNew witnesses rind.aarch64.p256_ecdsa_public_key_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness p256_ecdsa_public_key_new using witness.p256EcdsaNew

/-- info: 'rind.aarch64.p256_ecdsa_public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 vg_p256_verify_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_public_key_new

/-- info: rind.witness.derToFixed witnesses rind.der.der_to_fixed_correct; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.der_to_fixed_correct using rind.witness.derToFixed

/-- info: 'rind.der.der_to_fixed_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.der_to_fixed_correct

/-- info: rind.witness.derDecodeSec1 witnesses rind.der.decodeSec1_der; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.decodeSec1_der using rind.witness.derDecodeSec1

/-- info: 'rind.der.decodeSec1_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.decodeSec1_der

/-- info: rind.witness.derDecodeSec1Pkcs8 witnesses rind.der.decodeSec1Pkcs8_der; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.decodeSec1Pkcs8_der using rind.witness.derDecodeSec1Pkcs8

/-- info: 'rind.der.decodeSec1Pkcs8_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.decodeSec1Pkcs8_der

/-- info: rind.witness.derPkcs1Components witnesses rind.der.pkcs1Components_der; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.pkcs1Components_der using rind.witness.derPkcs1Components

/-- info: 'rind.der.pkcs1Components_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.pkcs1Components_der

/-- info: rind.witness.derPrivate witnesses rind.der.privateComponents_der; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.privateComponents_der using rind.witness.derPrivate

/-- info: 'rind.der.privateComponents_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.privateComponents_der

/-- info: rind.witness.derPkcs8Private witnesses rind.der.pkcs8PrivateComponents_der; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.pkcs8PrivateComponents_der using rind.witness.derPkcs8Private

/-- info: 'rind.der.pkcs8PrivateComponents_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.pkcs8PrivateComponents_der

/-- info: rind.witness.derReadSpki witnesses rind.der.readSpki_der; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.readSpki_der using rind.witness.derReadSpki

/-- info: 'rind.der.readSpki_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.readSpki_der

/-- info: rind.aarch64.witness.p256EcdsaNewAsn1 witnesses rind.aarch64.p256_ecdsa_public_key_new_asn1; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness p256_ecdsa_public_key_new_asn1 using witness.p256EcdsaNewAsn1

/-- info: 'rind.aarch64.p256_ecdsa_public_key_new_asn1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 vg_p256_verify_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_public_key_new_asn1

/-- info: rind.aarch64.witness.p384EcdsaGenerate witnesses rind.aarch64.p384_ecdsa_generate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 48#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p384_ecdsa_generate using witness.p384EcdsaGenerate

/-- info: 'rind.aarch64.p384_ecdsa_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_generate

/-- info: rind.aarch64.witness.p384EcdsaFromScalar witnesses rind.aarch64.p384_ecdsa_from_scalar_and_public_key; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p384_ecdsa_from_scalar_and_public_key using witness.p384EcdsaFromScalar

/-- info: 'rind.aarch64.p384_ecdsa_from_scalar_and_public_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_from_scalar_and_public_key

/-- info: rind.aarch64.witness.p384EcdsaLoad witnesses rind.aarch64.p384_ecdsa_from_pkcs8; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p384_ecdsa_from_pkcs8 using witness.p384EcdsaLoad

/-- info: 'rind.aarch64.p384_ecdsa_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_from_pkcs8

/-- info: rind.aarch64.witness.p384EcdsaLoad witnesses rind.aarch64.p384_ecdsa_from_sec1; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p384_ecdsa_from_sec1 using witness.p384EcdsaLoad

/-- info: 'rind.aarch64.p384_ecdsa_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_from_sec1

/-- info: rind.aarch64.witness.p384EcdsaSign witnesses rind.aarch64.p384_ecdsa_sign; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 16#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p384_ecdsa_sign using witness.p384EcdsaSign

/-- info: 'rind.aarch64.p384_ecdsa_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_spec,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_sign

/-- info: rind.aarch64.witness.p384EcdsaPublic witnesses rind.aarch64.p384_ecdsa_key_pair_public_key; outside facts: [] -/
#guard_msgs in
#check_witness p384_ecdsa_key_pair_public_key using witness.p384EcdsaPublic

/-- info: 'rind.aarch64.p384_ecdsa_key_pair_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p384_ecdsa_key_pair_public_key

/-- info: rind.aarch64.witness.p384EcdsaVerify witnesses rind.aarch64.p384_ecdsa_key_pair_verify; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness p384_ecdsa_key_pair_verify using witness.p384EcdsaVerify

/-- info: 'rind.aarch64.p384_ecdsa_key_pair_verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_verify_spec,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_key_pair_verify

/-- info: rind.aarch64.witness.p384EcdsaNew witnesses rind.aarch64.p384_ecdsa_public_key_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness p384_ecdsa_public_key_new using witness.p384EcdsaNew

/-- info: 'rind.aarch64.p384_ecdsa_public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_verify_spec,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_public_key_new

/-- info: rind.aarch64.witness.p384EcdsaNewAsn1 witnesses rind.aarch64.p384_ecdsa_public_key_new_asn1; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness p384_ecdsa_public_key_new_asn1 using witness.p384EcdsaNewAsn1

/-- info: 'rind.aarch64.p384_ecdsa_public_key_new_asn1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_verify_spec,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_public_key_new_asn1

/-- info: rind.aarch64.witness.p521EcdsaGenerate witnesses rind.aarch64.p521_ecdsa_generate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 66#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p521_ecdsa_generate using witness.p521EcdsaGenerate

/-- info: 'rind.aarch64.p521_ecdsa_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_generate

/-- info: rind.aarch64.witness.p521EcdsaFromScalar witnesses rind.aarch64.p521_ecdsa_from_scalar_and_public_key; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p521_ecdsa_from_scalar_and_public_key using witness.p521EcdsaFromScalar

/-- info: 'rind.aarch64.p521_ecdsa_from_scalar_and_public_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_from_scalar_and_public_key

/-- info: rind.aarch64.witness.p521EcdsaLoad witnesses rind.aarch64.p521_ecdsa_from_pkcs8; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p521_ecdsa_from_pkcs8 using witness.p521EcdsaLoad

/-- info: 'rind.aarch64.p521_ecdsa_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_from_pkcs8

/-- info: rind.aarch64.witness.p521EcdsaLoad witnesses rind.aarch64.p521_ecdsa_from_sec1; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p521_ecdsa_from_sec1 using witness.p521EcdsaLoad

/-- info: 'rind.aarch64.p521_ecdsa_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_from_sec1

/-- info: rind.aarch64.witness.p521EcdsaSign witnesses rind.aarch64.p521_ecdsa_sign; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 16#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p521_ecdsa_sign using witness.p521EcdsaSign

/-- info: 'rind.aarch64.p521_ecdsa_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 compress_aligned_spec,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms p521_ecdsa_sign

/-- info: rind.aarch64.witness.p521EcdsaPublic witnesses rind.aarch64.p521_ecdsa_key_pair_public_key; outside facts: [] -/
#guard_msgs in
#check_witness p521_ecdsa_key_pair_public_key using witness.p521EcdsaPublic

/-- info: 'rind.aarch64.p521_ecdsa_key_pair_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p521_ecdsa_key_pair_public_key

/-- info: rind.aarch64.witness.p521EcdsaVerify witnesses rind.aarch64.p521_ecdsa_key_pair_verify; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness p521_ecdsa_key_pair_verify using witness.p521EcdsaVerify

/-- info: 'rind.aarch64.p521_ecdsa_key_pair_verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 compress_aligned_spec,
 p521_jadd_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms p521_ecdsa_key_pair_verify

/-- info: rind.aarch64.witness.p521EcdsaNew witnesses rind.aarch64.p521_ecdsa_public_key_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness p521_ecdsa_public_key_new using witness.p521EcdsaNew

/-- info: 'rind.aarch64.p521_ecdsa_public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 compress_aligned_spec,
 p521_jadd_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms p521_ecdsa_public_key_new

/-- info: rind.aarch64.witness.p521EcdsaNew witnesses rind.aarch64.p521_ecdsa_public_key_new_asn1; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness p521_ecdsa_public_key_new_asn1 using witness.p521EcdsaNew

/-- info: 'rind.aarch64.p521_ecdsa_public_key_new_asn1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 compress_aligned_spec,
 p521_jadd_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms p521_ecdsa_public_key_new_asn1

/-- info: rind.aarch64.witness.sha3Digest witnesses rind.aarch64.sha3_family_digest; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness sha3_family_digest using witness.sha3Digest

/-- info: 'rind.aarch64.sha3_family_digest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms sha3_family_digest

/-- info: rind.aarch64.witness.sha3Context witnesses rind.aarch64.sha3_family_context; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness sha3_family_context using witness.sha3Context

/-- info: 'rind.aarch64.sha3_family_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms sha3_family_context

/-- info: rind.witness.noArguments witnesses rind.aarch64.sha3Family_fips202; outside facts: [] -/
#guard_msgs in
#check_witness sha3Family_fips202 using rind.witness.noArguments

/-- info: 'rind.aarch64.sha3Family_fips202' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha3Family_fips202

/-- info: rind.aarch64.witness.spongeNew witnesses rind.aarch64.sponge_new_spec; outside facts: [] -/
#guard_msgs in
#check_witness sponge_new_spec using witness.spongeNew

/-- info: 'rind.aarch64.sponge_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sponge_new_spec

/-- info: rind.aarch64.witness.absorb witnesses rind.aarch64.sponge_absorb_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness sponge_absorb_spec using witness.absorb

/-- info: 'rind.aarch64.sponge_absorb_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms sponge_absorb_spec

/-- info: rind.aarch64.witness.spongeFinish witnesses rind.aarch64.sponge_finish_spec; outside facts: [] -/
#guard_msgs in
#check_witness sponge_finish_spec using witness.spongeFinish

/-- info: 'rind.aarch64.sponge_finish_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sponge_finish_spec

/-- info: rind.aarch64.witness.squeeze witnesses rind.aarch64.squeezing_squeeze_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness squeezing_squeeze_spec using witness.squeeze

/-- info: 'rind.aarch64.squeezing_squeeze_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms squeezing_squeeze_spec

/-- info: rind.aarch64.witness.shake128New witnesses rind.aarch64.shake128x4_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness shake128x4_new_spec using witness.shake128New

/-- info: 'rind.aarch64.shake128x4_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms shake128x4_new_spec

/-- info: rind.aarch64.witness.shake128Squeeze witnesses rind.aarch64.shake128x4_squeeze_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness shake128x4_squeeze_spec using witness.shake128Squeeze

/-- info: 'rind.aarch64.shake128x4_squeeze_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms shake128x4_squeeze_spec

/-- info: rind.aarch64.witness.shake256Batch witnesses rind.aarch64.shake256_batch_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness shake256_batch_spec using witness.shake256Batch

/-- info: 'rind.aarch64.shake256_batch_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms shake256_batch_spec

/-- info: rind.aarch64.witness.aesModeNew witnesses rind.aarch64.expand_key_mode_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)] -/
#guard_msgs in
#check_witness expand_key_mode_spec using witness.aesModeNew

/-- info: 'rind.aarch64.expand_key_mode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms expand_key_mode_spec

/-- info: rind.aarch64.witness.aesModeDecNew witnesses rind.aarch64.dec_key_new_mode_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)] -/
#guard_msgs in
#check_witness dec_key_new_mode_spec using witness.aesModeDecNew

/-- info: 'rind.aarch64.dec_key_new_mode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dec_key_new_mode_spec

/-- info: rind.aarch64.witness.aesCtr witnesses rind.aarch64.aes_ctr_apply_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)] -/
#guard_msgs in
#check_witness aes_ctr_apply_spec using witness.aesCtr

/-- info: 'rind.aarch64.aes_ctr_apply_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_ctr_apply_spec

/-- info: rind.aarch64.witness.aesCbcEncrypt witnesses rind.aarch64.aes_cbc_encrypt_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)] -/
#guard_msgs in
#check_witness aes_cbc_encrypt_spec using witness.aesCbcEncrypt

/-- info: 'rind.aarch64.aes_cbc_encrypt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_cbc_encrypt_spec

/-- info: rind.aarch64.witness.aesCbcDecrypt witnesses rind.aarch64.aes_cbc_decrypt_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)] -/
#guard_msgs in
#check_witness aes_cbc_decrypt_spec using witness.aesCbcDecrypt

/-- info: 'rind.aarch64.aes_cbc_decrypt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_cbc_decrypt_spec

/-- info: rind.aarch64.witness.kekNew witnesses rind.aarch64.kek_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)] -/
#guard_msgs in
#check_witness kek_new_spec using witness.kekNew

/-- info: 'rind.aarch64.kek_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kek_new_spec

/-- info: rind.aarch64.witness.kekWrap witnesses rind.aarch64.kek_wrap_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)] -/
#guard_msgs in
#check_witness kek_wrap_spec using witness.kekWrap

/-- info: 'rind.aarch64.kek_wrap_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kek_wrap_spec

/-- info: rind.aarch64.witness.kekUnwrap witnesses rind.aarch64.kek_unwrap_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw),
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness kek_unwrap_spec using witness.kekUnwrap

/-- info: 'rind.aarch64.kek_unwrap_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated] -/
#guard_msgs in
#print axioms kek_unwrap_spec

/-- info: rind.aarch64.witness.kekWrapPadded witnesses rind.aarch64.kek_wrap_padded_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)] -/
#guard_msgs in
#check_witness kek_wrap_padded_spec using witness.kekWrapPadded

/-- info: 'rind.aarch64.kek_wrap_padded_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kek_wrap_padded_spec

/-- info: rind.aarch64.witness.kekUnwrapPadded witnesses rind.aarch64.kek_unwrap_padded_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw),
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness kek_unwrap_padded_spec using witness.kekUnwrapPadded

/-- info: 'rind.aarch64.kek_unwrap_padded_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated] -/
#guard_msgs in
#print axioms kek_unwrap_padded_spec

/-- info: rind.aarch64.witness.kekWrapKey witnesses rind.aarch64.kek_wrap_key_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)] -/
#guard_msgs in
#check_witness kek_wrap_key_spec using witness.kekWrapKey

/-- info: 'rind.aarch64.kek_wrap_key_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kek_wrap_key_spec

/-- info: rind.aarch64.witness.kekUnwrapKey witnesses rind.aarch64.kek_unwrap_key_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw),
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness kek_unwrap_key_spec using witness.kekUnwrapKey

/-- info: 'rind.aarch64.kek_unwrap_key_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated] -/
#guard_msgs in
#print axioms kek_unwrap_key_spec

/-- info: rind.aarch64.witness.aesCtrNew witnesses rind.aarch64.aes_ctr_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)] -/
#guard_msgs in
#check_witness aes_ctr_new_spec using witness.aesCtrNew

/-- info: 'rind.aarch64.aes_ctr_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_ctr_new_spec

/-- info: rind.aarch64.witness.aesCtrApi witnesses rind.aarch64.aes_ctr_apply_keystream_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)] -/
#guard_msgs in
#check_witness aes_ctr_apply_keystream_spec using witness.aesCtrApi

/-- info: 'rind.aarch64.aes_ctr_apply_keystream_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_ctr_apply_keystream_spec

/-- info: rind.aarch64.witness.aesCbcNew witnesses rind.aarch64.aes_cbc_encrypting_key_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)] -/
#guard_msgs in
#check_witness aes_cbc_encrypting_key_new_spec using witness.aesCbcNew

/-- info: 'rind.aarch64.aes_cbc_encrypting_key_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_cbc_encrypting_key_new_spec

/-- info: rind.aarch64.witness.aesCbcDecNew witnesses rind.aarch64.aes_cbc_decrypting_key_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)] -/
#guard_msgs in
#check_witness aes_cbc_decrypting_key_new_spec using witness.aesCbcDecNew

/-- info: 'rind.aarch64.aes_cbc_decrypting_key_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_cbc_decrypting_key_new_spec

/-- info: rind.aarch64.witness.aesCbcEncryptBlocks witnesses rind.aarch64.aes_cbc_encrypt_blocks_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)] -/
#guard_msgs in
#check_witness aes_cbc_encrypt_blocks_spec using witness.aesCbcEncryptBlocks

/-- info: 'rind.aarch64.aes_cbc_encrypt_blocks_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_cbc_encrypt_blocks_spec

/-- info: rind.aarch64.witness.aesCbcDecryptBlocks witnesses rind.aarch64.aes_cbc_decrypt_blocks_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)] -/
#guard_msgs in
#check_witness aes_cbc_decrypt_blocks_spec using witness.aesCbcDecryptBlocks

/-- info: 'rind.aarch64.aes_cbc_decrypt_blocks_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_cbc_decrypt_blocks_spec

/-- info: rind.aarch64.witness.aesCbcEncryptVec witnesses rind.aarch64.aes_cbc_encrypt_vec_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)] -/
#guard_msgs in
#check_witness aes_cbc_encrypt_vec_spec using witness.aesCbcEncryptVec

/-- info: 'rind.aarch64.aes_cbc_encrypt_vec_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_cbc_encrypt_vec_spec

/-- info: rind.aarch64.witness.aesCbcDecryptApi witnesses rind.aarch64.aes_cbc_decrypting_key_decrypt_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)] -/
#guard_msgs in
#check_witness aes_cbc_decrypting_key_decrypt_spec using witness.aesCbcDecryptApi

/-- info: 'rind.aarch64.aes_cbc_decrypting_key_decrypt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_cbc_decrypting_key_decrypt_spec

/-- info: rind.aarch64.witness.assembly.d4_constant_time witnesses rind.aarch64.MlKemCompress.d4_constant_time; outside facts: [] -/
#guard_msgs in
#check_witness MlKemCompress.d4_constant_time using witness.assembly.d4_constant_time

/-- info: 'rind.aarch64.MlKemCompress.d4_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCompress.d4_constant_time

/-- info: rind.aarch64.witness.assembly.d5_constant_time witnesses rind.aarch64.MlKemCompress.d5_constant_time; outside facts: [] -/
#guard_msgs in
#check_witness MlKemCompress.d5_constant_time using witness.assembly.d5_constant_time

/-- info: 'rind.aarch64.MlKemCompress.d5_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCompress.d5_constant_time

/-- info: rind.aarch64.witness.assembly.d10_constant_time witnesses rind.aarch64.MlKemCompress.d10_constant_time; outside facts: [] -/
#guard_msgs in
#check_witness MlKemCompress.d10_constant_time using witness.assembly.d10_constant_time

/-- info: 'rind.aarch64.MlKemCompress.d10_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCompress.d10_constant_time

/-- info: rind.aarch64.witness.assembly.d11_constant_time witnesses rind.aarch64.MlKemCompress.d11_constant_time; outside facts: [] -/
#guard_msgs in
#check_witness MlKemCompress.d11_constant_time using witness.assembly.d11_constant_time

/-- info: 'rind.aarch64.MlKemCompress.d11_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCompress.d11_constant_time

/-- info: rind.aarch64.witness.mlkemDecompress witnesses rind.aarch64.MlKemCoding.decompress_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemCoding.decompress_spec using witness.mlkemDecompress

/-- info: 'rind.aarch64.MlKemCoding.decompress_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCoding.decompress_spec

/-- info: rind.aarch64.witness.bytes32 witnesses rind.aarch64.MlKemCoding.from_message_bits_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemCoding.from_message_bits_spec using witness.bytes32

/-- info: 'rind.aarch64.MlKemCoding.from_message_bits_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCoding.from_message_bits_spec

/-- info: rind.aarch64.witness.mlkemToMessage witnesses rind.aarch64.MlKemCoding.to_message_bits_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemCoding.to_message_bits_spec using witness.mlkemToMessage

/-- info: 'rind.aarch64.MlKemCoding.to_message_bits_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCoding.to_message_bits_spec

/-- info: rind.aarch64.witness.mlkemCbd2 witnesses rind.aarch64.MlKemCoding.sample_cbd2_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemCoding.sample_cbd2_spec using witness.mlkemCbd2

/-- info: 'rind.aarch64.MlKemCoding.sample_cbd2_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCoding.sample_cbd2_spec

/-- info: rind.aarch64.witness.mlkemCbd3 witnesses rind.aarch64.MlKemCoding.sample_cbd3_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemCoding.sample_cbd3_spec using witness.mlkemCbd3

/-- info: 'rind.aarch64.MlKemCoding.sample_cbd3_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCoding.sample_cbd3_spec

/-- info: rind.aarch64.witness.mlkemFromBytes witnesses rind.aarch64.MlKemGeneric.mlkem_frombytes_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemGeneric.mlkem_frombytes_spec using witness.mlkemFromBytes

/-- info: 'rind.aarch64.MlKemGeneric.mlkem_frombytes_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemGeneric.mlkem_frombytes_spec

/-- info: rind.aarch64.witness.mlkemDecrypt witnesses rind.aarch64.MlKemPke.kpke_decrypt_fips; outside facts: [] -/
#guard_msgs in
#check_witness MlKemPke.kpke_decrypt_fips using witness.mlkemDecrypt

/-- info: 'rind.aarch64.MlKemPke.kpke_decrypt_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated] -/
#guard_msgs in
#print axioms MlKemPke.kpke_decrypt_fips

/-- info: rind.aarch64.witness.mlkemSample witnesses rind.aarch64.MlKemCbd.sample_poly_cbd_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemCbd.sample_poly_cbd_spec using witness.mlkemSample

/-- info: 'rind.aarch64.MlKemCbd.sample_poly_cbd_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemCbd.sample_poly_cbd_spec

/-- info: rind.aarch64.witness.mlkemEncrypt witnesses rind.aarch64.MlKemEncrypt.kpke_encrypt_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t,
         low.aarch64.cpu.HaveSha3.check =
           Aeneas.Std.Result.ok t]; additional axioms: [rind.aarch64.mlkem_rej_uniform_vartime_generated] -/
#guard_msgs in
#check_witness MlKemEncrypt.kpke_encrypt_fips using witness.mlkemEncrypt with [mlkem_rej_uniform_vartime_generated]

/-- info: 'rind.aarch64.MlKemEncrypt.kpke_encrypt_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemEncrypt.kpke_encrypt_fips

/-- info: rind.aarch64.witness.mlkemDecoded witnesses rind.aarch64.MlKemSample.decoded_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemSample.decoded_new_spec using witness.mlkemDecoded

/-- info: 'rind.aarch64.MlKemSample.decoded_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemSample.decoded_new_spec

/-- info: rind.aarch64.witness.mlkemKpkeKeygen witnesses rind.aarch64.MlKemKeygen.kpke_keygen_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemKeygen.kpke_keygen_fips using witness.mlkemKpkeKeygen

/-- info: 'rind.aarch64.MlKemKeygen.kpke_keygen_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 mlkem_tobytes_generated,
 mlkem_tomont_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemKeygen.kpke_keygen_fips

/-- info: rind.aarch64.witness.mlkemEncapsRind witnesses rind.aarch64.MlKemKem.encaps_rind_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t,
         low.aarch64.cpu.HaveSha3.check =
           Aeneas.Std.Result.ok t]; additional axioms: [rind.aarch64.mlkem_rej_uniform_vartime_generated] -/
#guard_msgs in
#check_witness MlKemKem.encaps_rind_fips using witness.mlkemEncapsRind with [mlkem_rej_uniform_vartime_generated]

/-- info: 'rind.aarch64.MlKemKem.encaps_rind_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemKem.encaps_rind_fips

/-- info: rind.aarch64.witness.mlkemDecapsRind witnesses rind.aarch64.MlKemKem.decaps_rind_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t,
         low.aarch64.cpu.HaveSha3.check =
           Aeneas.Std.Result.ok t]; additional axioms: [rind.aarch64.mlkem_rej_uniform_vartime_generated] -/
#guard_msgs in
#check_witness MlKemKem.decaps_rind_fips using witness.mlkemDecapsRind with [mlkem_rej_uniform_vartime_generated]

/-- info: 'rind.aarch64.MlKemKem.decaps_rind_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemKem.decaps_rind_fips

/-- info: rind.aarch64.witness.mlkemDecaps witnesses rind.aarch64.MlKemKem.decaps_mitigated_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t,
         low.aarch64.cpu.HaveSha3.check =
           Aeneas.Std.Result.ok t]; additional axioms: [rind.aarch64.mlkem_rej_uniform_vartime_generated] -/
#guard_msgs in
#check_witness MlKemKem.decaps_mitigated_fips using witness.mlkemDecaps with [mlkem_rej_uniform_vartime_generated]

/-- info: 'rind.aarch64.MlKemKem.decaps_mitigated_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemKem.decaps_mitigated_fips

/-- info: rind.aarch64.witness.mlkemEncap witnesses rind.aarch64.MlKemKem.encaps_mitigated_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemKem.encaps_mitigated_fips using witness.mlkemEncap

/-- info: 'rind.aarch64.MlKemKem.encaps_mitigated_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_encaps_spec] -/
#guard_msgs in
#print axioms MlKemKem.encaps_mitigated_fips

/-- info: rind.aarch64.witness.mlkemParse witnesses rind.aarch64.MlKemKem.parse_mitigated_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemKem.parse_mitigated_fips using witness.mlkemParse

/-- info: 'rind.aarch64.MlKemKem.parse_mitigated_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 mlkem_tobytes_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_check_ek_spec] -/
#guard_msgs in
#print axioms MlKemKem.parse_mitigated_fips

/-- info: rind.aarch64.witness.mlkemDecapLoad witnesses rind.aarch64.MlKemDecapKey.from_bytes_mitigated_fips; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemDecapKey.from_bytes_mitigated_fips using witness.mlkemDecapLoad

/-- info: 'rind.aarch64.MlKemDecapKey.from_bytes_mitigated_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemDecapKey.from_bytes_mitigated_fips

/-- info: rind.aarch64.witness.mlkemDecapParse witnesses rind.aarch64.MlKemDecapKey.parse_mitigated_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemDecapKey.parse_mitigated_fips using witness.mlkemDecapParse

/-- info: 'rind.aarch64.MlKemDecapKey.parse_mitigated_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 mlkem_tobytes_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemDecapKey.parse_mitigated_fips

/-- info: rind.aarch64.witness.mlkemKeygen witnesses rind.aarch64.MlKemDecapKey.keygen_mitigated_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemDecapKey.keygen_mitigated_fips using witness.mlkemKeygen

/-- info: 'rind.aarch64.MlKemDecapKey.keygen_mitigated_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 mlkem_tobytes_generated,
 mlkem_tomont_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemDecapKey.keygen_mitigated_fips

/-- info: rind.aarch64.witness.kem.undecoded witnesses rind.aarch64.MlKemDecapKey.decaps_undecoded_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemDecapKey.decaps_undecoded_fips using witness.kem.undecoded

/-- info: 'rind.aarch64.MlKemDecapKey.decaps_undecoded_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemDecapKey.decaps_undecoded_fips

/-- info: rind.aarch64.witness.mlkemDecapsParsed witnesses rind.aarch64.MlKemDecapKey.decaps_parsed_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemDecapKey.decaps_parsed_fips using witness.mlkemDecapsParsed

/-- info: 'rind.aarch64.MlKemDecapKey.decaps_parsed_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemDecapKey.decaps_parsed_fips

/-- info: rind.aarch64.witness.kem.encode witnesses rind.aarch64.MlKemDecapKey.encode_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemDecapKey.encode_spec using witness.kem.encode

/-- info: 'rind.aarch64.MlKemDecapKey.encode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemDecapKey.encode_spec

/-- info: rind.aarch64.witness.kem.fromSeed witnesses rind.aarch64.MlKemApi.from_seed_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemApi.from_seed_fips using witness.kem.fromSeed

/-- info: 'rind.aarch64.MlKemApi.from_seed_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 mlkem_tobytes_generated,
 mlkem_tomont_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemApi.from_seed_fips

/-- info: rind.aarch64.witness.kem.generate witnesses rind.aarch64.MlKemApi.generate_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 64#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlKemApi.generate_fips using witness.kem.generate

/-- info: 'rind.aarch64.MlKemApi.generate_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 mlkem_tobytes_generated,
 mlkem_tomont_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemApi.generate_fips

/-- info: rind.aarch64.witness.kem.decapsulate witnesses rind.aarch64.MlKemApi.decapsulate_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemApi.decapsulate_fips using witness.kem.decapsulate

/-- info: 'rind.aarch64.MlKemApi.decapsulate_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemApi.decapsulate_fips

/-- info: rind.aarch64.witness.kem.newKey witnesses rind.aarch64.MlKemApi.new_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemApi.new_fips using witness.kem.newKey

/-- info: 'rind.aarch64.MlKemApi.new_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 mlkem_tobytes_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemApi.new_fips

/-- info: rind.aarch64.witness.kem.newKey witnesses rind.aarch64.MlKemApi.encapsulation_key_new_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemApi.encapsulation_key_new_fips using witness.kem.newKey

/-- info: 'rind.aarch64.MlKemApi.encapsulation_key_new_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 mlkem_tobytes_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_check_ek_spec] -/
#guard_msgs in
#print axioms MlKemApi.encapsulation_key_new_fips

/-- info: rind.aarch64.witness.kem.encapsulate witnesses rind.aarch64.MlKemApi.encapsulate_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlKemApi.encapsulate_fips using witness.kem.encapsulate

/-- info: 'rind.aarch64.MlKemApi.encapsulate_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_encaps_spec] -/
#guard_msgs in
#print axioms MlKemApi.encapsulate_fips

/-- info: rind.aarch64.witness.kem.message witnesses rind.aarch64.MlKemApi.message_encapsulate_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemApi.message_encapsulate_fips using witness.kem.message

/-- info: 'rind.aarch64.MlKemApi.message_encapsulate_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_encaps_spec] -/
#guard_msgs in
#print axioms MlKemApi.message_encapsulate_fips

/-- info: rind.aarch64.witness.mlkemToBytes witnesses rind.aarch64.MlKemPoly.to_bytes_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemPoly.to_bytes_spec using witness.mlkemToBytes

/-- info: 'rind.aarch64.MlKemPoly.to_bytes_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_tobytes_generated] -/
#guard_msgs in
#print axioms MlKemPoly.to_bytes_spec

/-- info: rind.aarch64.witness.mlkemInverseNtt witnesses rind.aarch64.MlKemPoly.inverse_ntt_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemPoly.inverse_ntt_spec using witness.mlkemInverseNtt

/-- info: 'rind.aarch64.MlKemPoly.inverse_ntt_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_intt_generated] -/
#guard_msgs in
#print axioms MlKemPoly.inverse_ntt_spec

/-- info: rind.aarch64.witness.mlkemReduce witnesses rind.aarch64.MlKemPoly.reduce_in_place_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemPoly.reduce_in_place_spec using witness.mlkemReduce

/-- info: 'rind.aarch64.MlKemPoly.reduce_in_place_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_reduce_generated] -/
#guard_msgs in
#print axioms MlKemPoly.reduce_in_place_spec

/-- info: rind.aarch64.witness.mlkemAdd witnesses rind.aarch64.MlKemPoly.add1_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemPoly.add1_spec using witness.mlkemAdd

/-- info: 'rind.aarch64.MlKemPoly.add1_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemPoly.add1_spec

/-- info: rind.aarch64.witness.mlkemToMont witnesses rind.aarch64.MlKemRoutines.mlkem_tomont_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_tomont_spec using witness.mlkemToMont

/-- info: 'rind.aarch64.MlKemRoutines.mlkem_tomont_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_tomont_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_tomont_spec

/-- info: rind.aarch64.witness.mlkemCompress10 witnesses rind.aarch64.MlKemRoutines.mlkem_compress_d10_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_compress_d10_spec using witness.mlkemCompress10

/-- info: 'rind.aarch64.MlKemRoutines.mlkem_compress_d10_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_compress_d10_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_compress_d10_spec

/-- info: rind.aarch64.witness.mlkemCompress4 witnesses rind.aarch64.MlKemRoutines.mlkem_compress_d4_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_compress_d4_spec using witness.mlkemCompress4

/-- info: 'rind.aarch64.MlKemRoutines.mlkem_compress_d4_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_compress_d4_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_compress_d4_spec

/-- info: rind.aarch64.witness.ghashTable witnesses rind.aarch64.pmull.ghash_table_new_spec; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness pmull.ghash_table_new_spec using witness.ghashTable

/-- info: 'rind.aarch64.pmull.ghash_table_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pmull.ghash_table_new_spec

/-- info: rind.aarch64.witness.ghashAdd witnesses rind.aarch64.pmull.ghash_add_spec; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness pmull.ghash_add_spec using witness.ghashAdd

/-- info: 'rind.aarch64.pmull.ghash_add_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pmull.ghash_add_spec

/-- info: rind.aarch64.witness.gcmCounterBlock witnesses rind.aarch64.counter_block_eq; outside facts: [] -/
#guard_msgs in
#check_witness counter_block_eq using witness.gcmCounterBlock

/-- info: 'rind.aarch64.counter_block_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms counter_block_eq

/-- info: rind.aarch64.witness.initialCounter witnesses rind.aarch64.initial_counter_spec; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness initial_counter_spec using witness.initialCounter

/-- info: 'rind.aarch64.initial_counter_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms initial_counter_spec

/-- info: rind.aarch64.witness.taggedFromShort witnesses rind.aarch64.tagged_from_short_spec; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness tagged_from_short_spec using witness.taggedFromShort

/-- info: 'rind.aarch64.tagged_from_short_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tagged_from_short_spec

/-- info: rind.aarch64.witness.taggedSealShort witnesses rind.aarch64.tagged_seal_short_spec; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness tagged_seal_short_spec using witness.taggedSealShort

/-- info: 'rind.aarch64.tagged_seal_short_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tagged_seal_short_spec

/-- info: rind.aarch64.witness.taggedOpenShort witnesses rind.aarch64.tagged_open_short_spec; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness tagged_open_short_spec using witness.taggedOpenShort

/-- info: 'rind.aarch64.tagged_open_short_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tagged_open_short_spec

/-- info: rind.aarch64.witness.taggedFrom witnesses rind.aarch64.long.tagged_from_spec; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness long.tagged_from_spec using witness.taggedFrom

/-- info: 'rind.aarch64.long.tagged_from_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes128_gcm_dec_alt_spec_generated,
 aes128_gcm_dec_spec_generated,
 aes128_gcm_enc_alt_spec_generated,
 aes128_gcm_enc_spec_generated,
 aes256_gcm_dec_alt_spec_generated,
 aes256_gcm_dec_spec_generated,
 aes256_gcm_enc_alt_spec_generated,
 aes256_gcm_enc_spec_generated,
 aesv8_gcm_8x_dec_192_spec,
 aesv8_gcm_8x_enc_192_spec] -/
#guard_msgs in
#print axioms long.tagged_from_spec

/-- info: rind.aarch64.witness.taggedSeal witnesses rind.aarch64.long.tagged_seal_spec; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness long.tagged_seal_spec using witness.taggedSeal

/-- info: 'rind.aarch64.long.tagged_seal_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes128_gcm_dec_alt_spec_generated,
 aes128_gcm_dec_spec_generated,
 aes128_gcm_enc_alt_spec_generated,
 aes128_gcm_enc_spec_generated,
 aes256_gcm_dec_alt_spec_generated,
 aes256_gcm_dec_spec_generated,
 aes256_gcm_enc_alt_spec_generated,
 aes256_gcm_enc_spec_generated,
 aesv8_gcm_8x_dec_192_spec,
 aesv8_gcm_8x_enc_192_spec] -/
#guard_msgs in
#print axioms long.tagged_seal_spec

/-- info: rind.aarch64.witness.taggedSeal witnesses rind.aarch64.long.tagged_open_spec; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness long.tagged_open_spec using witness.taggedSeal

/-- info: 'rind.aarch64.long.tagged_open_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes128_gcm_dec_alt_spec_generated,
 aes128_gcm_dec_spec_generated,
 aes128_gcm_enc_alt_spec_generated,
 aes128_gcm_enc_spec_generated,
 aes256_gcm_dec_alt_spec_generated,
 aes256_gcm_dec_spec_generated,
 aes256_gcm_enc_alt_spec_generated,
 aes256_gcm_enc_spec_generated,
 aesv8_gcm_8x_dec_192_spec,
 aesv8_gcm_8x_enc_192_spec] -/
#guard_msgs in
#print axioms long.tagged_open_spec

/-- info: rind.aarch64.witness.composedGcm witnesses rind.aarch64.composed.composed_spec; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness composed.composed_spec using witness.composedGcm

/-- info: 'rind.aarch64.composed.composed_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms composed.composed_spec

/-- info: rind.aarch64.witness.aesGcmNew witnesses rind.aarch64.aes_gcm_new; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness aes_gcm_new using witness.aesGcmNew

/-- info: 'rind.aarch64.aes_gcm_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_gcm_new

/-- info: rind.aarch64.witness.aesGcmSeal witnesses rind.aarch64.aes_gcm_seal; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness aes_gcm_seal using witness.aesGcmSeal

/-- info: 'rind.aarch64.aes_gcm_seal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes128_gcm_dec_alt_spec_generated,
 aes128_gcm_dec_spec_generated,
 aes128_gcm_enc_alt_spec_generated,
 aes128_gcm_enc_spec_generated,
 aes256_gcm_dec_alt_spec_generated,
 aes256_gcm_dec_spec_generated,
 aes256_gcm_enc_alt_spec_generated,
 aes256_gcm_enc_spec_generated,
 aesv8_gcm_8x_dec_192_spec,
 aesv8_gcm_8x_enc_192_spec,
 vg_aes_gcm_seal_with_powers_aes_spec,
 vg_aes_gcm_store_powers_aes_spec] -/
#guard_msgs in
#print axioms aes_gcm_seal

/-- info: rind.aarch64.witness.aesGcmAppend witnesses rind.aarch64.aes_gcm_seal_append_tag; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness aes_gcm_seal_append_tag using witness.aesGcmAppend

/-- info: 'rind.aarch64.aes_gcm_seal_append_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes128_gcm_dec_alt_spec_generated,
 aes128_gcm_dec_spec_generated,
 aes128_gcm_enc_alt_spec_generated,
 aes128_gcm_enc_spec_generated,
 aes256_gcm_dec_alt_spec_generated,
 aes256_gcm_dec_spec_generated,
 aes256_gcm_enc_alt_spec_generated,
 aes256_gcm_enc_spec_generated,
 aesv8_gcm_8x_dec_192_spec,
 aesv8_gcm_8x_enc_192_spec,
 vg_aes_gcm_seal_with_powers_aes_spec,
 vg_aes_gcm_store_powers_aes_spec] -/
#guard_msgs in
#print axioms aes_gcm_seal_append_tag

/-- info: rind.aarch64.witness.aesGcmSealVec witnesses rind.aarch64.aes_gcm_seal_append_tag_vec; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness aes_gcm_seal_append_tag_vec using witness.aesGcmSealVec

/-- info: 'rind.aarch64.aes_gcm_seal_append_tag_vec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes128_gcm_dec_alt_spec_generated,
 aes128_gcm_dec_spec_generated,
 aes128_gcm_enc_alt_spec_generated,
 aes128_gcm_enc_spec_generated,
 aes256_gcm_dec_alt_spec_generated,
 aes256_gcm_dec_spec_generated,
 aes256_gcm_enc_alt_spec_generated,
 aes256_gcm_enc_spec_generated,
 aesv8_gcm_8x_dec_192_spec,
 aesv8_gcm_8x_enc_192_spec,
 vg_aes_gcm_seal_with_powers_aes_spec,
 vg_aes_gcm_store_powers_aes_spec] -/
#guard_msgs in
#print axioms aes_gcm_seal_append_tag_vec

/-- info: rind.aarch64.witness.aesGcmOpenTag witnesses rind.aarch64.aes_gcm_open_separate_tag; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness aes_gcm_open_separate_tag using witness.aesGcmOpenTag

/-- info: 'rind.aarch64.aes_gcm_open_separate_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes128_gcm_dec_alt_spec_generated,
 aes128_gcm_dec_spec_generated,
 aes128_gcm_enc_alt_spec_generated,
 aes128_gcm_enc_spec_generated,
 aes256_gcm_dec_alt_spec_generated,
 aes256_gcm_dec_spec_generated,
 aes256_gcm_enc_alt_spec_generated,
 aes256_gcm_enc_spec_generated,
 aesv8_gcm_8x_dec_192_spec,
 aesv8_gcm_8x_enc_192_spec,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 vg_aes_gcm_open_with_powers_aes_spec,
 vg_aes_gcm_store_powers_aes_spec] -/
#guard_msgs in
#print axioms aes_gcm_open_separate_tag

/-- info: rind.aarch64.witness.aesGcmOpen witnesses rind.aarch64.aes_gcm_open; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness aes_gcm_open using witness.aesGcmOpen

/-- info: 'rind.aarch64.aes_gcm_open' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes128_gcm_dec_alt_spec_generated,
 aes128_gcm_dec_spec_generated,
 aes128_gcm_enc_alt_spec_generated,
 aes128_gcm_enc_spec_generated,
 aes256_gcm_dec_alt_spec_generated,
 aes256_gcm_dec_spec_generated,
 aes256_gcm_enc_alt_spec_generated,
 aes256_gcm_enc_spec_generated,
 aesv8_gcm_8x_dec_192_spec,
 aesv8_gcm_8x_enc_192_spec,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 vg_aes_gcm_open_with_powers_aes_spec,
 vg_aes_gcm_store_powers_aes_spec] -/
#guard_msgs in
#print axioms aes_gcm_open

/-- info: rind.aarch64.witness.gcmNew witnesses rind.aarch64.gcm_key_new; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness gcm_key_new using witness.gcmNew

/-- info: 'rind.aarch64.gcm_key_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gcm_key_new

/-- info: rind.aarch64.witness.gcmSeal witnesses rind.aarch64.gcm_key_seal; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness gcm_key_seal using witness.gcmSeal

/-- info: 'rind.aarch64.gcm_key_seal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes128_gcm_dec_alt_spec_generated,
 aes128_gcm_dec_spec_generated,
 aes128_gcm_enc_alt_spec_generated,
 aes128_gcm_enc_spec_generated,
 aes256_gcm_dec_alt_spec_generated,
 aes256_gcm_dec_spec_generated,
 aes256_gcm_enc_alt_spec_generated,
 aes256_gcm_enc_spec_generated,
 aesv8_gcm_8x_dec_192_spec,
 aesv8_gcm_8x_enc_192_spec,
 vg_aes_gcm_seal_with_powers_aes_spec,
 vg_aes_gcm_store_powers_aes_spec] -/
#guard_msgs in
#print axioms gcm_key_seal

/-- info: rind.aarch64.witness.gcmAppend witnesses rind.aarch64.gcm_key_seal_append_tag; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness gcm_key_seal_append_tag using witness.gcmAppend

/-- info: 'rind.aarch64.gcm_key_seal_append_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes128_gcm_dec_alt_spec_generated,
 aes128_gcm_dec_spec_generated,
 aes128_gcm_enc_alt_spec_generated,
 aes128_gcm_enc_spec_generated,
 aes256_gcm_dec_alt_spec_generated,
 aes256_gcm_dec_spec_generated,
 aes256_gcm_enc_alt_spec_generated,
 aes256_gcm_enc_spec_generated,
 aesv8_gcm_8x_dec_192_spec,
 aesv8_gcm_8x_enc_192_spec,
 vg_aes_gcm_seal_with_powers_aes_spec,
 vg_aes_gcm_store_powers_aes_spec] -/
#guard_msgs in
#print axioms gcm_key_seal_append_tag

/-- info: rind.aarch64.witness.gcmOpenTag witnesses rind.aarch64.gcm_key_open_separate_tag; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness gcm_key_open_separate_tag using witness.gcmOpenTag

/-- info: 'rind.aarch64.gcm_key_open_separate_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes128_gcm_dec_alt_spec_generated,
 aes128_gcm_dec_spec_generated,
 aes128_gcm_enc_alt_spec_generated,
 aes128_gcm_enc_spec_generated,
 aes256_gcm_dec_alt_spec_generated,
 aes256_gcm_dec_spec_generated,
 aes256_gcm_enc_alt_spec_generated,
 aes256_gcm_enc_spec_generated,
 aesv8_gcm_8x_dec_192_spec,
 aesv8_gcm_8x_enc_192_spec,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 vg_aes_gcm_open_with_powers_aes_spec,
 vg_aes_gcm_store_powers_aes_spec] -/
#guard_msgs in
#print axioms gcm_key_open_separate_tag

/-- info: rind.aarch64.witness.gcmOpen witnesses rind.aarch64.gcm_key_open; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness gcm_key_open using witness.gcmOpen

/-- info: 'rind.aarch64.gcm_key_open' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes128_gcm_dec_alt_spec_generated,
 aes128_gcm_dec_spec_generated,
 aes128_gcm_enc_alt_spec_generated,
 aes128_gcm_enc_spec_generated,
 aes256_gcm_dec_alt_spec_generated,
 aes256_gcm_dec_spec_generated,
 aes256_gcm_enc_alt_spec_generated,
 aes256_gcm_enc_spec_generated,
 aesv8_gcm_8x_dec_192_spec,
 aesv8_gcm_8x_enc_192_spec,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 vg_aes_gcm_open_with_powers_aes_spec,
 vg_aes_gcm_store_powers_aes_spec] -/
#guard_msgs in
#print axioms gcm_key_open

/-- info: rind.aarch64.witness.sealSve2 witnesses rind.aarch64.chacha20_poly1305_seal_sve2_spec; outside facts: [∃ t,
   symmetric.low.aarch64.cpu.HaveSve2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness chacha20_poly1305_seal_sve2_spec using witness.sealSve2

/-- info: 'rind.aarch64.chacha20_poly1305_seal_sve2_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_chacha20_poly1305_seal_sve2_spec] -/
#guard_msgs in
#print axioms chacha20_poly1305_seal_sve2_spec

/-- info: rind.aarch64.witness.openSve2 witnesses rind.aarch64.chacha20_poly1305_open_sve2_spec; outside facts: [∃ t,
   symmetric.low.aarch64.cpu.HaveSve2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness chacha20_poly1305_open_sve2_spec using witness.openSve2

/-- info: 'rind.aarch64.chacha20_poly1305_open_sve2_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_chacha20_poly1305_open_sve2_spec] -/
#guard_msgs in
#print axioms chacha20_poly1305_open_sve2_spec

/-- info: rind.aarch64.witness.sealNeon witnesses rind.aarch64.chacha20_poly1305_seal_neon_spec; outside facts: [symmetric.low.aarch64.cpu.HaveSve2.check =
   Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness chacha20_poly1305_seal_neon_spec using witness.sealNeon

/-- info: 'rind.aarch64.chacha20_poly1305_seal_neon_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_chacha20_poly1305_seal_neon_spec] -/
#guard_msgs in
#print axioms chacha20_poly1305_seal_neon_spec

/-- info: rind.aarch64.witness.openNeon witnesses rind.aarch64.chacha20_poly1305_open_neon_spec; outside facts: [symmetric.low.aarch64.cpu.HaveSve2.check =
   Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness chacha20_poly1305_open_neon_spec using witness.openNeon

/-- info: 'rind.aarch64.chacha20_poly1305_open_neon_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_chacha20_poly1305_open_neon_spec] -/
#guard_msgs in
#print axioms chacha20_poly1305_open_neon_spec

/-- info: rind.aarch64.witness.sealAwsLc witnesses rind.aarch64.chacha20_poly1305_seal_aws_lc_spec; outside facts: [symmetric.low.aarch64.cpu.HaveSve2.check =
   Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness chacha20_poly1305_seal_aws_lc_spec using witness.sealAwsLc

/-- info: 'rind.aarch64.chacha20_poly1305_seal_aws_lc_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 seal_aws_lc_spec] -/
#guard_msgs in
#print axioms chacha20_poly1305_seal_aws_lc_spec

/-- info: rind.aarch64.witness.openAwsLc witnesses rind.aarch64.chacha20_poly1305_open_aws_lc_spec; outside facts: [low.entry.Entry.assert_held =
   Aeneas.Std.Result.ok (),
 symmetric.low.aarch64.cpu.HaveSve2.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness chacha20_poly1305_open_aws_lc_spec using witness.openAwsLc

/-- info: 'rind.aarch64.chacha20_poly1305_open_aws_lc_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 open_aws_lc_spec] -/
#guard_msgs in
#print axioms chacha20_poly1305_open_aws_lc_spec

/-- info: rind.aarch64.witness.sealsDispatch witnesses rind.aarch64.seals; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, symmetric.low.aarch64.cpu.HaveSve2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness seals using witness.sealsDispatch

/-- info: 'rind.aarch64.seals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 seal_aws_lc_spec,
 vg_chacha20_poly1305_seal_neon_spec,
 vg_chacha20_poly1305_seal_sve2_spec] -/
#guard_msgs in
#print axioms seals

/-- info: rind.aarch64.witness.opensDispatch witnesses rind.aarch64.opens; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, symmetric.low.aarch64.cpu.HaveSve2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness opens using witness.opensDispatch

/-- info: 'rind.aarch64.opens' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 open_aws_lc_spec,
 vg_chacha20_poly1305_open_neon_spec,
 vg_chacha20_poly1305_open_sve2_spec] -/
#guard_msgs in
#print axioms opens

/-- info: rind.aarch64.witness.chachaKey witnesses rind.aarch64.chacha20_poly1305_new; outside facts: [] -/
#guard_msgs in
#check_witness chacha20_poly1305_new using witness.chachaKey

/-- info: 'rind.aarch64.chacha20_poly1305_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_new

/-- info: rind.aarch64.witness.chachaSeal witnesses rind.aarch64.chacha20_poly1305_seal; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     symmetric.low.aarch64.cpu.HaveSve2.check =
       Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.aarch64.vg_chacha20_poly1305_seal_sve2_spec] -/
#guard_msgs in
#check_witness chacha20_poly1305_seal using witness.chachaSeal
  with [vg_chacha20_poly1305_seal_sve2_spec]

/-- info: 'rind.aarch64.chacha20_poly1305_seal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_seal

/-- info: rind.aarch64.witness.chachaSealAppendTag witnesses rind.aarch64.chacha20_poly1305_seal_append_tag; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     symmetric.low.aarch64.cpu.HaveSve2.check =
       Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.aarch64.vg_chacha20_poly1305_seal_sve2_spec] -/
#guard_msgs in
#check_witness chacha20_poly1305_seal_append_tag using witness.chachaSealAppendTag
  with [vg_chacha20_poly1305_seal_sve2_spec]

/-- info: 'rind.aarch64.chacha20_poly1305_seal_append_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_seal_append_tag

/-- info: rind.aarch64.witness.chachaSealVec witnesses rind.aarch64.chacha20_poly1305_seal_append_tag_vec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     symmetric.low.aarch64.cpu.HaveSve2.check =
       Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.aarch64.vg_chacha20_poly1305_seal_sve2_spec] -/
#guard_msgs in
#check_witness chacha20_poly1305_seal_append_tag_vec using witness.chachaSealVec
  with [vg_chacha20_poly1305_seal_sve2_spec]

/-- info: 'rind.aarch64.chacha20_poly1305_seal_append_tag_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_seal_append_tag_vec

/-- info: rind.aarch64.witness.chachaOpenTag witnesses rind.aarch64.chacha20_poly1305_open_separate_tag; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     symmetric.low.aarch64.cpu.HaveSve2.check =
       Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.aarch64.vg_chacha20_poly1305_open_sve2_spec] -/
#guard_msgs in
#check_witness chacha20_poly1305_open_separate_tag using witness.chachaOpenTag
  with [vg_chacha20_poly1305_open_sve2_spec]

/-- info: 'rind.aarch64.chacha20_poly1305_open_separate_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_open_separate_tag

/-- info: rind.aarch64.witness.chachaOpen witnesses rind.aarch64.chacha20_poly1305_open; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     symmetric.low.aarch64.cpu.HaveSve2.check =
       Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.aarch64.vg_chacha20_poly1305_open_sve2_spec] -/
#guard_msgs in
#check_witness chacha20_poly1305_open using witness.chachaOpen
  with [vg_chacha20_poly1305_open_sve2_spec]

/-- info: 'rind.aarch64.chacha20_poly1305_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_open

/-- info: rind.aarch64.witness.bytes32 witnesses rind.aarch64.randomized_nonce_key_new; outside facts: [] -/
#guard_msgs in
#check_witness randomized_nonce_key_new using witness.bytes32

/-- info: 'rind.aarch64.randomized_nonce_key_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms randomized_nonce_key_new

open Aeneas Aeneas.Std Result rind.aarch64.symmetric in
theorem rind.aarch64.witness.randomNonceSeal
    (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hc : ∃ t, low.aarch64.cpu.HaveSve2.check = ok (some t)) (hf : getrandom.Returns 24#usize) :
    hypotheses_of% randomized_nonce_key_seal_append_tag_vec := by
  obtain ⟨t, ht⟩ := hc
  have h : Seals 0 := witness.sealsZero ⟨he, t, ht⟩
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  have room : 16 ≤ Usize.max := by
    rcases Usize.bounds_eq with w | w <;> simp [w, U32.max_eq, U64.max_eq]
  exact ⟨⟨⟨Array.repeat 32#usize 0#u8⟩⟩, witness.emptyBytes, ⟨witness.emptyBytes⟩, h,
    room, r, out, hr, trivial⟩

/-- info: rind.aarch64.witness.randomNonceSeal witnesses rind.aarch64.randomized_nonce_key_seal_append_tag_vec; outside facts: [∃
   e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ t, symmetric.low.aarch64.cpu.HaveSve2.check = Aeneas.Std.Result.ok (some t),
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 24#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok p]; additional axioms: [rind.aarch64.vg_chacha20_poly1305_seal_sve2_spec] -/
#guard_msgs in
#check_witness randomized_nonce_key_seal_append_tag_vec using witness.randomNonceSeal
  with [vg_chacha20_poly1305_seal_sve2_spec]

/-- info: 'rind.aarch64.randomized_nonce_key_seal_append_tag_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms randomized_nonce_key_seal_append_tag_vec

/-- info: rind.aarch64.witness.randomNonceOpen witnesses rind.aarch64.randomized_nonce_key_open; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     symmetric.low.aarch64.cpu.HaveSve2.check =
       Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.aarch64.vg_chacha20_poly1305_open_sve2_spec] -/
#guard_msgs in
#check_witness randomized_nonce_key_open using witness.randomNonceOpen
  with [vg_chacha20_poly1305_open_sve2_spec]

/-- info: 'rind.aarch64.randomized_nonce_key_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms randomized_nonce_key_open

/-- info: rind.aarch64.witness.chachaCipher witnesses rind.aarch64.chacha20_apply_keystream; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ s, symmetric.low.aarch64.chacha20.VgState.uninit = Aeneas.Std.Result.ok s) ∧
     ∃ s, symmetric.low.aarch64.cpu.HaveSve2.check = Aeneas.Std.Result.ok s] -/
#guard_msgs in
#check_witness chacha20_apply_keystream using witness.chachaCipher

/-- info: 'rind.aarch64.chacha20_apply_keystream' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_chacha20_apply_neon_spec,
 vg_chacha20_apply_sve2_spec,
 vg_chacha20_init_spec] -/
#guard_msgs in
#print axioms chacha20_apply_keystream

-- `Classical.choice` reaches these two through VG's `AArch64.eval`, which uses Lean
-- core's `BitVec.instLinearOrderPackage`, whose proof uses `Classical.not_not` from 4.36.
/-- info: 'rind.aarch64.vg_chacha20_poly1305_seal_sve2_ct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_chacha20_poly1305_seal_sve2_ct] -/
#guard_msgs in
#print axioms vg_chacha20_poly1305_seal_sve2_ct

/-- info: 'rind.aarch64.vg_chacha20_poly1305_open_sve2_ct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_chacha20_poly1305_open_sve2_ct] -/
#guard_msgs in
#print axioms vg_chacha20_poly1305_open_sve2_ct

/-- info: 'rind.aarch64.vg_aes_gcm_seal_with_powers_aes_ct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_aes_gcm_seal_with_powers_aes_ct] -/
#guard_msgs in
#print axioms vg_aes_gcm_seal_with_powers_aes_ct

/-- info: 'rind.aarch64.vg_aes_gcm_open_with_powers_aes_ct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_aes_gcm_open_with_powers_aes_ct] -/
#guard_msgs in
#print axioms vg_aes_gcm_open_with_powers_aes_ct

/-- info: 'rind.aarch64.vg_aes_gcm_store_powers_aes_ct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 vg_aes_gcm_store_powers_aes_ct] -/
#guard_msgs in
#print axioms vg_aes_gcm_store_powers_aes_ct

/-- info: rind.witness.ristrettoDecode witnesses rind.spec.ristretto255.decode_with_invsqrt; outside facts: [] -/
#guard_msgs in
#check_witness rind.spec.ristretto255.decode_with_invsqrt using rind.witness.ristrettoDecode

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

/-- info: rind.aarch64.witness.ristrettoEqual witnesses rind.spec.ristretto255.equal_iff; outside facts: [] -/
#guard_msgs in
#check_witness rind.spec.ristretto255.equal_iff using witness.ristrettoEqual

/-- info: 'rind.spec.ristretto255.equal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.spec.ristretto255.equal_iff

/-- info: rind.aarch64.witness.ristrettoRadix witnesses rind.aarch64.Radix16.recode; outside facts: [] -/
#guard_msgs in
#check_witness Radix16.recode using witness.ristrettoRadix

/-- info: 'rind.aarch64.Radix16.recode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Radix16.recode

/-- info: rind.aarch64.witness.ristrettoMulS2n witnesses rind.aarch64.RistrettoMul.mul_s2n; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness RistrettoMul.mul_s2n using witness.ristrettoMulS2n

/-- info: 'rind.aarch64.RistrettoMul.mul_s2n' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated] -/
#guard_msgs in
#print axioms RistrettoMul.mul_s2n

/-- info: rind.aarch64.witness.ristrettoMul witnesses rind.aarch64.RistrettoMul.mul; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness RistrettoMul.mul using witness.ristrettoMul

/-- info: 'rind.aarch64.RistrettoMul.mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated] -/
#guard_msgs in
#print axioms RistrettoMul.mul

/-- info: rind.aarch64.witness.p256HashKey witnesses rind.aarch64.P256.Swu.hash_to_key; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness P256.Swu.hash_to_key using witness.p256HashKey

/-- info: 'rind.aarch64.P256.Swu.hash_to_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms P256.Swu.hash_to_key

/-- info: rind.aarch64.witness.p384HashKey witnesses rind.aarch64.P384.Swu.hash_to_key; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness P384.Swu.hash_to_key using witness.p384HashKey

/-- info: 'rind.aarch64.P384.Swu.hash_to_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms P384.Swu.hash_to_key

/-- info: rind.aarch64.witness.p521HashKey witnesses rind.aarch64.P521.Swu.hash_to_key; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness P521.Swu.hash_to_key using witness.p521HashKey

/-- info: 'rind.aarch64.P521.Swu.hash_to_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 compress_aligned_spec,
 p521_jadd_spec_generated,
 p521_jdouble_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms P521.Swu.hash_to_key

/-- info: rind.aarch64.witness.p521AffineOfJacobian witnesses rind.aarch64.P521.Swu.as_affine_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness P521.Swu.as_affine_spec using witness.p521AffineOfJacobian

/-- info: 'rind.aarch64.P521.Swu.as_affine_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_inv_p521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_sqr_p521_spec_generated] -/
#guard_msgs in
#print axioms P521.Swu.as_affine_spec

/-- info: rind.aarch64.witness.p521Agree witnesses rind.aarch64.p521_agree; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness p521_agree using witness.p521Agree

/-- info: 'rind.aarch64.p521_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jscalarmul_spec_generated] -/
#guard_msgs in
#print axioms p521_agree

/-- info: rind.aarch64.witness.p521Secret witnesses rind.aarch64.p521_shared_secret; outside facts: [] -/
#guard_msgs in
#check_witness p521_shared_secret using witness.p521Secret

/-- info: 'rind.aarch64.p521_shared_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p521_shared_secret

/-- info: rind.aarch64.witness.p521Generate witnesses rind.aarch64.p521_generate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 ∀ (i : ℕ), ∃ p, mid.p521.PrivateKey.draw i (Aeneas.Std.Array.repeat 66#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p521_generate using witness.p521Generate

/-- info: 'rind.aarch64.p521_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_generate

/-- info: rind.aarch64.witness.p521FromScalar witnesses rind.aarch64.p521_from_scalar; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness p521_from_scalar using witness.p521FromScalar

/-- info: 'rind.aarch64.p521_from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_from_scalar

/-- info: rind.aarch64.witness.p521FromScalar witnesses rind.aarch64.p521_from_pkcs8; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness p521_from_pkcs8 using witness.p521FromScalar

/-- info: 'rind.aarch64.p521_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_from_pkcs8

/-- info: rind.aarch64.witness.p521FromScalar witnesses rind.aarch64.p521_from_sec1; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness p521_from_sec1 using witness.p521FromScalar

/-- info: 'rind.aarch64.p521_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_from_sec1

/-- info: rind.aarch64.witness.p521Public witnesses rind.aarch64.p521_public_key; outside facts: [] -/
#guard_msgs in
#check_witness p521_public_key using witness.p521Public

/-- info: 'rind.aarch64.p521_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p521_public_key

/-- info: rind.aarch64.witness.ristrettoDecode witnesses rind.aarch64.ristretto255_from_bytes; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness ristretto255_from_bytes using witness.ristrettoDecode

/-- info: 'rind.aarch64.ristretto255_from_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated] -/
#guard_msgs in
#print axioms ristretto255_from_bytes

/-- info: rind.aarch64.witness.ristrettoEncode witnesses rind.aarch64.ristretto255_to_bytes; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness ristretto255_to_bytes using witness.ristrettoEncode

/-- info: 'rind.aarch64.ristretto255_to_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated] -/
#guard_msgs in
#print axioms ristretto255_to_bytes

/-- info: rind.aarch64.witness.ristrettoMulBase witnesses rind.aarch64.ristretto255_mul_base; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness ristretto255_mul_base using witness.ristrettoMulBase

/-- info: 'rind.aarch64.ristretto255_mul_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mul_p25519_spec_generated,
 edwards25519_scalarmulbase_spec_generated] -/
#guard_msgs in
#print axioms ristretto255_mul_base

/-- info: rind.aarch64.witness.ristrettoFromUniform witnesses rind.aarch64.ristretto255_from_uniform_bytes; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness ristretto255_from_uniform_bytes using witness.ristrettoFromUniform

/-- info: 'rind.aarch64.ristretto255_from_uniform_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 edwards25519_epadd_spec_generated] -/
#guard_msgs in
#print axioms ristretto255_from_uniform_bytes

/-- info: rind.aarch64.witness.ristrettoHashScalar witnesses rind.aarch64.ristretto255_hash_to_scalar; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness ristretto255_hash_to_scalar using witness.ristrettoHashScalar

/-- info: 'rind.aarch64.ristretto255_hash_to_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mod_n25519_spec_generated,
 compress_aligned_spec,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms ristretto255_hash_to_scalar

/-- info: rind.aarch64.witness.ristrettoHashGroup witnesses rind.aarch64.ristretto255_hash_to_group; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness ristretto255_hash_to_group using witness.ristrettoHashGroup

/-- info: 'rind.aarch64.ristretto255_hash_to_group' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_epadd_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms ristretto255_hash_to_group

/-- info: rind.aarch64.witness.p256HashCurve witnesses rind.aarch64.P256.Swu.hash_to_curve; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness P256.Swu.hash_to_curve using witness.p256HashCurve

/-- info: 'rind.aarch64.P256.Swu.hash_to_curve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms P256.Swu.hash_to_curve

/-- info: rind.aarch64.witness.p256HashScalar witnesses rind.aarch64.P256.hash_to_scalar; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness P256.hash_to_scalar using witness.p256HashScalar

/-- info: 'rind.aarch64.P256.hash_to_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 sha256_block_data_order_hw_spec_generated] -/
#guard_msgs in
#print axioms P256.hash_to_scalar

/-- info: rind.aarch64.witness.p384HashCurve witnesses rind.aarch64.P384.Swu.hash_to_curve; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness P384.Swu.hash_to_curve using witness.p384HashCurve

/-- info: 'rind.aarch64.P384.Swu.hash_to_curve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms P384.Swu.hash_to_curve

/-- info: rind.aarch64.witness.p384HashScalar witnesses rind.aarch64.P384.hash_to_scalar; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness P384.hash_to_scalar using witness.p384HashScalar

/-- info: 'rind.aarch64.P384.hash_to_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 compress_aligned_spec,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms P384.hash_to_scalar

/-- info: rind.aarch64.witness.p521HashCurve witnesses rind.aarch64.P521.Swu.hash_to_curve; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness P521.Swu.hash_to_curve using witness.p521HashCurve

/-- info: 'rind.aarch64.P521.Swu.hash_to_curve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 compress_aligned_spec,
 p521_jadd_spec_generated,
 p521_jdouble_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms P521.Swu.hash_to_curve

/-- info: rind.aarch64.witness.p521HashScalar witnesses rind.aarch64.P521.hash_to_scalar; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness P521.hash_to_scalar using witness.p521HashScalar

/-- info: 'rind.aarch64.P521.hash_to_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mod_n521_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 compress_aligned_spec,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms P521.hash_to_scalar

/-- info: rind.witness.noArguments witnesses rind.aarch64.ristretto255_constants; outside facts: [] -/
#guard_msgs in
#check_witness ristretto255_constants using rind.witness.noArguments

/-- info: 'rind.aarch64.ristretto255_constants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ristretto255_constants

/-- info: rind.aarch64.witness.swuSqrtRatio witnesses rind.aarch64.sqrt_ratio_spec; outside facts: [] -/
#guard_msgs in
#check_witness sqrt_ratio_spec using witness.swuSqrtRatio

/-- info: 'rind.aarch64.sqrt_ratio_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sqrt_ratio_spec

/-- info: rind.aarch64.witness.swuMap witnesses rind.aarch64.map_to_curve_spec; outside facts: [] -/
#guard_msgs in
#check_witness map_to_curve_spec using witness.swuMap

/-- info: 'rind.aarch64.map_to_curve_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms map_to_curve_spec

/-- info: rind.aarch64.witness.swuSum witnesses rind.aarch64.sum_spec; outside facts: [] -/
#guard_msgs in
#check_witness sum_spec using witness.swuSum

/-- info: 'rind.aarch64.sum_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_spec

/-- info: rind.aarch64.witness.swuAffine witnesses rind.aarch64.affine_or_small_order_spec; outside facts: [] -/
#guard_msgs in
#check_witness affine_or_small_order_spec using witness.swuAffine

/-- info: 'rind.aarch64.affine_or_small_order_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affine_or_small_order_spec

/-- info: rind.aarch64.witness.assembly.pointwise_acc_l4_ct witnesses rind.aarch64.MlDsaCt.pointwise_acc_l4_ct; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaCt.pointwise_acc_l4_ct using witness.assembly.pointwise_acc_l4_ct

/-- info: 'rind.aarch64.MlDsaCt.pointwise_acc_l4_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaCt.pointwise_acc_l4_ct

/-- info: rind.aarch64.witness.assembly.pointwise_acc_l5_ct witnesses rind.aarch64.MlDsaCt.pointwise_acc_l5_ct; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaCt.pointwise_acc_l5_ct using witness.assembly.pointwise_acc_l5_ct

/-- info: 'rind.aarch64.MlDsaCt.pointwise_acc_l5_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaCt.pointwise_acc_l5_ct

/-- info: rind.aarch64.witness.assembly.pointwise_acc_l7_ct witnesses rind.aarch64.MlDsaCt.pointwise_acc_l7_ct; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaCt.pointwise_acc_l7_ct using witness.assembly.pointwise_acc_l7_ct

/-- info: 'rind.aarch64.MlDsaCt.pointwise_acc_l7_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaCt.pointwise_acc_l7_ct

/-- info: rind.aarch64.witness.mlDsaDecompose32 witnesses rind.aarch64.MlDsaRoutines.decompose32_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaRoutines.decompose32_spec using witness.mlDsaDecompose32

/-- info: 'rind.aarch64.MlDsaRoutines.decompose32_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_decompose_32_generated] -/
#guard_msgs in
#print axioms MlDsaRoutines.decompose32_spec

/-- info: rind.aarch64.witness.mlDsaDecompose88 witnesses rind.aarch64.MlDsaRoutines.decompose88_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaRoutines.decompose88_spec using witness.mlDsaDecompose88

/-- info: 'rind.aarch64.MlDsaRoutines.decompose88_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_decompose_88_generated] -/
#guard_msgs in
#print axioms MlDsaRoutines.decompose88_spec

/-- info: rind.aarch64.witness.mlDsaUseHint32 witnesses rind.aarch64.MlDsaRoutines.useHint32_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaRoutines.useHint32_spec using witness.mlDsaUseHint32

/-- info: 'rind.aarch64.MlDsaRoutines.useHint32_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_poly_use_hint_32_generated] -/
#guard_msgs in
#print axioms MlDsaRoutines.useHint32_spec

/-- info: rind.aarch64.witness.mlDsaUseHint88 witnesses rind.aarch64.MlDsaRoutines.useHint88_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaRoutines.useHint88_spec using witness.mlDsaUseHint88

/-- info: 'rind.aarch64.MlDsaRoutines.useHint88_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_poly_use_hint_88_generated] -/
#guard_msgs in
#print axioms MlDsaRoutines.useHint88_spec

/-- info: rind.aarch64.witness.mlDsaPointwiseAcc witnesses rind.aarch64.MlDsaRoutines.pointwiseAcc_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaRoutines.pointwiseAcc_spec using witness.mlDsaPointwiseAcc

/-- info: 'rind.aarch64.MlDsaRoutines.pointwiseAcc_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated] -/
#guard_msgs in
#print axioms MlDsaRoutines.pointwiseAcc_spec

/-- info: rind.aarch64.witness.dsa.keygen44 witnesses rind.aarch64.MlDsaKeygen.keygen_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaKeygen.keygen_44 using witness.dsa.keygen44

/-- info: 'rind.aarch64.MlDsaKeygen.keygen_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeygen.keygen_44

/-- info: rind.aarch64.witness.dsa.keygen65 witnesses rind.aarch64.MlDsaKeygen.keygen_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaKeygen.keygen_65 using witness.dsa.keygen65

/-- info: 'rind.aarch64.MlDsaKeygen.keygen_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeygen.keygen_65

/-- info: rind.aarch64.witness.dsa.keygen87 witnesses rind.aarch64.MlDsaKeygen.keygen_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaKeygen.keygen_87 using witness.dsa.keygen87

/-- info: 'rind.aarch64.MlDsaKeygen.keygen_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeygen.keygen_87

/-- info: rind.aarch64.witness.dsa.seeded44 witnesses rind.aarch64.MlDsaKeyPair.from_seed_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaKeyPair.from_seed_44 using witness.dsa.seeded44

/-- info: 'rind.aarch64.MlDsaKeyPair.from_seed_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_44

/-- info: rind.aarch64.witness.dsa.seeded65 witnesses rind.aarch64.MlDsaKeyPair.from_seed_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaKeyPair.from_seed_65 using witness.dsa.seeded65

/-- info: 'rind.aarch64.MlDsaKeyPair.from_seed_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_65

/-- info: rind.aarch64.witness.dsa.seeded87 witnesses rind.aarch64.MlDsaKeyPair.from_seed_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaKeyPair.from_seed_87 using witness.dsa.seeded87

/-- info: 'rind.aarch64.MlDsaKeyPair.from_seed_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_87

/-- info: rind.aarch64.witness.dsa.generateExact44 witnesses rind.aarch64.MlDsaKeyPair.generate_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaKeyPair.generate_44 using witness.dsa.generateExact44

/-- info: 'rind.aarch64.MlDsaKeyPair.generate_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_44

/-- info: rind.aarch64.witness.dsa.generateExact65 witnesses rind.aarch64.MlDsaKeyPair.generate_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaKeyPair.generate_65 using witness.dsa.generateExact65

/-- info: 'rind.aarch64.MlDsaKeyPair.generate_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_65

/-- info: rind.aarch64.witness.dsa.generateExact87 witnesses rind.aarch64.MlDsaKeyPair.generate_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaKeyPair.generate_87 using witness.dsa.generateExact87

/-- info: 'rind.aarch64.MlDsaKeyPair.generate_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_87

/-- info: rind.aarch64.witness.dsa.fromSeed44 witnesses rind.aarch64.MlDsaKeyPair.from_seed_44_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaKeyPair.from_seed_44_returns using witness.dsa.fromSeed44

/-- info: 'rind.aarch64.MlDsaKeyPair.from_seed_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_44_returns

/-- info: rind.aarch64.witness.dsa.fromSeed65 witnesses rind.aarch64.MlDsaKeyPair.from_seed_65_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaKeyPair.from_seed_65_returns using witness.dsa.fromSeed65

/-- info: 'rind.aarch64.MlDsaKeyPair.from_seed_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_65_returns

/-- info: rind.aarch64.witness.dsa.fromSeed87 witnesses rind.aarch64.MlDsaKeyPair.from_seed_87_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaKeyPair.from_seed_87_returns using witness.dsa.fromSeed87

/-- info: 'rind.aarch64.MlDsaKeyPair.from_seed_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_87_returns

/-- info: rind.aarch64.witness.dsa.generate44 witnesses rind.aarch64.MlDsaKeyPair.generate_44_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaKeyPair.generate_44_returns using witness.dsa.generate44

/-- info: 'rind.aarch64.MlDsaKeyPair.generate_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_44_returns

/-- info: rind.aarch64.witness.dsa.generate65 witnesses rind.aarch64.MlDsaKeyPair.generate_65_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaKeyPair.generate_65_returns using witness.dsa.generate65

/-- info: 'rind.aarch64.MlDsaKeyPair.generate_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_65_returns

/-- info: rind.aarch64.witness.dsa.generate87 witnesses rind.aarch64.MlDsaKeyPair.generate_87_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaKeyPair.generate_87_returns using witness.dsa.generate87

/-- info: 'rind.aarch64.MlDsaKeyPair.generate_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_87_returns

/-- info: rind.aarch64.witness.dsa.loadSecret44 witnesses rind.aarch64.MlDsaLoad.from_secret_key_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e,
   low.entry.Entry.new_secret =
     Aeneas.Std.Result.ok
       e]; additional axioms: [rind.aarch64.mldsa_rej_uniform_eta2_vartime_generated,
 rind.aarch64.mldsa_rej_uniform_eta4_vartime_generated] -/
#guard_msgs in
#check_witness MlDsaLoad.from_secret_key_44 using witness.dsa.loadSecret44 with [
  rind.aarch64.mldsa_rej_uniform_eta2_vartime_generated, rind.aarch64.mldsa_rej_uniform_eta4_vartime_generated]

/-- info: 'rind.aarch64.MlDsaLoad.from_secret_key_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_44

/-- info: rind.aarch64.witness.dsa.loadSecret65 witnesses rind.aarch64.MlDsaLoad.from_secret_key_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e,
   low.entry.Entry.new_secret =
     Aeneas.Std.Result.ok
       e]; additional axioms: [rind.aarch64.mldsa_rej_uniform_eta2_vartime_generated,
 rind.aarch64.mldsa_rej_uniform_eta4_vartime_generated] -/
#guard_msgs in
#check_witness MlDsaLoad.from_secret_key_65 using witness.dsa.loadSecret65 with [
  rind.aarch64.mldsa_rej_uniform_eta2_vartime_generated, rind.aarch64.mldsa_rej_uniform_eta4_vartime_generated]

/-- info: 'rind.aarch64.MlDsaLoad.from_secret_key_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_65

/-- info: rind.aarch64.witness.dsa.loadSecret87 witnesses rind.aarch64.MlDsaLoad.from_secret_key_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e,
   low.entry.Entry.new_secret =
     Aeneas.Std.Result.ok
       e]; additional axioms: [rind.aarch64.mldsa_rej_uniform_eta2_vartime_generated,
 rind.aarch64.mldsa_rej_uniform_eta4_vartime_generated] -/
#guard_msgs in
#check_witness MlDsaLoad.from_secret_key_87 using witness.dsa.loadSecret87 with [
  rind.aarch64.mldsa_rej_uniform_eta2_vartime_generated, rind.aarch64.mldsa_rej_uniform_eta4_vartime_generated]

/-- info: 'rind.aarch64.MlDsaLoad.from_secret_key_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_87

/-- info: rind.aarch64.witness.dsa.fromSecret44 witnesses rind.aarch64.MlDsaLoad.from_secret_key_44_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaLoad.from_secret_key_44_returns using witness.dsa.fromSecret44

/-- info: 'rind.aarch64.MlDsaLoad.from_secret_key_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_44_returns

/-- info: rind.aarch64.witness.dsa.fromSecret65 witnesses rind.aarch64.MlDsaLoad.from_secret_key_65_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaLoad.from_secret_key_65_returns using witness.dsa.fromSecret65

/-- info: 'rind.aarch64.MlDsaLoad.from_secret_key_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_65_returns

/-- info: rind.aarch64.witness.dsa.fromSecret87 witnesses rind.aarch64.MlDsaLoad.from_secret_key_87_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaLoad.from_secret_key_87_returns using witness.dsa.fromSecret87

/-- info: 'rind.aarch64.MlDsaLoad.from_secret_key_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_87_returns

/-- info: rind.aarch64.witness.dsa.loadsKey witnesses rind.aarch64.MlDsaLoad.keyGen_loads; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaLoad.keyGen_loads using witness.dsa.loadsKey

/-- info: 'rind.aarch64.MlDsaLoad.keyGen_loads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaLoad.keyGen_loads

/-- info: rind.witness.derMlDsa witnesses rind.der.decodeMlDsa_der; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.decodeMlDsa_der using rind.witness.derMlDsa

/-- info: 'rind.der.decodeMlDsa_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.decodeMlDsa_der

/-- info: rind.witness.derWithOid witnesses rind.der.ml_dsa_decode_pkcs8_spec; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.ml_dsa_decode_pkcs8_spec using rind.witness.derWithOid

/-- info: 'rind.der.ml_dsa_decode_pkcs8_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.ml_dsa_decode_pkcs8_spec

/-- info: rind.aarch64.witness.dsa.wrongLength witnesses rind.aarch64.MlDsaStream.wrong_length; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlDsaStream.wrong_length using witness.dsa.wrongLength

/-- info: 'rind.aarch64.MlDsaStream.wrong_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaStream.wrong_length

/-- info: rind.aarch64.witness.dsa.streamSign witnesses rind.aarch64.MlDsaStream.sign_mu; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e,
   low.entry.Entry.new_secret =
     Aeneas.Std.Result.ok
       e]; additional axioms: [rind.aarch64.mldsa_caddq_generated,
 rind.aarch64.mldsa_intt_generated,
 rind.aarch64.mldsa_ntt_generated,
 rind.aarch64.mldsa_pointwise_acc_l4_generated,
 rind.aarch64.mldsa_pointwise_acc_l5_generated,
 rind.aarch64.mldsa_pointwise_acc_l7_generated,
 rind.aarch64.mldsa_rej_uniform_eta2_vartime_generated,
 rind.aarch64.mldsa_rej_uniform_eta4_vartime_generated,
 rind.aarch64.mldsa_rej_uniform_vartime_unchecked_generated,
 rind.aarch64.sha3_keccak2_f1600_spec_generated,
 rind.aarch64.sha3_keccak4_f1600_alt_spec_generated,
 rind.aarch64.sha3_keccak4_f1600_spec_generated] -/
#guard_msgs in
#check_witness MlDsaStream.sign_mu using witness.dsa.streamSign with [
  rind.aarch64.mldsa_caddq_generated, rind.aarch64.mldsa_intt_generated, rind.aarch64.mldsa_ntt_generated,
  rind.aarch64.mldsa_pointwise_acc_l4_generated, rind.aarch64.mldsa_pointwise_acc_l5_generated,
  rind.aarch64.mldsa_pointwise_acc_l7_generated, rind.aarch64.mldsa_rej_uniform_eta2_vartime_generated,
  rind.aarch64.mldsa_rej_uniform_eta4_vartime_generated, rind.aarch64.mldsa_rej_uniform_vartime_unchecked_generated,
  rind.aarch64.sha3_keccak2_f1600_spec_generated, rind.aarch64.sha3_keccak4_f1600_alt_spec_generated,
  rind.aarch64.sha3_keccak4_f1600_spec_generated]

/-- info: 'rind.aarch64.MlDsaStream.sign_mu' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaStream.sign_mu

/-- info: rind.aarch64.witness.dsa.streamVerify witnesses rind.aarch64.MlDsaStream.verify_mu; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaStream.verify_mu using witness.dsa.streamVerify

/-- info: 'rind.aarch64.MlDsaStream.verify_mu' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaStream.verify_mu

/-- info: rind.aarch64.witness.dsa.streamSignEq witnesses rind.aarch64.MlDsaStream.sign_eq; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e,
   low.entry.Entry.new_secret =
     Aeneas.Std.Result.ok
       e]; additional axioms: [rind.aarch64.mldsa_caddq_generated,
 rind.aarch64.mldsa_intt_generated,
 rind.aarch64.mldsa_ntt_generated,
 rind.aarch64.mldsa_pointwise_acc_l4_generated,
 rind.aarch64.mldsa_pointwise_acc_l5_generated,
 rind.aarch64.mldsa_pointwise_acc_l7_generated,
 rind.aarch64.mldsa_rej_uniform_eta2_vartime_generated,
 rind.aarch64.mldsa_rej_uniform_eta4_vartime_generated,
 rind.aarch64.mldsa_rej_uniform_vartime_unchecked_generated,
 rind.aarch64.sha3_keccak2_f1600_spec_generated,
 rind.aarch64.sha3_keccak4_f1600_alt_spec_generated,
 rind.aarch64.sha3_keccak4_f1600_spec_generated] -/
#guard_msgs in
#check_witness MlDsaStream.sign_eq using witness.dsa.streamSignEq with [
  rind.aarch64.mldsa_caddq_generated, rind.aarch64.mldsa_intt_generated, rind.aarch64.mldsa_ntt_generated,
  rind.aarch64.mldsa_pointwise_acc_l4_generated, rind.aarch64.mldsa_pointwise_acc_l5_generated,
  rind.aarch64.mldsa_pointwise_acc_l7_generated, rind.aarch64.mldsa_rej_uniform_eta2_vartime_generated,
  rind.aarch64.mldsa_rej_uniform_eta4_vartime_generated, rind.aarch64.mldsa_rej_uniform_vartime_unchecked_generated,
  rind.aarch64.sha3_keccak2_f1600_spec_generated, rind.aarch64.sha3_keccak4_f1600_alt_spec_generated,
  rind.aarch64.sha3_keccak4_f1600_spec_generated]

/-- info: 'rind.aarch64.MlDsaStream.sign_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaStream.sign_eq

/-- info: rind.aarch64.witness.dsa.streamEq witnesses rind.aarch64.MlDsaStream.verify_eq; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaStream.verify_eq using witness.dsa.streamEq

/-- info: 'rind.aarch64.MlDsaStream.verify_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaStream.verify_eq

/-- info: rind.aarch64.witness.dsa.pkcs44 witnesses rind.aarch64.MlDsaPkcs8.from_pkcs8_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaPkcs8.from_pkcs8_44 using witness.dsa.pkcs44

/-- info: 'rind.aarch64.MlDsaPkcs8.from_pkcs8_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaPkcs8.from_pkcs8_44

/-- info: rind.aarch64.witness.dsa.pkcs65 witnesses rind.aarch64.MlDsaPkcs8.from_pkcs8_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaPkcs8.from_pkcs8_65 using witness.dsa.pkcs65

/-- info: 'rind.aarch64.MlDsaPkcs8.from_pkcs8_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaPkcs8.from_pkcs8_65

/-- info: rind.aarch64.witness.dsa.pkcs87 witnesses rind.aarch64.MlDsaPkcs8.from_pkcs8_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaPkcs8.from_pkcs8_87 using witness.dsa.pkcs87

/-- info: 'rind.aarch64.MlDsaPkcs8.from_pkcs8_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaPkcs8.from_pkcs8_87

/-- info: rind.witness.derWithOid witnesses rind.der.ml_dsa_decode_spki_spec; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.ml_dsa_decode_spki_spec using rind.witness.derWithOid

/-- info: 'rind.der.ml_dsa_decode_spki_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.ml_dsa_decode_spki_spec

/-- info: rind.witness.derDecodeSpki witnesses rind.der.decodeSpki_der; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.decodeSpki_der using rind.witness.derDecodeSpki

/-- info: 'rind.der.decodeSpki_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.decodeSpki_der

/-- info: rind.aarch64.witness.dsa.spki44 witnesses rind.aarch64.MlDsaSpki.from_spki_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaSpki.from_spki_44 using witness.dsa.spki44

/-- info: 'rind.aarch64.MlDsaSpki.from_spki_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSpki.from_spki_44

/-- info: rind.aarch64.witness.dsa.spki65 witnesses rind.aarch64.MlDsaSpki.from_spki_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaSpki.from_spki_65 using witness.dsa.spki65

/-- info: 'rind.aarch64.MlDsaSpki.from_spki_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSpki.from_spki_65

/-- info: rind.aarch64.witness.dsa.spki87 witnesses rind.aarch64.MlDsaSpki.from_spki_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaSpki.from_spki_87 using witness.dsa.spki87

/-- info: 'rind.aarch64.MlDsaSpki.from_spki_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSpki.from_spki_87

/-- info: rind.aarch64.witness.dsa.loadsDer witnesses rind.aarch64.MlDsaSpki.loads_der; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaSpki.loads_der using witness.dsa.loadsDer

/-- info: 'rind.aarch64.MlDsaSpki.loads_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaSpki.loads_der

/-- info: rind.aarch64.witness.dsa.holdsVerifies witnesses rind.aarch64.MlDsaSpki.holds_verifies; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaSpki.holds_verifies using witness.dsa.holdsVerifies

/-- info: 'rind.aarch64.MlDsaSpki.holds_verifies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaSpki.holds_verifies

/-- info: rind.aarch64.witness.dsa.signMuExact44 witnesses rind.aarch64.MlDsaSignFips.sign_mu_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e,
   low.entry.Entry.new_secret =
     Aeneas.Std.Result.ok
       e]; additional axioms: [rind.aarch64.mldsa_rej_uniform_eta2_vartime_generated,
 rind.aarch64.mldsa_rej_uniform_eta4_vartime_generated,
 rind.aarch64.mldsa_rej_uniform_vartime_unchecked_generated] -/
#guard_msgs in
#check_witness MlDsaSignFips.sign_mu_44 using witness.dsa.signMuExact44 with [
  rind.aarch64.mldsa_rej_uniform_eta2_vartime_generated, rind.aarch64.mldsa_rej_uniform_eta4_vartime_generated,
  rind.aarch64.mldsa_rej_uniform_vartime_unchecked_generated]

/-- info: 'rind.aarch64.MlDsaSignFips.sign_mu_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_44

/-- info: rind.aarch64.witness.dsa.signMuExact65 witnesses rind.aarch64.MlDsaSignFips.sign_mu_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e,
   low.entry.Entry.new_secret =
     Aeneas.Std.Result.ok
       e]; additional axioms: [rind.aarch64.mldsa_rej_uniform_eta2_vartime_generated,
 rind.aarch64.mldsa_rej_uniform_eta4_vartime_generated,
 rind.aarch64.mldsa_rej_uniform_vartime_unchecked_generated] -/
#guard_msgs in
#check_witness MlDsaSignFips.sign_mu_65 using witness.dsa.signMuExact65 with [
  rind.aarch64.mldsa_rej_uniform_eta2_vartime_generated, rind.aarch64.mldsa_rej_uniform_eta4_vartime_generated,
  rind.aarch64.mldsa_rej_uniform_vartime_unchecked_generated]

/-- info: 'rind.aarch64.MlDsaSignFips.sign_mu_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_65

/-- info: rind.aarch64.witness.dsa.signMuExact87 witnesses rind.aarch64.MlDsaSignFips.sign_mu_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e,
   low.entry.Entry.new_secret =
     Aeneas.Std.Result.ok
       e]; additional axioms: [rind.aarch64.mldsa_rej_uniform_eta2_vartime_generated,
 rind.aarch64.mldsa_rej_uniform_eta4_vartime_generated,
 rind.aarch64.mldsa_rej_uniform_vartime_unchecked_generated] -/
#guard_msgs in
#check_witness MlDsaSignFips.sign_mu_87 using witness.dsa.signMuExact87 with [
  rind.aarch64.mldsa_rej_uniform_eta2_vartime_generated, rind.aarch64.mldsa_rej_uniform_eta4_vartime_generated,
  rind.aarch64.mldsa_rej_uniform_vartime_unchecked_generated]

/-- info: 'rind.aarch64.MlDsaSignFips.sign_mu_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_87

/-- info: rind.aarch64.witness.dsa.signMuReturns44 witnesses rind.aarch64.MlDsaSignFips.sign_mu_44_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e,
   low.entry.Entry.new_secret =
     Aeneas.Std.Result.ok
       e]; additional axioms: [rind.aarch64.mldsa_rej_uniform_eta2_vartime_generated,
 rind.aarch64.mldsa_rej_uniform_eta4_vartime_generated,
 rind.aarch64.mldsa_rej_uniform_vartime_unchecked_generated] -/
#guard_msgs in
#check_witness MlDsaSignFips.sign_mu_44_returns using witness.dsa.signMuReturns44 with [
  rind.aarch64.mldsa_rej_uniform_eta2_vartime_generated, rind.aarch64.mldsa_rej_uniform_eta4_vartime_generated,
  rind.aarch64.mldsa_rej_uniform_vartime_unchecked_generated]

/-- info: 'rind.aarch64.MlDsaSignFips.sign_mu_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_44_returns

/-- info: rind.aarch64.witness.dsa.signMuReturns65 witnesses rind.aarch64.MlDsaSignFips.sign_mu_65_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e,
   low.entry.Entry.new_secret =
     Aeneas.Std.Result.ok
       e]; additional axioms: [rind.aarch64.mldsa_rej_uniform_eta2_vartime_generated,
 rind.aarch64.mldsa_rej_uniform_eta4_vartime_generated,
 rind.aarch64.mldsa_rej_uniform_vartime_unchecked_generated] -/
#guard_msgs in
#check_witness MlDsaSignFips.sign_mu_65_returns using witness.dsa.signMuReturns65 with [
  rind.aarch64.mldsa_rej_uniform_eta2_vartime_generated, rind.aarch64.mldsa_rej_uniform_eta4_vartime_generated,
  rind.aarch64.mldsa_rej_uniform_vartime_unchecked_generated]

/-- info: 'rind.aarch64.MlDsaSignFips.sign_mu_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_65_returns

/-- info: rind.aarch64.witness.dsa.signMuReturns87 witnesses rind.aarch64.MlDsaSignFips.sign_mu_87_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e,
   low.entry.Entry.new_secret =
     Aeneas.Std.Result.ok
       e]; additional axioms: [rind.aarch64.mldsa_rej_uniform_eta2_vartime_generated,
 rind.aarch64.mldsa_rej_uniform_eta4_vartime_generated,
 rind.aarch64.mldsa_rej_uniform_vartime_unchecked_generated] -/
#guard_msgs in
#check_witness MlDsaSignFips.sign_mu_87_returns using witness.dsa.signMuReturns87 with [
  rind.aarch64.mldsa_rej_uniform_eta2_vartime_generated, rind.aarch64.mldsa_rej_uniform_eta4_vartime_generated,
  rind.aarch64.mldsa_rej_uniform_vartime_unchecked_generated]

/-- info: 'rind.aarch64.MlDsaSignFips.sign_mu_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_87_returns

/-- info: rind.aarch64.witness.dsa.signContext44 witnesses rind.aarch64.MlDsaSignApi.sign_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok
       p]; additional axioms: [rind.aarch64.mldsa_rej_uniform_eta2_vartime_generated,
 rind.aarch64.mldsa_rej_uniform_eta4_vartime_generated,
 rind.aarch64.mldsa_rej_uniform_vartime_unchecked_generated] -/
#guard_msgs in
#check_witness MlDsaSignApi.sign_44 using witness.dsa.signContext44 with [
  rind.aarch64.mldsa_rej_uniform_eta2_vartime_generated, rind.aarch64.mldsa_rej_uniform_eta4_vartime_generated,
  rind.aarch64.mldsa_rej_uniform_vartime_unchecked_generated]

/-- info: 'rind.aarch64.MlDsaSignApi.sign_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_44

/-- info: rind.aarch64.witness.dsa.signContext65 witnesses rind.aarch64.MlDsaSignApi.sign_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok
       p]; additional axioms: [rind.aarch64.mldsa_rej_uniform_eta2_vartime_generated,
 rind.aarch64.mldsa_rej_uniform_eta4_vartime_generated,
 rind.aarch64.mldsa_rej_uniform_vartime_unchecked_generated] -/
#guard_msgs in
#check_witness MlDsaSignApi.sign_65 using witness.dsa.signContext65 with [
  rind.aarch64.mldsa_rej_uniform_eta2_vartime_generated, rind.aarch64.mldsa_rej_uniform_eta4_vartime_generated,
  rind.aarch64.mldsa_rej_uniform_vartime_unchecked_generated]

/-- info: 'rind.aarch64.MlDsaSignApi.sign_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_65

/-- info: rind.aarch64.witness.dsa.signContext87 witnesses rind.aarch64.MlDsaSignApi.sign_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok
       p]; additional axioms: [rind.aarch64.mldsa_rej_uniform_eta2_vartime_generated,
 rind.aarch64.mldsa_rej_uniform_eta4_vartime_generated,
 rind.aarch64.mldsa_rej_uniform_vartime_unchecked_generated] -/
#guard_msgs in
#check_witness MlDsaSignApi.sign_87 using witness.dsa.signContext87 with [
  rind.aarch64.mldsa_rej_uniform_eta2_vartime_generated, rind.aarch64.mldsa_rej_uniform_eta4_vartime_generated,
  rind.aarch64.mldsa_rej_uniform_vartime_unchecked_generated]

/-- info: 'rind.aarch64.MlDsaSignApi.sign_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_87

/-- info: rind.aarch64.witness.dsa.signReturns44 witnesses rind.aarch64.MlDsaSignApi.sign_44_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok
       p]; additional axioms: [rind.aarch64.mldsa_rej_uniform_eta2_vartime_generated,
 rind.aarch64.mldsa_rej_uniform_eta4_vartime_generated,
 rind.aarch64.mldsa_rej_uniform_vartime_unchecked_generated] -/
#guard_msgs in
#check_witness MlDsaSignApi.sign_44_returns using witness.dsa.signReturns44 with [
  rind.aarch64.mldsa_rej_uniform_eta2_vartime_generated, rind.aarch64.mldsa_rej_uniform_eta4_vartime_generated,
  rind.aarch64.mldsa_rej_uniform_vartime_unchecked_generated]

/-- info: 'rind.aarch64.MlDsaSignApi.sign_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_44_returns

/-- info: rind.aarch64.witness.dsa.signReturns65 witnesses rind.aarch64.MlDsaSignApi.sign_65_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok
       p]; additional axioms: [rind.aarch64.mldsa_rej_uniform_eta2_vartime_generated,
 rind.aarch64.mldsa_rej_uniform_eta4_vartime_generated,
 rind.aarch64.mldsa_rej_uniform_vartime_unchecked_generated] -/
#guard_msgs in
#check_witness MlDsaSignApi.sign_65_returns using witness.dsa.signReturns65 with [
  rind.aarch64.mldsa_rej_uniform_eta2_vartime_generated, rind.aarch64.mldsa_rej_uniform_eta4_vartime_generated,
  rind.aarch64.mldsa_rej_uniform_vartime_unchecked_generated]

/-- info: 'rind.aarch64.MlDsaSignApi.sign_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_65_returns

/-- info: rind.aarch64.witness.dsa.signReturns87 witnesses rind.aarch64.MlDsaSignApi.sign_87_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok
       p]; additional axioms: [rind.aarch64.mldsa_rej_uniform_eta2_vartime_generated,
 rind.aarch64.mldsa_rej_uniform_eta4_vartime_generated,
 rind.aarch64.mldsa_rej_uniform_vartime_unchecked_generated] -/
#guard_msgs in
#check_witness MlDsaSignApi.sign_87_returns using witness.dsa.signReturns87 with [
  rind.aarch64.mldsa_rej_uniform_eta2_vartime_generated, rind.aarch64.mldsa_rej_uniform_eta4_vartime_generated,
  rind.aarch64.mldsa_rej_uniform_vartime_unchecked_generated]

/-- info: 'rind.aarch64.MlDsaSignApi.sign_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_87_returns

/-- info: rind.aarch64.witness.dsa.verifyMu44 witnesses rind.aarch64.MlDsaVerifyFips.verify_mu_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_mu_44 using witness.dsa.verifyMu44

/-- info: 'rind.aarch64.MlDsaVerifyFips.verify_mu_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_mu_44

/-- info: rind.aarch64.witness.dsa.verifyMu65 witnesses rind.aarch64.MlDsaVerifyFips.verify_mu_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_mu_65 using witness.dsa.verifyMu65

/-- info: 'rind.aarch64.MlDsaVerifyFips.verify_mu_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_mu_65

/-- info: rind.aarch64.witness.dsa.verifyMu87 witnesses rind.aarch64.MlDsaVerifyFips.verify_mu_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_mu_87 using witness.dsa.verifyMu87

/-- info: 'rind.aarch64.MlDsaVerifyFips.verify_mu_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_mu_87

/-- info: rind.aarch64.witness.dsa.internal44 witnesses rind.aarch64.MlDsaVerifyFips.verify_internal_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_internal_44 using witness.dsa.internal44

/-- info: 'rind.aarch64.MlDsaVerifyFips.verify_internal_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_44

/-- info: rind.aarch64.witness.dsa.internalReturns44 witnesses rind.aarch64.MlDsaVerifyFips.verify_internal_44_returns; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_internal_44_returns using witness.dsa.internalReturns44

/-- info: 'rind.aarch64.MlDsaVerifyFips.verify_internal_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_44_returns

/-- info: rind.aarch64.witness.dsa.internal65 witnesses rind.aarch64.MlDsaVerifyFips.verify_internal_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_internal_65 using witness.dsa.internal65

/-- info: 'rind.aarch64.MlDsaVerifyFips.verify_internal_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_65

/-- info: rind.aarch64.witness.dsa.internalReturns65 witnesses rind.aarch64.MlDsaVerifyFips.verify_internal_65_returns; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_internal_65_returns using witness.dsa.internalReturns65

/-- info: 'rind.aarch64.MlDsaVerifyFips.verify_internal_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_65_returns

/-- info: rind.aarch64.witness.dsa.internal87 witnesses rind.aarch64.MlDsaVerifyFips.verify_internal_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_internal_87 using witness.dsa.internal87

/-- info: 'rind.aarch64.MlDsaVerifyFips.verify_internal_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_87

/-- info: rind.aarch64.witness.dsa.internalReturns87 witnesses rind.aarch64.MlDsaVerifyFips.verify_internal_87_returns; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_internal_87_returns using witness.dsa.internalReturns87

/-- info: 'rind.aarch64.MlDsaVerifyFips.verify_internal_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_87_returns

/-- info: rind.aarch64.witness.dsa.verify44 witnesses rind.aarch64.MlDsaApi.verify_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.verify_44 using witness.dsa.verify44

/-- info: 'rind.aarch64.MlDsaApi.verify_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaApi.verify_44

/-- info: rind.aarch64.witness.dsa.verifyReturns44 witnesses rind.aarch64.MlDsaApi.verify_44_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.verify_44_returns using witness.dsa.verifyReturns44

/-- info: 'rind.aarch64.MlDsaApi.verify_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaApi.verify_44_returns

/-- info: rind.aarch64.witness.dsa.verify65 witnesses rind.aarch64.MlDsaApi.verify_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.verify_65 using witness.dsa.verify65

/-- info: 'rind.aarch64.MlDsaApi.verify_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaApi.verify_65

/-- info: rind.aarch64.witness.dsa.verifyReturns65 witnesses rind.aarch64.MlDsaApi.verify_65_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.verify_65_returns using witness.dsa.verifyReturns65

/-- info: 'rind.aarch64.MlDsaApi.verify_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaApi.verify_65_returns

/-- info: rind.aarch64.witness.dsa.verify87 witnesses rind.aarch64.MlDsaApi.verify_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.verify_87 using witness.dsa.verify87

/-- info: 'rind.aarch64.MlDsaApi.verify_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaApi.verify_87

/-- info: rind.aarch64.witness.dsa.verifyReturns87 witnesses rind.aarch64.MlDsaApi.verify_87_returns; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.verify_87_returns using witness.dsa.verifyReturns87

/-- info: 'rind.aarch64.MlDsaApi.verify_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaApi.verify_87_returns

/-- info: rind.aarch64.witness.dsa.newKey witnesses rind.aarch64.MlDsaApi.new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.new_spec using witness.dsa.newKey

/-- info: 'rind.aarch64.MlDsaApi.new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaApi.new_spec

/-- info: rind.aarch64.witness.xwingCombiner witnesses rind.aarch64.XWing.combiner_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness XWing.combiner_spec using witness.xwingCombiner

/-- info: 'rind.aarch64.XWing.combiner_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms XWing.combiner_spec

/-- info: rind.aarch64.witness.xwingExpand witnesses rind.aarch64.XWing.expand_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness XWing.expand_spec using witness.xwingExpand

/-- info: 'rind.aarch64.XWing.expand_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms XWing.expand_spec

/-- info: rind.aarch64.witness.xwingGenerate witnesses rind.aarch64.XWing.xwing_generate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ o, low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok o,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness XWing.xwing_generate using witness.xwingGenerate

/-- info: 'rind.aarch64.XWing.xwing_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms XWing.xwing_generate

/-- info: rind.aarch64.witness.xwingFromSeed witnesses rind.aarch64.XWing.xwing_from_seed; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ o, low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness XWing.xwing_from_seed using witness.xwingFromSeed

/-- info: 'rind.aarch64.XWing.xwing_from_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms XWing.xwing_from_seed

/-- info: rind.aarch64.witness.xwingPublicKey witnesses rind.aarch64.XWing.xwing_public_key; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness XWing.xwing_public_key using witness.xwingPublicKey

/-- info: 'rind.aarch64.XWing.xwing_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XWing.xwing_public_key

/-- info: rind.aarch64.witness.xwingKeyBytes witnesses rind.aarch64.XWing.xwing_encapsulation_key_bytes; outside facts: [] -/
#guard_msgs in
#check_witness XWing.xwing_encapsulation_key_bytes using witness.xwingKeyBytes

/-- info: 'rind.aarch64.XWing.xwing_encapsulation_key_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XWing.xwing_encapsulation_key_bytes

/-- info: rind.aarch64.witness.xwingParseKey witnesses rind.aarch64.XWing.xwing_parse_encapsulation_key; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness XWing.xwing_parse_encapsulation_key using witness.xwingParseKey

/-- info: 'rind.aarch64.XWing.xwing_parse_encapsulation_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XWing.xwing_parse_encapsulation_key

theorem rind.aarch64.witness.xwingEncapsulate (h : Runs) (h3 : RunsSha3)
    (hc : NoCurveIfma) (hf : getrandom.Returns 64#usize) : hypotheses_of% XWing.xwing_encapsulate :=
  xwingEncapsulateOf (o := none) h h3 hc hc hf

/-- info: rind.aarch64.witness.xwingEncapsulate witnesses rind.aarch64.XWing.xwing_encapsulate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 64#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness XWing.xwing_encapsulate using witness.xwingEncapsulate

/-- info: 'rind.aarch64.XWing.xwing_encapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519_spec_generated,
 curve25519_x25519base_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms XWing.xwing_encapsulate

/-- info: rind.aarch64.witness.chachaKey witnesses rind.aarch64.XWing.xwing_parse_ciphertext; outside facts: [] -/
#guard_msgs in
#check_witness XWing.xwing_parse_ciphertext using witness.chachaKey

/-- info: 'rind.aarch64.XWing.xwing_parse_ciphertext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XWing.xwing_parse_ciphertext

/-- info: rind.aarch64.witness.xwingDecapsulate witnesses rind.aarch64.XWing.xwing_decapsulate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness XWing.xwing_decapsulate using witness.xwingDecapsulate

/-- info: 'rind.aarch64.XWing.xwing_decapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms XWing.xwing_decapsulate

/-- info: rind.aarch64.witness.montMul witnesses rind.aarch64.mont_mul_spec; outside facts: [] -/
#guard_msgs in
#check_witness mont_mul_spec using witness.montMul

/-- info: 'rind.aarch64.mont_mul_spec' depends on axioms: [propext, Classical.choice, Quot.sound, mul_mont_spec_generated] -/
#guard_msgs in
#print axioms mont_mul_spec

/-- info: rind.aarch64.witness.montSqr witnesses rind.aarch64.mont_sqr_spec; outside facts: [] -/
#guard_msgs in
#check_witness mont_sqr_spec using witness.montSqr

/-- info: 'rind.aarch64.mont_sqr_spec' depends on axioms: [propext, Classical.choice, Quot.sound, mul_mont_spec_generated] -/
#guard_msgs in
#print axioms mont_sqr_spec

/-- info: rind.aarch64.witness.montProducts witnesses rind.aarch64.mont_products; outside facts: [] -/
#guard_msgs in
#check_witness mont_products using witness.montProducts

/-- info: 'rind.aarch64.mont_products' depends on axioms: [propext, Classical.choice, Quot.sound, mul_mont_spec_generated] -/
#guard_msgs in
#print axioms mont_products

/-- info: rind.aarch64.witness.slh.verify witnesses rind.aarch64.SlhDsaApi.api_verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness SlhDsaApi.api_verify_spec using witness.slh.verify

/-- info: 'rind.aarch64.SlhDsaApi.api_verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms SlhDsaApi.api_verify_spec

/-- info: rind.aarch64.witness.slh.sign witnesses rind.aarch64.SlhDsaSign.api_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 16#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness SlhDsaSign.api_sign_spec using witness.slh.sign

/-- info: 'rind.aarch64.SlhDsaSign.api_sign_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms SlhDsaSign.api_sign_spec

/-- info: rind.aarch64.witness.slh.generate witnesses rind.aarch64.SlhDsaSign.api_generate_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 48#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness SlhDsaSign.api_generate_spec using witness.slh.generate

/-- info: 'rind.aarch64.SlhDsaSign.api_generate_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms SlhDsaSign.api_generate_spec

/-- info: rind.aarch64.witness.slh.load witnesses rind.aarch64.SlhDsaSign.from_secret_key_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness SlhDsaSign.from_secret_key_spec using witness.slh.load

/-- info: 'rind.aarch64.SlhDsaSign.from_secret_key_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms SlhDsaSign.from_secret_key_spec

/-- info: rind.aarch64.witness.xwingApi.generate witnesses rind.aarch64.XWingApi.keygen; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ o, low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok o,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness XWingApi.keygen using witness.xwingApi.generate

/-- info: 'rind.aarch64.XWingApi.keygen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_spec_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 mlkem_tobytes_generated,
 mlkem_tomont_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms XWingApi.keygen

/-- info: rind.aarch64.witness.xwingApi.encapsulate witnesses rind.aarch64.XWingApi.encapsulate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 64#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok p]; additional axioms: [rind.aarch64.mlkem_tomont_generated] -/
#guard_msgs in
#check_witness XWingApi.encapsulate using witness.xwingApi.encapsulate with [rind.aarch64.mlkem_tomont_generated]

/-- info: 'rind.aarch64.XWingApi.encapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519_spec_generated,
 curve25519_x25519base_spec_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 mlkem_tobytes_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_check_ek_spec,
 vg_mlkem768_encaps_spec] -/
#guard_msgs in
#print axioms XWingApi.encapsulate

/-- info: rind.aarch64.witness.xwingApi.decapsulate witnesses rind.aarch64.XWingApi.decapsulate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check =
   Aeneas.Std.Result.ok
     none]; additional axioms: [rind.aarch64.curve25519_x25519base_spec_generated,
 rind.aarch64.mlkem_tobytes_generated,
 rind.aarch64.mlkem_tomont_generated] -/
#guard_msgs in
#check_witness XWingApi.decapsulate using witness.xwingApi.decapsulate with [
  rind.aarch64.curve25519_x25519base_spec_generated, rind.aarch64.mlkem_tobytes_generated,
  rind.aarch64.mlkem_tomont_generated]

/-- info: 'rind.aarch64.XWingApi.decapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 curve25519_x25519_spec_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms XWingApi.decapsulate

/-- info: rind.aarch64.witness.xwingApi.fromSeed witnesses rind.aarch64.XWingApi.from_seed; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ o, low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness XWingApi.from_seed using witness.xwingApi.fromSeed

/-- info: 'rind.aarch64.XWingApi.from_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_spec_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 mlkem_tobytes_generated,
 mlkem_tomont_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms XWingApi.from_seed

/-- info: rind.aarch64.witness.xwingApi.parse witnesses rind.aarch64.XWingApi.parse_encapsulation_key; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness XWingApi.parse_encapsulation_key using witness.xwingApi.parse

/-- info: 'rind.aarch64.XWingApi.parse_encapsulation_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 mlkem_tobytes_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_check_ek_spec] -/
#guard_msgs in
#print axioms XWingApi.parse_encapsulation_key

/-- info: rind.aarch64.witness.xwingApi.fromSeed witnesses rind.aarch64.XWingApi.from_seed_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ o, low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness XWingApi.from_seed_panic_free using witness.xwingApi.fromSeed

/-- info: 'rind.aarch64.XWingApi.from_seed_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_spec_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 mlkem_tobytes_generated,
 mlkem_tomont_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms XWingApi.from_seed_panic_free

/-- info: rind.aarch64.witness.xwingApi.parse witnesses rind.aarch64.XWingApi.encapsulation_key_new_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness XWingApi.encapsulation_key_new_panic_free using witness.xwingApi.parse

/-- info: 'rind.aarch64.XWingApi.encapsulation_key_new_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 mlkem_tobytes_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_check_ek_spec] -/
#guard_msgs in
#print axioms XWingApi.encapsulation_key_new_panic_free

/-- info: rind.aarch64.witness.xwingApi.decapsulate witnesses rind.aarch64.XWingApi.decapsulate_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check =
   Aeneas.Std.Result.ok
     none]; additional axioms: [rind.aarch64.curve25519_x25519base_spec_generated,
 rind.aarch64.mlkem_tobytes_generated,
 rind.aarch64.mlkem_tomont_generated] -/
#guard_msgs in
#check_witness XWingApi.decapsulate_panic_free using witness.xwingApi.decapsulate with [
  rind.aarch64.curve25519_x25519base_spec_generated, rind.aarch64.mlkem_tobytes_generated,
  rind.aarch64.mlkem_tomont_generated]

/-- info: 'rind.aarch64.XWingApi.decapsulate_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 curve25519_x25519_spec_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms XWingApi.decapsulate_panic_free

/-- info: rind.aarch64.witness.xwingApi.vgKeyChecks witnesses rind.aarch64.XWingApi.vgKeyPairChecks; outside facts: [] -/
#guard_msgs in
#check_witness XWingApi.vgKeyPairChecks using witness.xwingApi.vgKeyChecks

/-- info: 'rind.aarch64.XWingApi.vgKeyPairChecks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XWingApi.vgKeyPairChecks

/-- info: rind.aarch64.witness.xwingApi.vgChecks witnesses rind.aarch64.XWingApi.vgEncapsChecks; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness XWingApi.vgEncapsChecks using witness.xwingApi.vgChecks

/-- info: 'rind.aarch64.XWingApi.vgEncapsChecks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XWingApi.vgEncapsChecks

/-! Panic freedom: each hostile-input entry point's `PanicFree` corollary,
which rests on its total-correctness theorem's axioms and nothing more. -/

/-- info: rind.aarch64.witness.p256FromScalar witnesses rind.aarch64.p256_from_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p256_from_pkcs8_panic_free using witness.p256FromScalar

/-- info: 'rind.aarch64.p256_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmulbase_spec_generated,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_from_pkcs8_panic_free

/-- info: rind.aarch64.witness.p256FromScalar witnesses rind.aarch64.p256_from_sec1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p256_from_sec1_panic_free using witness.p256FromScalar

/-- info: 'rind.aarch64.p256_from_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmulbase_spec_generated,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_from_sec1_panic_free

/-- info: rind.aarch64.witness.p384FromScalar witnesses rind.aarch64.p384_from_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p384_from_pkcs8_panic_free using witness.p384FromScalar

/-- info: 'rind.aarch64.p384_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_from_pkcs8_panic_free

/-- info: rind.aarch64.witness.p384FromScalar witnesses rind.aarch64.p384_from_sec1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p384_from_sec1_panic_free using witness.p384FromScalar

/-- info: 'rind.aarch64.p384_from_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_from_sec1_panic_free

/-- info: rind.aarch64.witness.p521FromScalar witnesses rind.aarch64.p521_from_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness p521_from_pkcs8_panic_free using witness.p521FromScalar

/-- info: 'rind.aarch64.p521_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_from_pkcs8_panic_free

/-- info: rind.aarch64.witness.p521FromScalar witnesses rind.aarch64.p521_from_sec1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness p521_from_sec1_panic_free using witness.p521FromScalar

/-- info: 'rind.aarch64.p521_from_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_from_sec1_panic_free

/-- info: rind.aarch64.witness.p256EcdsaLoad witnesses rind.aarch64.p256_ecdsa_from_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p256_ecdsa_from_pkcs8_panic_free using witness.p256EcdsaLoad

/-- info: 'rind.aarch64.p256_ecdsa_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmulbase_spec_generated,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_from_pkcs8_panic_free

/-- info: rind.aarch64.witness.p256EcdsaLoad witnesses rind.aarch64.p256_ecdsa_from_sec1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p256_ecdsa_from_sec1_panic_free using witness.p256EcdsaLoad

/-- info: 'rind.aarch64.p256_ecdsa_from_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmulbase_spec_generated,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_from_sec1_panic_free

/-- info: rind.aarch64.witness.p384EcdsaLoad witnesses rind.aarch64.p384_ecdsa_from_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p384_ecdsa_from_pkcs8_panic_free using witness.p384EcdsaLoad

/-- info: 'rind.aarch64.p384_ecdsa_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_from_pkcs8_panic_free

/-- info: rind.aarch64.witness.p384EcdsaLoad witnesses rind.aarch64.p384_ecdsa_from_sec1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p384_ecdsa_from_sec1_panic_free using witness.p384EcdsaLoad

/-- info: 'rind.aarch64.p384_ecdsa_from_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_from_sec1_panic_free

/-- info: rind.aarch64.witness.p521EcdsaLoad witnesses rind.aarch64.p521_ecdsa_from_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p521_ecdsa_from_pkcs8_panic_free using witness.p521EcdsaLoad

/-- info: 'rind.aarch64.p521_ecdsa_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_from_pkcs8_panic_free

/-- info: rind.aarch64.witness.p521EcdsaLoad witnesses rind.aarch64.p521_ecdsa_from_sec1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p521_ecdsa_from_sec1_panic_free using witness.p521EcdsaLoad

/-- info: 'rind.aarch64.p521_ecdsa_from_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_from_sec1_panic_free

/-- info: rind.aarch64.witness.p256EcdsaNew witnesses rind.aarch64.p256_ecdsa_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness p256_ecdsa_verify_panic_free using witness.p256EcdsaNew

/-- info: 'rind.aarch64.p256_ecdsa_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 vg_p256_verify_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_verify_panic_free

/-- info: rind.aarch64.witness.p256EcdsaNew witnesses rind.aarch64.p256_ecdsa_verify_asn1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness p256_ecdsa_verify_asn1_panic_free using witness.p256EcdsaNew

/-- info: 'rind.aarch64.p256_ecdsa_verify_asn1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_same_x_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 vg_p256_verify_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_verify_asn1_panic_free

/-- info: rind.aarch64.witness.p384EcdsaNew witnesses rind.aarch64.p384_ecdsa_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness p384_ecdsa_verify_panic_free using witness.p384EcdsaNew

/-- info: 'rind.aarch64.p384_ecdsa_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_verify_spec,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_verify_panic_free

/-- info: rind.aarch64.witness.p384EcdsaNew witnesses rind.aarch64.p384_ecdsa_verify_asn1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness p384_ecdsa_verify_asn1_panic_free using witness.p384EcdsaNew

/-- info: 'rind.aarch64.p384_ecdsa_verify_asn1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_same_x_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_verify_spec,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_verify_asn1_panic_free

/-- info: rind.aarch64.witness.p521EcdsaNew witnesses rind.aarch64.p521_ecdsa_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness p521_ecdsa_verify_panic_free using witness.p521EcdsaNew

/-- info: 'rind.aarch64.p521_ecdsa_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 compress_aligned_spec,
 p521_jadd_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms p521_ecdsa_verify_panic_free

/-- info: rind.aarch64.witness.p521EcdsaNew witnesses rind.aarch64.p521_ecdsa_verify_asn1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness p521_ecdsa_verify_asn1_panic_free using witness.p521EcdsaNew

/-- info: 'rind.aarch64.p521_ecdsa_verify_asn1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 compress_aligned_spec,
 p521_jadd_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms p521_ecdsa_verify_asn1_panic_free

/-- info: rind.aarch64.witness.ed25519Parse witnesses rind.aarch64.ed25519_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 low.aarch64.curve25519_avx_ifma.Curve25519AvxIfma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness ed25519_verify_panic_free using witness.ed25519Parse

/-- info: 'rind.aarch64.ed25519_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_neg_p25519_spec_generated,
 compress_aligned_spec,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms ed25519_verify_panic_free

/-- info: rind.aarch64.witness.x25519Agree witnesses rind.aarch64.x25519_agree_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness x25519_agree_panic_free using witness.x25519Agree

/-- info: 'rind.aarch64.x25519_agree_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_eq_spec_generated,
 curve25519_x25519_spec_generated] -/
#guard_msgs in
#print axioms x25519_agree_panic_free

/-- info: rind.aarch64.witness.p256Agree witnesses rind.aarch64.p256_agree_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p256_agree_panic_free using witness.p256Agree

/-- info: 'rind.aarch64.p256_agree_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmul_spec_generated,
 vg_p256_ecdh_spec] -/
#guard_msgs in
#print axioms p256_agree_panic_free

/-- info: rind.aarch64.witness.p384Agree witnesses rind.aarch64.p384_agree_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness p384_agree_panic_free using witness.p384Agree

/-- info: 'rind.aarch64.p384_agree_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjscalarmul_spec_generated] -/
#guard_msgs in
#print axioms p384_agree_panic_free

/-- info: rind.aarch64.witness.p521Agree witnesses rind.aarch64.p521_agree_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness p521_agree_panic_free using witness.p521Agree

/-- info: 'rind.aarch64.p521_agree_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jscalarmul_spec_generated] -/
#guard_msgs in
#print axioms p521_agree_panic_free

/-- info: rind.aarch64.witness.aesGcmOpen witnesses rind.aarch64.aes_gcm_open_panic_free; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness aes_gcm_open_panic_free using witness.aesGcmOpen

/-- info: 'rind.aarch64.aes_gcm_open_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes128_gcm_dec_alt_spec_generated,
 aes128_gcm_dec_spec_generated,
 aes128_gcm_enc_alt_spec_generated,
 aes128_gcm_enc_spec_generated,
 aes256_gcm_dec_alt_spec_generated,
 aes256_gcm_dec_spec_generated,
 aes256_gcm_enc_alt_spec_generated,
 aes256_gcm_enc_spec_generated,
 aesv8_gcm_8x_dec_192_spec,
 aesv8_gcm_8x_enc_192_spec,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 vg_aes_gcm_open_with_powers_aes_spec,
 vg_aes_gcm_store_powers_aes_spec] -/
#guard_msgs in
#print axioms aes_gcm_open_panic_free

/-- info: rind.aarch64.witness.aesGcmOpenTag witnesses rind.aarch64.aes_gcm_open_separate_tag_panic_free; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness aes_gcm_open_separate_tag_panic_free using witness.aesGcmOpenTag

/-- info: 'rind.aarch64.aes_gcm_open_separate_tag_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes128_gcm_dec_alt_spec_generated,
 aes128_gcm_dec_spec_generated,
 aes128_gcm_enc_alt_spec_generated,
 aes128_gcm_enc_spec_generated,
 aes256_gcm_dec_alt_spec_generated,
 aes256_gcm_dec_spec_generated,
 aes256_gcm_enc_alt_spec_generated,
 aes256_gcm_enc_spec_generated,
 aesv8_gcm_8x_dec_192_spec,
 aesv8_gcm_8x_enc_192_spec,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 vg_aes_gcm_open_with_powers_aes_spec,
 vg_aes_gcm_store_powers_aes_spec] -/
#guard_msgs in
#print axioms aes_gcm_open_separate_tag_panic_free

/-- info: rind.aarch64.witness.gcmOpen witnesses rind.aarch64.gcm_key_open_panic_free; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness gcm_key_open_panic_free using witness.gcmOpen

/-- info: 'rind.aarch64.gcm_key_open_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes128_gcm_dec_alt_spec_generated,
 aes128_gcm_dec_spec_generated,
 aes128_gcm_enc_alt_spec_generated,
 aes128_gcm_enc_spec_generated,
 aes256_gcm_dec_alt_spec_generated,
 aes256_gcm_dec_spec_generated,
 aes256_gcm_enc_alt_spec_generated,
 aes256_gcm_enc_spec_generated,
 aesv8_gcm_8x_dec_192_spec,
 aesv8_gcm_8x_enc_192_spec,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 vg_aes_gcm_open_with_powers_aes_spec,
 vg_aes_gcm_store_powers_aes_spec] -/
#guard_msgs in
#print axioms gcm_key_open_panic_free

/-- info: rind.aarch64.witness.gcmOpenTag witnesses rind.aarch64.gcm_key_open_separate_tag_panic_free; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw)) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness gcm_key_open_separate_tag_panic_free using witness.gcmOpenTag

/-- info: 'rind.aarch64.gcm_key_open_separate_tag_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes128_gcm_dec_alt_spec_generated,
 aes128_gcm_dec_spec_generated,
 aes128_gcm_enc_alt_spec_generated,
 aes128_gcm_enc_spec_generated,
 aes256_gcm_dec_alt_spec_generated,
 aes256_gcm_dec_spec_generated,
 aes256_gcm_enc_alt_spec_generated,
 aes256_gcm_enc_spec_generated,
 aesv8_gcm_8x_dec_192_spec,
 aesv8_gcm_8x_enc_192_spec,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 vg_aes_gcm_open_with_powers_aes_spec,
 vg_aes_gcm_store_powers_aes_spec] -/
#guard_msgs in
#print axioms gcm_key_open_separate_tag_panic_free

/-- info: rind.aarch64.witness.chachaOpen witnesses rind.aarch64.chacha20_poly1305_open_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     symmetric.low.aarch64.cpu.HaveSve2.check =
       Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.aarch64.vg_chacha20_poly1305_open_sve2_spec] -/
#guard_msgs in
#check_witness chacha20_poly1305_open_panic_free using witness.chachaOpen
  with [vg_chacha20_poly1305_open_sve2_spec]

/-- info: 'rind.aarch64.chacha20_poly1305_open_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_open_panic_free

/-- info: rind.aarch64.witness.chachaOpenTag witnesses rind.aarch64.chacha20_poly1305_open_separate_tag_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     symmetric.low.aarch64.cpu.HaveSve2.check =
       Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.aarch64.vg_chacha20_poly1305_open_sve2_spec] -/
#guard_msgs in
#check_witness chacha20_poly1305_open_separate_tag_panic_free using witness.chachaOpenTag
  with [vg_chacha20_poly1305_open_sve2_spec]

/-- info: 'rind.aarch64.chacha20_poly1305_open_separate_tag_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_open_separate_tag_panic_free

/-- info: rind.aarch64.witness.randomNonceOpen witnesses rind.aarch64.randomized_nonce_key_open_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     symmetric.low.aarch64.cpu.HaveSve2.check =
       Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.aarch64.vg_chacha20_poly1305_open_sve2_spec] -/
#guard_msgs in
#check_witness randomized_nonce_key_open_panic_free using witness.randomNonceOpen
  with [vg_chacha20_poly1305_open_sve2_spec]

/-- info: 'rind.aarch64.randomized_nonce_key_open_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms randomized_nonce_key_open_panic_free

/-- info: rind.aarch64.witness.kekUnwrapKey witnesses rind.aarch64.kek_unwrap_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ hw, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some hw),
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness kek_unwrap_panic_free using witness.kekUnwrapKey

/-- info: 'rind.aarch64.kek_unwrap_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated] -/
#guard_msgs in
#print axioms kek_unwrap_panic_free

/-- info: rind.aarch64.witness.kem.ciphertextNew witnesses rind.aarch64.mlkem_ciphertext_new_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness mlkem_ciphertext_new_panic_free using witness.kem.ciphertextNew

/-- info: 'rind.aarch64.mlkem_ciphertext_new_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mlkem_ciphertext_new_panic_free

/-- info: rind.aarch64.witness.kem.newKey witnesses rind.aarch64.mlkem_encapsulation_key_new_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness mlkem_encapsulation_key_new_panic_free using witness.kem.newKey

/-- info: 'rind.aarch64.mlkem_encapsulation_key_new_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 mlkem_tobytes_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_check_ek_spec] -/
#guard_msgs in
#print axioms mlkem_encapsulation_key_new_panic_free

/-- info: rind.aarch64.witness.kem.newKey witnesses rind.aarch64.mlkem_decapsulation_key_new_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness mlkem_decapsulation_key_new_panic_free using witness.kem.newKey

/-- info: 'rind.aarch64.mlkem_decapsulation_key_new_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 mlkem_tobytes_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms mlkem_decapsulation_key_new_panic_free

/-- info: rind.aarch64.witness.mlkemDecapPanicFree witnesses rind.aarch64.mlkem_decapsulate_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness mlkem_decapsulate_panic_free using witness.mlkemDecapPanicFree

/-- info: 'rind.aarch64.mlkem_decapsulate_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms mlkem_decapsulate_panic_free

/-- info: rind.aarch64.witness.xwingCiphertext witnesses rind.aarch64.xwing_ciphertext_new_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness xwing_ciphertext_new_panic_free using witness.xwingCiphertext

/-- info: 'rind.aarch64.xwing_ciphertext_new_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms xwing_ciphertext_new_panic_free

/-- info: rind.aarch64.witness.xwingParseKey witnesses rind.aarch64.xwing_encapsulation_key_new_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness xwing_encapsulation_key_new_panic_free using witness.xwingParseKey

/-- info: 'rind.aarch64.xwing_encapsulation_key_new_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms xwing_encapsulation_key_new_panic_free

/-- info: rind.aarch64.witness.xwingDecapsulate witnesses rind.aarch64.xwing_decapsulate_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness xwing_decapsulate_panic_free using witness.xwingDecapsulate

/-- info: 'rind.aarch64.xwing_decapsulate_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms xwing_decapsulate_panic_free

/-- info: rind.aarch64.witness.dsa.newKey witnesses rind.aarch64.mldsa_public_key_new_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa_public_key_new_panic_free using witness.dsa.newKey

/-- info: 'rind.aarch64.mldsa_public_key_new_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms mldsa_public_key_new_panic_free

/-- info: rind.aarch64.witness.dsa.spkiPanicFree witnesses rind.aarch64.mldsa_public_key_from_spki_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa_public_key_from_spki_panic_free using witness.dsa.spkiPanicFree

/-- info: 'rind.aarch64.mldsa_public_key_from_spki_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms mldsa_public_key_from_spki_panic_free

/-- info: rind.aarch64.witness.dsa.verifyReturns44 witnesses rind.aarch64.mldsa44_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa44_verify_panic_free using witness.dsa.verifyReturns44

/-- info: 'rind.aarch64.mldsa44_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms mldsa44_verify_panic_free

/-- info: rind.aarch64.witness.dsa.verifyReturns65 witnesses rind.aarch64.mldsa65_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa65_verify_panic_free using witness.dsa.verifyReturns65

/-- info: 'rind.aarch64.mldsa65_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms mldsa65_verify_panic_free

/-- info: rind.aarch64.witness.dsa.verifyReturns87 witnesses rind.aarch64.mldsa87_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa87_verify_panic_free using witness.dsa.verifyReturns87

/-- info: 'rind.aarch64.mldsa87_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms mldsa87_verify_panic_free

/-- info: rind.aarch64.witness.dsa.fromSecret44 witnesses rind.aarch64.mldsa44_from_secret_key_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa44_from_secret_key_panic_free using witness.dsa.fromSecret44

/-- info: 'rind.aarch64.mldsa44_from_secret_key_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms mldsa44_from_secret_key_panic_free

/-- info: rind.aarch64.witness.dsa.fromSecret65 witnesses rind.aarch64.mldsa65_from_secret_key_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa65_from_secret_key_panic_free using witness.dsa.fromSecret65

/-- info: 'rind.aarch64.mldsa65_from_secret_key_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms mldsa65_from_secret_key_panic_free

/-- info: rind.aarch64.witness.dsa.fromSecret87 witnesses rind.aarch64.mldsa87_from_secret_key_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa87_from_secret_key_panic_free using witness.dsa.fromSecret87

/-- info: 'rind.aarch64.mldsa87_from_secret_key_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms mldsa87_from_secret_key_panic_free

/-- info: rind.aarch64.witness.slh.verify witnesses rind.aarch64.slhdsa_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness slhdsa_verify_panic_free using witness.slh.verify

/-- info: 'rind.aarch64.slhdsa_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_sha512_compress_sha512_spec] -/
#guard_msgs in
#print axioms slhdsa_verify_panic_free

/-- info: rind.witness.derBytesInput witnesses rind.der.ecdsa_sig_from_bytes_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.ecdsa_sig_from_bytes_panic_free using rind.witness.derBytesInput

/-- info: 'rind.der.ecdsa_sig_from_bytes_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.ecdsa_sig_from_bytes_panic_free

/-- info: rind.witness.derFixedBuffer witnesses rind.der.der_to_fixed_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.der_to_fixed_panic_free using rind.witness.derFixedBuffer

/-- info: 'rind.der.der_to_fixed_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.der_to_fixed_panic_free

/-- info: rind.witness.derBytesInput witnesses rind.der.decode_rsa_public_key_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.decode_rsa_public_key_panic_free using rind.witness.derBytesInput

/-- info: 'rind.der.decode_rsa_public_key_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.decode_rsa_public_key_panic_free

/-- info: rind.witness.derWithAlgorithms witnesses rind.der.pkcs8_decode_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.pkcs8_decode_panic_free using rind.witness.derWithAlgorithms

/-- info: 'rind.der.pkcs8_decode_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.pkcs8_decode_panic_free

/-- info: rind.witness.derWithOid witnesses rind.der.sec1_decode_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.sec1_decode_panic_free using rind.witness.derWithOid

/-- info: 'rind.der.sec1_decode_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.sec1_decode_panic_free

/-- info: rind.witness.derWithOid witnesses rind.der.sec1_decode_pkcs8_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.sec1_decode_pkcs8_panic_free using rind.witness.derWithOid

/-- info: 'rind.der.sec1_decode_pkcs8_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.sec1_decode_pkcs8_panic_free

/-- info: rind.witness.derWithAlgorithms witnesses rind.der.spki_decode_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.spki_decode_panic_free using rind.witness.derWithAlgorithms

/-- info: 'rind.der.spki_decode_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.spki_decode_panic_free

/-- info: rind.witness.derBytesInput witnesses rind.der.pkcs1_components_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.pkcs1_components_panic_free using rind.witness.derBytesInput

/-- info: 'rind.der.pkcs1_components_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.pkcs1_components_panic_free

/-- info: rind.witness.derBytesInput witnesses rind.der.spki_components_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.spki_components_panic_free using rind.witness.derBytesInput

/-- info: 'rind.der.spki_components_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.spki_components_panic_free

/-- info: rind.witness.derBytesInput witnesses rind.der.private_components_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.private_components_panic_free using rind.witness.derBytesInput

/-- info: 'rind.der.private_components_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.private_components_panic_free

/-- info: rind.witness.derBytesInput witnesses rind.der.pkcs8_private_components_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.pkcs8_private_components_panic_free using rind.witness.derBytesInput

/-- info: 'rind.der.pkcs8_private_components_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.pkcs8_private_components_panic_free

/-- info: rind.aarch64.witness.md5Digest witnesses rind.aarch64.md5_digest_api_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness md5_digest_api_spec using witness.md5Digest

/-- info: 'rind.aarch64.md5_digest_api_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms md5_digest_api_spec

/-- info: rind.aarch64.witness.md5Context witnesses rind.aarch64.md5_context_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness md5_context_spec using witness.md5Context

/-- info: 'rind.aarch64.md5_context_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms md5_context_spec

/-- info: rind.witness.noArguments witnesses Rind.Argon2.Aarch64.dispatch_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.Aarch64.dispatch_spec using rind.witness.noArguments

/-- info: 'Rind.Argon2.Aarch64.dispatch_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.Aarch64.dispatch_spec

/-- info: Rind.Argon2.apiWitness witnesses Rind.Argon2.Aarch64.derive_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.Aarch64.derive_spec using Rind.Argon2.apiWitness

/-- info: 'Rind.Argon2.Aarch64.derive_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.Aarch64.derive_spec

/-- info: Rind.Argon2.apiWitness witnesses Rind.Argon2.Aarch64.verify_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.Aarch64.verify_spec using Rind.Argon2.apiWitness

/-- info: 'Rind.Argon2.Aarch64.verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated] -/
#guard_msgs in
#print axioms Rind.Argon2.Aarch64.verify_spec
