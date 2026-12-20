module
import Rind.HypothesisWitness
public import Rind.Aarch64.ChaCha20Poly1305Audit
public import Rind.Aarch64.ChaCha20Audit
import all Rind.FunsExternal
import all Rind.Aarch64.FunsExternal
public import Rind.Aarch64.AssemblyWitnesses
public import Rind.Aarch64.ChaChaApiWitnesses
public import Rind.Aarch64.EcdsaPublicWitnesses
public import Rind.Aarch64.GcmWitnesses
public import Rind.Aarch64.AgreementWitnesses
public import Rind.Aarch64.ChaChaDispatchWitnesses
public import Rind.Aarch64.Ed25519Witnesses
public import Rind.Aarch64.Ed448Witnesses
public import Rind.Aarch64.KwWitnesses
public import Rind.Aarch64.Pbkdf2Witnesses
public import Rind.Aarch64.MlKemPolyWitnesses
public import Rind.Aarch64.MlDsaWitnesses
public import Rind.Aarch64.MlDsaApiWitnesses
public import Rind.Aarch64.SlhDsaWitnesses
public import Rind.Aarch64.AesWitnesses
public import Rind.Aarch64.DispatchWitnesses
public import Rind.Aarch64.MlKemWitnesses
public import Rind.SpecWitnesses
public import Rind.Aarch64.RsaWitnesses
public import Rind.Aarch64.RsaApiWitnesses
public import Rind.Aarch64.RngWitnesses
public import Rind.Aarch64.ChaChaWitnesses
public import Rind.Aarch64.HashWitnesses
public import Rind.Aarch64.KdfWitnesses
public import Rind.Aarch64.HpkeWitnesses
public import Rind.Aarch64.MlKemApiWitnesses
public import Rind.Aarch64.Sha3Witnesses
public import Rind.Aarch64.XWingWitnesses
import all Rind.Aarch64.Aes.FunsExternal
import all Rind.Aarch64.ChaCha20.FunsExternal
public import Rind.Aarch64.Argon2
public import Rind.Aarch64.Md5
public import Rind.Aarch64.PanicFree
import Rind.Aarch64.Generated.CompareBytes
import Rind.Aarch64.Generated.CompareFixed
import Rind.Aarch64.Generated.MixAddP256
import Rind.Aarch64.Generated.MixAddP384
public import Rind.Aarch64.Generated.S2nBignum
public import Rind.Aarch64.Generated.S2nCurve25519
public import Rind.Aarch64.Generated.S2nNist
public import Rind.Aarch64.X25519Agreement
public import Rind.Aarch64.P384
public import Rind.Aarch64.P384Keygen
public import Rind.Aarch64.P521
public import Rind.Aarch64.P521Keygen
public import Rind.Aarch64.P256AgreementKeyLoad
public import Rind.Aarch64.P384AgreementKeyLoad
public import Rind.Aarch64.P521AgreementKeyLoad
public import Rind.Aarch64.Sha512
public import Rind.Aarch64.Pbkdf2
public import Rind.Aarch64.Pbkdf2Vg
public import Rind.Aarch64.P256
public import Rind.Aarch64.ChaCha20
public import Rind.Aarch64.Ed25519
public import Rind.Aarch64.Ed25519Verify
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
public import Rind.Aarch64.BignumEqCt
public import Rind.Aarch64.BignumCmpLtCt
public import Rind.Aarch64.BignumMuxCt
public import Rind.Aarch64.BignumModAddCt
public import Rind.Aarch64.BignumModSubCt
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
public import Rind.Aarch64.HpkeConstructors
public import Rind.Aarch64.ChaCha20Poly1305
public import Rind.Aarch64.VgChaCha20Poly1305
public import Rind.Aarch64.ChaCha20Neon
public import Rind.Aarch64.RsaMont
public import Rind.Aarch64.VgChaCha20Poly1305Ct
public import Rind.Aarch64.VgMlKem768Ct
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
sampling, plus `aapcs64_call` for rind's Lean multiply-accumulate proofs
in `Rind.Aarch64.MlDsaAccAsm`; for the SHA-512 family, for HMAC,
HKDF, and PBKDF2, which cover SHA-384 and SHA-512, and for Ed25519's hashes,
aws-lc's scalar routine's in `Rind.Aarch64.AwsLc` and, on the SHA-512
instructions, pyca/verified-garbage's Lean proof of its block function,
which `Rind.Aarch64.VgSha512` restates; both generated SHA-256 wrapper
axioms in `Rind.Aarch64.Generated.Sha256Hw` and `Rind.Aarch64.Generated.Sha256Scalar`,
which `admin/prove lean` derives from the assembly proofs, for the theorems
over every HMAC algorithm; the generated contracts of the Lean comparison proofs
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
For mixed addition, `Rind.Aarch64.S2nNist` combines the unequal-point
contracts with `Generated.MixAddP256` and `Generated.MixAddP384`, derived
from the Lean proofs in `Rind.Aarch64.MixAsm`, to cover equal and opposite
inputs too.
P-384's comb table select rests on no axiom, only on the hand model in
`Rind.Aarch64.PointSelectModel`. The PMULL GHASH's table and `Ghash::add`, and
AES-GCM's counter blocks and its `tagged_from` and `tagged` on short messages
with the crypto extension's key, rest on no axiom, only on the hand model in
`Rind.Aarch64.AesGcmModel`. The all-length `tagged_from` and `tagged` proofs,
and the AEAD API and `gcm::Key` above them, rest also on s2n-bignum's
stitched kernels' contracts for AES-128 and AES-256 keys, the `_alt` ones'
taking their address bound from the compare `stitched` makes before running
one, `KernelBuffersLow` in the hand model, and on `aapcs64_call` in
`Rind.Aarch64.AesGcm192` for the Lean proofs of rind's copies of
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
ChaCha20-Poly1305's one pass uses `aapcs64_call` for both backends.
`Rind.Aarch64.ChaCha20Poly1305Audit` supplies the checked SVE2 and NEON
executions. Where aws-lc's routines run, `Rind.Aarch64.ChaCha20Poly1305`
uses `seal_correct` and `open_correct` and the constant-time compare proofs.
The Rust object bound
on the AAD and the message counter bound imply both length premises.
`admin/prove lean` checks the program bytes in the Linux build and
`admin/apple-bytes` in Apple's. The AEAD API above
it rests on none, taking the one pass as the hypotheses `Seals` and `Opens`.
Its two theorems that VG's SVE2 routines are constant time under their contracts,
in `Rind.Aarch64.VgChaCha20Poly1305Ct`, are used by no theorem about rind's
wrappers.
The same holds for the three AES-192-GCM theorems in `Rind.Aarch64.VgAesGcmCt`
and the four encapsulation theorems in `Rind.Aarch64.VgMlKem768Ct`.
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
ChaCha20's `apply_keystream` rests on the registered executions of
pyca/verified-garbage's routines, which `Rind.Aarch64.ChaCha20Audit` applies
through `aapcs64_call` to the wrappers in `Rind.Aarch64.VgChaCha20`.
`Rind.Aarch64.ChaCha20Neon` proves rind's NEON code's contract, `Neon`, over
`Rind.Aarch64.Neon`'s models of the NEON intrinsics, which
`admin/neon-vectors.rs` tests against the CPU, and the hand models of its three
transmutes in `Rind.Aarch64.ChaCha20NeonModel`, which the spec server runs
against Rust word rotations and bytewise XOR.
Four-way SHA-256 compression also uses those intrinsic models and the
quote-checked block model in `Rind.Aarch64.Sha256x4Model`.
RSA's Montgomery products rest on the axiom in `Rind.Aarch64.RsaMont` that
restates rind's HOL Light proof of aws-lc's `bn_mul_mont`. `admin/apple-bytes`
checks that Apple's build holds the same bytes. The axiom trusts that Linux
and macOS user-space addresses leave room for the 4x path's `x + 32` and
`m + 32` additions. RSA verification in `Rind.Aarch64.Rsa` also rests on the
generated axiom restating s2n-bignum's HOL Light proof of
`bignum_negmodinv`, and RSA public key loading on pyca/verified-garbage's
Lean proof of its `R² mod n` routine, which `Rind.Aarch64.VgRsa` uses.
SLH-DSA's key generation, signing, private key loading, and verification,
for every parameter set, rest on SHA-256's, the SHA-512 family's, and SHA-3's
axioms above. They take as hypotheses, which no axiom states, that each
hash's dispatch runs those routines (`Sha256Blocks`, `RunsSha512`,
`RunsSha3`), that the entry guard returns, what the parameter set's `Params`
impl is (`Consts`, `IsBytes`), since Aeneas cannot translate it, and that the
multilane hash glue, which Aeneas cannot translate either, is its models in
`Rind.Aarch64.SlhDsaGlue` (`Glue`), which `admin/prove` quote-checks against
the Rust. The random draws `KeyPair::generate` and `KeyPair::sign` take are
hypotheses, outside the functional spec.
MD5's digest API rests on no axiom, only on `Rind.Hide`'s hand model of
the optimiser barrier its steps run; `RunsMd5`, its hypothesis, states only
its entry checks.
A change here is a change to the trust base.
-/

/-- info: rind.aarch64.witness.sha256Compress witnesses rind.aarch64.sha256x4.block_spec; outside facts: [] -/
#guard_msgs in
#check_witness rind.aarch64.sha256x4.block_spec using witness.sha256Compress

/-- info: 'rind.aarch64.sha256x4.block_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.sha256x4.block_spec

/-- info: rind.aarch64.witness.x448Generate witnesses rind.aarch64.x448_generate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 56#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness x448_generate using witness.x448Generate

/-- info: 'rind.aarch64.x448_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve448.fiat_p448_add_spec,
 curve448.fiat_p448_carry_spec,
 curve448.fiat_p448_from_bytes_spec,
 curve448.fiat_p448_opp_spec,
 curve448.fiat_p448_relax_spec,
 curve448.fiat_p448_selectznz_spec,
 curve448.fiat_p448_sub_spec,
 curve448.fiat_p448_to_bytes_spec] -/
#guard_msgs in
#print axioms x448_generate

/-- info: rind.aarch64.witness.x448FromScalar witnesses rind.aarch64.x448_from_scalar; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness x448_from_scalar using witness.x448FromScalar

/-- info: 'rind.aarch64.x448_from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve448.fiat_p448_add_spec,
 curve448.fiat_p448_carry_spec,
 curve448.fiat_p448_from_bytes_spec,
 curve448.fiat_p448_opp_spec,
 curve448.fiat_p448_relax_spec,
 curve448.fiat_p448_selectznz_spec,
 curve448.fiat_p448_sub_spec,
 curve448.fiat_p448_to_bytes_spec] -/
#guard_msgs in
#print axioms x448_from_scalar

/-- info: rind.aarch64.witness.x448FromScalar witnesses rind.aarch64.x448_from_scalar_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness x448_from_scalar_panic_free using witness.x448FromScalar

/-- info: 'rind.aarch64.x448_from_scalar_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve448.fiat_p448_add_spec,
 curve448.fiat_p448_carry_spec,
 curve448.fiat_p448_from_bytes_spec,
 curve448.fiat_p448_opp_spec,
 curve448.fiat_p448_relax_spec,
 curve448.fiat_p448_selectznz_spec,
 curve448.fiat_p448_sub_spec,
 curve448.fiat_p448_to_bytes_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms x448_from_scalar_panic_free

/-- info: rind.aarch64.witness.x448FromScalar witnesses rind.aarch64.x448_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness x448_pkcs8_panic_free using witness.x448FromScalar

/-- info: 'rind.aarch64.x448_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve448.fiat_p448_add_spec,
 curve448.fiat_p448_carry_spec,
 curve448.fiat_p448_from_bytes_spec,
 curve448.fiat_p448_opp_spec,
 curve448.fiat_p448_relax_spec,
 curve448.fiat_p448_selectznz_spec,
 curve448.fiat_p448_sub_spec,
 curve448.fiat_p448_to_bytes_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms x448_pkcs8_panic_free

/-- info: rind.aarch64.witness.x448Public witnesses rind.aarch64.x448_public_key; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e,
     low.entry.Entry.new_public =
       Aeneas.Std.Result.ok
         e]; additional axioms: [rind.aarch64.curve448.fiat_p448_add_spec,
 rind.aarch64.curve448.fiat_p448_carry_spec,
 rind.aarch64.curve448.fiat_p448_from_bytes_spec,
 rind.aarch64.curve448.fiat_p448_opp_spec,
 rind.aarch64.curve448.fiat_p448_relax_spec,
 rind.aarch64.curve448.fiat_p448_selectznz_spec,
 rind.aarch64.curve448.fiat_p448_sub_spec,
 rind.aarch64.curve448.fiat_p448_to_bytes_spec] -/
#guard_msgs in
#check_witness x448_public_key using witness.x448Public with [curve448.fiat_p448_add_spec, curve448.fiat_p448_carry_spec, curve448.fiat_p448_from_bytes_spec, curve448.fiat_p448_opp_spec, curve448.fiat_p448_relax_spec, curve448.fiat_p448_selectznz_spec, curve448.fiat_p448_sub_spec, curve448.fiat_p448_to_bytes_spec]

/-- info: 'rind.aarch64.x448_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms x448_public_key

/-- info: rind.aarch64.witness.x448Agree witnesses rind.aarch64.x448_agree; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held =
   Aeneas.Std.Result.ok ()]; additional axioms: [rind.aarch64.curve448.fiat_p448_from_bytes_spec] -/
#guard_msgs in
#check_witness x448_agree using witness.x448Agree with [curve448.fiat_p448_from_bytes_spec]

/-- info: 'rind.aarch64.x448_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 curve448.fiat_p448_add_spec,
 curve448.fiat_p448_relax_spec,
 curve448.fiat_p448_selectznz_spec,
 curve448.fiat_p448_sub_spec,
 curve448.fiat_p448_to_bytes_spec] -/
#guard_msgs in
#print axioms x448_agree

/-- info: rind.aarch64.witness.x448Agree witnesses rind.aarch64.x448_agree_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held =
   Aeneas.Std.Result.ok ()]; additional axioms: [rind.aarch64.curve448.fiat_p448_from_bytes_spec] -/
#guard_msgs (whitespace := lax) in
#check_witness x448_agree_panic_free using witness.x448Agree with [curve448.fiat_p448_from_bytes_spec]

/-- info: 'rind.aarch64.x448_agree_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 curve448.fiat_p448_add_spec,
 curve448.fiat_p448_relax_spec,
 curve448.fiat_p448_selectznz_spec,
 curve448.fiat_p448_sub_spec,
 curve448.fiat_p448_to_bytes_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms x448_agree_panic_free

/-- info: rind.aarch64.witness.x448Secret witnesses rind.aarch64.x448_shared_secret; outside facts: [] -/
#guard_msgs in
#check_witness x448_shared_secret using witness.x448Secret

/-- info: 'rind.aarch64.x448_shared_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms x448_shared_secret

/-- info: rind.aarch64.curve448.witness.fromSeed witnesses rind.aarch64.curve448.Points.SigningKey.from_seed_spec; outside facts: [] -/
#guard_msgs in
#check_witness curve448.Points.SigningKey.from_seed_spec using curve448.witness.fromSeed

/-- info: 'rind.aarch64.curve448.Points.SigningKey.from_seed_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve448.fiat_p448_add_spec,
 curve448.fiat_p448_carry_spec,
 curve448.fiat_p448_opp_spec,
 curve448.fiat_p448_relax_spec,
 curve448.fiat_p448_selectznz_spec,
 curve448.fiat_p448_sub_spec,
 curve448.fiat_p448_to_bytes_spec] -/
#guard_msgs in
#print axioms curve448.Points.SigningKey.from_seed_spec

/-- info: rind.aarch64.curve448.witness.sign witnesses rind.aarch64.curve448.Points.SigningKey.sign_spec; outside facts: [] -/
#guard_msgs in
#check_witness curve448.Points.SigningKey.sign_spec using curve448.witness.sign

/-- info: 'rind.aarch64.curve448.Points.SigningKey.sign_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve448.fiat_p448_add_spec,
 curve448.fiat_p448_carry_spec,
 curve448.fiat_p448_opp_spec,
 curve448.fiat_p448_relax_spec,
 curve448.fiat_p448_selectznz_spec,
 curve448.fiat_p448_sub_spec,
 curve448.fiat_p448_to_bytes_spec] -/
#guard_msgs in
#print axioms curve448.Points.SigningKey.sign_spec

/-- info: rind.aarch64.curve448.witness.fromBytes witnesses rind.aarch64.curve448.Points.VerifyingKey.from_bytes_spec; outside facts: [] -/
#guard_msgs in
#check_witness curve448.Points.VerifyingKey.from_bytes_spec using curve448.witness.fromBytes

/-- info: 'rind.aarch64.curve448.Points.VerifyingKey.from_bytes_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 curve448.fiat_p448_add_spec,
 curve448.fiat_p448_carry_spec,
 curve448.fiat_p448_from_bytes_spec,
 curve448.fiat_p448_opp_spec,
 curve448.fiat_p448_relax_spec,
 curve448.fiat_p448_sub_spec,
 curve448.fiat_p448_to_bytes_spec] -/
#guard_msgs in
#print axioms curve448.Points.VerifyingKey.from_bytes_spec

/-- info: rind.aarch64.curve448.witness.verify witnesses rind.aarch64.curve448.Points.VerifyingKey.verify_spec; outside facts: [] -/
#guard_msgs in
#check_witness curve448.Points.VerifyingKey.verify_spec using curve448.witness.verify

/-- info: 'rind.aarch64.curve448.Points.VerifyingKey.verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 curve448.fiat_p448_add_spec,
 curve448.fiat_p448_carry_spec,
 curve448.fiat_p448_from_bytes_spec,
 curve448.fiat_p448_opp_spec,
 curve448.fiat_p448_relax_spec,
 curve448.fiat_p448_sub_spec,
 curve448.fiat_p448_to_bytes_spec] -/
#guard_msgs in
#print axioms curve448.Points.VerifyingKey.verify_spec

/-- info: rind.aarch64.curve448.witness.fromBytes witnesses rind.aarch64.curve448.ed448_pkcs8_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness curve448.ed448_pkcs8_panic_free using curve448.witness.fromBytes

/-- info: 'rind.aarch64.curve448.ed448_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve448.fiat_p448_add_spec,
 curve448.fiat_p448_carry_spec,
 curve448.fiat_p448_opp_spec,
 curve448.fiat_p448_relax_spec,
 curve448.fiat_p448_selectznz_spec,
 curve448.fiat_p448_sub_spec,
 curve448.fiat_p448_to_bytes_spec] -/
#guard_msgs in
#print axioms curve448.ed448_pkcs8_panic_free

/-- info: rind.aarch64.curve448.witness.fromBytes witnesses rind.aarch64.curve448.ed448_spki_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness curve448.ed448_spki_panic_free using curve448.witness.fromBytes

/-- info: 'rind.aarch64.curve448.ed448_spki_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 curve448.fiat_p448_add_spec,
 curve448.fiat_p448_carry_spec,
 curve448.fiat_p448_from_bytes_spec,
 curve448.fiat_p448_opp_spec,
 curve448.fiat_p448_relax_spec,
 curve448.fiat_p448_sub_spec,
 curve448.fiat_p448_to_bytes_spec] -/
#guard_msgs in
#print axioms curve448.ed448_spki_panic_free

/-- info: rind.aarch64.curve448.witness.wrongLength witnesses rind.aarch64.curve448.ed448_verify_wrong_length; outside facts: [] -/
#guard_msgs in
#check_witness curve448.ed448_verify_wrong_length using curve448.witness.wrongLength

/-- info: 'rind.aarch64.curve448.ed448_verify_wrong_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms curve448.ed448_verify_wrong_length

/-- info: rind.aarch64.curve448.witness.fromBytes witnesses rind.aarch64.curve448.ed448_verify_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness curve448.ed448_verify_panic_free using curve448.witness.fromBytes

/-- info: 'rind.aarch64.curve448.ed448_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 curve448.fiat_p448_add_spec,
 curve448.fiat_p448_carry_spec,
 curve448.fiat_p448_from_bytes_spec,
 curve448.fiat_p448_opp_spec,
 curve448.fiat_p448_relax_spec,
 curve448.fiat_p448_sub_spec,
 curve448.fiat_p448_to_bytes_spec] -/
#guard_msgs in
#print axioms curve448.ed448_verify_panic_free

/-- info: rind.aarch64.witness.hpke.x448_parse witnesses rind.aarch64.setup.x448_parse; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness setup.x448_parse using witness.hpke.x448_parse

/-- info: 'rind.aarch64.setup.x448_parse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve448.fiat_p448_from_bytes_spec] -/
#guard_msgs in
#print axioms setup.x448_parse

/-- info: rind.aarch64.witness.hpke.dh_derive_x448 witnesses rind.aarch64.setup.dh_derive_x448; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness setup.dh_derive_x448 using witness.hpke.dh_derive_x448

/-- info: 'rind.aarch64.setup.dh_derive_x448' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 vg_sha512_compress_sha512_ffi,
 curve448.fiat_p448_add_spec,
 curve448.fiat_p448_carry_spec,
 curve448.fiat_p448_from_bytes_spec,
 curve448.fiat_p448_opp_spec,
 curve448.fiat_p448_relax_spec,
 curve448.fiat_p448_selectznz_spec,
 curve448.fiat_p448_sub_spec,
 curve448.fiat_p448_to_bytes_spec] -/
#guard_msgs in
#print axioms setup.dh_derive_x448

/-- info: rind.aarch64.witness.hpke.load_x448 witnesses rind.aarch64.constructors.load_x448; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness constructors.load_x448 using witness.hpke.load_x448

/-- info: 'rind.aarch64.constructors.load_x448' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve448.fiat_p448_add_spec,
 curve448.fiat_p448_carry_spec,
 curve448.fiat_p448_from_bytes_spec,
 curve448.fiat_p448_opp_spec,
 curve448.fiat_p448_relax_spec,
 curve448.fiat_p448_selectznz_spec,
 curve448.fiat_p448_sub_spec,
 curve448.fiat_p448_to_bytes_spec] -/
#guard_msgs in
#print axioms constructors.load_x448

/-- info: rind.aarch64.witness.hpke.load_x448 witnesses rind.aarch64.constructors.load_x448_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness constructors.load_x448_panic_free using witness.hpke.load_x448

/-- info: 'rind.aarch64.constructors.load_x448_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve448.fiat_p448_add_spec,
 curve448.fiat_p448_carry_spec,
 curve448.fiat_p448_from_bytes_spec,
 curve448.fiat_p448_opp_spec,
 curve448.fiat_p448_relax_spec,
 curve448.fiat_p448_selectznz_spec,
 curve448.fiat_p448_sub_spec,
 curve448.fiat_p448_to_bytes_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms constructors.load_x448_panic_free

/-- info: rind.aarch64.witness.hpke.derive_x448 witnesses rind.aarch64.constructors.derive_x448; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness constructors.derive_x448 using witness.hpke.derive_x448

/-- info: 'rind.aarch64.constructors.derive_x448' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 vg_sha512_compress_sha512_ffi,
 curve448.fiat_p448_add_spec,
 curve448.fiat_p448_carry_spec,
 curve448.fiat_p448_from_bytes_spec,
 curve448.fiat_p448_opp_spec,
 curve448.fiat_p448_relax_spec,
 curve448.fiat_p448_selectznz_spec,
 curve448.fiat_p448_sub_spec,
 curve448.fiat_p448_to_bytes_spec] -/
#guard_msgs in
#print axioms constructors.derive_x448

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

/-- info: rind.aarch64.witness.x25519FromScalar witnesses rind.aarch64.x25519_from_scalar_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs (whitespace := lax) in
#check_witness x25519_from_scalar_panic_free using witness.x25519FromScalar

/-- info: 'rind.aarch64.x25519_from_scalar_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_spec_generated] -/
#guard_msgs (whitespace := lax) in
#print axioms x25519_from_scalar_panic_free

/-- info: rind.aarch64.witness.x25519FromScalar witnesses rind.aarch64.x25519_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs (whitespace := lax) in
#check_witness x25519_pkcs8_panic_free using witness.x25519FromScalar

/-- info: 'rind.aarch64.x25519_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_spec_generated] -/
#guard_msgs (whitespace := lax) in
#print axioms x25519_pkcs8_panic_free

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

/-- info: rind.aarch64.witness.x25519ParseAgree witnesses rind.aarch64.x25519_new_agree; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness x25519_new_agree using witness.x25519ParseAgree

/-- info: 'rind.aarch64.x25519_new_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_eq_spec_generated,
 curve25519_x25519_spec_generated] -/
#guard_msgs in
#print axioms x25519_new_agree

/-- info: rind.aarch64.witness.x25519ParseAgree witnesses rind.aarch64.x25519_from_spki_agree; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness x25519_from_spki_agree using witness.x25519ParseAgree

/-- info: 'rind.aarch64.x25519_from_spki_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_eq_spec_generated,
 curve25519_x25519_spec_generated] -/
#guard_msgs in
#print axioms x25519_from_spki_agree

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
 vg_p256_public_key_ffi] -/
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
 vg_p256_public_key_ffi] -/
#guard_msgs in
#print axioms p256_from_scalar

/-- info: rind.aarch64.witness.p256FromScalar witnesses rind.aarch64.p256_from_scalar_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t] -/
#guard_msgs (whitespace := lax) in
#check_witness p256_from_scalar_panic_free using witness.p256FromScalar

/-- info: 'rind.aarch64.p256_from_scalar_panic_free' depends on axioms: [propext,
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
 vg_p256_public_key_ffi] -/
#guard_msgs (whitespace := lax) in
#print axioms p256_from_scalar_panic_free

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
 vg_p256_public_key_ffi] -/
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
 vg_p256_public_key_ffi] -/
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
 vg_p256_ecdh_ffi] -/
#guard_msgs in
#print axioms p256_agree

/-- info: rind.aarch64.witness.p256ParseAgree witnesses rind.aarch64.p256_new_agree; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p256_new_agree using witness.p256ParseAgree

/-- info: 'rind.aarch64.p256_new_agree' depends on axioms: [propext,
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
 p256_scalarmul_spec_generated,
 vg_p256_ecdh_ffi] -/
#guard_msgs in
#print axioms p256_new_agree

/-- info: rind.aarch64.witness.p256ParseAgree witnesses rind.aarch64.p256_from_spki_agree; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p256_from_spki_agree using witness.p256ParseAgree

/-- info: 'rind.aarch64.p256_from_spki_agree' depends on axioms: [propext,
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
 p256_scalarmul_spec_generated,
 vg_p256_ecdh_ffi] -/
#guard_msgs in
#print axioms p256_from_spki_agree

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
 aapcs64_call,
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
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_ffi] -/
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
 aapcs64_call,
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
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_ffi] -/
#guard_msgs in
#print axioms p384_from_scalar

/-- info: rind.aarch64.witness.p384FromScalar witnesses rind.aarch64.p384_from_scalar_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t] -/
#guard_msgs (whitespace := lax) in
#check_witness p384_from_scalar_panic_free using witness.p384FromScalar

/-- info: 'rind.aarch64.p384_from_scalar_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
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
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_ffi] -/
#guard_msgs (whitespace := lax) in
#print axioms p384_from_scalar_panic_free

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
 aapcs64_call,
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
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_ffi] -/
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
 aapcs64_call,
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
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_ffi] -/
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

/-- info: rind.aarch64.witness.p384ParseAgree witnesses rind.aarch64.p384_new_agree; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness p384_new_agree using witness.p384ParseAgree

/-- info: 'rind.aarch64.p384_new_agree' depends on axioms: [propext,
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
 p384_montjscalarmul_spec_generated] -/
#guard_msgs in
#print axioms p384_new_agree

/-- info: rind.aarch64.witness.p384ParseAgree witnesses rind.aarch64.p384_from_spki_agree; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness p384_from_spki_agree using witness.p384ParseAgree

/-- info: 'rind.aarch64.p384_from_spki_agree' depends on axioms: [propext,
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
 p384_montjscalarmul_spec_generated] -/
#guard_msgs in
#print axioms p384_from_spki_agree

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
 vg_sha512_compress_sha512_ffi] -/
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
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#print axioms sha512_family_context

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
 sha256_block_data_order_nohw_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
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
 sha256_block_data_order_nohw_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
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
 aapcs64_call,
 compress_aligned_spec,
 ct_compare_bytes_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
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
 sha256_block_data_order_nohw_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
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
 sha256_block_data_order_nohw_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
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
 sha256_block_data_order_nohw_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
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
 sha256_block_data_order_nohw_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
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
 sha256_block_data_order_nohw_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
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
 sha256_block_data_order_nohw_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#print axioms kdf.hkdf_fill

/-- info: rind.aarch64.witness.expandHmac witnesses rind.aarch64.kdf.expand_hmac_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness kdf.expand_hmac_spec using witness.expandHmac

/-- info: 'rind.aarch64.kdf.expand_hmac_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#print axioms kdf.expand_hmac_spec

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
 sha256_block_data_order_nohw_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#print axioms kdf.prk_new_fill

/-- info: rind.aarch64.witness.hkdfAesGcm witnesses rind.aarch64.kdf.expand_aes_gcm_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness kdf.expand_aes_gcm_spec using witness.hkdfAesGcm

/-- info: 'rind.aarch64.kdf.expand_aes_gcm_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#print axioms kdf.expand_aes_gcm_spec

/-- info: rind.aarch64.witness.hkdfChaCha witnesses rind.aarch64.kdf.expand_chacha20_poly1305_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness kdf.expand_chacha20_poly1305_spec using witness.hkdfChaCha

/-- info: 'rind.aarch64.kdf.expand_chacha20_poly1305_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#print axioms kdf.expand_chacha20_poly1305_spec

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
 sha256_block_data_order_nohw_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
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
 aapcs64_call,
 compress_aligned_spec,
 ct_compare_bytes_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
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
 sha256_block_data_order_nohw_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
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
 sha256_block_data_order_nohw_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#print axioms kdf.exporter_export_spec

/-- info: rind.aarch64.witness.hpke.context_export_spec witnesses rind.aarch64.kdf.context_export_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness kdf.context_export_spec using witness.hpke.context_export_spec

/-- info: 'rind.aarch64.kdf.context_export_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#print axioms kdf.context_export_spec

/-- info: rind.aarch64.witness.hpke.sealing_step_spec witnesses rind.aarch64.kdf.sealing_step_spec; outside facts: [] -/
#guard_msgs in
#check_witness kdf.sealing_step_spec using witness.hpke.sealing_step_spec

/-- info: 'rind.aarch64.kdf.sealing_step_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kdf.sealing_step_spec

/-- info: rind.aarch64.witness.hpke.labeled_derive_seed_spec witnesses rind.aarch64.kdf.labeled_derive_seed_spec; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness kdf.labeled_derive_seed_spec using witness.hpke.labeled_derive_seed_spec

/-- info: 'rind.aarch64.kdf.labeled_derive_seed_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms kdf.labeled_derive_seed_spec

/-- info: rind.aarch64.witness.hpke.sender_seal_spec witnesses rind.aarch64.kdf.sender_seal_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     chacha20.low.aarch64.cpu.HaveSve2.check =
       Aeneas.Std.Result.ok
         (some
           t)]; additional axioms: [rind.aarch64.compress_aligned_spec,
 rind.aarch64.sha256_block_data_order_hw_spec_generated,
 rind.aarch64.sha256_block_data_order_nohw_spec_generated,
 rind.aarch64.vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#check_witness kdf.sender_seal_spec using witness.hpke.sender_seal_spec with [
    compress_aligned_spec,
    sha256_block_data_order_hw_spec_generated,
    sha256_block_data_order_nohw_spec_generated,
    vg_sha512_compress_sha512_ffi]

/-- info: 'rind.aarch64.kdf.sender_seal_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 aes128_gcm_dec_alt_spec_generated,
 aes128_gcm_dec_spec_generated,
 aes128_gcm_enc_alt_spec_generated,
 aes128_gcm_enc_spec_generated,
 aes256_gcm_dec_alt_spec_generated,
 aes256_gcm_dec_spec_generated,
 aes256_gcm_enc_alt_spec_generated,
 aes256_gcm_enc_spec_generated,
 vg_aes_gcm_prepare_aes_ffi,
 vg_aes_gcm_seal_contiguous_prepared_aes_ffi] -/
#guard_msgs in
#print axioms kdf.sender_seal_spec

/-- info: rind.aarch64.witness.hpke.recipient_open_spec witnesses rind.aarch64.kdf.recipient_open_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     chacha20.low.aarch64.cpu.HaveSve2.check =
       Aeneas.Std.Result.ok
         (some
           t)]; additional axioms: [rind.aarch64.compress_aligned_spec,
 rind.aarch64.sha256_block_data_order_hw_spec_generated,
 rind.aarch64.sha256_block_data_order_nohw_spec_generated,
 rind.aarch64.vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#check_witness kdf.recipient_open_spec using witness.hpke.recipient_open_spec with [
    compress_aligned_spec,
    sha256_block_data_order_hw_spec_generated,
    sha256_block_data_order_nohw_spec_generated,
    vg_sha512_compress_sha512_ffi]

/-- info: 'rind.aarch64.kdf.recipient_open_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 aes128_gcm_dec_alt_spec_generated,
 aes128_gcm_dec_spec_generated,
 aes128_gcm_enc_alt_spec_generated,
 aes128_gcm_enc_spec_generated,
 aes256_gcm_dec_alt_spec_generated,
 aes256_gcm_dec_spec_generated,
 aes256_gcm_enc_alt_spec_generated,
 aes256_gcm_enc_spec_generated,
 ct_compare_bytes_spec_generated,
 vg_aes_gcm_open_prepared_aes_ffi,
 vg_aes_gcm_prepare_aes_ffi] -/
#guard_msgs in
#print axioms kdf.recipient_open_spec

/-- info: rind.aarch64.witness.hpke.recipient_open_spec witnesses rind.aarch64.kdf.recipient_open_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     chacha20.low.aarch64.cpu.HaveSve2.check =
       Aeneas.Std.Result.ok
         (some
           t)]; additional axioms: [rind.aarch64.compress_aligned_spec,
 rind.aarch64.sha256_block_data_order_hw_spec_generated,
 rind.aarch64.sha256_block_data_order_nohw_spec_generated,
 rind.aarch64.vg_sha512_compress_sha512_ffi] -/
#guard_msgs (whitespace := lax) in
#check_witness kdf.recipient_open_panic_free using witness.hpke.recipient_open_spec with [
    compress_aligned_spec,
    sha256_block_data_order_hw_spec_generated,
    sha256_block_data_order_nohw_spec_generated,
    vg_sha512_compress_sha512_ffi]

/-- info: 'rind.aarch64.kdf.recipient_open_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 aes128_gcm_dec_alt_spec_generated,
 aes128_gcm_dec_spec_generated,
 aes128_gcm_enc_alt_spec_generated,
 aes128_gcm_enc_spec_generated,
 aes256_gcm_dec_alt_spec_generated,
 aes256_gcm_dec_spec_generated,
 aes256_gcm_enc_alt_spec_generated,
 aes256_gcm_enc_spec_generated,
 ct_compare_bytes_spec_generated,
 vg_aes_gcm_open_prepared_aes_ffi,
 vg_aes_gcm_prepare_aes_ffi] -/
#guard_msgs (whitespace := lax) in
#print axioms kdf.recipient_open_panic_free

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
 sha256_block_data_order_nohw_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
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
 sha256_block_data_order_nohw_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#print axioms kdf.schedule_spec

/-- info: rind.aarch64.witness.hpke.sender_result witnesses rind.aarch64.setup.sender_result; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok
       p]; additional axioms: [rind.aarch64.mlkem_basemul_k2_generated,
 rind.aarch64.mlkem_basemul_k3_generated,
 rind.aarch64.mlkem_basemul_k4_generated,
 rind.aarch64.mlkem_compress_d10_generated,
 rind.aarch64.mlkem_compress_d11_generated,
 rind.aarch64.mlkem_compress_d4_generated,
 rind.aarch64.mlkem_compress_d5_generated,
 rind.aarch64.mlkem_intt_generated,
 rind.aarch64.mlkem_mulcache_compute_generated,
 rind.aarch64.mlkem_ntt_generated,
 rind.aarch64.mlkem_reduce_generated,
 rind.aarch64.mlkem_rej_uniform_vartime_generated,
 rind.aarch64.sha3_keccak2_f1600_spec_generated,
 rind.aarch64.sha3_keccak4_f1600_alt_spec_generated,
 rind.aarch64.sha3_keccak4_f1600_spec_generated,
 rind.aarch64.sha3_keccak_f1600_alt_spec_generated,
 rind.aarch64.sha3_keccak_f1600_spec_generated,
 rind.aarch64.vg_mlkem768_encaps_ffi,
 rind.aarch64.vg_mlkem768_encaps_h_ffi] -/
#guard_msgs in
#check_witness setup.sender_result using witness.hpke.sender_result with [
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
    vg_mlkem768_encaps_ffi,
    vg_mlkem768_encaps_h_ffi]

/-- info: 'rind.aarch64.setup.sender_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#print axioms setup.sender_result

/-- info: rind.aarch64.witness.hpke.recipient_result witnesses rind.aarch64.setup.recipient_result; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok
           c]; additional axioms: [rind.aarch64.aapcs64_call,
 rind.aarch64.ct_compare_bytes_spec_generated,
 rind.aarch64.mlkem_basemul_k2_generated,
 rind.aarch64.mlkem_basemul_k3_generated,
 rind.aarch64.mlkem_basemul_k4_generated,
 rind.aarch64.mlkem_compress_d10_generated,
 rind.aarch64.mlkem_compress_d11_generated,
 rind.aarch64.mlkem_compress_d4_generated,
 rind.aarch64.mlkem_compress_d5_generated,
 rind.aarch64.mlkem_intt_generated,
 rind.aarch64.mlkem_mulcache_compute_generated,
 rind.aarch64.mlkem_ntt_generated,
 rind.aarch64.mlkem_reduce_generated,
 rind.aarch64.mlkem_rej_uniform_vartime_generated,
 rind.aarch64.sha3_keccak2_f1600_spec_generated,
 rind.aarch64.sha3_keccak4_f1600_alt_spec_generated,
 rind.aarch64.sha3_keccak4_f1600_spec_generated,
 rind.aarch64.sha3_keccak_f1600_alt_spec_generated,
 rind.aarch64.sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#check_witness setup.recipient_result using witness.hpke.recipient_result with [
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
  sha3_keccak_f1600_spec_generated,
  aapcs64_call]

/-- info: 'rind.aarch64.setup.recipient_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#print axioms setup.recipient_result

/-- info: rind.aarch64.witness.hpke.recipient_result witnesses rind.aarch64.setup.recipient_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok
           c]; additional axioms: [rind.aarch64.aapcs64_call,
 rind.aarch64.ct_compare_bytes_spec_generated,
 rind.aarch64.mlkem_basemul_k2_generated,
 rind.aarch64.mlkem_basemul_k3_generated,
 rind.aarch64.mlkem_basemul_k4_generated,
 rind.aarch64.mlkem_compress_d10_generated,
 rind.aarch64.mlkem_compress_d11_generated,
 rind.aarch64.mlkem_compress_d4_generated,
 rind.aarch64.mlkem_compress_d5_generated,
 rind.aarch64.mlkem_intt_generated,
 rind.aarch64.mlkem_mulcache_compute_generated,
 rind.aarch64.mlkem_ntt_generated,
 rind.aarch64.mlkem_reduce_generated,
 rind.aarch64.mlkem_rej_uniform_vartime_generated,
 rind.aarch64.sha3_keccak2_f1600_spec_generated,
 rind.aarch64.sha3_keccak4_f1600_alt_spec_generated,
 rind.aarch64.sha3_keccak4_f1600_spec_generated,
 rind.aarch64.sha3_keccak_f1600_alt_spec_generated,
 rind.aarch64.sha3_keccak_f1600_spec_generated] -/
#guard_msgs (whitespace := lax) in
#check_witness setup.recipient_panic_free using witness.hpke.recipient_result with [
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
  sha3_keccak_f1600_spec_generated,
  aapcs64_call]

/-- info: 'rind.aarch64.setup.recipient_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs (whitespace := lax) in
#print axioms setup.recipient_panic_free

/-- info: rind.aarch64.witness.hpke.x25519_parse witnesses rind.aarch64.setup.x25519_parse; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness setup.x25519_parse using witness.hpke.x25519_parse

/-- info: 'rind.aarch64.setup.x25519_parse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.x25519_parse

/-- info: rind.aarch64.witness.hpke.p256_parse witnesses rind.aarch64.setup.p256_parse; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness setup.p256_parse using witness.hpke.p256_parse

/-- info: 'rind.aarch64.setup.p256_parse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_spec_generated] -/
#guard_msgs in
#print axioms setup.p256_parse

/-- info: rind.aarch64.witness.hpke.agreementSpki witnesses rind.aarch64.setup.agreement_spki_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness setup.agreement_spki_panic_free using witness.hpke.agreementSpki

/-- info: 'rind.aarch64.setup.agreement_spki_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_add_p384_spec_generated,
 bignum_add_p521_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 bignum_tomont_p256_spec_generated,
 bignum_tomont_p384_spec_generated,
 curve448.fiat_p448_from_bytes_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms setup.agreement_spki_panic_free

/-- info: rind.aarch64.witness.hpke.x25519_parse witnesses rind.aarch64.setup.p384_parse; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness setup.p384_parse using witness.hpke.x25519_parse

/-- info: 'rind.aarch64.setup.p384_parse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_spec_generated] -/
#guard_msgs in
#print axioms setup.p384_parse

/-- info: rind.aarch64.witness.hpke.x25519_parse witnesses rind.aarch64.setup.p521_parse; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness setup.p521_parse using witness.hpke.x25519_parse

/-- info: 'rind.aarch64.setup.p521_parse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated] -/
#guard_msgs in
#print axioms setup.p521_parse

/-- info: rind.aarch64.witness.hpke.recipient_length witnesses rind.aarch64.setup.recipient_length; outside facts: [] -/
#guard_msgs in
#check_witness setup.recipient_length using witness.hpke.recipient_length

/-- info: 'rind.aarch64.setup.recipient_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.recipient_length

/-- info: rind.aarch64.witness.hpke.recipient_hybrid witnesses rind.aarch64.setup.recipient_hybrid; outside facts: [] -/
#guard_msgs in
#check_witness setup.recipient_hybrid using witness.hpke.recipient_hybrid

/-- info: 'rind.aarch64.setup.recipient_hybrid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.recipient_hybrid

/-- info: rind.aarch64.witness.hpke.dh_pair witnesses rind.aarch64.setup.dh_pair; outside facts: [] -/
#guard_msgs in
#check_witness setup.dh_pair using witness.hpke.dh_pair

/-- info: 'rind.aarch64.setup.dh_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.dh_pair

/-- info: rind.aarch64.witness.hpke.dh_derive_x25519 witnesses rind.aarch64.setup.dh_derive_x25519; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness setup.dh_derive_x25519 using witness.hpke.dh_derive_x25519

/-- info: 'rind.aarch64.setup.dh_derive_x25519' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 curve25519_x25519base_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#print axioms setup.dh_derive_x25519

/-- info: rind.aarch64.witness.hpke.dh_derive_p256 witnesses rind.aarch64.setup.dh_derive_p256; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness setup.dh_derive_p256 using witness.hpke.dh_derive_p256

/-- info: 'rind.aarch64.setup.dh_derive_p256' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 compress_aligned_spec,
 p256_scalarmulbase_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 vg_p256_public_key_ffi,
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#print axioms setup.dh_derive_p256

/-- info: rind.aarch64.witness.hpke.dh_derive_p384 witnesses rind.aarch64.setup.dh_derive_p384; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness setup.dh_derive_p384 using witness.hpke.dh_derive_p384

/-- info: 'rind.aarch64.setup.dh_derive_p384' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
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
 compress_aligned_spec,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 vg_p384_public_key_ffi,
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#print axioms setup.dh_derive_p384

/-- info: rind.aarch64.witness.hpke.dh_derive_p521 witnesses rind.aarch64.setup.dh_derive_p521; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness setup.dh_derive_p521 using witness.hpke.dh_derive_p521

/-- info: 'rind.aarch64.setup.dh_derive_p521' depends on axioms: [propext,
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
 compress_aligned_spec,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#print axioms setup.dh_derive_p521

/-- info: rind.aarch64.witness.hpke.recipient_parse witnesses rind.aarch64.setup.recipient_parse; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness setup.recipient_parse using witness.hpke.recipient_parse

/-- info: 'rind.aarch64.setup.recipient_parse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.recipient_parse

/-- info: rind.aarch64.witness.hpke.dh_decap_result witnesses rind.aarch64.setup.dh_decap_result; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ c,
       low.aarch64.cpu.HaveSha3.check =
         Aeneas.Std.Result.ok
           c]; additional axioms: [rind.aarch64.bignum_add_p384_spec_generated,
 rind.aarch64.bignum_demont_p384_spec_generated,
 rind.aarch64.bignum_eq_spec_generated,
 rind.aarch64.bignum_inv_p384_spec_generated,
 rind.aarch64.bignum_montmul_p384_spec_generated,
 rind.aarch64.bignum_montsqr_p384_spec_generated,
 rind.aarch64.bignum_mux_unchecked_spec_generated,
 rind.aarch64.bignum_neg_p384_spec_generated,
 rind.aarch64.bignum_tomont_p384_spec_generated,
 rind.aarch64.p384_montjscalarmul_spec_generated] -/
#guard_msgs in
#check_witness setup.dh_decap_result using witness.hpke.dh_decap_result with [
    bignum_add_p384_spec_generated,
    bignum_demont_p384_spec_generated,
    bignum_eq_spec_generated,
    bignum_inv_p384_spec_generated,
    bignum_montmul_p384_spec_generated,
    bignum_montsqr_p384_spec_generated,
    bignum_mux_unchecked_spec_generated,
    bignum_neg_p384_spec_generated,
    bignum_tomont_p384_spec_generated,
    p384_montjscalarmul_spec_generated]

/-- info: 'rind.aarch64.setup.dh_decap_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#print axioms setup.dh_decap_result

/-- info: rind.aarch64.witness.hpke.dh_encap_result witnesses rind.aarch64.setup.dh_encap_result; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness setup.dh_encap_result using witness.hpke.dh_encap_result

/-- info: 'rind.aarch64.setup.dh_encap_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#print axioms setup.dh_encap_result

/-- info: rind.aarch64.witness.hpke.pq_public witnesses rind.aarch64.setup.pq_public; outside facts: [] -/
#guard_msgs in
#check_witness setup.pq_public using witness.hpke.pq_public

/-- info: 'rind.aarch64.setup.pq_public' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.pq_public

/-- info: rind.aarch64.witness.hpke.pq_ciphertext witnesses rind.aarch64.setup.pq_ciphertext; outside facts: [] -/
#guard_msgs in
#check_witness setup.pq_ciphertext using witness.hpke.pq_ciphertext

/-- info: 'rind.aarch64.setup.pq_ciphertext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.pq_ciphertext

/-- info: rind.aarch64.witness.hpke.pq_public witnesses rind.aarch64.setup.pq_encap_result; outside facts: [] -/
#guard_msgs in
#check_witness setup.pq_encap_result using witness.hpke.pq_public

/-- info: 'rind.aarch64.setup.pq_encap_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.pq_encap_result

/-- info: rind.aarch64.witness.hpke.pq_decap_result witnesses rind.aarch64.setup.pq_decap_result; outside facts: [] -/
#guard_msgs in
#check_witness setup.pq_decap_result using witness.hpke.pq_decap_result

/-- info: 'rind.aarch64.setup.pq_decap_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.pq_decap_result

/-- info: rind.aarch64.witness.hpke.mlkem_seed witnesses rind.aarch64.setup.mlkem_seed; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness setup.mlkem_seed using witness.hpke.mlkem_seed

/-- info: 'rind.aarch64.setup.mlkem_seed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.mlkem_seed

/-- info: rind.aarch64.witness.hpke.xwing_seed witnesses rind.aarch64.setup.xwing_seed; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness setup.xwing_seed using witness.hpke.xwing_seed

/-- info: 'rind.aarch64.setup.xwing_seed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.xwing_seed

/-- info: rind.aarch64.witness.hpke.mlkem_bad_length witnesses rind.aarch64.setup.mlkem_bad_length; outside facts: [] -/
#guard_msgs in
#check_witness setup.mlkem_bad_length using witness.hpke.mlkem_bad_length

/-- info: 'rind.aarch64.setup.mlkem_bad_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.mlkem_bad_length

/-- info: rind.aarch64.witness.hpke.xwing_bad_length witnesses rind.aarch64.setup.xwing_bad_length; outside facts: [] -/
#guard_msgs in
#check_witness setup.xwing_bad_length using witness.hpke.xwing_bad_length

/-- info: 'rind.aarch64.setup.xwing_bad_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.xwing_bad_length

/-- info: rind.aarch64.witness.hpke.scalar_bytes witnesses rind.aarch64.setup.scalar_bytes; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_secret_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness setup.scalar_bytes using witness.hpke.scalar_bytes

/-- info: 'rind.aarch64.setup.scalar_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.scalar_bytes

/-- info: rind.aarch64.witness.hpke.dh_private witnesses rind.aarch64.setup.dh_private; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_secret_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness setup.dh_private using witness.hpke.dh_private

/-- info: 'rind.aarch64.setup.dh_private' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup.dh_private

/-- info: rind.aarch64.witness.hpke.first_seal witnesses rind.aarch64.setup.first_seal; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     chacha20.low.aarch64.cpu.HaveSve2.check =
       Aeneas.Std.Result.ok
         (some
           t)]; additional axioms: [rind.aarch64.compress_aligned_spec,
 rind.aarch64.sha256_block_data_order_hw_spec_generated,
 rind.aarch64.sha256_block_data_order_nohw_spec_generated,
 rind.aarch64.vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#check_witness setup.first_seal using witness.hpke.first_seal with [
    compress_aligned_spec,
    sha256_block_data_order_hw_spec_generated,
    sha256_block_data_order_nohw_spec_generated,
    vg_sha512_compress_sha512_ffi]

/-- info: 'rind.aarch64.setup.first_seal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 aes128_gcm_dec_alt_spec_generated,
 aes128_gcm_dec_spec_generated,
 aes128_gcm_enc_alt_spec_generated,
 aes128_gcm_enc_spec_generated,
 aes256_gcm_dec_alt_spec_generated,
 aes256_gcm_dec_spec_generated,
 aes256_gcm_enc_alt_spec_generated,
 aes256_gcm_enc_spec_generated,
 vg_aes_gcm_prepare_aes_ffi,
 vg_aes_gcm_seal_contiguous_prepared_aes_ffi] -/
#guard_msgs in
#print axioms setup.first_seal

/-- info: rind.aarch64.witness.hpke.first_open witnesses rind.aarch64.setup.first_open; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     chacha20.low.aarch64.cpu.HaveSve2.check =
       Aeneas.Std.Result.ok
         (some
           t)]; additional axioms: [rind.aarch64.compress_aligned_spec,
 rind.aarch64.sha256_block_data_order_hw_spec_generated,
 rind.aarch64.sha256_block_data_order_nohw_spec_generated,
 rind.aarch64.vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#check_witness setup.first_open using witness.hpke.first_open with [
    compress_aligned_spec,
    sha256_block_data_order_hw_spec_generated,
    sha256_block_data_order_nohw_spec_generated,
    vg_sha512_compress_sha512_ffi]

/-- info: 'rind.aarch64.setup.first_open' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 aes128_gcm_dec_alt_spec_generated,
 aes128_gcm_dec_spec_generated,
 aes128_gcm_enc_alt_spec_generated,
 aes128_gcm_enc_spec_generated,
 aes256_gcm_dec_alt_spec_generated,
 aes256_gcm_dec_spec_generated,
 aes256_gcm_enc_alt_spec_generated,
 aes256_gcm_enc_spec_generated,
 ct_compare_bytes_spec_generated,
 vg_aes_gcm_open_prepared_aes_ffi,
 vg_aes_gcm_prepare_aes_ffi] -/
#guard_msgs in
#print axioms setup.first_open

/-- info: rind.aarch64.witness.hpke.export_context witnesses rind.aarch64.setup.export_context; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness setup.export_context using witness.hpke.export_context

/-- info: 'rind.aarch64.setup.export_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#print axioms setup.export_context

/-- info: rind.aarch64.witness.hpke.export_only witnesses rind.aarch64.setup.export_only; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness setup.export_only using witness.hpke.export_only

/-- info: 'rind.aarch64.setup.export_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#print axioms setup.export_only

/-- info: rind.aarch64.witness.hpke.generate_result witnesses rind.aarch64.constructors.generate_result; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness constructors.generate_result using witness.hpke.generate_result

/-- info: 'rind.aarch64.constructors.generate_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms constructors.generate_result

/-- info: rind.aarch64.witness.hpke.parseDh witnesses rind.aarch64.constructors.parse_dh_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness constructors.parse_dh_panic_free using witness.hpke.parseDh
/-- info: 'rind.aarch64.constructors.parse_dh_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_add_p384_spec_generated,
 bignum_add_p521_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 bignum_tomont_p256_spec_generated,
 bignum_tomont_p384_spec_generated,
 curve448.fiat_p448_from_bytes_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms constructors.parse_dh_panic_free

/-- info: rind.aarch64.witness.hpke.mlkemKeys witnesses rind.aarch64.constructors.mlkem_keys_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs (whitespace := lax) in
#check_witness constructors.mlkem_keys_panic_free using witness.hpke.mlkemKeys
/-- info: 'rind.aarch64.constructors.mlkem_keys_panic_free' depends on axioms: [propext,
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
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_check_ek_ffi] -/
#guard_msgs (whitespace := lax) in
#print axioms constructors.mlkem_keys_panic_free

/-- info: rind.aarch64.witness.hpke.xwingKeys witnesses rind.aarch64.constructors.xwing_keys_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ o, low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok o] -/
#guard_msgs (whitespace := lax) in
#check_witness constructors.xwing_keys_panic_free using witness.hpke.xwingKeys
/-- info: 'rind.aarch64.constructors.xwing_keys_panic_free' depends on axioms: [propext,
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
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_check_ek_ffi] -/
#guard_msgs (whitespace := lax) in
#print axioms constructors.xwing_keys_panic_free

/-- info: rind.aarch64.witness.hpke.decapDh witnesses rind.aarch64.constructors.decap_dh_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs (whitespace := lax) in
#check_witness constructors.decap_dh_panic_free using witness.hpke.decapDh
/-- info: 'rind.aarch64.constructors.decap_dh_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 bignum_add_p256_spec_generated,
 bignum_add_p384_spec_generated,
 bignum_add_p521_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 bignum_tomont_p256_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 ct_compare_bytes_spec_generated,
 curve25519_x25519_spec_generated,
 p256_scalarmul_spec_generated,
 p384_montjscalarmul_spec_generated,
 p521_jscalarmul_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 vg_p256_ecdh_ffi,
 vg_sha512_compress_sha512_ffi,
 curve448.fiat_p448_add_spec,
 curve448.fiat_p448_from_bytes_spec,
 curve448.fiat_p448_relax_spec,
 curve448.fiat_p448_selectznz_spec,
 curve448.fiat_p448_sub_spec,
 curve448.fiat_p448_to_bytes_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms constructors.decap_dh_panic_free

/-- info: rind.aarch64.witness.hpke.mlkem_decap_panic_free witnesses rind.aarch64.constructors.mlkem_decap_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs (whitespace := lax) in
#check_witness constructors.mlkem_decap_panic_free using witness.hpke.mlkem_decap_panic_free
/-- info: 'rind.aarch64.constructors.mlkem_decap_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 compress_aligned_spec,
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
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs (whitespace := lax) in
#print axioms constructors.mlkem_decap_panic_free

/-- info: rind.aarch64.witness.hpke.xwing_decap_panic_free witnesses rind.aarch64.constructors.xwing_decap_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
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
#guard_msgs (whitespace := lax) in
#check_witness constructors.xwing_decap_panic_free using witness.hpke.xwing_decap_panic_free with [
  curve25519_x25519base_spec_generated,
  mlkem_tobytes_generated,
  mlkem_tomont_generated]
/-- info: 'rind.aarch64.constructors.xwing_decap_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 compress_aligned_spec,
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
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs (whitespace := lax) in
#print axioms constructors.xwing_decap_panic_free

/-- info: rind.aarch64.witness.hpke.parse witnesses rind.aarch64.constructors.parse; outside facts: [] -/
#guard_msgs in
#check_witness constructors.parse using witness.hpke.parse

/-- info: 'rind.aarch64.constructors.parse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms constructors.parse

/-- info: rind.aarch64.witness.hpke.from_bytes witnesses rind.aarch64.constructors.from_bytes; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e,
     low.entry.Entry.new_public =
       Aeneas.Std.Result.ok
         e]; additional axioms: [rind.aarch64.bignum_add_p521_spec_generated,
 rind.aarch64.bignum_eq_spec_generated,
 rind.aarch64.bignum_inv_p521_spec_generated,
 rind.aarch64.bignum_mod_n521_spec_generated,
 rind.aarch64.bignum_mul_p521_spec_generated,
 rind.aarch64.bignum_mux_unchecked_spec_generated,
 rind.aarch64.bignum_neg_p521_spec_generated,
 rind.aarch64.bignum_sqr_p521_spec_generated,
 rind.aarch64.p521_jdouble_spec_generated,
 rind.aarch64.p521_jmixadd_spec_generated] -/
#guard_msgs in
#check_witness constructors.from_bytes using witness.hpke.from_bytes with [
    bignum_add_p521_spec_generated,
    bignum_eq_spec_generated,
    bignum_inv_p521_spec_generated,
    bignum_mod_n521_spec_generated,
    bignum_mul_p521_spec_generated,
    bignum_mux_unchecked_spec_generated,
    bignum_neg_p521_spec_generated,
    bignum_sqr_p521_spec_generated,
    p521_jdouble_spec_generated,
    p521_jmixadd_spec_generated]

/-- info: 'rind.aarch64.constructors.from_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms constructors.from_bytes

/-- info: rind.aarch64.witness.hpke.load_x25519 witnesses rind.aarch64.constructors.load_x25519; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness constructors.load_x25519 using witness.hpke.load_x25519

/-- info: 'rind.aarch64.constructors.load_x25519' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_spec_generated] -/
#guard_msgs in
#print axioms constructors.load_x25519

/-- info: rind.aarch64.witness.hpke.load_x25519 witnesses rind.aarch64.constructors.load_x25519_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs (whitespace := lax) in
#check_witness constructors.load_x25519_panic_free using witness.hpke.load_x25519

/-- info: 'rind.aarch64.constructors.load_x25519_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_spec_generated] -/
#guard_msgs (whitespace := lax) in
#print axioms constructors.load_x25519_panic_free

/-- info: rind.aarch64.witness.hpke.load_nist witnesses rind.aarch64.constructors.load_nist; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e,
     low.entry.Entry.new_public =
       Aeneas.Std.Result.ok
         e]; additional axioms: [rind.aarch64.bignum_add_p521_spec_generated,
 rind.aarch64.bignum_eq_spec_generated,
 rind.aarch64.bignum_inv_p521_spec_generated,
 rind.aarch64.bignum_mod_n521_spec_generated,
 rind.aarch64.bignum_mul_p521_spec_generated,
 rind.aarch64.bignum_mux_unchecked_spec_generated,
 rind.aarch64.bignum_neg_p521_spec_generated,
 rind.aarch64.bignum_sqr_p521_spec_generated,
 rind.aarch64.p521_jdouble_spec_generated,
 rind.aarch64.p521_jmixadd_spec_generated] -/
#guard_msgs in
#check_witness constructors.load_nist using witness.hpke.load_nist with [
    bignum_add_p521_spec_generated,
    bignum_eq_spec_generated,
    bignum_inv_p521_spec_generated,
    bignum_mod_n521_spec_generated,
    bignum_mul_p521_spec_generated,
    bignum_mux_unchecked_spec_generated,
    bignum_neg_p521_spec_generated,
    bignum_sqr_p521_spec_generated,
    p521_jdouble_spec_generated,
    p521_jmixadd_spec_generated]

/-- info: 'rind.aarch64.constructors.load_nist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms constructors.load_nist

/-- info: rind.aarch64.witness.hpke.load_nist witnesses rind.aarch64.constructors.load_nist_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e,
     low.entry.Entry.new_public =
       Aeneas.Std.Result.ok
         e]; additional axioms: [rind.aarch64.bignum_add_p521_spec_generated,
 rind.aarch64.bignum_eq_spec_generated,
 rind.aarch64.bignum_inv_p521_spec_generated,
 rind.aarch64.bignum_mod_n521_spec_generated,
 rind.aarch64.bignum_mul_p521_spec_generated,
 rind.aarch64.bignum_mux_unchecked_spec_generated,
 rind.aarch64.bignum_neg_p521_spec_generated,
 rind.aarch64.bignum_sqr_p521_spec_generated,
 rind.aarch64.p521_jdouble_spec_generated,
 rind.aarch64.p521_jmixadd_spec_generated] -/
#guard_msgs (whitespace := lax) in
#check_witness constructors.load_nist_panic_free using witness.hpke.load_nist with [
    bignum_add_p521_spec_generated,
    bignum_eq_spec_generated,
    bignum_inv_p521_spec_generated,
    bignum_mod_n521_spec_generated,
    bignum_mul_p521_spec_generated,
    bignum_mux_unchecked_spec_generated,
    bignum_neg_p521_spec_generated,
    bignum_sqr_p521_spec_generated,
    p521_jdouble_spec_generated,
    p521_jmixadd_spec_generated]

/-- info: 'rind.aarch64.constructors.load_nist_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms constructors.load_nist_panic_free

/-- info: rind.aarch64.witness.hpke.load_pq_result witnesses rind.aarch64.constructors.load_pq_result; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness constructors.load_pq_result using witness.hpke.load_pq_result

/-- info: 'rind.aarch64.constructors.load_pq_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms constructors.load_pq_result

/-- info: rind.aarch64.witness.hpke.parse_pq_result witnesses rind.aarch64.constructors.parse_pq_result; outside facts: [] -/
#guard_msgs in
#check_witness constructors.parse_pq_result using witness.hpke.parse_pq_result

/-- info: 'rind.aarch64.constructors.parse_pq_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms constructors.parse_pq_result

/-- info: rind.aarch64.witness.hpke.derive_x25519 witnesses rind.aarch64.constructors.derive_x25519; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness constructors.derive_x25519 using witness.hpke.derive_x25519

/-- info: 'rind.aarch64.constructors.derive_x25519' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 curve25519_x25519base_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#print axioms constructors.derive_x25519

/-- info: rind.aarch64.witness.hpke.derive_p256 witnesses rind.aarch64.constructors.derive_p256; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness constructors.derive_p256 using witness.hpke.derive_p256

/-- info: 'rind.aarch64.constructors.derive_p256' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_spec_generated,
 compress_aligned_spec,
 p256_scalarmulbase_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 vg_p256_public_key_ffi,
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#print axioms constructors.derive_p256

/-- info: rind.aarch64.witness.hpke.derive_p384 witnesses rind.aarch64.constructors.derive_p384; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness constructors.derive_p384 using witness.hpke.derive_p384

/-- info: 'rind.aarch64.constructors.derive_p384' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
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
 compress_aligned_spec,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 vg_p384_public_key_ffi,
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#print axioms constructors.derive_p384

/-- info: rind.aarch64.witness.hpke.derive_p521 witnesses rind.aarch64.constructors.derive_p521; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness constructors.derive_p521 using witness.hpke.derive_p521

/-- info: 'rind.aarch64.constructors.derive_p521' depends on axioms: [propext,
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
 compress_aligned_spec,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#print axioms constructors.derive_p521

/-- info: rind.aarch64.witness.hpke.derive_mlkem_result witnesses rind.aarch64.constructors.derive_mlkem_result; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness constructors.derive_mlkem_result using witness.hpke.derive_mlkem_result

/-- info: 'rind.aarch64.constructors.derive_mlkem_result' depends on axioms: [propext,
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
#print axioms constructors.derive_mlkem_result

/-- info: rind.aarch64.witness.hpke.derive_xwing_result witnesses rind.aarch64.constructors.derive_xwing_result; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ o, low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness constructors.derive_xwing_result using witness.hpke.derive_xwing_result

/-- info: 'rind.aarch64.constructors.derive_xwing_result' depends on axioms: [propext,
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
#print axioms constructors.derive_xwing_result

/-- info: rind.aarch64.witness.hpke.encap_dh witnesses rind.aarch64.constructors.encap_dh; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness constructors.encap_dh using witness.hpke.encap_dh

/-- info: 'rind.aarch64.constructors.encap_dh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 bignum_add_p256_spec_generated,
 bignum_add_p384_spec_generated,
 bignum_add_p521_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 bignum_tomont_p256_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 ct_compare_bytes_spec_generated,
 curve25519_x25519_spec_generated,
 curve25519_x25519base_spec_generated,
 p256_scalarmul_spec_generated,
 p256_scalarmulbase_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 p384_montjscalarmul_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated,
 p521_jscalarmul_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 vg_p256_ecdh_ffi,
 vg_p256_public_key_ffi,
 vg_p384_public_key_ffi,
 vg_sha512_compress_sha512_ffi,
 curve448.fiat_p448_add_spec,
 curve448.fiat_p448_carry_spec,
 curve448.fiat_p448_from_bytes_spec,
 curve448.fiat_p448_opp_spec,
 curve448.fiat_p448_relax_spec,
 curve448.fiat_p448_selectznz_spec,
 curve448.fiat_p448_sub_spec,
 curve448.fiat_p448_to_bytes_spec] -/
#guard_msgs in
#print axioms constructors.encap_dh

/-- info: rind.aarch64.witness.hpke.decap_dh witnesses rind.aarch64.constructors.decap_dh; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness constructors.decap_dh using witness.hpke.decap_dh

/-- info: 'rind.aarch64.constructors.decap_dh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 bignum_add_p256_spec_generated,
 bignum_add_p384_spec_generated,
 bignum_add_p521_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 bignum_tomont_p256_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_aligned_spec,
 ct_compare_bytes_spec_generated,
 curve25519_x25519_spec_generated,
 p256_scalarmul_spec_generated,
 p384_montjscalarmul_spec_generated,
 p521_jscalarmul_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 vg_p256_ecdh_ffi,
 vg_sha512_compress_sha512_ffi,
 curve448.fiat_p448_add_spec,
 curve448.fiat_p448_from_bytes_spec,
 curve448.fiat_p448_relax_spec,
 curve448.fiat_p448_selectznz_spec,
 curve448.fiat_p448_sub_spec,
 curve448.fiat_p448_to_bytes_spec] -/
#guard_msgs in
#print axioms constructors.decap_dh

/-- info: rind.aarch64.witness.hpke.mlkem_encap_result witnesses rind.aarch64.constructors.mlkem_encap_result; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness constructors.mlkem_encap_result using witness.hpke.mlkem_encap_result

/-- info: 'rind.aarch64.constructors.mlkem_encap_result' depends on axioms: [propext,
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
 vg_mlkem768_encaps_ffi,
 vg_mlkem768_encaps_h_ffi] -/
#guard_msgs in
#print axioms constructors.mlkem_encap_result

/-- info: rind.aarch64.witness.hpke.mlkem_decap_result witnesses rind.aarch64.constructors.mlkem_decap_result; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness constructors.mlkem_decap_result using witness.hpke.mlkem_decap_result

/-- info: 'rind.aarch64.constructors.mlkem_decap_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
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
#print axioms constructors.mlkem_decap_result

/-- info: rind.aarch64.witness.hpke.xwing_encap_result witnesses rind.aarch64.constructors.xwing_encap_result; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 64#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok
       p]; additional axioms: [rind.aarch64.mlkem_tobytes_generated, rind.aarch64.mlkem_tomont_generated] -/
#guard_msgs in
#check_witness constructors.xwing_encap_result using witness.hpke.xwing_encap_result with [
    mlkem_tobytes_generated,
    mlkem_tomont_generated]

/-- info: 'rind.aarch64.constructors.xwing_encap_result' depends on axioms: [propext,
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
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_encaps_ffi,
 vg_mlkem768_encaps_h_ffi] -/
#guard_msgs in
#print axioms constructors.xwing_encap_result

/-- info: rind.aarch64.witness.hpke.xwing_decap witnesses rind.aarch64.constructors.xwing_decap; outside facts: [(∃ e,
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
#check_witness constructors.xwing_decap using witness.hpke.xwing_decap with [
    curve25519_x25519base_spec_generated,
    mlkem_tobytes_generated,
    mlkem_tomont_generated]

/-- info: 'rind.aarch64.constructors.xwing_decap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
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
#print axioms constructors.xwing_decap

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
 sha256_block_data_order_nohw_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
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
 sha256_block_data_order_nohw_spec_generated,
 vg_pbkdf2_hmac_sha1_sha2_ffi,
 vg_pbkdf2_hmac_sha256_sha2_ffi,
 vg_pbkdf2_hmac_sha384_sha512_ffi,
 vg_pbkdf2_hmac_sha512_sha512_ffi,
 vg_sha512_compress_sha512_ffi] -/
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
 aapcs64_call,
 compress_aligned_spec,
 ct_compare_bytes_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 vg_pbkdf2_hmac_sha1_sha2_ffi,
 vg_pbkdf2_hmac_sha256_sha2_ffi,
 vg_pbkdf2_hmac_sha384_sha512_ffi,
 vg_pbkdf2_hmac_sha512_sha512_ffi,
 vg_sha512_compress_sha512_ffi] -/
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
 vg_sha512_compress_sha512_ffi] -/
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
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#print axioms ed25519_from_seed_and_public_key

/-- info: rind.aarch64.witness.ed25519Pkcs8 witnesses rind.aarch64.ed25519_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs (whitespace := lax) in
#check_witness ed25519_pkcs8_panic_free using witness.ed25519Pkcs8

/-- info: 'rind.aarch64.ed25519_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 edwards25519_scalarmulbase_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs (whitespace := lax) in
#print axioms ed25519_pkcs8_panic_free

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
 vg_sha512_compress_sha512_ffi] -/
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
 vg_sha512_compress_sha512_ffi] -/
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
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#print axioms ed25519_public_key_new

/-- info: rind.aarch64.witness.ed25519Parse witnesses rind.aarch64.ed25519_spki_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 low.aarch64.curve25519_avx_ifma.Curve25519AvxIfma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs (whitespace := lax) in
#check_witness ed25519_spki_panic_free using witness.ed25519Parse

/-- info: 'rind.aarch64.ed25519_spki_panic_free' depends on axioms: [propext,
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
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs (whitespace := lax) in
#print axioms ed25519_spki_panic_free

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
 vg_p256_public_key_ffi] -/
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
 vg_p256_public_key_ffi] -/
#guard_msgs in
#print axioms p256_ecdsa_from_scalar_and_public_key

/-- info: rind.aarch64.witness.p256EcdsaFromScalar witnesses rind.aarch64.p256_ecdsa_from_scalar_and_public_key_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness p256_ecdsa_from_scalar_and_public_key_panic_free using witness.p256EcdsaFromScalar

/-- info: 'rind.aarch64.p256_ecdsa_from_scalar_and_public_key_panic_free' depends on axioms: [propext,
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
 vg_p256_public_key_ffi] -/
#guard_msgs (whitespace := lax) in
#print axioms p256_ecdsa_from_scalar_and_public_key_panic_free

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
 vg_p256_public_key_ffi] -/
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
 vg_p256_public_key_ffi] -/
#guard_msgs in
#print axioms p256_ecdsa_from_sec1

/-- info: rind.aarch64.witness.p256EcdsaSign witnesses rind.aarch64.p256_ecdsa_sign; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t,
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
 sha256_block_data_order_nohw_spec_generated,
 vg_p256_public_key_ffi] -/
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
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p256_ecdsa_key_pair_verify using witness.p256EcdsaVerify

/-- info: 'rind.aarch64.p256_ecdsa_key_pair_verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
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
 p256_montjmixadd_unequal_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 vg_p256_verify_ffi] -/
#guard_msgs in
#print axioms p256_ecdsa_key_pair_verify

/-- info: rind.aarch64.witness.p256EcdsaNew witnesses rind.aarch64.p256_ecdsa_public_key_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p256_ecdsa_public_key_new using witness.p256EcdsaNew

/-- info: 'rind.aarch64.p256_ecdsa_public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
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
 p256_montjmixadd_unequal_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 vg_p256_verify_ffi] -/
#guard_msgs in
#print axioms p256_ecdsa_public_key_new

/-- info: rind.aarch64.witness.p256EcdsaNew witnesses rind.aarch64.p256_ecdsa_spki_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs (whitespace := lax) in
#check_witness p256_ecdsa_spki_panic_free using witness.p256EcdsaNew

/-- info: 'rind.aarch64.p256_ecdsa_spki_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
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
 p256_montjmixadd_unequal_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 vg_p256_verify_ffi] -/
#guard_msgs (whitespace := lax) in
#print axioms p256_ecdsa_spki_panic_free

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
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p256_ecdsa_public_key_new_asn1 using witness.p256EcdsaNewAsn1

/-- info: 'rind.aarch64.p256_ecdsa_public_key_new_asn1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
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
 p256_montjmixadd_unequal_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 vg_p256_verify_ffi] -/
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
 aapcs64_call,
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
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_ffi] -/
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
 aapcs64_call,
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
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_ffi] -/
#guard_msgs in
#print axioms p384_ecdsa_from_scalar_and_public_key

/-- info: rind.aarch64.witness.p384EcdsaFromScalar witnesses rind.aarch64.p384_ecdsa_from_scalar_and_public_key_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness p384_ecdsa_from_scalar_and_public_key_panic_free using witness.p384EcdsaFromScalar

/-- info: 'rind.aarch64.p384_ecdsa_from_scalar_and_public_key_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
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
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_ffi] -/
#guard_msgs (whitespace := lax) in
#print axioms p384_ecdsa_from_scalar_and_public_key_panic_free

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
 aapcs64_call,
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
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_ffi] -/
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
 aapcs64_call,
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
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_ffi] -/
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
 aapcs64_call,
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
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_ffi,
 vg_sha512_compress_sha512_ffi] -/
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
 aapcs64_call,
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
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_verify_ffi,
 vg_sha512_compress_sha512_ffi] -/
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
 aapcs64_call,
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
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_verify_ffi,
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#print axioms p384_ecdsa_public_key_new

/-- info: rind.aarch64.witness.p384EcdsaNew witnesses rind.aarch64.p384_ecdsa_spki_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs (whitespace := lax) in
#check_witness p384_ecdsa_spki_panic_free using witness.p384EcdsaNew

/-- info: 'rind.aarch64.p384_ecdsa_spki_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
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
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_verify_ffi,
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs (whitespace := lax) in
#print axioms p384_ecdsa_spki_panic_free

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
 aapcs64_call,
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
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_verify_ffi,
 vg_sha512_compress_sha512_ffi] -/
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

/-- info: rind.aarch64.witness.p521EcdsaFromScalar witnesses rind.aarch64.p521_ecdsa_from_scalar_and_public_key_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness p521_ecdsa_from_scalar_and_public_key_panic_free using witness.p521EcdsaFromScalar

/-- info: 'rind.aarch64.p521_ecdsa_from_scalar_and_public_key_panic_free' depends on axioms: [propext,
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
#guard_msgs (whitespace := lax) in
#print axioms p521_ecdsa_from_scalar_and_public_key_panic_free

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
 vg_sha512_compress_sha512_ffi] -/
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
 vg_sha512_compress_sha512_ffi] -/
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
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#print axioms p521_ecdsa_public_key_new

/-- info: rind.aarch64.witness.p521EcdsaNew witnesses rind.aarch64.p521_ecdsa_spki_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs (whitespace := lax) in
#check_witness p521_ecdsa_spki_panic_free using witness.p521EcdsaNew

/-- info: 'rind.aarch64.p521_ecdsa_spki_panic_free' depends on axioms: [propext,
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
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs (whitespace := lax) in
#print axioms p521_ecdsa_spki_panic_free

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
 vg_sha512_compress_sha512_ffi] -/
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

/-- info: rind.aarch64.witness.sha3FinishReset witnesses rind.aarch64.sha3_family_finish_reset; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness sha3_family_finish_reset using witness.sha3FinishReset

/-- info: 'rind.aarch64.sha3_family_finish_reset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms sha3_family_finish_reset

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
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt] -/
#guard_msgs in
#check_witness expand_key_mode_spec using witness.aesModeNew

/-- info: 'rind.aarch64.expand_key_mode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms expand_key_mode_spec

/-- info: rind.aarch64.witness.aesModeDecNew witnesses rind.aarch64.dec_key_new_mode_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt] -/
#guard_msgs in
#check_witness dec_key_new_mode_spec using witness.aesModeDecNew

/-- info: 'rind.aarch64.dec_key_new_mode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dec_key_new_mode_spec

/-- info: rind.aarch64.witness.aesCtr witnesses rind.aarch64.aes_ctr_apply_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt] -/
#guard_msgs in
#check_witness aes_ctr_apply_spec using witness.aesCtr

/-- info: 'rind.aarch64.aes_ctr_apply_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_ctr_apply_spec

/-- info: rind.aarch64.witness.aesCbcEncrypt witnesses rind.aarch64.aes_cbc_encrypt_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt] -/
#guard_msgs in
#check_witness aes_cbc_encrypt_spec using witness.aesCbcEncrypt

/-- info: 'rind.aarch64.aes_cbc_encrypt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_cbc_encrypt_spec

/-- info: rind.aarch64.witness.aesCbcDecrypt witnesses rind.aarch64.aes_cbc_decrypt_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt] -/
#guard_msgs in
#check_witness aes_cbc_decrypt_spec using witness.aesCbcDecrypt

/-- info: 'rind.aarch64.aes_cbc_decrypt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_cbc_decrypt_spec

/-- info: rind.aarch64.witness.kekNew witnesses rind.aarch64.kek_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt] -/
#guard_msgs in
#check_witness kek_new_spec using witness.kekNew

/-- info: 'rind.aarch64.kek_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kek_new_spec

/-- info: rind.aarch64.witness.kekWrap witnesses rind.aarch64.kek_wrap_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt] -/
#guard_msgs in
#check_witness kek_wrap_spec using witness.kekWrap

/-- info: 'rind.aarch64.kek_wrap_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kek_wrap_spec

/-- info: rind.aarch64.witness.kekUnwrap witnesses rind.aarch64.kek_unwrap_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness kek_unwrap_spec using witness.kekUnwrap

/-- info: 'rind.aarch64.kek_unwrap_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 ct_compare_bytes_spec_generated] -/
#guard_msgs in
#print axioms kek_unwrap_spec

/-- info: rind.aarch64.witness.kekWrapPadded witnesses rind.aarch64.kek_wrap_padded_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt] -/
#guard_msgs in
#check_witness kek_wrap_padded_spec using witness.kekWrapPadded

/-- info: 'rind.aarch64.kek_wrap_padded_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kek_wrap_padded_spec

/-- info: rind.aarch64.witness.kekUnwrapPadded witnesses rind.aarch64.kek_unwrap_padded_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness kek_unwrap_padded_spec using witness.kekUnwrapPadded

/-- info: 'rind.aarch64.kek_unwrap_padded_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 ct_compare_bytes_spec_generated] -/
#guard_msgs in
#print axioms kek_unwrap_padded_spec

/-- info: rind.aarch64.witness.kekWrapKey witnesses rind.aarch64.kek_wrap_key_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt] -/
#guard_msgs in
#check_witness kek_wrap_key_spec using witness.kekWrapKey

/-- info: 'rind.aarch64.kek_wrap_key_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kek_wrap_key_spec

/-- info: rind.aarch64.witness.kekUnwrapKey witnesses rind.aarch64.kek_unwrap_key_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness kek_unwrap_key_spec using witness.kekUnwrapKey

/-- info: 'rind.aarch64.kek_unwrap_key_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 ct_compare_bytes_spec_generated] -/
#guard_msgs in
#print axioms kek_unwrap_key_spec

/-- info: rind.aarch64.witness.aesCtrNew witnesses rind.aarch64.aes_ctr_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt] -/
#guard_msgs in
#check_witness aes_ctr_new_spec using witness.aesCtrNew

/-- info: 'rind.aarch64.aes_ctr_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_ctr_new_spec

/-- info: rind.aarch64.witness.aesCtrApi witnesses rind.aarch64.aes_ctr_apply_keystream_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt] -/
#guard_msgs in
#check_witness aes_ctr_apply_keystream_spec using witness.aesCtrApi

/-- info: 'rind.aarch64.aes_ctr_apply_keystream_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_ctr_apply_keystream_spec

/-- info: rind.aarch64.witness.aesCbcNew witnesses rind.aarch64.aes_cbc_encrypting_key_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt] -/
#guard_msgs in
#check_witness aes_cbc_encrypting_key_new_spec using witness.aesCbcNew

/-- info: 'rind.aarch64.aes_cbc_encrypting_key_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_cbc_encrypting_key_new_spec

/-- info: rind.aarch64.witness.aesCbcDecNew witnesses rind.aarch64.aes_cbc_decrypting_key_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt] -/
#guard_msgs in
#check_witness aes_cbc_decrypting_key_new_spec using witness.aesCbcDecNew

/-- info: 'rind.aarch64.aes_cbc_decrypting_key_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_cbc_decrypting_key_new_spec

/-- info: rind.aarch64.witness.aesCbcEncryptBlocks witnesses rind.aarch64.aes_cbc_encrypt_blocks_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt] -/
#guard_msgs in
#check_witness aes_cbc_encrypt_blocks_spec using witness.aesCbcEncryptBlocks

/-- info: 'rind.aarch64.aes_cbc_encrypt_blocks_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_cbc_encrypt_blocks_spec

/-- info: rind.aarch64.witness.aesCbcDecryptBlocks witnesses rind.aarch64.aes_cbc_decrypt_blocks_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt] -/
#guard_msgs in
#check_witness aes_cbc_decrypt_blocks_spec using witness.aesCbcDecryptBlocks

/-- info: 'rind.aarch64.aes_cbc_decrypt_blocks_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_cbc_decrypt_blocks_spec

/-- info: rind.aarch64.witness.aesCbcEncryptVec witnesses rind.aarch64.aes_cbc_encrypt_vec_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt] -/
#guard_msgs in
#check_witness aes_cbc_encrypt_vec_spec using witness.aesCbcEncryptVec

/-- info: 'rind.aarch64.aes_cbc_encrypt_vec_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_cbc_encrypt_vec_spec

/-- info: rind.aarch64.witness.aesCbcDecryptApi witnesses rind.aarch64.aes_cbc_decrypting_key_decrypt_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt] -/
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

/-- info: rind.aarch64.witness.assembly.bignum_eq_constant_time witnesses rind.aarch64.bignumEq.constant_time; outside facts: [] -/
#guard_msgs in
#check_witness bignumEq.constant_time using witness.assembly.bignum_eq_constant_time

/-- info: 'rind.aarch64.bignumEq.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignumEq.constant_time

/-- info: rind.aarch64.witness.assembly.bignum_cmp_lt_constant_time witnesses rind.aarch64.bignumCmpLt.constant_time; outside facts: [] -/
#guard_msgs in
#check_witness bignumCmpLt.constant_time using witness.assembly.bignum_cmp_lt_constant_time

/-- info: 'rind.aarch64.bignumCmpLt.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignumCmpLt.constant_time

/-- info: rind.aarch64.witness.assembly.bignum_mux_constant_time witnesses rind.aarch64.bignumMux.constant_time; outside facts: [] -/
#guard_msgs in
#check_witness bignumMux.constant_time using witness.assembly.bignum_mux_constant_time

/-- info: 'rind.aarch64.bignumMux.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignumMux.constant_time

/-- info: rind.aarch64.witness.assembly.bignum_modadd_constant_time witnesses rind.aarch64.bignumModAdd.constant_time; outside facts: [] -/
#guard_msgs in
#check_witness bignumModAdd.constant_time using witness.assembly.bignum_modadd_constant_time

/-- info: 'rind.aarch64.bignumModAdd.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignumModAdd.constant_time

/-- info: rind.aarch64.witness.assembly.bignum_modsub_constant_time witnesses rind.aarch64.bignumModSub.constant_time; outside facts: [] -/
#guard_msgs in
#check_witness bignumModSub.constant_time using witness.assembly.bignum_modsub_constant_time

/-- info: 'rind.aarch64.bignumModSub.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignumModSub.constant_time

/-- info: rind.aarch64.witness.assembly.bignum_demont_constant_time witnesses rind.aarch64.bignumDemont.constant_time; outside facts: [] -/
#guard_msgs in
#check_witness bignumDemont.constant_time using witness.assembly.bignum_demont_constant_time

/-- info: 'rind.aarch64.bignumDemont.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignumDemont.constant_time

/-- info: rind.aarch64.witness.assembly.bignum_montmul_constant_time witnesses rind.aarch64.bignumMontmul.constant_time; outside facts: [] -/
#guard_msgs in
#check_witness bignumMontmul.constant_time using witness.assembly.bignum_montmul_constant_time

/-- info: 'rind.aarch64.bignumMontmul.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignumMontmul.constant_time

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
 aapcs64_call,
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
 aapcs64_call,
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
 vg_mlkem768_encaps_ffi,
 vg_mlkem768_encaps_h_ffi] -/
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
 vg_mlkem768_check_ek_ffi] -/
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
 aapcs64_call,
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
 aapcs64_call,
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
 aapcs64_call,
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
 aapcs64_call,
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
 aapcs64_call,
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
 vg_mlkem768_check_ek_ffi] -/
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
 vg_mlkem768_encaps_ffi,
 vg_mlkem768_encaps_h_ffi] -/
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
 vg_mlkem768_encaps_ffi,
 vg_mlkem768_encaps_h_ffi] -/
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

/-- info: rind.aarch64.witness.initialCounter witnesses rind.aarch64.initial_counter_spec; outside facts: [] -/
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

/-- info: rind.aarch64.witness.taggedFrom witnesses rind.aarch64.long.tagged_from_spec; outside facts: [] -/
#guard_msgs in
#check_witness long.tagged_from_spec using witness.taggedFrom

/-- info: 'rind.aarch64.long.tagged_from_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 aes128_gcm_dec_alt_spec_generated,
 aes128_gcm_dec_spec_generated,
 aes128_gcm_enc_alt_spec_generated,
 aes128_gcm_enc_spec_generated,
 aes256_gcm_dec_alt_spec_generated,
 aes256_gcm_dec_spec_generated,
 aes256_gcm_enc_alt_spec_generated,
 aes256_gcm_enc_spec_generated] -/
#guard_msgs in
#print axioms long.tagged_from_spec

/-- info: rind.aarch64.witness.taggedSeal witnesses rind.aarch64.long.tagged_seal_spec; outside facts: [] -/
#guard_msgs in
#check_witness long.tagged_seal_spec using witness.taggedSeal

/-- info: 'rind.aarch64.long.tagged_seal_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 aes128_gcm_dec_alt_spec_generated,
 aes128_gcm_dec_spec_generated,
 aes128_gcm_enc_alt_spec_generated,
 aes128_gcm_enc_spec_generated,
 aes256_gcm_dec_alt_spec_generated,
 aes256_gcm_dec_spec_generated,
 aes256_gcm_enc_alt_spec_generated,
 aes256_gcm_enc_spec_generated] -/
#guard_msgs in
#print axioms long.tagged_seal_spec

/-- info: rind.aarch64.witness.taggedSeal witnesses rind.aarch64.long.tagged_open_spec; outside facts: [] -/
#guard_msgs in
#check_witness long.tagged_open_spec using witness.taggedSeal

/-- info: 'rind.aarch64.long.tagged_open_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 aes128_gcm_dec_alt_spec_generated,
 aes128_gcm_dec_spec_generated,
 aes128_gcm_enc_alt_spec_generated,
 aes128_gcm_enc_spec_generated,
 aes256_gcm_dec_alt_spec_generated,
 aes256_gcm_dec_spec_generated,
 aes256_gcm_enc_alt_spec_generated,
 aes256_gcm_enc_spec_generated] -/
#guard_msgs in
#print axioms long.tagged_open_spec

/-- info: rind.aarch64.witness.composedGcm witnesses rind.aarch64.composed.composed_spec; outside facts: [] -/
#guard_msgs in
#check_witness composed.composed_spec using witness.composedGcm

/-- info: 'rind.aarch64.composed.composed_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms composed.composed_spec

/-- info: rind.aarch64.witness.aesGcmNew witnesses rind.aarch64.aes_gcm_new; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness aes_gcm_new using witness.aesGcmNew

/-- info: 'rind.aarch64.aes_gcm_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_gcm_new

/-- info: rind.aarch64.witness.aesGcmSealer witnesses rind.aarch64.aes_gcm_sealer; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness aes_gcm_sealer using witness.aesGcmSealer

/-- info: 'rind.aarch64.aes_gcm_sealer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aes_gcm_sealer

/-- info: rind.aarch64.witness.aesGcmSeal witnesses rind.aarch64.aes_gcm_seal; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness aes_gcm_seal using witness.aesGcmSeal

/-- info: 'rind.aarch64.aes_gcm_seal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 aes128_gcm_dec_alt_spec_generated,
 aes128_gcm_dec_spec_generated,
 aes128_gcm_enc_alt_spec_generated,
 aes128_gcm_enc_spec_generated,
 aes256_gcm_dec_alt_spec_generated,
 aes256_gcm_dec_spec_generated,
 aes256_gcm_enc_alt_spec_generated,
 aes256_gcm_enc_spec_generated,
 vg_aes_gcm_prepare_aes_ffi,
 vg_aes_gcm_seal_contiguous_prepared_aes_ffi] -/
#guard_msgs in
#print axioms aes_gcm_seal

/-- info: rind.aarch64.witness.aesGcmAppend witnesses rind.aarch64.aes_gcm_seal_append_tag; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness aes_gcm_seal_append_tag using witness.aesGcmAppend

/-- info: 'rind.aarch64.aes_gcm_seal_append_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 aes128_gcm_dec_alt_spec_generated,
 aes128_gcm_dec_spec_generated,
 aes128_gcm_enc_alt_spec_generated,
 aes128_gcm_enc_spec_generated,
 aes256_gcm_dec_alt_spec_generated,
 aes256_gcm_dec_spec_generated,
 aes256_gcm_enc_alt_spec_generated,
 aes256_gcm_enc_spec_generated,
 vg_aes_gcm_prepare_aes_ffi,
 vg_aes_gcm_seal_contiguous_prepared_aes_ffi] -/
#guard_msgs in
#print axioms aes_gcm_seal_append_tag

/-- info: rind.aarch64.witness.aesGcmSealVec witnesses rind.aarch64.aes_gcm_seal_append_tag_vec; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness aes_gcm_seal_append_tag_vec using witness.aesGcmSealVec

/-- info: 'rind.aarch64.aes_gcm_seal_append_tag_vec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 aes128_gcm_dec_alt_spec_generated,
 aes128_gcm_dec_spec_generated,
 aes128_gcm_enc_alt_spec_generated,
 aes128_gcm_enc_spec_generated,
 aes256_gcm_dec_alt_spec_generated,
 aes256_gcm_dec_spec_generated,
 aes256_gcm_enc_alt_spec_generated,
 aes256_gcm_enc_spec_generated,
 vg_aes_gcm_prepare_aes_ffi,
 vg_aes_gcm_seal_contiguous_prepared_aes_ffi] -/
#guard_msgs in
#print axioms aes_gcm_seal_append_tag_vec

/-- info: rind.aarch64.witness.aesGcmOpenTag witnesses rind.aarch64.aes_gcm_open_separate_tag; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness aes_gcm_open_separate_tag using witness.aesGcmOpenTag

/-- info: 'rind.aarch64.aes_gcm_open_separate_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 aes128_gcm_dec_alt_spec_generated,
 aes128_gcm_dec_spec_generated,
 aes128_gcm_enc_alt_spec_generated,
 aes128_gcm_enc_spec_generated,
 aes256_gcm_dec_alt_spec_generated,
 aes256_gcm_dec_spec_generated,
 aes256_gcm_enc_alt_spec_generated,
 aes256_gcm_enc_spec_generated,
 ct_compare_bytes_spec_generated,
 vg_aes_gcm_open_prepared_aes_ffi,
 vg_aes_gcm_prepare_aes_ffi] -/
#guard_msgs in
#print axioms aes_gcm_open_separate_tag

/-- info: rind.aarch64.witness.aesGcmOpen witnesses rind.aarch64.aes_gcm_open; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness aes_gcm_open using witness.aesGcmOpen

/-- info: 'rind.aarch64.aes_gcm_open' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 aes128_gcm_dec_alt_spec_generated,
 aes128_gcm_dec_spec_generated,
 aes128_gcm_enc_alt_spec_generated,
 aes128_gcm_enc_spec_generated,
 aes256_gcm_dec_alt_spec_generated,
 aes256_gcm_dec_spec_generated,
 aes256_gcm_enc_alt_spec_generated,
 aes256_gcm_enc_spec_generated,
 ct_compare_bytes_spec_generated,
 vg_aes_gcm_open_prepared_aes_ffi,
 vg_aes_gcm_prepare_aes_ffi] -/
#guard_msgs in
#print axioms aes_gcm_open

/-- info: rind.aarch64.witness.gcmNew witnesses rind.aarch64.gcm_key_new; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness gcm_key_new using witness.gcmNew

/-- info: 'rind.aarch64.gcm_key_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gcm_key_new

/-- info: rind.aarch64.witness.gcmSeal witnesses rind.aarch64.gcm_key_seal; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness gcm_key_seal using witness.gcmSeal

/-- info: 'rind.aarch64.gcm_key_seal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 aes128_gcm_dec_alt_spec_generated,
 aes128_gcm_dec_spec_generated,
 aes128_gcm_enc_alt_spec_generated,
 aes128_gcm_enc_spec_generated,
 aes256_gcm_dec_alt_spec_generated,
 aes256_gcm_dec_spec_generated,
 aes256_gcm_enc_alt_spec_generated,
 aes256_gcm_enc_spec_generated,
 vg_aes_gcm_prepare_aes_ffi,
 vg_aes_gcm_seal_contiguous_prepared_aes_ffi] -/
#guard_msgs in
#print axioms gcm_key_seal

/-- info: rind.aarch64.witness.gcmAppend witnesses rind.aarch64.gcm_key_seal_append_tag; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness gcm_key_seal_append_tag using witness.gcmAppend

/-- info: 'rind.aarch64.gcm_key_seal_append_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 aes128_gcm_dec_alt_spec_generated,
 aes128_gcm_dec_spec_generated,
 aes128_gcm_enc_alt_spec_generated,
 aes128_gcm_enc_spec_generated,
 aes256_gcm_dec_alt_spec_generated,
 aes256_gcm_dec_spec_generated,
 aes256_gcm_enc_alt_spec_generated,
 aes256_gcm_enc_spec_generated,
 vg_aes_gcm_prepare_aes_ffi,
 vg_aes_gcm_seal_contiguous_prepared_aes_ffi] -/
#guard_msgs in
#print axioms gcm_key_seal_append_tag

/-- info: rind.aarch64.witness.gcmOpenTag witnesses rind.aarch64.gcm_key_open_separate_tag; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness gcm_key_open_separate_tag using witness.gcmOpenTag

/-- info: 'rind.aarch64.gcm_key_open_separate_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 aes128_gcm_dec_alt_spec_generated,
 aes128_gcm_dec_spec_generated,
 aes128_gcm_enc_alt_spec_generated,
 aes128_gcm_enc_spec_generated,
 aes256_gcm_dec_alt_spec_generated,
 aes256_gcm_dec_spec_generated,
 aes256_gcm_enc_alt_spec_generated,
 aes256_gcm_enc_spec_generated,
 ct_compare_bytes_spec_generated,
 vg_aes_gcm_open_prepared_aes_ffi,
 vg_aes_gcm_prepare_aes_ffi] -/
#guard_msgs in
#print axioms gcm_key_open_separate_tag

/-- info: rind.aarch64.witness.gcmOpen witnesses rind.aarch64.gcm_key_open; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness gcm_key_open using witness.gcmOpen

/-- info: 'rind.aarch64.gcm_key_open' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 aes128_gcm_dec_alt_spec_generated,
 aes128_gcm_dec_spec_generated,
 aes128_gcm_enc_alt_spec_generated,
 aes128_gcm_enc_spec_generated,
 aes256_gcm_dec_alt_spec_generated,
 aes256_gcm_dec_spec_generated,
 aes256_gcm_enc_alt_spec_generated,
 aes256_gcm_enc_spec_generated,
 ct_compare_bytes_spec_generated,
 vg_aes_gcm_open_prepared_aes_ffi,
 vg_aes_gcm_prepare_aes_ffi] -/
#guard_msgs in
#print axioms gcm_key_open

/-- info: rind.aarch64.witness.sealSve2 witnesses rind.aarch64.chacha20_poly1305_seal_sve2_spec; outside facts: [∃ t,
   chacha20.low.aarch64.cpu.HaveSve2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness chacha20_poly1305_seal_sve2_spec using witness.sealSve2

/-- info: 'rind.aarch64.chacha20_poly1305_seal_sve2_spec' depends on axioms: [propext, Classical.choice, Quot.sound, aapcs64_call] -/
#guard_msgs in
#print axioms chacha20_poly1305_seal_sve2_spec

/-- info: rind.aarch64.witness.openSve2 witnesses rind.aarch64.chacha20_poly1305_open_sve2_spec; outside facts: [∃ t,
   chacha20.low.aarch64.cpu.HaveSve2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness chacha20_poly1305_open_sve2_spec using witness.openSve2

/-- info: 'rind.aarch64.chacha20_poly1305_open_sve2_spec' depends on axioms: [propext, Classical.choice, Quot.sound, aapcs64_call] -/
#guard_msgs in
#print axioms chacha20_poly1305_open_sve2_spec

/-- info: rind.aarch64.witness.sealNeon witnesses rind.aarch64.chacha20_poly1305_seal_neon_spec; outside facts: [chacha20.low.aarch64.cpu.HaveSve2.check =
   Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness chacha20_poly1305_seal_neon_spec using witness.sealNeon

/-- info: 'rind.aarch64.chacha20_poly1305_seal_neon_spec' depends on axioms: [propext, Classical.choice, Quot.sound, aapcs64_call] -/
#guard_msgs in
#print axioms chacha20_poly1305_seal_neon_spec

/-- info: rind.aarch64.witness.openNeon witnesses rind.aarch64.chacha20_poly1305_open_neon_spec; outside facts: [chacha20.low.aarch64.cpu.HaveSve2.check =
   Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness chacha20_poly1305_open_neon_spec using witness.openNeon

/-- info: 'rind.aarch64.chacha20_poly1305_open_neon_spec' depends on axioms: [propext, Classical.choice, Quot.sound, aapcs64_call] -/
#guard_msgs in
#print axioms chacha20_poly1305_open_neon_spec

/-- info: rind.aarch64.witness.sealAwsLc witnesses rind.aarch64.chacha20_poly1305_seal_aws_lc_spec; outside facts: [chacha20.low.aarch64.cpu.HaveSve2.check =
   Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness chacha20_poly1305_seal_aws_lc_spec using witness.sealAwsLc

/-- info: 'rind.aarch64.chacha20_poly1305_seal_aws_lc_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call] -/
#guard_msgs in
#print axioms chacha20_poly1305_seal_aws_lc_spec

/-- info: rind.aarch64.witness.openAwsLc witnesses rind.aarch64.chacha20_poly1305_open_aws_lc_spec; outside facts: [low.entry.Entry.assert_held =
   Aeneas.Std.Result.ok (),
 chacha20.low.aarch64.cpu.HaveSve2.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness chacha20_poly1305_open_aws_lc_spec using witness.openAwsLc

/-- info: 'rind.aarch64.chacha20_poly1305_open_aws_lc_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 ct_compare_bytes_spec_generated] -/
#guard_msgs in
#print axioms chacha20_poly1305_open_aws_lc_spec

/-- info: rind.aarch64.witness.sealsDispatch witnesses rind.aarch64.seals; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, chacha20.low.aarch64.cpu.HaveSve2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness seals using witness.sealsDispatch

/-- info: 'rind.aarch64.seals' depends on axioms: [propext, Classical.choice, Quot.sound, aapcs64_call] -/
#guard_msgs in
#print axioms seals

/-- info: rind.aarch64.witness.opensDispatch witnesses rind.aarch64.opens; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, chacha20.low.aarch64.cpu.HaveSve2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness opens using witness.opensDispatch

/-- info: 'rind.aarch64.opens' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 ct_compare_bytes_spec_generated] -/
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
     chacha20.low.aarch64.cpu.HaveSve2.check =
       Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.aarch64.aapcs64_call] -/
#guard_msgs in
#check_witness chacha20_poly1305_seal using witness.chachaSeal
  with [aapcs64_call]

/-- info: 'rind.aarch64.chacha20_poly1305_seal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_seal

/-- info: rind.aarch64.witness.chachaSealAppendTag witnesses rind.aarch64.chacha20_poly1305_seal_append_tag; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     chacha20.low.aarch64.cpu.HaveSve2.check =
       Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.aarch64.aapcs64_call] -/
#guard_msgs in
#check_witness chacha20_poly1305_seal_append_tag using witness.chachaSealAppendTag
  with [aapcs64_call]

/-- info: 'rind.aarch64.chacha20_poly1305_seal_append_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_seal_append_tag

/-- info: rind.aarch64.witness.chachaSealVec witnesses rind.aarch64.chacha20_poly1305_seal_append_tag_vec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     chacha20.low.aarch64.cpu.HaveSve2.check =
       Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.aarch64.aapcs64_call] -/
#guard_msgs in
#check_witness chacha20_poly1305_seal_append_tag_vec using witness.chachaSealVec
  with [aapcs64_call]

/-- info: 'rind.aarch64.chacha20_poly1305_seal_append_tag_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_seal_append_tag_vec

/-- info: rind.aarch64.witness.chachaOpenTag witnesses rind.aarch64.chacha20_poly1305_open_separate_tag; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     chacha20.low.aarch64.cpu.HaveSve2.check =
       Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.aarch64.aapcs64_call] -/
#guard_msgs in
#check_witness chacha20_poly1305_open_separate_tag using witness.chachaOpenTag
  with [aapcs64_call]

/-- info: 'rind.aarch64.chacha20_poly1305_open_separate_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_open_separate_tag

/-- info: rind.aarch64.witness.chachaOpen witnesses rind.aarch64.chacha20_poly1305_open; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     chacha20.low.aarch64.cpu.HaveSve2.check =
       Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.aarch64.aapcs64_call] -/
#guard_msgs in
#check_witness chacha20_poly1305_open using witness.chachaOpen
  with [aapcs64_call]

/-- info: 'rind.aarch64.chacha20_poly1305_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_open

/-- info: rind.aarch64.witness.bytes32 witnesses rind.aarch64.randomized_nonce_key_new; outside facts: [] -/
#guard_msgs in
#check_witness randomized_nonce_key_new using witness.bytes32

/-- info: 'rind.aarch64.randomized_nonce_key_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms randomized_nonce_key_new

open Aeneas Aeneas.Std Result rind.aarch64.chacha20 in
theorem rind.aarch64.witness.randomNonceSeal
    (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hc : ∃ t, low.aarch64.cpu.HaveSve2.check = ok (some t)) (hf : getrandom.Returns 24#usize) :
    hypotheses_of% randomized_nonce_key_seal_append_tag_vec := by
  obtain ⟨t, ht⟩ := hc
  have h := witness.sealsZero ⟨he, t, ht⟩
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  have room : 16 ≤ Usize.max := by
    rcases Usize.bounds_eq with w | w <;> simp [w, U32.max_eq, U64.max_eq]
  exact ⟨⟨⟨Array.repeat 32#usize 0#u8⟩⟩, witness.emptyBytes, ⟨witness.emptyBytes⟩, h,
    room, r, out, hr, trivial⟩

/-- info: rind.aarch64.witness.randomNonceSeal witnesses rind.aarch64.randomized_nonce_key_seal_append_tag_vec; outside facts: [∃
   e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ t, chacha20.low.aarch64.cpu.HaveSve2.check = Aeneas.Std.Result.ok (some t),
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 24#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok p]; additional axioms: [rind.aarch64.aapcs64_call] -/
#guard_msgs in
#check_witness randomized_nonce_key_seal_append_tag_vec using witness.randomNonceSeal
  with [aapcs64_call]

/-- info: 'rind.aarch64.randomized_nonce_key_seal_append_tag_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms randomized_nonce_key_seal_append_tag_vec

/-- info: rind.aarch64.witness.randomNonceOpen witnesses rind.aarch64.randomized_nonce_key_open; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     chacha20.low.aarch64.cpu.HaveSve2.check =
       Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.aarch64.aapcs64_call] -/
#guard_msgs in
#check_witness randomized_nonce_key_open using witness.randomNonceOpen
  with [aapcs64_call]

/-- info: 'rind.aarch64.randomized_nonce_key_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms randomized_nonce_key_open

/-- info: rind.aarch64.witness.chachaCipher witnesses rind.aarch64.chacha20_apply_keystream; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ s, chacha20.low.aarch64.chacha20.VgState.uninit = Aeneas.Std.Result.ok s) ∧
     ∃ s, chacha20.low.aarch64.cpu.HaveSve2.check = Aeneas.Std.Result.ok s] -/
#guard_msgs in
#check_witness chacha20_apply_keystream using witness.chachaCipher

/-- info: 'rind.aarch64.chacha20_apply_keystream' depends on axioms: [propext, Classical.choice, Quot.sound, aapcs64_call] -/
#guard_msgs in
#print axioms chacha20_apply_keystream

/-- info: rind.aarch64.witness.polyUnbounded witnesses rind.aarch64.poly_simd.Unbounded.mac_spec; outside facts: [] -/
#guard_msgs in
#check_witness poly_simd.Unbounded.mac_spec using witness.polyUnbounded

/-- info: 'rind.aarch64.poly_simd.Unbounded.mac_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms poly_simd.Unbounded.mac_spec

/-- info: rind.aarch64.witness.chachaSealer witnesses rind.aarch64.chacha20_poly1305_sealer; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ s, chacha20.low.aarch64.chacha20.VgState.uninit = Aeneas.Std.Result.ok s) ∧
     ∃ s, chacha20.low.aarch64.cpu.HaveSve2.check = Aeneas.Std.Result.ok s] -/
#guard_msgs in
#check_witness chacha20_poly1305_sealer using witness.chachaSealer

/-- info: 'rind.aarch64.chacha20_poly1305_sealer' depends on axioms: [propext, Classical.choice, Quot.sound, aapcs64_call] -/
#guard_msgs in
#print axioms chacha20_poly1305_sealer

/-- info: rind.aarch64.vg_mlkem768_encaps_x2_sha3_ct.witness witnesses rind.aarch64.vg_mlkem768_encaps_x2_sha3_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_mlkem768_encaps_x2_sha3_ct using vg_mlkem768_encaps_x2_sha3_ct.witness
/-- info: 'rind.aarch64.vg_mlkem768_encaps_x2_sha3_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_mlkem768_encaps_x2_sha3_ct

/-- info: rind.aarch64.vg_mlkem768_encaps_x2_sha3_keccak_sha3_ct.witness witnesses rind.aarch64.vg_mlkem768_encaps_x2_sha3_keccak_sha3_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_mlkem768_encaps_x2_sha3_keccak_sha3_ct using vg_mlkem768_encaps_x2_sha3_keccak_sha3_ct.witness
/-- info: 'rind.aarch64.vg_mlkem768_encaps_x2_sha3_keccak_sha3_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_mlkem768_encaps_x2_sha3_keccak_sha3_ct

/-- info: rind.aarch64.vg_mlkem768_encaps_h_x2_sha3_ct.witness witnesses rind.aarch64.vg_mlkem768_encaps_h_x2_sha3_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_mlkem768_encaps_h_x2_sha3_ct using vg_mlkem768_encaps_h_x2_sha3_ct.witness
/-- info: 'rind.aarch64.vg_mlkem768_encaps_h_x2_sha3_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_mlkem768_encaps_h_x2_sha3_ct

/-- info: rind.aarch64.vg_mlkem768_encaps_h_x2_sha3_keccak_sha3_ct.witness witnesses rind.aarch64.vg_mlkem768_encaps_h_x2_sha3_keccak_sha3_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_mlkem768_encaps_h_x2_sha3_keccak_sha3_ct using vg_mlkem768_encaps_h_x2_sha3_keccak_sha3_ct.witness
/-- info: 'rind.aarch64.vg_mlkem768_encaps_h_x2_sha3_keccak_sha3_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_mlkem768_encaps_h_x2_sha3_keccak_sha3_ct

-- `Classical.choice` reaches these two through VG's `AArch64.eval`, which uses Lean
-- core's `BitVec.instLinearOrderPackage`, whose proof uses `Classical.not_not` from 4.36.
/-- info: rind.aarch64.vg_chacha20_poly1305_seal_sve2_ct.witness witnesses rind.aarch64.vg_chacha20_poly1305_seal_sve2_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_chacha20_poly1305_seal_sve2_ct using vg_chacha20_poly1305_seal_sve2_ct.witness
/-- info: 'rind.aarch64.vg_chacha20_poly1305_seal_sve2_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_chacha20_poly1305_seal_sve2_ct

/-- info: rind.aarch64.vg_chacha20_poly1305_open_sve2_ct.witness witnesses rind.aarch64.vg_chacha20_poly1305_open_sve2_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_chacha20_poly1305_open_sve2_ct using vg_chacha20_poly1305_open_sve2_ct.witness
/-- info: 'rind.aarch64.vg_chacha20_poly1305_open_sve2_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_chacha20_poly1305_open_sve2_ct

/-- info: rind.aarch64.vg_aes_gcm_seal_contiguous_prepared_aes_ct.witness witnesses rind.aarch64.vg_aes_gcm_seal_contiguous_prepared_aes_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_aes_gcm_seal_contiguous_prepared_aes_ct using vg_aes_gcm_seal_contiguous_prepared_aes_ct.witness
/-- info: 'rind.aarch64.vg_aes_gcm_seal_contiguous_prepared_aes_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_aes_gcm_seal_contiguous_prepared_aes_ct

/-- info: rind.aarch64.vg_aes_gcm_open_prepared_aes_ct.witness witnesses rind.aarch64.vg_aes_gcm_open_prepared_aes_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_aes_gcm_open_prepared_aes_ct using vg_aes_gcm_open_prepared_aes_ct.witness
/-- info: 'rind.aarch64.vg_aes_gcm_open_prepared_aes_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_aes_gcm_open_prepared_aes_ct

/-- info: rind.aarch64.vg_aes_gcm_prepare_aes_ct.witness witnesses rind.aarch64.vg_aes_gcm_prepare_aes_ct; outside facts: [] -/
#guard_msgs in
#check_witness vg_aes_gcm_prepare_aes_ct using vg_aes_gcm_prepare_aes_ct.witness
/-- info: 'rind.aarch64.vg_aes_gcm_prepare_aes_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vg_aes_gcm_prepare_aes_ct

/-- info: rind.aarch64.witness.p521AffineOfJacobian witnesses rind.aarch64.P521.Field.as_affine_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness P521.Field.as_affine_spec using witness.p521AffineOfJacobian

/-- info: 'rind.aarch64.P521.Field.as_affine_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_inv_p521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_sqr_p521_spec_generated] -/
#guard_msgs in
#print axioms P521.Field.as_affine_spec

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

/-- info: rind.aarch64.witness.p521ParseAgree witnesses rind.aarch64.p521_new_agree; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness p521_new_agree using witness.p521ParseAgree

/-- info: 'rind.aarch64.p521_new_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jscalarmul_spec_generated] -/
#guard_msgs in
#print axioms p521_new_agree

/-- info: rind.aarch64.witness.p521ParseAgree witnesses rind.aarch64.p521_from_spki_agree; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness p521_from_spki_agree using witness.p521ParseAgree

/-- info: 'rind.aarch64.p521_from_spki_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jscalarmul_spec_generated] -/
#guard_msgs in
#print axioms p521_from_spki_agree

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

/-- info: rind.aarch64.witness.p521FromScalar witnesses rind.aarch64.p521_from_scalar_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness p521_from_scalar_panic_free using witness.p521FromScalar

/-- info: 'rind.aarch64.p521_from_scalar_panic_free' depends on axioms: [propext,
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
#guard_msgs (whitespace := lax) in
#print axioms p521_from_scalar_panic_free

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

/-- info: 'rind.aarch64.MlDsaRoutines.pointwiseAcc_spec' depends on axioms: [propext, Classical.choice, Quot.sound, aapcs64_call] -/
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
 aapcs64_call,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
       e]; additional axioms: [rind.aarch64.aapcs64_call,
 rind.aarch64.mldsa_caddq_generated,
 rind.aarch64.mldsa_intt_generated,
 rind.aarch64.mldsa_ntt_generated,
 rind.aarch64.mldsa_rej_uniform_eta2_vartime_generated,
 rind.aarch64.mldsa_rej_uniform_eta4_vartime_generated,
 rind.aarch64.mldsa_rej_uniform_vartime_unchecked_generated,
 rind.aarch64.sha3_keccak2_f1600_spec_generated,
 rind.aarch64.sha3_keccak4_f1600_alt_spec_generated,
 rind.aarch64.sha3_keccak4_f1600_spec_generated] -/
#guard_msgs in
#check_witness MlDsaStream.sign_mu using witness.dsa.streamSign with [
  rind.aarch64.mldsa_caddq_generated,
  rind.aarch64.mldsa_intt_generated,
  rind.aarch64.mldsa_ntt_generated,
  rind.aarch64.mldsa_rej_uniform_eta2_vartime_generated,
  rind.aarch64.mldsa_rej_uniform_eta4_vartime_generated,
  rind.aarch64.mldsa_rej_uniform_vartime_unchecked_generated,
  rind.aarch64.sha3_keccak2_f1600_spec_generated,
  rind.aarch64.sha3_keccak4_f1600_alt_spec_generated,
  rind.aarch64.sha3_keccak4_f1600_spec_generated,
  aapcs64_call]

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
       e]; additional axioms: [rind.aarch64.aapcs64_call,
 rind.aarch64.mldsa_caddq_generated,
 rind.aarch64.mldsa_intt_generated,
 rind.aarch64.mldsa_ntt_generated,
 rind.aarch64.mldsa_rej_uniform_eta2_vartime_generated,
 rind.aarch64.mldsa_rej_uniform_eta4_vartime_generated,
 rind.aarch64.mldsa_rej_uniform_vartime_unchecked_generated,
 rind.aarch64.sha3_keccak2_f1600_spec_generated,
 rind.aarch64.sha3_keccak4_f1600_alt_spec_generated,
 rind.aarch64.sha3_keccak4_f1600_spec_generated] -/
#guard_msgs in
#check_witness MlDsaStream.sign_eq using witness.dsa.streamSignEq with [
  rind.aarch64.mldsa_caddq_generated,
  rind.aarch64.mldsa_intt_generated,
  rind.aarch64.mldsa_ntt_generated,
  rind.aarch64.mldsa_rej_uniform_eta2_vartime_generated,
  rind.aarch64.mldsa_rej_uniform_eta4_vartime_generated,
  rind.aarch64.mldsa_rej_uniform_vartime_unchecked_generated,
  rind.aarch64.sha3_keccak2_f1600_spec_generated,
  rind.aarch64.sha3_keccak4_f1600_alt_spec_generated,
  rind.aarch64.sha3_keccak4_f1600_spec_generated,
  aapcs64_call]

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
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_decompose_32_generated,
 mldsa_decompose_88_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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

-- No higher-level pin reaches the modular subtraction wrapper's HOL Light contract.
/-- info: rind.aarch64.witness.modSub witnesses rind.aarch64.bignum_modsub_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_modsub_spec using witness.modSub

/-- info: 'rind.aarch64.bignum_modsub_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_modsub_unchecked_spec_generated] -/
#guard_msgs in
#print axioms bignum_modsub_spec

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

/-- info: rind.aarch64.witness.negModInv witnesses rind.aarch64.bignum_negmodinv_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_negmodinv_spec using witness.negModInv

/-- info: 'rind.aarch64.bignum_negmodinv_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated] -/
#guard_msgs in
#print axioms bignum_negmodinv_spec

/-- info: rind.aarch64.witness.rsaVerify witnesses rind.aarch64.pkcs1_sha256_verify; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness pkcs1_sha256_verify using witness.rsaVerify

/-- info: 'rind.aarch64.pkcs1_sha256_verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 mul_mont_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms pkcs1_sha256_verify

/-- info: rind.aarch64.witness.rsaPss witnesses rind.aarch64.pss_sha256_verify; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness pss_sha256_verify using witness.rsaPss

/-- info: 'rind.aarch64.pss_sha256_verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 bignum_cmp_lt_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 ct_compare_bytes_spec_generated,
 mul_mont_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms pss_sha256_verify

/-- info: rind.aarch64.witness.pssEncode witnesses rind.aarch64.encode_pss_sig_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok
       p]; additional axioms: [rind.aarch64.sha256_block_data_order_hw_spec_generated,
 rind.aarch64.sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#check_witness encode_pss_sig_spec using witness.pssEncode with [
  sha256_block_data_order_hw_spec_generated, sha256_block_data_order_nohw_spec_generated]

/-- info: 'rind.aarch64.encode_pss_sig_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms encode_pss_sig_spec

/-- info: rind.aarch64.witness.oaepEncode witnesses rind.aarch64.encode_oaep_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok
       p]; additional axioms: [rind.aarch64.sha256_block_data_order_hw_spec_generated,
 rind.aarch64.sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#check_witness encode_oaep_spec using witness.oaepEncode with [
  sha256_block_data_order_hw_spec_generated, sha256_block_data_order_nohw_spec_generated]

/-- info: 'rind.aarch64.encode_oaep_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms encode_oaep_spec

/-- info: rind.aarch64.witness.oaepDecode witnesses rind.aarch64.decode_oaep_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t,
       low.aarch64.cpu.HaveCryptoExt.check =
         Aeneas.Std.Result.ok
           t]; additional axioms: [rind.aarch64.sha256_block_data_order_hw_spec_generated,
 rind.aarch64.sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#check_witness decode_oaep_spec using witness.oaepDecode with [
  sha256_block_data_order_hw_spec_generated, sha256_block_data_order_nohw_spec_generated]

/-- info: 'rind.aarch64.decode_oaep_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 ct_compare_bytes_spec_generated] -/
#guard_msgs in
#print axioms decode_oaep_spec

/-- info: rind.aarch64.witness.rsaVerifySafe witnesses rind.aarch64.rsa_sha256_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness rsa_sha256_verify_panic_free using witness.rsaVerifySafe

/-- info: 'rind.aarch64.rsa_sha256_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 bignum_cmp_lt_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 ct_compare_bytes_spec_generated,
 mul_mont_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms rsa_sha256_verify_panic_free

/-- info: rind.aarch64.witness.rsaSha1VerifySafe witnesses rind.aarch64.rsa_sha1_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ low.aarch64.sha1.sha1_compress_blocks = witness.sha1Model] -/
#guard_msgs in
#check_witness rsa_sha1_verify_panic_free using witness.rsaSha1VerifySafe

/-- info: 'rind.aarch64.rsa_sha1_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 mul_mont_spec_generated] -/
#guard_msgs in
#print axioms rsa_sha1_verify_panic_free

/-- info: rind.aarch64.witness.rsaSha512VerifySafe witnesses rind.aarch64.rsa_sha512_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness rsa_sha512_verify_panic_free using witness.rsaSha512VerifySafe

/-- info: 'rind.aarch64.rsa_sha512_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 bignum_cmp_lt_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 compress_aligned_spec,
 ct_compare_bytes_spec_generated,
 mul_mont_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#print axioms rsa_sha512_verify_panic_free

/-- info: rind.aarch64.witness.rsaFromPkcs1 witnesses rind.aarch64.rsa_signature_from_pkcs1_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_signature_from_pkcs1_spec using witness.rsaFromPkcs1

/-- info: 'rind.aarch64.rsa_signature_from_pkcs1_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_vg_precompute_ffi] -/
#guard_msgs in
#print axioms rsa_signature_from_pkcs1_spec

/-- info: rind.aarch64.witness.rsaSpki witnesses rind.aarch64.rsa_signature_from_spki_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_signature_from_spki_spec using witness.rsaSpki

/-- info: 'rind.aarch64.rsa_signature_from_spki_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_vg_precompute_ffi] -/
#guard_msgs in
#print axioms rsa_signature_from_spki_spec

/-- info: rind.aarch64.witness.rsaLoad witnesses rind.aarch64.rsa_signature_from_pkcs1_load_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_signature_from_pkcs1_load_spec using witness.rsaLoad

/-- info: 'rind.aarch64.rsa_signature_from_pkcs1_load_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_vg_precompute_ffi] -/
#guard_msgs in
#print axioms rsa_signature_from_pkcs1_load_spec

/-- info: rind.aarch64.witness.rsaComponents witnesses rind.aarch64.rsa_signature_from_components_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_signature_from_components_spec using witness.rsaComponents

/-- info: 'rind.aarch64.rsa_signature_from_components_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_vg_precompute_ffi] -/
#guard_msgs in
#print axioms rsa_signature_from_components_spec

/-- info: rind.aarch64.witness.rsaComponentsSafe witnesses rind.aarch64.rsa_signature_from_components_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_signature_from_components_panic_free using witness.rsaComponentsSafe

/-- info: 'rind.aarch64.rsa_signature_from_components_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_vg_precompute_ffi] -/
#guard_msgs in
#print axioms rsa_signature_from_components_panic_free

/-- info: rind.aarch64.witness.rsaLoad witnesses rind.aarch64.rsa_signature_from_spki_load_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_signature_from_spki_load_spec using witness.rsaLoad

/-- info: 'rind.aarch64.rsa_signature_from_spki_load_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_vg_precompute_ffi] -/
#guard_msgs in
#print axioms rsa_signature_from_spki_load_spec

/-- info: rind.aarch64.witness.rsaLoad witnesses rind.aarch64.rsa_signature_from_pkcs1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_signature_from_pkcs1_panic_free using witness.rsaLoad

/-- info: 'rind.aarch64.rsa_signature_from_pkcs1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_vg_precompute_ffi] -/
#guard_msgs in
#print axioms rsa_signature_from_pkcs1_panic_free

/-- info: rind.aarch64.witness.rsaLoad witnesses rind.aarch64.rsa_signature_from_spki_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_signature_from_spki_panic_free using witness.rsaLoad

/-- info: 'rind.aarch64.rsa_signature_from_spki_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_vg_precompute_ffi] -/
#guard_msgs in
#print axioms rsa_signature_from_spki_panic_free

/-- info: rind.aarch64.witness.slh.verify witnesses rind.aarch64.SlhDsaApi.api_verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t,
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
 sha256_block_data_order_nohw_spec_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#print axioms SlhDsaApi.api_verify_spec

/-- info: rind.aarch64.witness.slh.sign witnesses rind.aarch64.SlhDsaSign.api_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t,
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
 sha256_block_data_order_nohw_spec_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#print axioms SlhDsaSign.api_sign_spec

/-- info: rind.aarch64.witness.slh.generate witnesses rind.aarch64.SlhDsaSign.api_generate_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t,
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
 sha256_block_data_order_nohw_spec_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#print axioms SlhDsaSign.api_generate_spec

/-- info: rind.aarch64.witness.slh.load witnesses rind.aarch64.SlhDsaSign.from_secret_key_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t,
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
 sha256_block_data_order_nohw_spec_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#print axioms SlhDsaSign.from_secret_key_spec

/-- info: rind.aarch64.witness.slh.pkcs8 witnesses rind.aarch64.SlhDsaSign.pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t] -/
#guard_msgs (whitespace := lax) in
#check_witness SlhDsaSign.pkcs8_panic_free using witness.slh.pkcs8

/-- info: 'rind.aarch64.SlhDsaSign.pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_aligned_spec,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs (whitespace := lax) in
#print axioms SlhDsaSign.pkcs8_panic_free

/-- info: rind.aarch64.witness.slh.spki witnesses rind.aarch64.SlhDsaSign.spki_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness SlhDsaSign.spki_panic_free using witness.slh.spki

/-- info: 'rind.aarch64.SlhDsaSign.spki_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SlhDsaSign.spki_panic_free

/-- info: rind.aarch64.witness.slh.newKey witnesses rind.aarch64.SlhDsaSign.new_panic_free; outside facts: [] -/
#guard_msgs (whitespace := lax) in
#check_witness SlhDsaSign.new_panic_free using witness.slh.newKey

/-- info: 'rind.aarch64.SlhDsaSign.new_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SlhDsaSign.new_panic_free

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
 vg_mlkem768_check_ek_ffi,
 vg_mlkem768_encaps_ffi,
 vg_mlkem768_encaps_h_ffi] -/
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
 aapcs64_call,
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
 vg_mlkem768_check_ek_ffi] -/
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
 vg_mlkem768_check_ek_ffi] -/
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
 aapcs64_call,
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
 vg_p256_public_key_ffi] -/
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
 vg_p256_public_key_ffi] -/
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
 aapcs64_call,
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
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_ffi] -/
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
 aapcs64_call,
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
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_ffi] -/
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
 vg_p256_public_key_ffi] -/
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
 vg_p256_public_key_ffi] -/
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
 aapcs64_call,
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
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_ffi] -/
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
 aapcs64_call,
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
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_ffi] -/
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
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p256_ecdsa_verify_panic_free using witness.p256EcdsaNew

/-- info: 'rind.aarch64.p256_ecdsa_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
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
 p256_montjmixadd_unequal_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 vg_p256_verify_ffi] -/
#guard_msgs in
#print axioms p256_ecdsa_verify_panic_free

/-- info: rind.aarch64.witness.p256EcdsaNew witnesses rind.aarch64.p256_ecdsa_verify_asn1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p256_ecdsa_verify_asn1_panic_free using witness.p256EcdsaNew

/-- info: 'rind.aarch64.p256_ecdsa_verify_asn1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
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
 p256_montjmixadd_unequal_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 vg_p256_verify_ffi] -/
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
 aapcs64_call,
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
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_verify_ffi,
 vg_sha512_compress_sha512_ffi] -/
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
 aapcs64_call,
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
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_verify_ffi,
 vg_sha512_compress_sha512_ffi] -/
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
 vg_sha512_compress_sha512_ffi] -/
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
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#print axioms p521_ecdsa_verify_asn1_panic_free

/-- info: rind.aarch64.witness.p256EcdsaSha512Safe witnesses rind.aarch64.p256_ecdsa_sha512_verify_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness p256_ecdsa_sha512_verify_panic_free using witness.p256EcdsaSha512Safe

/-- info: 'rind.aarch64.p256_ecdsa_sha512_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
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
 compress_aligned_spec,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 vg_p256_verify_ffi,
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#print axioms p256_ecdsa_sha512_verify_panic_free

/-- info: rind.aarch64.witness.p256EcdsaSha512Safe witnesses rind.aarch64.p256_ecdsa_sha512_spki_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs (whitespace := lax) in
#check_witness p256_ecdsa_sha512_spki_panic_free using witness.p256EcdsaSha512Safe

/-- info: 'rind.aarch64.p256_ecdsa_sha512_spki_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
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
 compress_aligned_spec,
 p256_montjadd_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_unequal_spec_generated,
 vg_p256_verify_ffi,
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs (whitespace := lax) in
#print axioms p256_ecdsa_sha512_spki_panic_free

/-- info: rind.aarch64.witness.p384EcdsaSha256Safe witnesses rind.aarch64.p384_ecdsa_sha256_verify_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p384_ecdsa_sha256_verify_panic_free using witness.p384EcdsaSha256Safe

/-- info: 'rind.aarch64.p384_ecdsa_sha256_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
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
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 vg_p384_verify_ffi] -/
#guard_msgs in
#print axioms p384_ecdsa_sha256_verify_panic_free

/-- info: rind.aarch64.witness.p384EcdsaSha256Safe witnesses rind.aarch64.p384_ecdsa_sha256_spki_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs (whitespace := lax) in
#check_witness p384_ecdsa_sha256_spki_panic_free using witness.p384EcdsaSha256Safe

/-- info: 'rind.aarch64.p384_ecdsa_sha256_spki_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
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
 p384_montjadd_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated,
 vg_p384_verify_ffi] -/
#guard_msgs (whitespace := lax) in
#print axioms p384_ecdsa_sha256_spki_panic_free

/-- info: rind.aarch64.witness.p384EcdsaNew witnesses rind.aarch64.p384_ecdsa_sha512_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness p384_ecdsa_sha512_verify_panic_free using witness.p384EcdsaNew

/-- info: 'rind.aarch64.p384_ecdsa_sha512_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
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
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_verify_ffi,
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#print axioms p384_ecdsa_sha512_verify_panic_free

/-- info: rind.aarch64.witness.p384EcdsaNew witnesses rind.aarch64.p384_ecdsa_sha512_spki_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs (whitespace := lax) in
#check_witness p384_ecdsa_sha512_spki_panic_free using witness.p384EcdsaNew

/-- info: 'rind.aarch64.p384_ecdsa_sha512_spki_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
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
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_verify_ffi,
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs (whitespace := lax) in
#print axioms p384_ecdsa_sha512_spki_panic_free

/-- info: rind.aarch64.witness.p521EcdsaSha256Safe witnesses rind.aarch64.p521_ecdsa_sha256_verify_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p521_ecdsa_sha256_verify_panic_free using witness.p521EcdsaSha256Safe

/-- info: 'rind.aarch64.p521_ecdsa_sha256_verify_panic_free' depends on axioms: [propext,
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
 p521_jadd_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_sha256_verify_panic_free

/-- info: rind.aarch64.witness.p521EcdsaSha256Safe witnesses rind.aarch64.p521_ecdsa_sha256_spki_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs (whitespace := lax) in
#check_witness p521_ecdsa_sha256_spki_panic_free using witness.p521EcdsaSha256Safe

/-- info: 'rind.aarch64.p521_ecdsa_sha256_spki_panic_free' depends on axioms: [propext,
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
 p521_jadd_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs (whitespace := lax) in
#print axioms p521_ecdsa_sha256_spki_panic_free

/-- info: rind.aarch64.witness.p521EcdsaNew witnesses rind.aarch64.p521_ecdsa_sha384_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs in
#check_witness p521_ecdsa_sha384_verify_panic_free using witness.p521EcdsaNew

/-- info: 'rind.aarch64.p521_ecdsa_sha384_verify_panic_free' depends on axioms: [propext,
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
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs in
#print axioms p521_ecdsa_sha384_verify_panic_free

/-- info: rind.aarch64.witness.p521EcdsaNew witnesses rind.aarch64.p521_ecdsa_sha384_spki_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ c, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok c] -/
#guard_msgs (whitespace := lax) in
#check_witness p521_ecdsa_sha384_spki_panic_free using witness.p521EcdsaNew

/-- info: 'rind.aarch64.p521_ecdsa_sha384_spki_panic_free' depends on axioms: [propext,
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
 vg_sha512_compress_sha512_ffi] -/
#guard_msgs (whitespace := lax) in
#print axioms p521_ecdsa_sha384_spki_panic_free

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
 vg_sha512_compress_sha512_ffi] -/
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

/-- info: rind.aarch64.witness.x25519ParseAgree witnesses rind.aarch64.x25519_new_agree_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness x25519_new_agree_panic_free using witness.x25519ParseAgree

/-- info: 'rind.aarch64.x25519_new_agree_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_eq_spec_generated,
 curve25519_x25519_spec_generated] -/
#guard_msgs in
#print axioms x25519_new_agree_panic_free

/-- info: rind.aarch64.witness.x25519ParseAgree witnesses rind.aarch64.x25519_from_spki_agree_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.aarch64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness x25519_from_spki_agree_panic_free using witness.x25519ParseAgree

/-- info: 'rind.aarch64.x25519_from_spki_agree_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_eq_spec_generated,
 curve25519_x25519_spec_generated] -/
#guard_msgs in
#print axioms x25519_from_spki_agree_panic_free

/-- info: rind.aarch64.witness.p256AgreeSafe witnesses rind.aarch64.p256_agree_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p256_agree_panic_free using witness.p256AgreeSafe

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
 vg_p256_ecdh_ffi] -/
#guard_msgs in
#print axioms p256_agree_panic_free

/-- info: rind.aarch64.witness.p384AgreeSafe witnesses rind.aarch64.p384_agree_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness p384_agree_panic_free using witness.p384AgreeSafe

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

/-- info: rind.aarch64.witness.p521AgreeSafe witnesses rind.aarch64.p521_agree_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness p521_agree_panic_free using witness.p521AgreeSafe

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

/-- info: rind.aarch64.witness.p256ParseAgree witnesses rind.aarch64.p256_new_agree_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p256_new_agree_panic_free using witness.p256ParseAgree

/-- info: 'rind.aarch64.p256_new_agree_panic_free' depends on axioms: [propext,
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
 p256_scalarmul_spec_generated,
 vg_p256_ecdh_ffi] -/
#guard_msgs in
#print axioms p256_new_agree_panic_free

/-- info: rind.aarch64.witness.p256ParseAgree witnesses rind.aarch64.p256_from_spki_agree_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p256_from_spki_agree_panic_free using witness.p256ParseAgree

/-- info: 'rind.aarch64.p256_from_spki_agree_panic_free' depends on axioms: [propext,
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
 p256_scalarmul_spec_generated,
 vg_p256_ecdh_ffi] -/
#guard_msgs in
#print axioms p256_from_spki_agree_panic_free

/-- info: rind.aarch64.witness.p384ParseAgree witnesses rind.aarch64.p384_new_agree_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness p384_new_agree_panic_free using witness.p384ParseAgree

/-- info: 'rind.aarch64.p384_new_agree_panic_free' depends on axioms: [propext,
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
 p384_montjscalarmul_spec_generated] -/
#guard_msgs in
#print axioms p384_new_agree_panic_free

/-- info: rind.aarch64.witness.p384ParseAgree witnesses rind.aarch64.p384_from_spki_agree_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness p384_from_spki_agree_panic_free using witness.p384ParseAgree

/-- info: 'rind.aarch64.p384_from_spki_agree_panic_free' depends on axioms: [propext,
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
 p384_montjscalarmul_spec_generated] -/
#guard_msgs in
#print axioms p384_from_spki_agree_panic_free

/-- info: rind.aarch64.witness.p521ParseAgree witnesses rind.aarch64.p521_new_agree_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness p521_new_agree_panic_free using witness.p521ParseAgree

/-- info: 'rind.aarch64.p521_new_agree_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jscalarmul_spec_generated] -/
#guard_msgs in
#print axioms p521_new_agree_panic_free

/-- info: rind.aarch64.witness.p521ParseAgree witnesses rind.aarch64.p521_from_spki_agree_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness p521_from_spki_agree_panic_free using witness.p521ParseAgree

/-- info: 'rind.aarch64.p521_from_spki_agree_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jscalarmul_spec_generated] -/
#guard_msgs in
#print axioms p521_from_spki_agree_panic_free

/-- info: rind.aarch64.witness.aesGcmOpen witnesses rind.aarch64.aes_gcm_open_panic_free; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness aes_gcm_open_panic_free using witness.aesGcmOpen

/-- info: 'rind.aarch64.aes_gcm_open_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 aes128_gcm_dec_alt_spec_generated,
 aes128_gcm_dec_spec_generated,
 aes128_gcm_enc_alt_spec_generated,
 aes128_gcm_enc_spec_generated,
 aes256_gcm_dec_alt_spec_generated,
 aes256_gcm_dec_spec_generated,
 aes256_gcm_enc_alt_spec_generated,
 aes256_gcm_enc_spec_generated,
 ct_compare_bytes_spec_generated,
 vg_aes_gcm_open_prepared_aes_ffi,
 vg_aes_gcm_prepare_aes_ffi] -/
#guard_msgs in
#print axioms aes_gcm_open_panic_free

/-- info: rind.aarch64.witness.aesGcmOpenTag witnesses rind.aarch64.aes_gcm_open_separate_tag_panic_free; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness aes_gcm_open_separate_tag_panic_free using witness.aesGcmOpenTag

/-- info: 'rind.aarch64.aes_gcm_open_separate_tag_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 aes128_gcm_dec_alt_spec_generated,
 aes128_gcm_dec_spec_generated,
 aes128_gcm_enc_alt_spec_generated,
 aes128_gcm_enc_spec_generated,
 aes256_gcm_dec_alt_spec_generated,
 aes256_gcm_dec_spec_generated,
 aes256_gcm_enc_alt_spec_generated,
 aes256_gcm_enc_spec_generated,
 ct_compare_bytes_spec_generated,
 vg_aes_gcm_open_prepared_aes_ffi,
 vg_aes_gcm_prepare_aes_ffi] -/
#guard_msgs in
#print axioms aes_gcm_open_separate_tag_panic_free

/-- info: rind.aarch64.witness.gcmOpen witnesses rind.aarch64.gcm_key_open_panic_free; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness gcm_key_open_panic_free using witness.gcmOpen

/-- info: 'rind.aarch64.gcm_key_open_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 aes128_gcm_dec_alt_spec_generated,
 aes128_gcm_dec_spec_generated,
 aes128_gcm_enc_alt_spec_generated,
 aes128_gcm_enc_spec_generated,
 aes256_gcm_dec_alt_spec_generated,
 aes256_gcm_dec_spec_generated,
 aes256_gcm_enc_alt_spec_generated,
 aes256_gcm_enc_spec_generated,
 ct_compare_bytes_spec_generated,
 vg_aes_gcm_open_prepared_aes_ffi,
 vg_aes_gcm_prepare_aes_ffi] -/
#guard_msgs in
#print axioms gcm_key_open_panic_free

/-- info: rind.aarch64.witness.gcmOpenTag witnesses rind.aarch64.gcm_key_open_separate_tag_panic_free; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt) ∧
   ∃ o, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok o,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness gcm_key_open_separate_tag_panic_free using witness.gcmOpenTag

/-- info: 'rind.aarch64.gcm_key_open_separate_tag_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 aes128_gcm_dec_alt_spec_generated,
 aes128_gcm_dec_spec_generated,
 aes128_gcm_enc_alt_spec_generated,
 aes128_gcm_enc_spec_generated,
 aes256_gcm_dec_alt_spec_generated,
 aes256_gcm_dec_spec_generated,
 aes256_gcm_enc_alt_spec_generated,
 aes256_gcm_enc_spec_generated,
 ct_compare_bytes_spec_generated,
 vg_aes_gcm_open_prepared_aes_ffi,
 vg_aes_gcm_prepare_aes_ffi] -/
#guard_msgs in
#print axioms gcm_key_open_separate_tag_panic_free

/-- info: rind.aarch64.witness.chachaOpen witnesses rind.aarch64.chacha20_poly1305_open_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     chacha20.low.aarch64.cpu.HaveSve2.check =
       Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.aarch64.aapcs64_call] -/
#guard_msgs in
#check_witness chacha20_poly1305_open_panic_free using witness.chachaOpen
  with [aapcs64_call]

/-- info: 'rind.aarch64.chacha20_poly1305_open_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_open_panic_free

/-- info: rind.aarch64.witness.chachaOpenTag witnesses rind.aarch64.chacha20_poly1305_open_separate_tag_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     chacha20.low.aarch64.cpu.HaveSve2.check =
       Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.aarch64.aapcs64_call] -/
#guard_msgs in
#check_witness chacha20_poly1305_open_separate_tag_panic_free using witness.chachaOpenTag
  with [aapcs64_call]

/-- info: 'rind.aarch64.chacha20_poly1305_open_separate_tag_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_open_separate_tag_panic_free

/-- info: rind.aarch64.witness.randomNonceOpen witnesses rind.aarch64.randomized_nonce_key_open_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ t,
     chacha20.low.aarch64.cpu.HaveSve2.check =
       Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.aarch64.aapcs64_call] -/
#guard_msgs in
#check_witness randomized_nonce_key_open_panic_free using witness.randomNonceOpen
  with [aapcs64_call]

/-- info: 'rind.aarch64.randomized_nonce_key_open_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms randomized_nonce_key_open_panic_free

/-- info: rind.aarch64.witness.kekUnwrapKey witnesses rind.aarch64.kek_unwrap_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ opt, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok opt,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness kek_unwrap_panic_free using witness.kekUnwrapKey

/-- info: 'rind.aarch64.kek_unwrap_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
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
 vg_mlkem768_check_ek_ffi] -/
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
 aapcs64_call,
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
 aapcs64_call,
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
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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

/-- info: rind.aarch64.witness.dsa.streamSafe44 witnesses rind.aarch64.mldsa44_stream_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa44_stream_verify_panic_free using witness.dsa.streamSafe44

/-- info: 'rind.aarch64.mldsa44_stream_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
#print axioms mldsa44_stream_verify_panic_free

/-- info: rind.aarch64.witness.dsa.streamSafe65 witnesses rind.aarch64.mldsa65_stream_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa65_stream_verify_panic_free using witness.dsa.streamSafe65

/-- info: 'rind.aarch64.mldsa65_stream_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
#print axioms mldsa65_stream_verify_panic_free

/-- info: rind.aarch64.witness.dsa.streamSafe87 witnesses rind.aarch64.mldsa87_stream_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa87_stream_verify_panic_free using witness.dsa.streamSafe87

/-- info: 'rind.aarch64.mldsa87_stream_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
#print axioms mldsa87_stream_verify_panic_free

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
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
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
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms mldsa87_from_secret_key_panic_free

/-- info: rind.aarch64.witness.dsa.pkcs44 witnesses rind.aarch64.mldsa44_from_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa44_from_pkcs8_panic_free using witness.dsa.pkcs44

/-- info: 'rind.aarch64.mldsa44_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms mldsa44_from_pkcs8_panic_free

/-- info: rind.aarch64.witness.dsa.pkcs65 witnesses rind.aarch64.mldsa65_from_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa65_from_pkcs8_panic_free using witness.dsa.pkcs65

/-- info: 'rind.aarch64.mldsa65_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms mldsa65_from_pkcs8_panic_free

/-- info: rind.aarch64.witness.dsa.pkcs87 witnesses rind.aarch64.mldsa87_from_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.aarch64.cpu.HaveSha3.check_fast = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.aarch64.cpu.HaveSha3.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa87_from_pkcs8_panic_free using witness.dsa.pkcs87

/-- info: 'rind.aarch64.mldsa87_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 ct_compare_bytes_spec_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_unchecked_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms mldsa87_from_pkcs8_panic_free

/-- info: rind.aarch64.witness.slh.verify witnesses rind.aarch64.slhdsa_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t,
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
 sha256_block_data_order_nohw_spec_generated,
 sha3_keccak2_f1600_spec_generated,
 sha3_keccak4_f1600_alt_spec_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_alt_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_sha512_compress_sha512_ffi] -/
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
 aapcs64_call,
 ct_compare_bytes_spec_generated] -/
#guard_msgs in
#print axioms Rind.Argon2.Aarch64.verify_spec

/- ECDSA signing loader panic-freedom pins. -/
/-- info: rind.aarch64.witness.p256SigningPkcs8 witnesses rind.aarch64.p256_signing_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p256_signing_pkcs8_panic_free using witness.p256SigningPkcs8
/-- info: 'rind.aarch64.p256_signing_pkcs8_panic_free' depends on axioms: [propext,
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
 vg_p256_public_key_ffi] -/
#guard_msgs in
#print axioms p256_signing_pkcs8_panic_free
/-- info: rind.aarch64.witness.p256SigningSec1 witnesses rind.aarch64.p256_signing_sec1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p256_signing_sec1_panic_free using witness.p256SigningSec1
/-- info: 'rind.aarch64.p256_signing_sec1_panic_free' depends on axioms: [propext,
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
 vg_p256_public_key_ffi] -/
#guard_msgs in
#print axioms p256_signing_sec1_panic_free
/-- info: rind.aarch64.witness.p256SigningScalar witnesses rind.aarch64.p256_signing_scalar_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p256_signing_scalar_panic_free using witness.p256SigningScalar
/-- info: 'rind.aarch64.p256_signing_scalar_panic_free' depends on axioms: [propext,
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
 vg_p256_public_key_ffi] -/
#guard_msgs in
#print axioms p256_signing_scalar_panic_free
/-- info: rind.aarch64.witness.p384SigningPkcs8 witnesses rind.aarch64.p384_signing_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p384_signing_pkcs8_panic_free using witness.p384SigningPkcs8
/-- info: 'rind.aarch64.p384_signing_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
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
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_ffi] -/
#guard_msgs in
#print axioms p384_signing_pkcs8_panic_free
/-- info: rind.aarch64.witness.p384SigningSec1 witnesses rind.aarch64.p384_signing_sec1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p384_signing_sec1_panic_free using witness.p384SigningSec1
/-- info: 'rind.aarch64.p384_signing_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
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
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_ffi] -/
#guard_msgs in
#print axioms p384_signing_sec1_panic_free
/-- info: rind.aarch64.witness.p384SigningScalar witnesses rind.aarch64.p384_signing_scalar_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p384_signing_scalar_panic_free using witness.p384SigningScalar
/-- info: 'rind.aarch64.p384_signing_scalar_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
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
 p384_montjmixadd_unequal_spec_generated,
 vg_p384_public_key_ffi] -/
#guard_msgs in
#print axioms p384_signing_scalar_panic_free
/-- info: rind.aarch64.witness.p521SigningPkcs8 witnesses rind.aarch64.p521_signing_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p521_signing_pkcs8_panic_free using witness.p521SigningPkcs8
/-- info: 'rind.aarch64.p521_signing_pkcs8_panic_free' depends on axioms: [propext,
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
#print axioms p521_signing_pkcs8_panic_free
/-- info: rind.aarch64.witness.p521SigningSec1 witnesses rind.aarch64.p521_signing_sec1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p521_signing_sec1_panic_free using witness.p521SigningSec1
/-- info: 'rind.aarch64.p521_signing_sec1_panic_free' depends on axioms: [propext,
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
#print axioms p521_signing_sec1_panic_free
/-- info: rind.aarch64.witness.p521SigningScalar witnesses rind.aarch64.p521_signing_scalar_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p521_signing_scalar_panic_free using witness.p521SigningScalar
/-- info: 'rind.aarch64.p521_signing_scalar_panic_free' depends on axioms: [propext,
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
#print axioms p521_signing_scalar_panic_free
/-- info: rind.aarch64.witness.ecdsaSigningPkcs8 witnesses rind.aarch64.ecdsa_signing_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness ecdsa_signing_pkcs8_panic_free using witness.ecdsaSigningPkcs8
/-- info: 'rind.aarch64.ecdsa_signing_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 bignum_add_p256_spec_generated,
 bignum_add_p384_spec_generated,
 bignum_add_p521_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 bignum_tomont_p256_spec_generated,
 bignum_tomont_p384_spec_generated,
 p256_scalarmulbase_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated,
 vg_p256_public_key_ffi,
 vg_p384_public_key_ffi] -/
#guard_msgs in
#print axioms ecdsa_signing_pkcs8_panic_free
/-- info: rind.aarch64.witness.ecdsaSigningSec1 witnesses rind.aarch64.ecdsa_signing_sec1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness ecdsa_signing_sec1_panic_free using witness.ecdsaSigningSec1
/-- info: 'rind.aarch64.ecdsa_signing_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 bignum_add_p256_spec_generated,
 bignum_add_p384_spec_generated,
 bignum_add_p521_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 bignum_tomont_p256_spec_generated,
 bignum_tomont_p384_spec_generated,
 p256_scalarmulbase_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated,
 vg_p256_public_key_ffi,
 vg_p384_public_key_ffi] -/
#guard_msgs in
#print axioms ecdsa_signing_sec1_panic_free
/-- info: rind.aarch64.witness.ecdsaSigningScalar witnesses rind.aarch64.ecdsa_signing_scalar_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ t, low.aarch64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ t, low.aarch64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.aarch64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness ecdsa_signing_scalar_panic_free using witness.ecdsaSigningScalar
/-- info: 'rind.aarch64.ecdsa_signing_scalar_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aapcs64_call,
 bignum_add_p256_spec_generated,
 bignum_add_p384_spec_generated,
 bignum_add_p521_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_spec_generated,
 bignum_tomont_p256_spec_generated,
 bignum_tomont_p384_spec_generated,
 p256_scalarmulbase_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_unequal_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_spec_generated,
 vg_p256_public_key_ffi,
 vg_p384_public_key_ffi] -/
#guard_msgs in
#print axioms ecdsa_signing_scalar_panic_free
