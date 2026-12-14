module
import all Rind.FunsExternal
import all Rind.X86_64.FunsExternal
import all Rind.X86_64.Rsa.AssemblyExternal
import all Rind.X86_64.GhashWide
import all Rind.X86_64.GhashNohw
import all Rind.X86_64.GhashFold
public import Rind.X86_64.AssemblyWitnesses
public import Rind.X86_64.ChaChaApiWitnesses
public import Rind.X86_64.VrfWitnesses
public import Rind.X86_64.FrostWitnesses
public import Rind.X86_64.OprfWitnesses
public import Rind.X86_64.MlDsaWitnesses
public import Rind.X86_64.MlDsaApiWitnesses
public import Rind.X86_64.SlhDsaWitnesses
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
public import Rind.X86_64.ChaChaWitnesses
public import Rind.X86_64.HashWitnesses
public import Rind.X86_64.KdfWitnesses
public import Rind.X86_64.HpkeWitnesses
public import Rind.X86_64.MlKemApiWitnesses
public import Rind.X86_64.Sha3Witnesses
public import Rind.X86_64.XWingWitnesses
public import Rind.X86_64.ShakeWitnesses
import all Rind.X86_64.Symmetric.FunsExternal
import Rind.BvAxioms
-- Inspect the private bv_decide declarations behind the exported proofs.
import all Rind.Aes
import all Rind.AesInverse
import all Rind.X86_64.AesNohw
import all Rind.X86_64.AesNohwBatch
import all Rind.X86_64.AesNohwCtr
import all Rind.X86_64.AesNohwCtrLoop
import all Rind.X86_64.AesNohwKey
import all Rind.X86_64.AesNohwRound
import all Rind.X86_64.GhashFold
import all Rind.X86_64.GhashNohw
import all Rind.X86_64.GhashWide
public import Rind.X86_64.AesGcmComposed
public import Rind.X86_64.AesNohwCbc
public import Rind.X86_64.AesNohwKey
import Rind.X86_64.Generated.S2nBignum
import Rind.X86_64.Generated.S2nMlDsa
import Rind.X86_64.Generated.S2nMlKem
import Rind.X86_64.Generated.S2nSha3
import Rind.X86_64.Generated.S2nSymmetric
public import Rind.X86_64.Argon2
public import Rind.X86_64.Md5
public import Rind.X86_64.RistrettoMul
public import Rind.X86_64.PanicFree
public import Rind.X86_64.NistKeys
public import Rind.X86_64.NistSuites
public import Rind.X86_64.NistScalars
public import Rind.X86_64.RistrettoHash
public import Rind.X86_64.Xmd
public import Rind.X86_64.X25519
public import Rind.X86_64.HashToCurve
public import Rind.X86_64.Ristretto255
public import Rind.Ristretto255
public import Rind.X86_64.P256Agree
public import Rind.X86_64.P256
public import Rind.X86_64.P256Base
public import Rind.X86_64.P384
public import Rind.X86_64.P384Keygen
public import Rind.X86_64.P521
public import Rind.X86_64.P521Keygen
public import Rind.X86_64.P521KeyLoad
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
public import Rind.X86_64.HkdfAes
public import Rind.X86_64.Hpke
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
public import Rind.X86_64.RsaLoad
public import Rind.X86_64.Sha3
public import Rind.X86_64.AesKw
public import Rind.X86_64.AesModesApi
public import Rind.X86_64.VgAesCtrCt
public import Rind.X86_64.P256Signature
public import Rind.X86_64.P384Signature
public import Rind.X86_64.P521Signature
public import Rind.X86_64.KeyLoad
public import Rind.X86_64.EcdsaPublicKey
public import Rind.X86_64.PointSelect
public import Rind.X86_64.S2nMlKemCt
public import Rind.X86_64.S2nKeccakCt
public import Rind.X86_64.MlKemCoding
public import Rind.X86_64.MlKemCompressCt
public import Rind.X86_64.MlKemGeneric
public import Rind.X86_64.MlKemPortable
public import Rind.X86_64.MlKemPortableBytes
public import Rind.X86_64.VgMlKem768Ct
public import Rind.X86_64.VgP256Ct
public import Rind.X86_64.MlKemCbd
public import Rind.X86_64.MlKemRoutines
public import Rind.X86_64.MlKemApi
public import Rind.X86_64.MlKemSample8x
public import Rind.X86_64.XWingApi
public import Rind.X86_64.Sha256x8
public import Rind.X86_64.Shake8Avx512
public import Rind.X86_64.MlDsaCt
public import Rind.X86_64.MlDsaRoutines
public import Rind.X86_64.MlDsaVerifyFips
public import Rind.X86_64.MlDsaApi
public import Rind.X86_64.MlDsaKeygen
public import Rind.X86_64.MlDsaKeyPair
public import Rind.X86_64.MlDsaSignApi
public import Rind.X86_64.MlDsaLoad
public import Rind.X86_64.MlDsaPkcs8
public import Rind.X86_64.MlDsaSpki
public import Rind.X86_64.SlhDsaSign
@[expose] public section
set_option rind.requireWitness true
set_option rind.requireBvWitness true
open rind.x86_64

/-!
The HOL Light contracts below are theorems derived from the axioms in
`Rind.X86_64.Generated`. The dependency lists name the generated
axioms. They include s2n-bignum's contracts
in `Rind.X86_64.S2nBignum` and its family modules for X25519, P-256 key generation, ECDH, and
ECDSA, P-384, Ed25519, RSA verification, signing, key loading, and the
private operation, and the Keccak-f of SHA-3 and ML-KEM's SHAKE; for the SHA-512
family, for HMAC, HKDF,
and PBKDF2, which cover SHA-384 and SHA-512, and for Ed25519's hashes, aws-lc's
AVX routine's in `Rind.X86_64.AwsLc` and rind's HOL Light proof there of
OpenSSL's AVX2 routine; for SHA-256, which the theorems over every HMAC algorithm cover,
rind's HOL Light proofs of its routines for the SHA extensions in
`Rind.X86_64.Sha256Shaext` and of OpenSSL's AVX2 routine in
`Rind.X86_64.ShaBlocks`; Vale's in
`Rind.X86_64.ValeAesGcm` for AES-GCM, with, on CPUs with VAES, rind's Lean
proofs of its copies of BoringSSL's update kernels in `Rind.X86_64.VaesUpdate`
and, on Zen 5, pyca/verified-garbage's of its routines in
`Rind.X86_64.VgAesGcm`, the generated axioms in `Rind.X86_64.Generated`
from rind's Lean proofs of `bn_mul_mont_nohw` for scalar RSA Montgomery products,
`bn_mul4x_mont` and `bn_mulx4x_mont` for the 4x products and of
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
routines and its P-256 ECDH on AVX-512 IFMA (which no theorem about rind's
wrappers uses), in `Rind.X86_64.VgMlKem768Ct` and `Rind.X86_64.VgP256Ct`; for
ML-KEM's AVX2 polynomial routines, s2n-bignum's and mlkem-native's contracts
in `Rind.X86_64.MlKemRoutines`; for
ML-DSA's AVX2 NTTs, pointwise product, reduction, decomposition, hint use, norm
check, `z` unpacking, and rejection sampling, s2n-bignum's contracts, and for
its multiply-accumulates rind's HOL Light proofs, in `Rind.X86_64.MlDsaRoutines`.
Eight-way SHA-256 compression uses the `bv_decide` compiled-checker axioms
pinned below.
Ed25519 verification and ECVRF-EDWARDS25519 verification take the hypothesis
`MsmRuns`, that `HaveAvx2::check_ed25519_verify` answers and `Mcdt::enter`
returns, which no axiom states: its multi-scalar multiplication is proven on
curve25519-dalek's AVX2 port and on s2n-bignum's point routines alike, in
`Rind.X86_64.Ed25519MsmDispatch`. ECVRF-EDWARDS25519 proving takes
`MulAvx2`, that the AVX2 multiplication by a scalar multiplies every point.
ristretto255-SHA512's OPRF and VOPRF take both, since its group contract
bundles every group operation, and so does FROST(Ed25519, SHA-512), whose
element decoding multiplies by a scalar to check the subgroup;
FROST(ristretto255, SHA-512) takes `MsmRuns`.
ChaCha20-Poly1305's one pass takes the feature and entry checks in
`RunsSeal` and `RunsOpen`. Where `check_seal` or `check_open` declines IFMA
and SSE4.1 is available, `one_pass_abi` restates the selected SysV call
using the corresponding machine-code theorem from
`Rind.X86_64.ChaCha20Poly1305Correct`. Its lane identities use the
`bv_decide` certificates below. The AEAD API takes `Seals` and `Opens`,
which `seals` and `opens` discharge for this dispatch.
The separate-pass theorems
`seals_separate` and `opens_separate` take `RunsSeparateSeal` and
`RunsSeparateOpen` respectively, and prove Graviola's scalar Poly1305 they
run. Both depend on the ChaCha20 cipher's axioms, and open also on
the constant-time compares. None of these hypotheses states an axiom. ChaCha20's
`apply_keystream` takes the hypothesis `LinuxBuild`, which no axiom states
either, where `new` picks no VG routine and finds SSSE3, since rind's HOL Light
proof of the SSSE3 routine covers the `x86_64-unknown-linux-gnu` build's object,
whose two tables share one read-only section. RSA's `mont_products` needs
`LinuxBuild` on CPUs with BMI2 and ADX for `bn_mulx4x_mont` alone.
`admin/apple-bytes` checks the other Montgomery routines and the AES-CTR
and AES-CBC routines against Apple's build.
`Rind.X86_64.ChaCha20Avx2` proves rind's two-block kernel
over `Rind.X86_64.Simd`'s models of the AVX2 intrinsics, and
`Rind.X86_64.Keccak8Avx512` rind's eight-way Keccak-f, which SHA-3's and
SHAKE's theorems take on AVX-512, over its models of the AVX-512 ones and
`Rind.X86_64.FunsExternal`'s hand model of its one store, and
`Rind.X86_64.Shake4xAvx2` and `Rind.X86_64.Shake8Avx512` SLH-DSA's four-way
AVX2 and eight-way AVX-512 SHAKE256 over the same models and the hand models
there of the four-way kernel's slice compare, row load, and store.
ML-KEM-768's key check, encapsulation, key generation and decapsulation take
VG's bounded contracts in `Rind.X86_64.VgMlKem`. `Rind.VgMlKemSpec` proves
that a successful matrix sample witnesses termination on every entry, so
the fallback needs no termination assumption.
ML-KEM-1024's matrix sampling, `MlKemSample8x.sample_ntt_fips`, takes
`RunsMlKem8x` for the eight-way sampler and `RunsSha3` for the SHA-3 entry
guard and dispatch. The sampler's AVX-512 body rests on that Keccak-f, those
models, and `Rind.X86_64.FunsExternal`'s hand models of its load and stores,
and its tails on s2n-bignum's Keccak-f; it returns FIPS 203's matrix when
`SampleNTT` finishes on every input and diverges without failing or panicking
otherwise. The generator tables' point selects rest on
no axiom, only on the hand model in
`Rind.X86_64.PointSelectModel`, as RSA's AVX2 table gather does on
`Rind.X86_64.GatherModel`; without AVX2, the gather rests on s2n-bignum's
`bignum_copy_row_from_table`. P-256's generator multiplication also rests
on `p256_point_add_affine_spec` in `Rind.X86_64.S2nNist`, which dispatches
between the two Lean-proved mixed additions in `Rind.X86_64.AffineProof`.
X-Wing's construction rests on X25519's and SHA-3's axioms and the hand
model in `Rind.X86_64.XWingModel`; it takes ML-KEM-768's operations as
contracts, hypotheses no axiom states. `XWingApi` discharges them with
the ML-KEM proofs above, including both VG selectors and the fallback.
ML-DSA's key generation, signing, expanded private key loading, and
verification take the hypothesis `HasAvx2`, that the CPU has AVX2, so that
each wrapper runs s2n-bignum's routine. Key generation rests on SHA-3's
axioms and those routines' in `Rind.X86_64.MlDsaRoutines`, `Mcdt::enter`
returning, and `IsSet`; its key pair API also on the entry guard returning,
on `Rind.ReuseCache`'s hand model of the expansion cache, and the `Params` impl's `keygen` (`IsKeygen`), which the macro
`Rind.X86_64.MlDsaApi` quotes writes. The random draw `KeyPair::generate`
expands is a hypothesis, outside the functional spec. Verification rests
also on SHA-3's axioms and on `Rind.ReuseCache`'s hand model of the key's
expansion cache, requires any cached expansion to match the key
(`Owned`), which loading the key establishes, and takes as hypotheses, which no axiom states,
that the entry guard and
`Mcdt::enter`, which sets the MXCSR mitigation, return, and what the
parameter set's `Params` impl is (`IsSet`, `IsImpl`), a hand model of the
macro `Rind.X86_64.MlDsaApi` quotes, which `admin/prove` fails on when the
macro changes.
Eight-way SHA-256 compression uses the modeled AVX2 intrinsics and the
quote-checked code in `Rind.X86_64.Sha256x8Model`.
SLH-DSA's key generation, signing, private key loading, and verification,
for every parameter set, rest on SHA-256's, the SHA-512 family's, and SHA-3's
axioms above and the eight-way SHA-256 compression's `bv_decide` axioms. They
take as hypotheses, which no axiom states, that each hash's dispatch runs
those routines (`Sha256Blocks`, `RunsSha512`, `RunsSha3`; on a CPU whose
SHA-256 dispatch picks neither the SHA extensions' nor the AVX2 routine,
`Sha256Blocks` assumes the SSSE3, AVX, or no-hardware routine it picks
computes FIPS 180-4's block function, `Sha256Routine`), that the entry
guard returns, what the parameter set's `Params` impl is (`Consts`,
`IsBytes`), since Aeneas cannot translate it. The translation installs
the multilane hash models directly, even on unequal lanes. `admin/prove`
checks the quotes in `Rind.X86_64.SlhDsaGlue` against Rust. Callers
prove `PartsAgree` to apply the SHAKE256 specification. The random draws `KeyPair::generate` and `KeyPair::sign` take are
hypotheses, outside the functional spec.
MD5's digest API rests on no axiom, only on `Rind.Hide`'s hand model of
the optimiser barrier its steps run; `RunsMd5`, its hypothesis, states only
its entry checks.
A change here is a
change to the trust base.
-/

/-! The SSE2 key expansion and cipher proofs use Lean's axioms and
the compiled certificate checker for bit identities. The mode proofs
consume the key and GHASH contracts that setup establishes.
The CBC and GCM iterators are the quoted models in
`AesNohwCbcModel` and `AesGcmModel`. -/

/-- info: rind.x86_64.witness.nohwNew witnesses rind.x86_64.low.x86_64.aes_nohw.new_spec; outside facts: [] -/
#guard_msgs in
#check_witness low.x86_64.aes_nohw.new_spec using witness.nohwNew
#bv_axioms low.x86_64.aes_nohw.new_spec

/-- info: rind.x86_64.witness.nohwEncrypt witnesses rind.x86_64.low.x86_64.aes_nohw.KeyIs.encrypt; outside facts: [] -/
#guard_msgs in
#check_witness low.x86_64.aes_nohw.KeyIs.encrypt using witness.nohwEncrypt
#bv_axioms low.x86_64.aes_nohw.KeyIs.encrypt

/-- info: rind.x86_64.witness.nohwDecrypt witnesses rind.x86_64.low.x86_64.aes_nohw.KeyIs.decrypt; outside facts: [] -/
#guard_msgs in
#check_witness low.x86_64.aes_nohw.KeyIs.decrypt using witness.nohwDecrypt
#bv_axioms low.x86_64.aes_nohw.KeyIs.decrypt

/-- info: rind.x86_64.witness.nohwCbcEncrypt witnesses rind.x86_64.low.x86_64.aes_nohw.KeyIs.cbc_encrypt; outside facts: [] -/
#guard_msgs in
#check_witness low.x86_64.aes_nohw.KeyIs.cbc_encrypt using witness.nohwCbcEncrypt
#bv_axioms low.x86_64.aes_nohw.KeyIs.cbc_encrypt

/-- info: rind.x86_64.witness.nohwCbcDecrypt witnesses rind.x86_64.low.x86_64.aes_nohw.KeyIs.cbc_decrypt; outside facts: [] -/
#guard_msgs in
#check_witness low.x86_64.aes_nohw.KeyIs.cbc_decrypt using witness.nohwCbcDecrypt
#bv_axioms low.x86_64.aes_nohw.KeyIs.cbc_decrypt

/-- info: rind.x86_64.witness.nohwCtr witnesses rind.x86_64.nohw_ctr_apply_spec; outside facts: [] -/
#guard_msgs in
#check_witness nohw_ctr_apply_spec using witness.nohwCtr
#bv_axioms nohw_ctr_apply_spec

/-- info: rind.x86_64.witness.gcmMulWide witnesses rind.x86_64.gcm_mul64_wide_spec; outside facts: [] -/
#guard_msgs in
#check_witness gcm_mul64_wide_spec using witness.gcmMulWide
#bv_axioms gcm_mul64_wide_spec

/-- info: rind.x86_64.witness.integerTable witnesses rind.x86_64.integer.table_new_spec; outside facts: [] -/
#guard_msgs in
#check_witness integer.table_new_spec using witness.integerTable
#bv_axioms integer.table_new_spec

/-- info: rind.x86_64.witness.integerGhash witnesses rind.x86_64.integer.ghash_spec; outside facts: [] -/
#guard_msgs in
#check_witness integer.ghash_spec using witness.integerGhash
#bv_axioms integer.ghash_spec

/-- info: rind.x86_64.witness.aesGcmNewSse2 witnesses rind.x86_64.aes_gcm_new_sse2; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
   low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness aes_gcm_new_sse2 using witness.aesGcmNewSse2
#bv_axioms aes_gcm_new_sse2

/-- info: rind.x86_64.witness.nohwTagged witnesses rind.x86_64.nohw_tagged_from; outside facts: []; additional axioms: [_private.Rind.X86_64.GhashNohw.0.rind.x86_64.join_masked._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashFold.0.rind.x86_64.integer.join_halves._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashFold.0.rind.x86_64.integer.reduce_bv._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.GhashFold.0.rind.x86_64.integer.xor_halves._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashWide.0.rind.x86_64.wide.distribute._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.GhashWide.0.rind.x86_64.wide.extra_eq._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.GhashWide.0.rind.x86_64.wide.mul_spec._native.bv_decide.ax_1_10,
 _private.Rind.X86_64.GhashWide.0.rind.x86_64.wide.mul_spec._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness nohw_tagged_from using witness.nohwTagged
  with [rind.x86_64.join_masked._native.bv_decide.ax_1_5,
    rind.x86_64.integer.join_halves._native.bv_decide.ax_1_5,
    rind.x86_64.integer.reduce_bv._native.bv_decide.ax_1_6,
    rind.x86_64.integer.xor_halves._native.bv_decide.ax_1_5,
    rind.x86_64.wide.distribute._native.bv_decide.ax_1_5,
    rind.x86_64.wide.extra_eq._native.bv_decide.ax_1_7,
    rind.x86_64.wide.mul_spec._native.bv_decide.ax_1_10,
    rind.x86_64.wide.mul_spec._native.bv_decide.ax_1_5]
#bv_axioms nohw_tagged_from

/-- info: rind.x86_64.witness.vrfSplitProof witnesses rind.x86_64.vrf_split_proof; outside facts: [] -/
#guard_msgs in
#check_witness vrf_split_proof using witness.vrfSplitProof

/-- info: 'rind.x86_64.vrf_split_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vrf_split_proof

/-- info: rind.x86_64.witness.vrfEdwardsResponse witnesses rind.x86_64.vrf_edwards_response; outside facts: [] -/
#guard_msgs in
#check_witness vrf_edwards_response using witness.vrfEdwardsResponse

/-- info: 'rind.x86_64.vrf_edwards_response' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated] -/
#guard_msgs in
#print axioms vrf_edwards_response

/-- info: rind.x86_64.witness.vrfEdwardsChallenge witnesses rind.x86_64.vrf_edwards_challenge; outside facts: [] -/
#guard_msgs in
#check_witness vrf_edwards_challenge using witness.vrfEdwardsChallenge

/-- info: 'rind.x86_64.vrf_edwards_challenge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated] -/
#guard_msgs in
#print axioms vrf_edwards_challenge

/-- info: rind.x86_64.witness.vrfP256Response witnesses rind.x86_64.vrf_p256_response; outside facts: [] -/
#guard_msgs in
#check_witness vrf_p256_response using witness.vrfP256Response

/-- info: 'rind.x86_64.vrf_p256_response' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated] -/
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
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 sha512_block_data_order_avx2_generated] -/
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
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 sha512_block_data_order_avx2_generated] -/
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
 bignum_mod_n25519_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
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
 bignum_eq_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated] -/
#guard_msgs in
#print axioms Edwards25519.public_key_new_spec

/-- info: rind.x86_64.witness.vrfEdwards.prove witnesses rind.x86_64.Edwards25519.prove_spec; outside facts: [(((∃ e,
         low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
       (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
         (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
           ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
     ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
             ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))) ∧
       (∃ o, low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok o) ∧
         ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g) ∧
   low.x86_64.cpu.HaveAvx2.check_edwards25519 = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness Edwards25519.prove_spec using witness.vrfEdwards.prove

/-- info: 'rind.x86_64.Edwards25519.prove_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms Edwards25519.prove_spec

/-- info: rind.x86_64.witness.vrfEdwards.verify witnesses rind.x86_64.Edwards25519.verify_spec; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
       (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
         ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
   ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
       low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
         ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
           ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))) ∧
     (∃ o, low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok o) ∧
       ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g]; additional axioms: [rind.x86_64.bignum_eq_spec_generated] -/
#guard_msgs in
#check_witness Edwards25519.verify_spec using witness.vrfEdwards.verify with [rind.x86_64.bignum_eq_spec_generated]

/-- info: 'rind.x86_64.Edwards25519.verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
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
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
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
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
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
 affine_spec_generated,
 affinex_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated] -/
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
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated] -/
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
 affine_spec_generated,
 affinex_spec_generated,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmul_alt_spec_generated,
 p256_scalarmul_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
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
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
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
       (∃ o, low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok o) ∧
         ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g) ∧
   low.x86_64.cpu.HaveAvx2.check_edwards25519 = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness OprfRistretto.server_derive using witness.oprf.ristrettoServerDerive

/-- info: 'rind.x86_64.OprfRistretto.server_derive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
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
       (∃ o, low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok o) ∧
         ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g) ∧
   low.x86_64.cpu.HaveAvx2.check_edwards25519 = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness OprfRistretto.server_blind_evaluate using witness.oprf.ristrettoServerBlindEvaluate

/-- info: 'rind.x86_64.OprfRistretto.server_blind_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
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
       (∃ o, low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok o) ∧
         ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g) ∧
   low.x86_64.cpu.HaveAvx2.check_edwards25519 = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness OprfRistretto.server_evaluate using witness.oprf.ristrettoServerEvaluate

/-- info: 'rind.x86_64.OprfRistretto.server_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms OprfRistretto.server_evaluate

/-- info: rind.x86_64.witness.oprf.ristrettoBlindFinalize witnesses rind.x86_64.OprfRistretto.blind_finalize; outside facts: [(((∃
         e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
       (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
         (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
           ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
     ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
             ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))) ∧
       (∃ o, low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok o) ∧
         ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g) ∧
   low.x86_64.cpu.HaveAvx2.check_edwards25519 = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness OprfRistretto.blind_finalize using witness.oprf.ristrettoBlindFinalize

/-- info: 'rind.x86_64.OprfRistretto.blind_finalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms OprfRistretto.blind_finalize

/-- info: rind.x86_64.witness.oprf.ristrettoBlindNew witnesses rind.x86_64.OprfRistretto.blind_new; outside facts: [(((∃ e,
         low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
       (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
         (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
           ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
     ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
             ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))) ∧
       (∃ o, low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok o) ∧
         ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g) ∧
   low.x86_64.cpu.HaveAvx2.check_edwards25519 = Aeneas.Std.Result.ok none,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 64#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness OprfRistretto.blind_new using witness.oprf.ristrettoBlindNew

/-- info: 'rind.x86_64.OprfRistretto.blind_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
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
       (∃ o, low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok o) ∧
         ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g) ∧
   low.x86_64.cpu.HaveAvx2.check_edwards25519 = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness OprfRistretto.voprf_server_derive using witness.oprf.ristrettoVoprfServerDerive

/-- info: 'rind.x86_64.OprfRistretto.voprf_server_derive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms OprfRistretto.voprf_server_derive

/-- info: rind.x86_64.witness.oprf.ristrettoVBlindEvaluate witnesses rind.x86_64.OprfRistretto.voprf_server_blind_evaluate; outside facts: [(((∃
         e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
       (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
         (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
           ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
     ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
             ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))) ∧
       (∃ o, low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok o) ∧
         ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g) ∧
   low.x86_64.cpu.HaveAvx2.check_edwards25519 = Aeneas.Std.Result.ok none,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 64#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness OprfRistretto.voprf_server_blind_evaluate using witness.oprf.ristrettoVBlindEvaluate

/-- info: 'rind.x86_64.OprfRistretto.voprf_server_blind_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms OprfRistretto.voprf_server_blind_evaluate

/-- info: rind.x86_64.witness.oprf.ristrettoVEvaluate witnesses rind.x86_64.OprfRistretto.voprf_server_evaluate; outside facts: [(((∃
         e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
       (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
         (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
           ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
     ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
             ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))) ∧
       (∃ o, low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok o) ∧
         ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g) ∧
   low.x86_64.cpu.HaveAvx2.check_edwards25519 = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness OprfRistretto.voprf_server_evaluate using witness.oprf.ristrettoVEvaluate

/-- info: 'rind.x86_64.OprfRistretto.voprf_server_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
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
       (∃ o, low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok o) ∧
         ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g) ∧
   low.x86_64.cpu.HaveAvx2.check_edwards25519 = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness OprfRistretto.public_key_new using witness.oprf.ristrettoPublicKeyNew

/-- info: 'rind.x86_64.OprfRistretto.public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms OprfRistretto.public_key_new

/-- info: rind.x86_64.witness.oprf.ristrettoBlindNew witnesses rind.x86_64.OprfRistretto.voprf_blind_new; outside facts: [(((∃ e,
         low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
       (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
         (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
           ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
     ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
             ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))) ∧
       (∃ o, low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok o) ∧
         ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g) ∧
   low.x86_64.cpu.HaveAvx2.check_edwards25519 = Aeneas.Std.Result.ok none,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 64#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness OprfRistretto.voprf_blind_new using witness.oprf.ristrettoBlindNew

/-- info: 'rind.x86_64.OprfRistretto.voprf_blind_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms OprfRistretto.voprf_blind_new

/-- info: rind.x86_64.witness.oprf.ristrettoVBatch witnesses rind.x86_64.OprfRistretto.voprf_blind_finalize_batch; outside facts: [(((∃
         e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
       (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
         (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
           ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
     ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
             ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))) ∧
       (∃ o, low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok o) ∧
         ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g) ∧
   low.x86_64.cpu.HaveAvx2.check_edwards25519 = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness OprfRistretto.voprf_blind_finalize_batch using witness.oprf.ristrettoVBatch

/-- info: 'rind.x86_64.OprfRistretto.voprf_blind_finalize_batch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms OprfRistretto.voprf_blind_finalize_batch

/-- info: rind.x86_64.witness.oprf.ristrettoVFinalize witnesses rind.x86_64.OprfRistretto.voprf_blind_finalize; outside facts: [(((∃
         e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
       (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
         (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
           ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
     ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
             ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))) ∧
       (∃ o, low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok o) ∧
         ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g) ∧
   low.x86_64.cpu.HaveAvx2.check_edwards25519 = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness OprfRistretto.voprf_blind_finalize using witness.oprf.ristrettoVFinalize

/-- info: 'rind.x86_64.OprfRistretto.voprf_blind_finalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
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
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 p384_montjscalarmul_alt_spec_generated,
 p384_montjscalarmul_spec_generated,
 sha512_block_data_order_avx2_generated] -/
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
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 p384_montjscalarmul_alt_spec_generated,
 p384_montjscalarmul_spec_generated,
 sha512_block_data_order_avx2_generated] -/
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
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 p384_montjscalarmul_alt_spec_generated,
 p384_montjscalarmul_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms OprfP384.server_evaluate

/-- info: rind.x86_64.witness.oprf.p384BlindFinalize witnesses rind.x86_64.OprfP384.blind_finalize; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness OprfP384.blind_finalize using witness.oprf.p384BlindFinalize

/-- info: 'rind.x86_64.OprfP384.blind_finalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 p384_montjscalarmul_alt_spec_generated,
 p384_montjscalarmul_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms OprfP384.blind_finalize

/-- info: rind.x86_64.witness.oprf.p384BlindNew witnesses rind.x86_64.OprfP384.blind_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t)),
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 48#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness OprfP384.blind_new using witness.oprf.p384BlindNew

/-- info: 'rind.x86_64.OprfP384.blind_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 p384_montjscalarmul_alt_spec_generated,
 p384_montjscalarmul_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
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
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 p384_montjscalarmul_alt_spec_generated,
 p384_montjscalarmul_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms OprfP384.voprf_server_derive

/-- info: rind.x86_64.witness.oprf.p384VoprfBlindEvaluate witnesses rind.x86_64.OprfP384.voprf_server_blind_evaluate; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t)),
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 48#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness OprfP384.voprf_server_blind_evaluate using witness.oprf.p384VoprfBlindEvaluate

/-- info: 'rind.x86_64.OprfP384.voprf_server_blind_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 p384_montjscalarmul_alt_spec_generated,
 p384_montjscalarmul_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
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
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 p384_montjscalarmul_alt_spec_generated,
 p384_montjscalarmul_spec_generated,
 sha512_block_data_order_avx2_generated] -/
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
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 p384_montjscalarmul_alt_spec_generated,
 p384_montjscalarmul_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms OprfP384.public_key_new

/-- info: rind.x86_64.witness.oprf.p384BlindNew witnesses rind.x86_64.OprfP384.voprf_blind_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t)),
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 48#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness OprfP384.voprf_blind_new using witness.oprf.p384BlindNew

/-- info: 'rind.x86_64.OprfP384.voprf_blind_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 p384_montjscalarmul_alt_spec_generated,
 p384_montjscalarmul_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms OprfP384.voprf_blind_new

/-- info: rind.x86_64.witness.oprf.p384VBatch witnesses rind.x86_64.OprfP384.voprf_blind_finalize_batch; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness OprfP384.voprf_blind_finalize_batch using witness.oprf.p384VBatch

/-- info: 'rind.x86_64.OprfP384.voprf_blind_finalize_batch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 p384_montjscalarmul_alt_spec_generated,
 p384_montjscalarmul_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms OprfP384.voprf_blind_finalize_batch

/-- info: rind.x86_64.witness.oprf.p384VFinalize witnesses rind.x86_64.OprfP384.voprf_blind_finalize; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness OprfP384.voprf_blind_finalize using witness.oprf.p384VFinalize

/-- info: 'rind.x86_64.OprfP384.voprf_blind_finalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 p384_montjscalarmul_alt_spec_generated,
 p384_montjscalarmul_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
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
 affine_spec_generated,
 affinex_spec_generated,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 p256_scalarmul_alt_spec_generated,
 p256_scalarmul_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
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
 affine_spec_generated,
 affinex_spec_generated,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 p256_scalarmul_alt_spec_generated,
 p256_scalarmul_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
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
 affine_spec_generated,
 affinex_spec_generated,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 p256_scalarmul_alt_spec_generated,
 p256_scalarmul_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms OprfP256.server_evaluate

/-- info: rind.x86_64.witness.oprf.p256BlindFinalize witnesses rind.x86_64.OprfP256.blind_finalize; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t)] -/
#guard_msgs in
#check_witness OprfP256.blind_finalize using witness.oprf.p256BlindFinalize

/-- info: 'rind.x86_64.OprfP256.blind_finalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 affine_spec_generated,
 affinex_spec_generated,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 p256_scalarmul_alt_spec_generated,
 p256_scalarmul_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms OprfP256.blind_finalize

/-- info: rind.x86_64.witness.oprf.p256BlindNew witnesses rind.x86_64.OprfP256.blind_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness OprfP256.blind_new using witness.oprf.p256BlindNew

/-- info: 'rind.x86_64.OprfP256.blind_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 affine_spec_generated,
 affinex_spec_generated,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 p256_scalarmul_alt_spec_generated,
 p256_scalarmul_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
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
 affine_spec_generated,
 affinex_spec_generated,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 p256_scalarmul_alt_spec_generated,
 p256_scalarmul_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms OprfP256.voprf_server_derive

/-- info: rind.x86_64.witness.oprf.p256VoprfBlindEvaluate witnesses rind.x86_64.OprfP256.voprf_server_blind_evaluate; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness OprfP256.voprf_server_blind_evaluate using witness.oprf.p256VoprfBlindEvaluate

/-- info: 'rind.x86_64.OprfP256.voprf_server_blind_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 affine_spec_generated,
 affinex_spec_generated,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 p256_scalarmul_alt_spec_generated,
 p256_scalarmul_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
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
 affine_spec_generated,
 affinex_spec_generated,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 p256_scalarmul_alt_spec_generated,
 p256_scalarmul_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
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
 affine_spec_generated,
 affinex_spec_generated,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 p256_scalarmul_alt_spec_generated,
 p256_scalarmul_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms OprfP256.public_key_new

/-- info: rind.x86_64.witness.oprf.p256BlindNew witnesses rind.x86_64.OprfP256.voprf_blind_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness OprfP256.voprf_blind_new using witness.oprf.p256BlindNew

/-- info: 'rind.x86_64.OprfP256.voprf_blind_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 affine_spec_generated,
 affinex_spec_generated,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 p256_scalarmul_alt_spec_generated,
 p256_scalarmul_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms OprfP256.voprf_blind_new

/-- info: rind.x86_64.witness.oprf.p256VBatch witnesses rind.x86_64.OprfP256.voprf_blind_finalize_batch; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t)] -/
#guard_msgs in
#check_witness OprfP256.voprf_blind_finalize_batch using witness.oprf.p256VBatch

/-- info: 'rind.x86_64.OprfP256.voprf_blind_finalize_batch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 affine_spec_generated,
 affinex_spec_generated,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 p256_scalarmul_alt_spec_generated,
 p256_scalarmul_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms OprfP256.voprf_blind_finalize_batch

/-- info: rind.x86_64.witness.oprf.p256VFinalize witnesses rind.x86_64.OprfP256.voprf_blind_finalize; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t)] -/
#guard_msgs in
#check_witness OprfP256.voprf_blind_finalize using witness.oprf.p256VFinalize

/-- info: 'rind.x86_64.OprfP256.voprf_blind_finalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 affine_spec_generated,
 affinex_spec_generated,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 p256_scalarmul_alt_spec_generated,
 p256_scalarmul_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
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
 affine_spec_generated,
 affinex_spec_generated,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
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
 affine_spec_generated,
 affinex_spec_generated,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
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
 affine_spec_generated,
 affinex_spec_generated,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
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
 affine_spec_generated,
 affinex_spec_generated,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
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
 affine_spec_generated,
 affinex_spec_generated,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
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
 affine_spec_generated,
 affinex_spec_generated,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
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
 affine_spec_generated,
 affinex_spec_generated,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms FrostP256.verify

/-- info: rind.x86_64.witness.frostP256.publicKeyNew witnesses rind.x86_64.FrostP256.public_key_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness FrostP256.public_key_new using witness.frostP256.publicKeyNew

/-- info: 'rind.x86_64.FrostP256.public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated] -/
#guard_msgs in
#print axioms FrostP256.public_key_new

/-- info: rind.x86_64.witness.frostP256.vssNew witnesses rind.x86_64.FrostP256.vss_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness FrostP256.vss_new using witness.frostP256.vssNew

/-- info: 'rind.x86_64.FrostP256.vss_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated] -/
#guard_msgs in
#print axioms FrostP256.vss_new

/-- info: rind.x86_64.witness.frostP256.fromScalar witnesses rind.x86_64.FrostP256.from_scalar; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness FrostP256.from_scalar using witness.frostP256.fromScalar

/-- info: 'rind.x86_64.FrostP256.from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 affine_spec_generated,
 affinex_spec_generated,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated] -/
#guard_msgs in
#print axioms FrostP256.from_scalar

/-- info: rind.x86_64.witness.frostP256.publicKeyNew witnesses rind.x86_64.FrostP256.commitments_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness FrostP256.commitments_new using witness.frostP256.publicKeyNew

/-- info: 'rind.x86_64.FrostP256.commitments_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated] -/
#guard_msgs in
#print axioms FrostP256.commitments_new

/-- info: rind.x86_64.witness.frostP256.publicKeyNew witnesses rind.x86_64.FrostP256.share_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness FrostP256.share_new using witness.frostP256.publicKeyNew

/-- info: 'rind.x86_64.FrostP256.share_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated] -/
#guard_msgs in
#print axioms FrostP256.share_new

/-- info: rind.x86_64.witness.frostEdwards.ristrettoDealWith witnesses rind.x86_64.FrostRistretto.deal_with; outside facts: [((∃
       e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
       (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
         ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
   ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
       low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
         ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
           ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))) ∧
     (∃ o, low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok o) ∧
       ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness FrostRistretto.deal_with using witness.frostEdwards.ristrettoDealWith

/-- info: 'rind.x86_64.FrostRistretto.deal_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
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
     (∃ o, low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok o) ∧
       ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness FrostRistretto.commit_with using witness.frostEdwards.ristrettoCommitWith

/-- info: 'rind.x86_64.FrostRistretto.commit_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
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
     (∃ o, low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok o) ∧
       ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness FrostRistretto.package_new using witness.frostEdwards.ristrettoPackageNew

/-- info: 'rind.x86_64.FrostRistretto.package_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms FrostRistretto.package_new

/-- info: rind.x86_64.witness.frostEdwards.ristrettoPackage.ristrettoSign witnesses rind.x86_64.FrostRistretto.sign; outside facts: [((∃
       e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
       (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
         ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
   ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
       low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
         ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
           ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))) ∧
     (∃ o, low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok o) ∧
       ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness FrostRistretto.sign using witness.frostEdwards.ristrettoPackage.ristrettoSign

/-- info: 'rind.x86_64.FrostRistretto.sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms FrostRistretto.sign

/-- info: rind.x86_64.witness.frostEdwards.ristrettoPackage.ristrettoVerifyShare witnesses rind.x86_64.FrostRistretto.verify_share; outside facts: [((∃
       e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
       (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
         ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
   ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
       low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
         ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
           ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))) ∧
     (∃ o, low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok o) ∧
       ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness FrostRistretto.verify_share using witness.frostEdwards.ristrettoPackage.ristrettoVerifyShare

/-- info: 'rind.x86_64.FrostRistretto.verify_share' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms FrostRistretto.verify_share

/-- info: rind.x86_64.witness.frostEdwards.ristrettoPackage.ristrettoAggregate witnesses rind.x86_64.FrostRistretto.aggregate; outside facts: [((∃
       e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
       (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
         ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
   ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
       low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
         ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
           ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))) ∧
     (∃ o, low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok o) ∧
       ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness FrostRistretto.aggregate using witness.frostEdwards.ristrettoPackage.ristrettoAggregate

/-- info: 'rind.x86_64.FrostRistretto.aggregate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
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
     (∃ o, low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok o) ∧
       ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness FrostRistretto.verify using witness.frostEdwards.ristrettoVerify

/-- info: 'rind.x86_64.FrostRistretto.verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms FrostRistretto.verify

/-- info: rind.x86_64.witness.frostEdwards.ristrettoPublicKeyNew witnesses rind.x86_64.FrostRistretto.public_key_new; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness FrostRistretto.public_key_new using witness.frostEdwards.ristrettoPublicKeyNew

/-- info: 'rind.x86_64.FrostRistretto.public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated] -/
#guard_msgs in
#print axioms FrostRistretto.public_key_new

/-- info: rind.x86_64.witness.frostEdwards.ristrettoVssNew witnesses rind.x86_64.FrostRistretto.vss_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness FrostRistretto.vss_new using witness.frostEdwards.ristrettoVssNew

/-- info: 'rind.x86_64.FrostRistretto.vss_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated] -/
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
     (∃ o, low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok o) ∧
       ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness FrostRistretto.from_scalar using witness.frostEdwards.ristrettoFromScalar

/-- info: 'rind.x86_64.FrostRistretto.from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated] -/
#guard_msgs in
#print axioms FrostRistretto.from_scalar

/-- info: rind.x86_64.witness.frostEdwards.ristrettoPublicKeyNew witnesses rind.x86_64.FrostRistretto.commitments_new; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness FrostRistretto.commitments_new using witness.frostEdwards.ristrettoPublicKeyNew

/-- info: 'rind.x86_64.FrostRistretto.commitments_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated] -/
#guard_msgs in
#print axioms FrostRistretto.commitments_new

/-- info: rind.x86_64.witness.frostEdwards.ristrettoPublicKeyNew witnesses rind.x86_64.FrostRistretto.share_new; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness FrostRistretto.share_new using witness.frostEdwards.ristrettoPublicKeyNew

/-- info: 'rind.x86_64.FrostRistretto.share_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated] -/
#guard_msgs in
#print axioms FrostRistretto.share_new

/-- info: rind.x86_64.witness.frostEdwards.edDealWith witnesses rind.x86_64.FrostEd25519.deal_with; outside facts: [(((∃ e,
         low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
       (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
         (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
           ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
     ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
             ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))) ∧
       (∃ o, low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok o) ∧
         ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g) ∧
   low.x86_64.cpu.HaveAvx2.check_edwards25519 = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness FrostEd25519.deal_with using witness.frostEdwards.edDealWith

/-- info: 'rind.x86_64.FrostEd25519.deal_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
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
       (∃ o, low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok o) ∧
         ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g) ∧
   low.x86_64.cpu.HaveAvx2.check_edwards25519 = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness FrostEd25519.commit_with using witness.frostEdwards.edCommitWith

/-- info: 'rind.x86_64.FrostEd25519.commit_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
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
       (∃ o, low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok o) ∧
         ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g) ∧
   low.x86_64.cpu.HaveAvx2.check_edwards25519 = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness FrostEd25519.package_new using witness.frostEdwards.edPackageNew

/-- info: 'rind.x86_64.FrostEd25519.package_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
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
       (∃ o, low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok o) ∧
         ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g) ∧
   low.x86_64.cpu.HaveAvx2.check_edwards25519 = Aeneas.Std.Result.ok none,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness FrostEd25519.sign using witness.frostEdwards.edSign

/-- info: 'rind.x86_64.FrostEd25519.sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_avx_spec,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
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
       (∃ o, low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok o) ∧
         ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g) ∧
   low.x86_64.cpu.HaveAvx2.check_edwards25519 = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness FrostEd25519.verify_share using witness.frostEdwards.edVerifyShare

/-- info: 'rind.x86_64.FrostEd25519.verify_share' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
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
       (∃ o, low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok o) ∧
         ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g) ∧
   low.x86_64.cpu.HaveAvx2.check_edwards25519 = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness FrostEd25519.aggregate using witness.frostEdwards.edAggregate

/-- info: 'rind.x86_64.FrostEd25519.aggregate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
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
     (∃ o, low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok o) ∧
       ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness FrostEd25519.verify using witness.frostEdwards.edVerify

/-- info: 'rind.x86_64.FrostEd25519.verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_neg_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 sha512_block_data_order_avx2_generated] -/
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
       (∃ o, low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok o) ∧
         ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g) ∧
   low.x86_64.cpu.HaveAvx2.check_edwards25519 = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness FrostEd25519.public_key_new using witness.frostEdwards.edPublicKeyNew

/-- info: 'rind.x86_64.FrostEd25519.public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated] -/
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
       (∃ o, low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok o) ∧
         ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g) ∧
   low.x86_64.cpu.HaveAvx2.check_edwards25519 = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness FrostEd25519.vss_new using witness.frostEdwards.edVssNew

/-- info: 'rind.x86_64.FrostEd25519.vss_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated] -/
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
       (∃ o, low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok o) ∧
         ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g) ∧
   low.x86_64.cpu.HaveAvx2.check_edwards25519 = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness FrostEd25519.from_scalar using witness.frostEdwards.edFromScalar

/-- info: 'rind.x86_64.FrostEd25519.from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated] -/
#guard_msgs in
#print axioms FrostEd25519.from_scalar

/-- info: rind.x86_64.witness.frostEdwards.edPublicKeyNew witnesses rind.x86_64.FrostEd25519.commitments_new; outside facts: [(((∃
         e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
       (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
         (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
           ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
     ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
             ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))) ∧
       (∃ o, low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok o) ∧
         ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g) ∧
   low.x86_64.cpu.HaveAvx2.check_edwards25519 = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness FrostEd25519.commitments_new using witness.frostEdwards.edPublicKeyNew

/-- info: 'rind.x86_64.FrostEd25519.commitments_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated] -/
#guard_msgs in
#print axioms FrostEd25519.commitments_new

/-- info: rind.x86_64.witness.frostEdwards.edPublicKeyNew witnesses rind.x86_64.FrostEd25519.share_new; outside facts: [(((∃ e,
         low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
       (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
         (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
           ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
     ((∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
             ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))) ∧
       (∃ o, low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok o) ∧
         ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g) ∧
   low.x86_64.cpu.HaveAvx2.check_edwards25519 = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness FrostEd25519.share_new using witness.frostEdwards.edPublicKeyNew

/-- info: 'rind.x86_64.FrostEd25519.share_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated] -/
#guard_msgs in
#print axioms FrostEd25519.share_new

/-- info: rind.x86_64.witness.sha256Compress witnesses rind.x86_64.sha256x8.compress_spec; outside facts: [] -/
#guard_msgs in
#check_witness rind.x86_64.sha256x8.compress_spec using witness.sha256Compress

/-- info: 'rind.x86_64.sha256x8.compress_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.majority_V._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.permutehi_V._native.bv_decide.ax_1_8,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.permutelo_V._native.bv_decide.ax_1_8,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.shuffle_spec._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpackhi32_V._native.bv_decide.ax_1_8,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpackhi64_V._native.bv_decide.ax_1_8,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpacklo32_V._native.bv_decide.ax_1_8,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpacklo64_V._native.bv_decide.ax_1_8] -/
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
 bignum_eq_spec_generated,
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
 affine_spec_generated,
 affinex_spec_generated,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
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
 affine_spec_generated,
 affinex_spec_generated,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_from_scalar

/-- info: rind.x86_64.witness.p256FromScalar witnesses rind.x86_64.p256_from_pkcs8; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p256_from_pkcs8 using witness.p256FromScalar

/-- info: 'rind.x86_64.p256_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 affine_spec_generated,
 affinex_spec_generated,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_from_pkcs8

/-- info: rind.x86_64.witness.p256FromScalar witnesses rind.x86_64.p256_from_sec1; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p256_from_sec1 using witness.p256FromScalar

/-- info: 'rind.x86_64.p256_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 affine_spec_generated,
 affinex_spec_generated,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_from_sec1

/-- info: rind.x86_64.witness.p256Public witnesses rind.x86_64.p256_public_key; outside facts: [] -/
#guard_msgs in
#check_witness p256_public_key using witness.p256Public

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
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmul_alt_spec_generated,
 p256_scalarmul_spec_generated,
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
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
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
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_from_scalar

/-- info: rind.x86_64.witness.p384FromScalar witnesses rind.x86_64.p384_from_pkcs8; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p384_from_pkcs8 using witness.p384FromScalar

/-- info: 'rind.x86_64.p384_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_from_pkcs8

/-- info: rind.x86_64.witness.p384FromScalar witnesses rind.x86_64.p384_from_sec1; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p384_from_sec1 using witness.p384FromScalar

/-- info: 'rind.x86_64.p384_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_from_sec1

/-- info: rind.x86_64.witness.p384Public witnesses rind.x86_64.p384_public_key; outside facts: [] -/
#guard_msgs in
#check_witness p384_public_key using witness.p384Public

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
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjscalarmul_alt_spec_generated,
 p384_montjscalarmul_spec_generated] -/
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
 sha512_block_data_order_avx2_generated] -/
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
 sha512_block_data_order_avx2_generated] -/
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
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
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
 sha512_block_data_order_avx2_generated] -/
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
 sha512_block_data_order_avx2_generated] -/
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
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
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
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated] -/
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
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated] -/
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
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated] -/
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
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated] -/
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
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated] -/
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
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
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
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated] -/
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
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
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
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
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
   (∃ hw, symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       symmetric.low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         symmetric.low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           symmetric.low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness kdf.aead_key_from_spec using witness.hkdfAesGcm
#bv_axioms kdf.aead_key_from_spec compress_avx_spec sha256_block_data_order_avx2_generated
  sha256_compress_blocks_shaext_generated sha256_finish_shaext_generated
  sha512_block_data_order_avx2_generated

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
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated] -/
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
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated] -/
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
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms kdf.verify_spec

/-- info: rind.x86_64.witness.hpkeDh witnesses rind.x86_64.kdf.shared_secret_dh_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness kdf.shared_secret_dh_spec using witness.hpkeDh

/-- info: 'rind.x86_64.kdf.shared_secret_dh_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 vg_hmac_sha384_init_avx512_spec,
 vg_hmac_sha512_init_avx512_spec] -/
#guard_msgs in
#print axioms kdf.shared_secret_dh_spec

/-- info: rind.x86_64.witness.hpkeKem witnesses rind.x86_64.kdf.shared_secret_kem_spec; outside facts: [] -/
#guard_msgs in
#check_witness kdf.shared_secret_kem_spec using witness.hpkeKem

/-- info: 'rind.x86_64.kdf.shared_secret_kem_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kdf.shared_secret_kem_spec

/-- info: rind.x86_64.witness.hpkeExport witnesses rind.x86_64.kdf.exporter_export_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness kdf.exporter_export_spec using witness.hpkeExport

/-- info: 'rind.x86_64.kdf.exporter_export_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms kdf.exporter_export_spec

/-- info: rind.x86_64.witness.hpkeExporterSchedule witnesses rind.x86_64.kdf.exporter_schedule_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness kdf.exporter_schedule_spec using witness.hpkeExporterSchedule

/-- info: 'rind.x86_64.kdf.exporter_schedule_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha512_block_data_order_avx2_generated,
 vg_hmac_sha384_init_avx512_spec,
 vg_hmac_sha512_init_avx512_spec] -/
#guard_msgs in
#print axioms kdf.exporter_schedule_spec

/-- info: rind.x86_64.witness.hpkeSchedule witnesses rind.x86_64.kdf.schedule_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness kdf.schedule_spec using witness.hpkeSchedule
#bv_axioms kdf.schedule_spec compress_avx_spec sha256_block_data_order_avx2_generated
  sha256_compress_blocks_shaext_generated sha256_finish_shaext_generated
  sha512_block_data_order_avx2_generated vg_hmac_sha384_init_avx512_spec vg_hmac_sha512_init_avx512_spec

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
 ∃ s, symmetric.low.x86_64.chacha20.VgState.uninit = Aeneas.Std.Result.ok s,
 ∃ a, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok a,
 ∃ b, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok b,
 low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness chacha20_apply_keystream using witness.chachaCipher

/-- info: 'rind.x86_64.chacha20_apply_keystream' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 chacha20_ctr32_ssse3_4x_generated,
 vg_chacha20_apply_avx2_spec,
 vg_chacha20_apply_avx512vl_spec,
 vg_chacha20_init_spec] -/
#guard_msgs in
#print axioms chacha20_apply_keystream

/-- info: rind.x86_64.witness.assembly.kernel witnesses rind.x86_64.avx2.kernel; outside facts: [] -/
#guard_msgs in
#check_witness avx2.kernel using witness.assembly.kernel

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
   (∃ s, symmetric.low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok s) ∧
     ∃ t,
       symmetric.low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal 0#usize =
         Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.x86_64.vg_chacha20_poly1305_seal_ifma_spec] -/
#guard_msgs in
#check_witness chacha20_poly1305_seal using witness.chachaSeal
  with [vg_chacha20_poly1305_seal_ifma_spec]

/-- info: 'rind.x86_64.chacha20_poly1305_seal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_seal

/-- info: rind.x86_64.witness.chachaSealAppendTag witnesses rind.x86_64.chacha20_poly1305_seal_append_tag; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ s, symmetric.low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok s) ∧
     ∃ t,
       symmetric.low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal 0#usize =
         Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.x86_64.vg_chacha20_poly1305_seal_ifma_spec] -/
#guard_msgs in
#check_witness chacha20_poly1305_seal_append_tag using witness.chachaSealAppendTag
  with [vg_chacha20_poly1305_seal_ifma_spec]

/-- info: 'rind.x86_64.chacha20_poly1305_seal_append_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_seal_append_tag

/-- info: rind.x86_64.witness.chachaSealVec witnesses rind.x86_64.chacha20_poly1305_seal_append_tag_vec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ s, symmetric.low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok s) ∧
     ∃ t,
       symmetric.low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal 0#usize =
         Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.x86_64.vg_chacha20_poly1305_seal_ifma_spec] -/
#guard_msgs in
#check_witness chacha20_poly1305_seal_append_tag_vec using witness.chachaSealVec
  with [vg_chacha20_poly1305_seal_ifma_spec]

/-- info: 'rind.x86_64.chacha20_poly1305_seal_append_tag_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_seal_append_tag_vec

/-- info: rind.x86_64.witness.chachaOpenTag witnesses rind.x86_64.chacha20_poly1305_open_separate_tag; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ s, symmetric.low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok s) ∧
     ∃ t,
       symmetric.low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open 0#usize =
         Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.x86_64.vg_chacha20_poly1305_open_ifma_spec] -/
#guard_msgs in
#check_witness chacha20_poly1305_open_separate_tag using witness.chachaOpenTag
  with [vg_chacha20_poly1305_open_ifma_spec]

/-- info: 'rind.x86_64.chacha20_poly1305_open_separate_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_open_separate_tag

/-- info: rind.x86_64.witness.chachaOpen witnesses rind.x86_64.chacha20_poly1305_open; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ s, symmetric.low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok s) ∧
     ∃ t,
       symmetric.low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open 0#usize =
         Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.x86_64.vg_chacha20_poly1305_open_ifma_spec] -/
#guard_msgs in
#check_witness chacha20_poly1305_open using witness.chachaOpen
  with [vg_chacha20_poly1305_open_ifma_spec]

/-- info: 'rind.x86_64.chacha20_poly1305_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_open

/-- info: rind.x86_64.witness.bytes32 witnesses rind.x86_64.randomized_nonce_key_new; outside facts: [] -/
#guard_msgs in
#check_witness randomized_nonce_key_new using witness.bytes32

/-- info: 'rind.x86_64.randomized_nonce_key_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms randomized_nonce_key_new

open Aeneas Aeneas.Std Result rind.x86_64.symmetric in
theorem rind.x86_64.witness.randomNonceSeal
    (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hc : ∃ t, low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal 0#usize = ok (some t))
    (hs : ∃ s, low.x86_64.cpu.HaveSse41.check = ok s) (hf : getrandom.Returns 24#usize) :
    hypotheses_of% randomized_nonce_key_seal_append_tag_vec := by
  have h := witness.sealsZero ⟨he, hs, hc⟩
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  have room : 16 ≤ Usize.max := by
    rcases Usize.bounds_eq with w | w <;> simp [w, U32.max_eq, U64.max_eq]
  exact ⟨⟨⟨Array.repeat 32#usize 0#u8⟩⟩, witness.emptyBytes, ⟨witness.emptyBytes⟩, h,
    room, r, out, hr, trivial⟩

/-- info: rind.x86_64.witness.randomNonceSeal witnesses rind.x86_64.randomized_nonce_key_seal_append_tag_vec; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ t, symmetric.low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal 0#usize = Aeneas.Std.Result.ok (some t),
 ∃ s, symmetric.low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok s,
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
   (∃ s, symmetric.low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok s) ∧
     ∃ t,
       symmetric.low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open 0#usize =
         Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.x86_64.vg_chacha20_poly1305_open_ifma_spec] -/
#guard_msgs in
#check_witness randomized_nonce_key_open using witness.randomNonceOpen
  with [vg_chacha20_poly1305_open_ifma_spec]

/-- info: 'rind.x86_64.randomized_nonce_key_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms randomized_nonce_key_open

/-- info: rind.x86_64.witness.onePass witnesses rind.x86_64.one_pass; outside facts: [∃ s,
   symmetric.low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok (some s)] -/
#guard_msgs in
#check_witness one_pass using witness.onePass

/-- info: 'rind.x86_64.one_pass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 one_pass_abi,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr12_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr4_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr8_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb16._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb8._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pxor_W._native.bv_decide.ax_1_43,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12a._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12b._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7a._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7b._native.bv_decide.ax_1_45] -/
#guard_msgs in
#print axioms one_pass

/-- info: rind.x86_64.witness.sealsDispatch witnesses rind.x86_64.seals; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ s, symmetric.low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok s,
 ∃ t, symmetric.low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal 0#usize = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness seals using witness.sealsDispatch

/-- info: 'rind.x86_64.seals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 one_pass_abi,
 vg_chacha20_poly1305_seal_ifma_spec,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr12_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr4_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr8_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb16._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb8._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pxor_W._native.bv_decide.ax_1_43,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12a._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12b._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7a._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7b._native.bv_decide.ax_1_45] -/
#guard_msgs in
#print axioms seals

/-- info: rind.x86_64.witness.opensDispatch witnesses rind.x86_64.opens; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ s, symmetric.low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok s,
 ∃ t, symmetric.low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open 0#usize = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness opens using witness.opensDispatch

/-- info: 'rind.x86_64.opens' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 one_pass_abi,
 vg_chacha20_poly1305_open_ifma_spec,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr12_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr4_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr8_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb16._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb8._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pxor_W._native.bv_decide.ax_1_43,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12a._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12b._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7a._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7b._native.bv_decide.ax_1_45] -/
#guard_msgs in
#print axioms opens

/-- info: rind.x86_64.witness.sealSeparate witnesses rind.x86_64.seals_separate; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 (∃ s, symmetric.low.x86_64.chacha20.VgState.uninit = Aeneas.Std.Result.ok s) ∧
   (∃ a, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok a) ∧
     (∃ b, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok b) ∧
       low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none ∧
         symmetric.low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok none,
 symmetric.low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal 0#usize = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness seals_separate using witness.sealSeparate

/-- info: 'rind.x86_64.seals_separate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 chacha20_ctr32_ssse3_4x_generated,
 vg_chacha20_apply_avx2_spec,
 vg_chacha20_apply_avx512vl_spec,
 vg_chacha20_init_spec] -/
#guard_msgs in
#print axioms seals_separate

/-- info: rind.x86_64.witness.openSeparate witnesses rind.x86_64.opens_separate; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 (∃ s, symmetric.low.x86_64.chacha20.VgState.uninit = Aeneas.Std.Result.ok s) ∧
   (∃ a, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok a) ∧
     (∃ b, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok b) ∧
       low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none ∧
         symmetric.low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok none,
 symmetric.low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open 0#usize = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness opens_separate using witness.openSeparate

/-- info: 'rind.x86_64.opens_separate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 chacha20_ctr32_ssse3_4x_generated,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 vg_chacha20_apply_avx2_spec,
 vg_chacha20_apply_avx512vl_spec,
 vg_chacha20_init_spec] -/
#guard_msgs in
#print axioms opens_separate

/-- info: rind.x86_64.witness.aesNew witnesses rind.x86_64.aes_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
       low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none)] -/
#guard_msgs in
#check_witness aes_new using witness.aesNew
#bv_axioms aes_new

/-- info: rind.x86_64.witness.aesEncrypt witnesses rind.x86_64.aes_encrypt_block; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness aes_encrypt_block using witness.aesEncrypt
#bv_axioms aes_encrypt_block

/-- info: rind.x86_64.witness.aesHeaderNew witnesses rind.x86_64.aes_header_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
       low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none)] -/
#guard_msgs in
#check_witness aes_header_new using witness.aesHeaderNew
#bv_axioms aes_header_new

/-- info: rind.x86_64.witness.aesHeaderMask witnesses rind.x86_64.aes_header_mask; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness aes_header_mask using witness.aesHeaderMask
#bv_axioms aes_header_mask

/-- info: rind.x86_64.witness.hkdfAesHeader witnesses rind.x86_64.kdf.aes_header_key_from_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t)),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
       low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none)] -/
#guard_msgs in
#check_witness kdf.aes_header_key_from_spec using witness.hkdfAesHeader
#bv_axioms kdf.aes_header_key_from_spec compress_avx_spec sha256_block_data_order_avx2_generated
  sha256_compress_blocks_shaext_generated sha256_finish_shaext_generated sha512_block_data_order_avx2_generated

/-- info: rind.x86_64.witness.aesGcmNew witnesses rind.x86_64.aes_gcm_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       symmetric.low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         symmetric.low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           symmetric.low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness aes_gcm_new using witness.aesGcmNew
#bv_axioms aes_gcm_new

/-- info: rind.x86_64.witness.aesGcmSeal witnesses rind.x86_64.aes_gcm_seal; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       symmetric.low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         symmetric.low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           symmetric.low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness aes_gcm_seal using witness.aesGcmSeal
#bv_axioms aes_gcm_seal avx2_update_spec avx512_update_spec counter_block_spec gcm128_encrypt_opt_spec
  gcm256_encrypt_opt_spec vg_aes_gcm_prepare_vpclmul_avx512_spec
  vg_aes_gcm_seal_prepared_vaes_vpclmul_avx512_spec

/-- info: rind.x86_64.witness.aesGcmAppend witnesses rind.x86_64.aes_gcm_seal_append_tag; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       symmetric.low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         symmetric.low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           symmetric.low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness aes_gcm_seal_append_tag using witness.aesGcmAppend
#bv_axioms aes_gcm_seal_append_tag avx2_update_spec avx512_update_spec counter_block_spec
  gcm128_encrypt_opt_spec gcm256_encrypt_opt_spec vg_aes_gcm_prepare_vpclmul_avx512_spec
  vg_aes_gcm_seal_prepared_vaes_vpclmul_avx512_spec

/-- info: rind.x86_64.witness.aesGcmSealVec witnesses rind.x86_64.aes_gcm_seal_append_tag_vec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       symmetric.low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         symmetric.low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           symmetric.low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness aes_gcm_seal_append_tag_vec using witness.aesGcmSealVec
#bv_axioms aes_gcm_seal_append_tag_vec avx2_update_spec avx512_update_spec counter_block_spec
  gcm128_encrypt_opt_spec gcm256_encrypt_opt_spec vg_aes_gcm_prepare_vpclmul_avx512_spec
  vg_aes_gcm_seal_prepared_vaes_vpclmul_avx512_spec

/-- info: rind.x86_64.witness.aesGcmOpenTag witnesses rind.x86_64.aes_gcm_open_separate_tag; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       symmetric.low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         symmetric.low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           symmetric.low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness aes_gcm_open_separate_tag using witness.aesGcmOpenTag
#bv_axioms aes_gcm_open_separate_tag avx2_update_spec avx512_update_spec counter_block_spec
  ct_compare_16_generated ct_compare_bytes_generated gcm128_decrypt_opt_spec gcm256_decrypt_opt_spec
  vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_spec vg_aes_gcm_prepare_vpclmul_avx512_spec

/-- info: rind.x86_64.witness.aesGcmOpen witnesses rind.x86_64.aes_gcm_open; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       symmetric.low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         symmetric.low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           symmetric.low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness aes_gcm_open using witness.aesGcmOpen
#bv_axioms aes_gcm_open avx2_update_spec avx512_update_spec counter_block_spec ct_compare_16_generated
  ct_compare_bytes_generated gcm128_decrypt_opt_spec gcm256_decrypt_opt_spec
  vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_spec vg_aes_gcm_prepare_vpclmul_avx512_spec

/-- info: rind.x86_64.witness.gcmNew witnesses rind.x86_64.gcm_key_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       symmetric.low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         symmetric.low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           symmetric.low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness gcm_key_new using witness.gcmNew
#bv_axioms gcm_key_new

/-- info: rind.x86_64.witness.gcmSeal witnesses rind.x86_64.gcm_key_seal; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       symmetric.low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         symmetric.low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           symmetric.low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness gcm_key_seal using witness.gcmSeal
#bv_axioms gcm_key_seal avx2_update_spec avx512_update_spec counter_block_spec gcm128_encrypt_opt_spec
  gcm256_encrypt_opt_spec vg_aes_gcm_prepare_vpclmul_avx512_spec
  vg_aes_gcm_seal_prepared_vaes_vpclmul_avx512_spec

/-- info: rind.x86_64.witness.gcmAppend witnesses rind.x86_64.gcm_key_seal_append_tag; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       symmetric.low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         symmetric.low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           symmetric.low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness gcm_key_seal_append_tag using witness.gcmAppend
#bv_axioms gcm_key_seal_append_tag avx2_update_spec avx512_update_spec counter_block_spec
  gcm128_encrypt_opt_spec gcm256_encrypt_opt_spec vg_aes_gcm_prepare_vpclmul_avx512_spec
  vg_aes_gcm_seal_prepared_vaes_vpclmul_avx512_spec

/-- info: rind.x86_64.witness.gcmOpenTag witnesses rind.x86_64.gcm_key_open_separate_tag; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       symmetric.low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         symmetric.low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           symmetric.low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness gcm_key_open_separate_tag using witness.gcmOpenTag
#bv_axioms gcm_key_open_separate_tag avx2_update_spec avx512_update_spec counter_block_spec
  ct_compare_16_generated ct_compare_bytes_generated gcm128_decrypt_opt_spec gcm256_decrypt_opt_spec
  vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_spec vg_aes_gcm_prepare_vpclmul_avx512_spec

/-- info: rind.x86_64.witness.gcmOpen witnesses rind.x86_64.gcm_key_open; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       symmetric.low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         symmetric.low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           symmetric.low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness gcm_key_open using witness.gcmOpen
#bv_axioms gcm_key_open avx2_update_spec avx512_update_spec counter_block_spec ct_compare_16_generated
  ct_compare_bytes_generated gcm128_decrypt_opt_spec gcm256_decrypt_opt_spec
  vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_spec vg_aes_gcm_prepare_vpclmul_avx512_spec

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
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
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
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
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
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 compress_avx_spec,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated,
 sha512_block_data_order_avx2_generated] -/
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
 (∃ o, low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok o) ∧
   ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness ed25519_key_pair_verify using witness.edVerify

/-- info: 'rind.x86_64.ed25519_key_pair_verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_neg_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms ed25519_key_pair_verify

/-- info: rind.x86_64.witness.ed25519Parse witnesses rind.x86_64.ed25519_public_key_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ o, low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok o) ∧
   ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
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
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_neg_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 sha512_block_data_order_avx2_generated] -/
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
 bignum_eq_spec_generated,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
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
 bignum_eq_spec_generated,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated] -/
#guard_msgs in
#print axioms ed25519_public_key_new_avx_ifma

/-- info: rind.x86_64.witness.p256EcdsaGenerate witnesses rind.x86_64.p256_ecdsa_generate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p256_ecdsa_generate using witness.p256EcdsaGenerate

/-- info: 'rind.x86_64.p256_ecdsa_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 affine_spec_generated,
 affinex_spec_generated,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_generate

/-- info: rind.x86_64.witness.p256EcdsaFromScalar witnesses rind.x86_64.p256_ecdsa_from_scalar_and_public_key; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p256_ecdsa_from_scalar_and_public_key using witness.p256EcdsaFromScalar

/-- info: 'rind.x86_64.p256_ecdsa_from_scalar_and_public_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 affine_spec_generated,
 affinex_spec_generated,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_from_scalar_and_public_key

/-- info: rind.x86_64.witness.p256EcdsaLoad witnesses rind.x86_64.p256_ecdsa_from_pkcs8; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p256_ecdsa_from_pkcs8 using witness.p256EcdsaLoad

/-- info: 'rind.x86_64.p256_ecdsa_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 affine_spec_generated,
 affinex_spec_generated,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_from_pkcs8

/-- info: rind.x86_64.witness.p256EcdsaLoad witnesses rind.x86_64.p256_ecdsa_from_sec1; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p256_ecdsa_from_sec1 using witness.p256EcdsaLoad

/-- info: 'rind.x86_64.p256_ecdsa_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 affine_spec_generated,
 affinex_spec_generated,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_from_sec1

/-- info: rind.x86_64.witness.p256EcdsaSign witnesses rind.x86_64.p256_ecdsa_sign; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 16#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p256_ecdsa_sign using witness.p256EcdsaSign

/-- info: 'rind.x86_64.p256_ecdsa_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 affine_spec_generated,
 affinex_spec_generated,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_sign

/-- info: rind.x86_64.witness.p256EcdsaPublic witnesses rind.x86_64.p256_ecdsa_key_pair_public_key; outside facts: [] -/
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
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t)] -/
#guard_msgs in
#check_witness p256_ecdsa_key_pair_verify using witness.p256EcdsaVerify

/-- info: 'rind.x86_64.p256_ecdsa_key_pair_verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 vg_p256_verify_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_key_pair_verify

/-- info: rind.x86_64.witness.p256EcdsaNew witnesses rind.x86_64.p256_ecdsa_public_key_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t)] -/
#guard_msgs in
#check_witness p256_ecdsa_public_key_new using witness.p256EcdsaNew

/-- info: 'rind.x86_64.p256_ecdsa_public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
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

/-- info: rind.x86_64.witness.p256EcdsaNewAsn1 witnesses rind.x86_64.p256_ecdsa_public_key_new_asn1; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t)] -/
#guard_msgs in
#check_witness p256_ecdsa_public_key_new_asn1 using witness.p256EcdsaNewAsn1

/-- info: 'rind.x86_64.p256_ecdsa_public_key_new_asn1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 vg_p256_verify_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_public_key_new_asn1

/-- info: rind.x86_64.witness.p384EcdsaGenerate witnesses rind.x86_64.p384_ecdsa_generate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 48#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p384_ecdsa_generate using witness.p384EcdsaGenerate

/-- info: 'rind.x86_64.p384_ecdsa_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_generate

/-- info: rind.x86_64.witness.p384EcdsaFromScalar witnesses rind.x86_64.p384_ecdsa_from_scalar_and_public_key; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p384_ecdsa_from_scalar_and_public_key using witness.p384EcdsaFromScalar

/-- info: 'rind.x86_64.p384_ecdsa_from_scalar_and_public_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_from_scalar_and_public_key

/-- info: rind.x86_64.witness.p384EcdsaLoad witnesses rind.x86_64.p384_ecdsa_from_pkcs8; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p384_ecdsa_from_pkcs8 using witness.p384EcdsaLoad

/-- info: 'rind.x86_64.p384_ecdsa_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_from_pkcs8

/-- info: rind.x86_64.witness.p384EcdsaLoad witnesses rind.x86_64.p384_ecdsa_from_sec1; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p384_ecdsa_from_sec1 using witness.p384EcdsaLoad

/-- info: 'rind.x86_64.p384_ecdsa_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_from_sec1

/-- info: rind.x86_64.witness.p384EcdsaSign witnesses rind.x86_64.p384_ecdsa_sign; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t)),
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 16#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok p]; additional axioms: [rind.x86_64.vg_hmac_sha384_init_avx512_spec] -/
#guard_msgs in
#check_witness p384_ecdsa_sign using witness.p384EcdsaSign with [vg_hmac_sha384_init_avx512_spec]

/-- info: 'rind.x86_64.p384_ecdsa_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 sha512_block_data_order_avx2_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_sign

/-- info: rind.x86_64.witness.p384EcdsaPublic witnesses rind.x86_64.p384_ecdsa_key_pair_public_key; outside facts: [] -/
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
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness p384_ecdsa_key_pair_verify using witness.p384EcdsaVerify

/-- info: 'rind.x86_64.p384_ecdsa_key_pair_verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 sha512_block_data_order_avx2_generated,
 vg_p384_verify_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_key_pair_verify

/-- info: rind.x86_64.witness.p384EcdsaNew witnesses rind.x86_64.p384_ecdsa_public_key_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness p384_ecdsa_public_key_new using witness.p384EcdsaNew

/-- info: 'rind.x86_64.p384_ecdsa_public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 sha512_block_data_order_avx2_generated,
 vg_p384_verify_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_public_key_new

/-- info: rind.x86_64.witness.p384EcdsaNewAsn1 witnesses rind.x86_64.p384_ecdsa_public_key_new_asn1; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness p384_ecdsa_public_key_new_asn1 using witness.p384EcdsaNewAsn1

/-- info: 'rind.x86_64.p384_ecdsa_public_key_new_asn1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 sha512_block_data_order_avx2_generated,
 vg_p384_verify_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_public_key_new_asn1

/-- info: rind.x86_64.witness.assembly.bisim witnesses rind.x86_64.bignum_mul_p521_bisim; outside facts: [] -/
#guard_msgs in
#check_witness bignum_mul_p521_bisim using witness.assembly.bisim

/-- info: 'rind.x86_64.bignum_mul_p521_bisim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignum_mul_p521_bisim

/-- info: rind.witness.noArguments witnesses rind.x86_64.bignum_mul_p521_verified; outside facts: [] -/
#guard_msgs in
#check_witness bignum_mul_p521_verified using rind.witness.noArguments

/-- info: 'rind.x86_64.bignum_mul_p521_verified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_mul_p521_hol,
 bignum_mul_p521_models] -/
#guard_msgs in
#print axioms bignum_mul_p521_verified

/-- info: rind.x86_64.witness.p521EcdsaGenerate witnesses rind.x86_64.p521_ecdsa_generate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 66#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p521_ecdsa_generate using witness.p521EcdsaGenerate

/-- info: 'rind.x86_64.p521_ecdsa_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_generate

/-- info: rind.x86_64.witness.p521EcdsaFromScalar witnesses rind.x86_64.p521_ecdsa_from_scalar_and_public_key; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p521_ecdsa_from_scalar_and_public_key using witness.p521EcdsaFromScalar

/-- info: 'rind.x86_64.p521_ecdsa_from_scalar_and_public_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_from_scalar_and_public_key

/-- info: rind.x86_64.witness.p521EcdsaLoad witnesses rind.x86_64.p521_ecdsa_from_pkcs8; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p521_ecdsa_from_pkcs8 using witness.p521EcdsaLoad

/-- info: 'rind.x86_64.p521_ecdsa_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_from_pkcs8

/-- info: rind.x86_64.witness.p521EcdsaLoad witnesses rind.x86_64.p521_ecdsa_from_sec1; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p521_ecdsa_from_sec1 using witness.p521EcdsaLoad

/-- info: 'rind.x86_64.p521_ecdsa_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_from_sec1

/-- info: rind.x86_64.witness.p521EcdsaSign witnesses rind.x86_64.p521_ecdsa_sign; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t)),
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 16#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok p]; additional axioms: [rind.x86_64.vg_hmac_sha512_init_avx512_spec] -/
#guard_msgs in
#check_witness p521_ecdsa_sign using witness.p521EcdsaSign with [vg_hmac_sha512_init_avx512_spec]

/-- info: 'rind.x86_64.p521_ecdsa_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 compress_avx_spec,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_sign

/-- info: rind.x86_64.witness.p521EcdsaPublic witnesses rind.x86_64.p521_ecdsa_key_pair_public_key; outside facts: [] -/
#guard_msgs in
#check_witness p521_ecdsa_key_pair_public_key using witness.p521EcdsaPublic

/-- info: 'rind.x86_64.p521_ecdsa_key_pair_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p521_ecdsa_key_pair_public_key

/-- info: rind.x86_64.witness.p521EcdsaVerify witnesses rind.x86_64.p521_ecdsa_key_pair_verify; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness p521_ecdsa_key_pair_verify using witness.p521EcdsaVerify

/-- info: 'rind.x86_64.p521_ecdsa_key_pair_verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 compress_avx_spec,
 p521_jadd_alt_spec_generated,
 p521_jadd_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_key_pair_verify

/-- info: rind.x86_64.witness.p521EcdsaNew witnesses rind.x86_64.p521_ecdsa_public_key_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness p521_ecdsa_public_key_new using witness.p521EcdsaNew

/-- info: 'rind.x86_64.p521_ecdsa_public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 compress_avx_spec,
 p521_jadd_alt_spec_generated,
 p521_jadd_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_public_key_new

/-- info: rind.x86_64.witness.p521EcdsaNew witnesses rind.x86_64.p521_ecdsa_public_key_new_asn1; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness p521_ecdsa_public_key_new_asn1 using witness.p521EcdsaNew

/-- info: 'rind.x86_64.p521_ecdsa_public_key_new_asn1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 compress_avx_spec,
 p521_jadd_alt_spec_generated,
 p521_jadd_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_public_key_new_asn1

/-- info: rind.x86_64.witness.rsaFromPkcs1 witnesses rind.x86_64.rsa_signature_from_pkcs1_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_signature_from_pkcs1_spec using witness.rsaFromPkcs1

/-- info: 'rind.x86_64.rsa_signature_from_pkcs1_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_vg_precompute_spec] -/
#guard_msgs in
#print axioms rsa_signature_from_pkcs1_spec

/-- info: rind.x86_64.witness.rsaSpki witnesses rind.x86_64.rsa_signature_from_spki_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_signature_from_spki_spec using witness.rsaSpki

/-- info: 'rind.x86_64.rsa_signature_from_spki_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_vg_precompute_spec] -/
#guard_msgs in
#print axioms rsa_signature_from_spki_spec

/-- info: rind.x86_64.witness.rsaLoad witnesses rind.x86_64.rsa_signature_from_pkcs1_load_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_signature_from_pkcs1_load_spec using witness.rsaLoad

/-- info: 'rind.x86_64.rsa_signature_from_pkcs1_load_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_vg_precompute_spec] -/
#guard_msgs in
#print axioms rsa_signature_from_pkcs1_load_spec

/-- info: rind.x86_64.witness.rsaLoad witnesses rind.x86_64.rsa_signature_from_spki_load_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_signature_from_spki_load_spec using witness.rsaLoad

/-- info: 'rind.x86_64.rsa_signature_from_spki_load_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_vg_precompute_spec] -/
#guard_msgs in
#print axioms rsa_signature_from_spki_load_spec

/-- info: rind.x86_64.witness.rsaComponents witnesses rind.x86_64.rsa_signature_from_components_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_signature_from_components_spec using witness.rsaComponents

/-- info: 'rind.x86_64.rsa_signature_from_components_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_vg_precompute_spec] -/
#guard_msgs in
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
       t]; additional axioms: [rind.x86_64.bignum_emontredc_8n_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_32_64_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_32_64_unchecked_spec_generated,
 rind.x86_64.bignum_optsub_unchecked_spec_generated] -/
#guard_msgs in
#check_witness rsa_pkcs1_sha256_verify_spec using witness.rsaPkcs1
  with [bignum_emontredc_8n_unchecked_spec_generated, bignum_kmul_16_32_unchecked_spec_generated, bignum_kmul_32_64_unchecked_spec_generated,
    bignum_ksqr_16_32_unchecked_spec_generated, bignum_ksqr_32_64_unchecked_spec_generated, bignum_optsub_unchecked_spec_generated]

/-- info: 'rind.x86_64.rsa_pkcs1_sha256_verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_ifma_public_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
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
       t]; additional axioms: [rind.x86_64.bignum_emontredc_8n_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_32_64_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_32_64_unchecked_spec_generated,
 rind.x86_64.bignum_optsub_unchecked_spec_generated] -/
#guard_msgs in
#check_witness rsa_pss_sha256_verify_spec using witness.rsaPss
  with [bignum_emontredc_8n_unchecked_spec_generated, bignum_kmul_16_32_unchecked_spec_generated, bignum_kmul_32_64_unchecked_spec_generated,
    bignum_ksqr_16_32_unchecked_spec_generated, bignum_ksqr_32_64_unchecked_spec_generated, bignum_optsub_unchecked_spec_generated]

/-- info: 'rind.x86_64.rsa_pss_sha256_verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 rsa_ifma_public_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms rsa_pss_sha256_verify_spec

/-- info: rind.x86_64.witness.rsa2048Mont witnesses rind.x86_64.rsa2048_mont_products; outside facts: [∃ t,
   low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness rsa2048_mont_products using witness.rsa2048Mont

/-- info: 'rind.x86_64.rsa2048_mont_products' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_emontredc_8n_unchecked_spec_generated,
 bignum_kmul_16_32_unchecked_spec_generated,
 bignum_kmul_32_64_unchecked_spec_generated,
 bignum_ksqr_16_32_unchecked_spec_generated,
 bignum_ksqr_32_64_unchecked_spec_generated,
 bignum_optsub_unchecked_spec_generated] -/
#guard_msgs in
#print axioms rsa2048_mont_products

/-- info: rind.x86_64.witness.mont witnesses rind.x86_64.mont_products; outside facts: [build.isLinuxGnu =
   Aeneas.Std.Result.ok true,
 ∃ o, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness mont_products using witness.mont

/-- info: 'rind.x86_64.mont_products' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_emontredc_8n_unchecked_spec_generated,
 bignum_kmul_16_32_unchecked_spec_generated,
 bignum_kmul_32_64_unchecked_spec_generated,
 bignum_ksqr_16_32_unchecked_spec_generated,
 bignum_ksqr_32_64_unchecked_spec_generated,
 bignum_optsub_unchecked_spec_generated,
 mul4x_spec_generated,
 mulx4x_spec_generated,
 nohw_spec_generated,
 sqr8x_spec_generated,
 sqrx8x_spec_generated] -/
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
 bignum_add_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
 bignum_digitsize_spec_generated,
 bignum_emontredc_8n_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_kmul_16_32_unchecked_spec_generated,
 bignum_kmul_32_64_unchecked_spec_generated,
 bignum_ksqr_16_32_unchecked_spec_generated,
 bignum_ksqr_32_64_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montredc_unchecked_spec_generated,
 bignum_mul_unchecked_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 bignum_optsub_unchecked_spec_generated,
 ifma_crt_spec,
 rsa_ifma_public_spec] -/
#guard_msgs in
#print axioms private_op_rsa2048_spec

/-- info: rind.x86_64.witness.rsaPrivateNew witnesses rind.x86_64.rsa_private_key_new_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 low.x86_64.cpu.HaveAvx512ForRsa.check =
   Aeneas.Std.Result.ok
     none]; additional axioms: [rind.x86_64.bignum_emontredc_8n_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_32_64_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_32_64_unchecked_spec_generated] -/
#guard_msgs in
#check_witness rsa_private_key_new_spec using witness.rsaPrivateNew with [
  rind.x86_64.bignum_emontredc_8n_unchecked_spec_generated, rind.x86_64.bignum_kmul_16_32_unchecked_spec_generated,
  rind.x86_64.bignum_kmul_32_64_unchecked_spec_generated, rind.x86_64.bignum_ksqr_16_32_unchecked_spec_generated,
  rind.x86_64.bignum_ksqr_32_64_unchecked_spec_generated]

/-- info: 'rind.x86_64.rsa_private_key_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_bitsize_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_montifier_unchecked_spec_generated,
 bignum_montredc_unchecked_spec_generated,
 bignum_mul_unchecked_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 bignum_optsub_unchecked_spec_generated,
 rsa_vg_precompute_spec,
 word_recip_spec_generated] -/
#guard_msgs in
#print axioms rsa_private_key_new_spec

/-- info: rind.x86_64.witness.rsaSign witnesses rind.x86_64.rsa_pkcs1_sha256_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ t,
   low.x86_64.cpu.HaveAvx512ForRsa.check =
     Aeneas.Std.Result.ok
       t]; additional axioms: [rind.x86_64.bignum_emontredc_8n_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_32_64_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_32_64_unchecked_spec_generated,
 rind.x86_64.bignum_optsub_unchecked_spec_generated] -/
#guard_msgs in
#check_witness rsa_pkcs1_sha256_sign_spec using witness.rsaSign with [
  rind.x86_64.bignum_emontredc_8n_unchecked_spec_generated, rind.x86_64.bignum_kmul_16_32_unchecked_spec_generated,
  rind.x86_64.bignum_kmul_32_64_unchecked_spec_generated, rind.x86_64.bignum_ksqr_16_32_unchecked_spec_generated,
  rind.x86_64.bignum_ksqr_32_64_unchecked_spec_generated, rind.x86_64.bignum_optsub_unchecked_spec_generated]

/-- info: 'rind.x86_64.rsa_pkcs1_sha256_sign_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
 bignum_digitsize_spec_generated,
 bignum_eq_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montredc_unchecked_spec_generated,
 bignum_mul_unchecked_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 ifma_crt_spec,
 rsa_ifma_public_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms rsa_pkcs1_sha256_sign_spec

/-- info: rind.x86_64.witness.rsaSignPss witnesses rind.x86_64.rsa_pss_sha256_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok
       p]; additional axioms: [rind.x86_64.bignum_emontredc_8n_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_32_64_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_32_64_unchecked_spec_generated,
 rind.x86_64.bignum_optsub_unchecked_spec_generated] -/
#guard_msgs in
#check_witness rsa_pss_sha256_sign_spec using witness.rsaSignPss with [
  rind.x86_64.bignum_emontredc_8n_unchecked_spec_generated, rind.x86_64.bignum_kmul_16_32_unchecked_spec_generated,
  rind.x86_64.bignum_kmul_32_64_unchecked_spec_generated, rind.x86_64.bignum_ksqr_16_32_unchecked_spec_generated,
  rind.x86_64.bignum_ksqr_32_64_unchecked_spec_generated, rind.x86_64.bignum_optsub_unchecked_spec_generated]

/-- info: 'rind.x86_64.rsa_pss_sha256_sign_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
 bignum_digitsize_spec_generated,
 bignum_eq_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montredc_unchecked_spec_generated,
 bignum_mul_unchecked_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 ifma_crt_spec,
 rsa_ifma_public_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms rsa_pss_sha256_sign_spec

/-- info: rind.x86_64.witness.sign2048 witnesses rind.x86_64.rsa2048_pkcs1_sha256_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness rsa2048_pkcs1_sha256_sign_spec using witness.sign2048

/-- info: 'rind.x86_64.rsa2048_pkcs1_sha256_sign_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
 bignum_digitsize_spec_generated,
 bignum_emontredc_8n_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_kmul_16_32_unchecked_spec_generated,
 bignum_kmul_32_64_unchecked_spec_generated,
 bignum_ksqr_16_32_unchecked_spec_generated,
 bignum_ksqr_32_64_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montredc_unchecked_spec_generated,
 bignum_mul_unchecked_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 bignum_optsub_unchecked_spec_generated,
 ifma_crt_spec,
 rsa_ifma_public_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms rsa2048_pkcs1_sha256_sign_spec

/-- info: rind.x86_64.witness.signPss2048 witnesses rind.x86_64.rsa2048_pss_sha256_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness rsa2048_pss_sha256_sign_spec using witness.signPss2048

/-- info: 'rind.x86_64.rsa2048_pss_sha256_sign_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_copy_row_from_table_unchecked_spec_generated,
 bignum_digitsize_spec_generated,
 bignum_emontredc_8n_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_kmul_16_32_unchecked_spec_generated,
 bignum_kmul_32_64_unchecked_spec_generated,
 bignum_ksqr_16_32_unchecked_spec_generated,
 bignum_ksqr_32_64_unchecked_spec_generated,
 bignum_modsub_unchecked_spec_generated,
 bignum_montredc_unchecked_spec_generated,
 bignum_mul_unchecked_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 bignum_optsub_unchecked_spec_generated,
 ifma_crt_spec,
 rsa_ifma_public_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
#guard_msgs in
#print axioms rsa2048_pss_sha256_sign_spec

/-- info: rind.x86_64.witness.rsaLoadComponents witnesses rind.x86_64.rsa_key_pair_from_components_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 ∃ t,
   low.x86_64.cpu.HaveBmi2Adx.check =
     Aeneas.Std.Result.ok
       (some
         t)]; additional axioms: [rind.x86_64.bignum_emontredc_8n_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_kmul_32_64_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_16_32_unchecked_spec_generated,
 rind.x86_64.bignum_ksqr_32_64_unchecked_spec_generated] -/
#guard_msgs in
#check_witness rsa_key_pair_from_components_spec using witness.rsaLoadComponents with [
  rind.x86_64.bignum_emontredc_8n_unchecked_spec_generated, rind.x86_64.bignum_kmul_16_32_unchecked_spec_generated,
  rind.x86_64.bignum_kmul_32_64_unchecked_spec_generated, rind.x86_64.bignum_ksqr_16_32_unchecked_spec_generated,
  rind.x86_64.bignum_ksqr_32_64_unchecked_spec_generated]

/-- info: 'rind.x86_64.rsa_key_pair_from_components_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_bitsize_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_montifier_unchecked_spec_generated,
 bignum_montredc_unchecked_spec_generated,
 bignum_mul_unchecked_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 bignum_optsub_unchecked_spec_generated,
 rsa_vg_precompute_spec,
 word_recip_spec_generated] -/
#guard_msgs in
#print axioms rsa_key_pair_from_components_spec

/-- info: rind.x86_64.witness.rsaLoadPrivate witnesses rind.x86_64.rsa_key_pair_from_pkcs1_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 build.isLinuxGnu = Aeneas.Std.Result.ok true] -/
#guard_msgs in
#check_witness rsa_key_pair_from_pkcs1_spec using witness.rsaLoadPrivate

/-- info: 'rind.x86_64.rsa_key_pair_from_pkcs1_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_bitsize_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_emontredc_8n_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_kmul_16_32_unchecked_spec_generated,
 bignum_kmul_32_64_unchecked_spec_generated,
 bignum_ksqr_16_32_unchecked_spec_generated,
 bignum_ksqr_32_64_unchecked_spec_generated,
 bignum_montifier_unchecked_spec_generated,
 bignum_montredc_unchecked_spec_generated,
 bignum_mul_unchecked_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 bignum_optsub_unchecked_spec_generated,
 mul4x_spec_generated,
 mulx4x_spec_generated,
 nohw_spec_generated,
 rsa_vg_precompute_spec,
 sqr8x_spec_generated,
 sqrx8x_spec_generated,
 word_recip_spec_generated] -/
#guard_msgs in
#print axioms rsa_key_pair_from_pkcs1_spec

/-- info: rind.x86_64.witness.rsaLoadPrivate witnesses rind.x86_64.rsa_key_pair_from_pkcs8_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 build.isLinuxGnu = Aeneas.Std.Result.ok true] -/
#guard_msgs in
#check_witness rsa_key_pair_from_pkcs8_spec using witness.rsaLoadPrivate

/-- info: 'rind.x86_64.rsa_key_pair_from_pkcs8_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_bitsize_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_emontredc_8n_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_kmul_16_32_unchecked_spec_generated,
 bignum_kmul_32_64_unchecked_spec_generated,
 bignum_ksqr_16_32_unchecked_spec_generated,
 bignum_ksqr_32_64_unchecked_spec_generated,
 bignum_montifier_unchecked_spec_generated,
 bignum_montredc_unchecked_spec_generated,
 bignum_mul_unchecked_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 bignum_optsub_unchecked_spec_generated,
 mul4x_spec_generated,
 mulx4x_spec_generated,
 nohw_spec_generated,
 rsa_vg_precompute_spec,
 sqr8x_spec_generated,
 sqrx8x_spec_generated,
 word_recip_spec_generated] -/
#guard_msgs in
#print axioms rsa_key_pair_from_pkcs8_spec

/-- info: rind.x86_64.witness.rsaLoad2048 witnesses rind.x86_64.rsa2048_key_pair_from_pkcs1_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 ∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness rsa2048_key_pair_from_pkcs1_spec using witness.rsaLoad2048

/-- info: 'rind.x86_64.rsa2048_key_pair_from_pkcs1_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_bitsize_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_emontredc_8n_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_kmul_16_32_unchecked_spec_generated,
 bignum_kmul_32_64_unchecked_spec_generated,
 bignum_ksqr_16_32_unchecked_spec_generated,
 bignum_ksqr_32_64_unchecked_spec_generated,
 bignum_montifier_unchecked_spec_generated,
 bignum_montredc_unchecked_spec_generated,
 bignum_mul_unchecked_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 bignum_optsub_unchecked_spec_generated,
 rsa_vg_precompute_spec,
 word_recip_spec_generated] -/
#guard_msgs in
#print axioms rsa2048_key_pair_from_pkcs1_spec

/-- info: rind.x86_64.witness.rsaLoad2048Pkcs8 witnesses rind.x86_64.rsa2048_key_pair_from_pkcs8_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 ∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness rsa2048_key_pair_from_pkcs8_spec using witness.rsaLoad2048Pkcs8

/-- info: 'rind.x86_64.rsa2048_key_pair_from_pkcs8_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_bitsize_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_emontredc_8n_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_kmul_16_32_unchecked_spec_generated,
 bignum_kmul_32_64_unchecked_spec_generated,
 bignum_ksqr_16_32_unchecked_spec_generated,
 bignum_ksqr_32_64_unchecked_spec_generated,
 bignum_montifier_unchecked_spec_generated,
 bignum_montredc_unchecked_spec_generated,
 bignum_mul_unchecked_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 bignum_optsub_unchecked_spec_generated,
 rsa_vg_precompute_spec,
 word_recip_spec_generated] -/
#guard_msgs in
#print axioms rsa2048_key_pair_from_pkcs8_spec

/-- info: rind.x86_64.witness.sha3Digest witnesses rind.x86_64.sha3_family_digest; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness sha3_family_digest using witness.sha3Digest

/-- info: 'rind.x86_64.sha3_family_digest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms sha3_family_digest

/-- info: rind.x86_64.witness.sha3Context witnesses rind.x86_64.sha3_family_context; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness sha3_family_context using witness.sha3Context

/-- info: 'rind.x86_64.sha3_family_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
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

/-- info: 'rind.x86_64.sponge_absorb_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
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

/-- info: 'rind.x86_64.squeezing_squeeze_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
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
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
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
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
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
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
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
   (((∃ hw, symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
       low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none)] -/
#guard_msgs in
#check_witness kek_new_spec using witness.kekNew

/-- info: 'rind.x86_64.kek_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kek_new_spec

/-- info: rind.x86_64.witness.kekWrap witnesses rind.x86_64.kek_wrap_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
       low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none)] -/
#guard_msgs in
#check_witness kek_wrap_spec using witness.kekWrap
#bv_axioms kek_wrap_spec

/-- info: rind.x86_64.witness.kekUnwrap witnesses rind.x86_64.kek_unwrap_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
       low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none),
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness kek_unwrap_spec using witness.kekUnwrap
#bv_axioms kek_unwrap_spec ct_compare_16_generated ct_compare_bytes_generated

/-- info: rind.x86_64.witness.kekWrapPadded witnesses rind.x86_64.kek_wrap_padded_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
       low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none)] -/
#guard_msgs in
#check_witness kek_wrap_padded_spec using witness.kekWrapPadded
#bv_axioms kek_wrap_padded_spec

/-- info: rind.x86_64.witness.kekUnwrapPadded witnesses rind.x86_64.kek_unwrap_padded_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
       low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none),
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness kek_unwrap_padded_spec using witness.kekUnwrapPadded
#bv_axioms kek_unwrap_padded_spec ct_compare_16_generated ct_compare_bytes_generated

/-- info: rind.x86_64.witness.kekWrapKey witnesses rind.x86_64.kek_wrap_key_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
       low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none)] -/
#guard_msgs in
#check_witness kek_wrap_key_spec using witness.kekWrapKey
#bv_axioms kek_wrap_key_spec

/-- info: rind.x86_64.witness.kekUnwrapKey witnesses rind.x86_64.kek_unwrap_key_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
       low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none),
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness kek_unwrap_key_spec using witness.kekUnwrapKey
#bv_axioms kek_unwrap_key_spec ct_compare_16_generated ct_compare_bytes_generated

/-- info: rind.x86_64.witness.aesModeNew witnesses rind.x86_64.expand_key_mode_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
       low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none)] -/
#guard_msgs in
#check_witness expand_key_mode_spec using witness.aesModeNew
#bv_axioms expand_key_mode_spec

/-- info: rind.x86_64.witness.aesModeDecNew witnesses rind.x86_64.dec_key_new_mode_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
       low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none)] -/
#guard_msgs in
#check_witness dec_key_new_mode_spec using witness.aesModeDecNew
#bv_axioms dec_key_new_mode_spec

/-- info: rind.x86_64.witness.aesCtr witnesses rind.x86_64.aes_ctr_apply_spec; outside facts: [] -/
#guard_msgs in
#check_witness aes_ctr_apply_spec using witness.aesCtr
#bv_axioms aes_ctr_apply_spec aes_hw_ctr32_encrypt_blocks_generated vg_aes_ctr_vaes_spec

/-- info: rind.x86_64.witness.aesCbcEncrypt witnesses rind.x86_64.aes_cbc_encrypt_spec; outside facts: [] -/
#guard_msgs in
#check_witness aes_cbc_encrypt_spec using witness.aesCbcEncrypt
#bv_axioms aes_cbc_encrypt_spec hw_encrypt_generated

/-- info: rind.x86_64.witness.aesCbcDecrypt witnesses rind.x86_64.aes_cbc_decrypt_spec; outside facts: [] -/
#guard_msgs in
#check_witness aes_cbc_decrypt_spec using witness.aesCbcDecrypt
#bv_axioms aes_cbc_decrypt_spec hw_decrypt_generated vaes_cbc_decrypt_ffi

/-- info: rind.x86_64.witness.aesCtrNew witnesses rind.x86_64.aes_ctr_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
       low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none)] -/
#guard_msgs in
#check_witness aes_ctr_new_spec using witness.aesCtrNew
#bv_axioms aes_ctr_new_spec

/-- info: rind.x86_64.witness.aesCtrApi witnesses rind.x86_64.aes_ctr_apply_keystream_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
       low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none)] -/
#guard_msgs in
#check_witness aes_ctr_apply_keystream_spec using witness.aesCtrApi
#bv_axioms aes_ctr_apply_keystream_spec aes_hw_ctr32_encrypt_blocks_generated vg_aes_ctr_vaes_spec

/-- info: 'rind.x86_64.vg_aes_ctr_vaes_ct' depends on axioms: [propext, Classical.choice, Quot.sound, vg_aes_ctr_vaes_ct] -/
#guard_msgs in
#print axioms vg_aes_ctr_vaes_ct

/-- info: rind.x86_64.witness.aesCbcNew witnesses rind.x86_64.aes_cbc_encrypting_key_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
       low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none)] -/
#guard_msgs in
#check_witness aes_cbc_encrypting_key_new_spec using witness.aesCbcNew
#bv_axioms aes_cbc_encrypting_key_new_spec

/-- info: rind.x86_64.witness.aesCbcDecNew witnesses rind.x86_64.aes_cbc_decrypting_key_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
       low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none)] -/
#guard_msgs in
#check_witness aes_cbc_decrypting_key_new_spec using witness.aesCbcDecNew
#bv_axioms aes_cbc_decrypting_key_new_spec

/-- info: rind.x86_64.witness.aesCbcEncryptBlocks witnesses rind.x86_64.aes_cbc_encrypt_blocks_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
       low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none)] -/
#guard_msgs in
#check_witness aes_cbc_encrypt_blocks_spec using witness.aesCbcEncryptBlocks
#bv_axioms aes_cbc_encrypt_blocks_spec hw_encrypt_generated

/-- info: rind.x86_64.witness.aesCbcDecryptBlocks witnesses rind.x86_64.aes_cbc_decrypt_blocks_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
       low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none)] -/
#guard_msgs in
#check_witness aes_cbc_decrypt_blocks_spec using witness.aesCbcDecryptBlocks
#bv_axioms aes_cbc_decrypt_blocks_spec hw_decrypt_generated vaes_cbc_decrypt_ffi

/-- info: rind.x86_64.witness.aesCbcEncryptVec witnesses rind.x86_64.aes_cbc_encrypt_vec_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
       low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none)] -/
#guard_msgs in
#check_witness aes_cbc_encrypt_vec_spec using witness.aesCbcEncryptVec
#bv_axioms aes_cbc_encrypt_vec_spec hw_encrypt_generated

/-- info: rind.x86_64.witness.aesCbcDecryptApi witnesses rind.x86_64.aes_cbc_decrypting_key_decrypt_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
       low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none)] -/
#guard_msgs in
#check_witness aes_cbc_decrypting_key_decrypt_spec using witness.aesCbcDecryptApi
#bv_axioms aes_cbc_decrypting_key_decrypt_spec hw_decrypt_generated vaes_cbc_decrypt_ffi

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

/-- info: rind.x86_64.witness.assembly.tabulated witnesses rind.x86_64.P256Base.tabulated; outside facts: [] -/
#guard_msgs in
#check_witness P256Base.tabulated using witness.assembly.tabulated

/-- info: 'rind.x86_64.P256Base.tabulated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms P256Base.tabulated

/-- info: rind.x86_64.witness.p256FirstRow witnesses rind.x86_64.P256Base.first_row; outside facts: [] -/
#guard_msgs in
#check_witness P256Base.first_row using witness.p256FirstRow

/-- info: 'rind.x86_64.P256Base.first_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms P256Base.first_row

/-- info: rind.x86_64.witness.p256JacBase witnesses rind.x86_64.P256Base.jac_base_multiply_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness P256Base.jac_base_multiply_spec using witness.p256JacBase

/-- info: 'rind.x86_64.P256Base.jac_base_multiply_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 affine_spec_generated,
 affinex_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated] -/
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
 affine_spec_generated,
 affinex_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated] -/
#guard_msgs in
#print axioms P256Base.base_multiply_spec

/-- info: 'rind.x86_64.vg_ecdh_p256_ifma_ct' depends on axioms: [propext, Classical.choice, Quot.sound, vg_ecdh_p256_ifma_ct] -/
#guard_msgs in
#print axioms vg_ecdh_p256_ifma_ct

/-- info: rind.x86_64.witness.assembly.d4_constant_time witnesses rind.x86_64.MlKemCompress.d4_constant_time; outside facts: [] -/
#guard_msgs in
#check_witness MlKemCompress.d4_constant_time using witness.assembly.d4_constant_time

/-- info: 'rind.x86_64.MlKemCompress.d4_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCompress.d4_constant_time

/-- info: rind.x86_64.witness.assembly.d5_constant_time witnesses rind.x86_64.MlKemCompress.d5_constant_time; outside facts: [] -/
#guard_msgs in
#check_witness MlKemCompress.d5_constant_time using witness.assembly.d5_constant_time

/-- info: 'rind.x86_64.MlKemCompress.d5_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCompress.d5_constant_time

/-- info: rind.x86_64.witness.assembly.d10_constant_time witnesses rind.x86_64.MlKemCompress.d10_constant_time; outside facts: [] -/
#guard_msgs in
#check_witness MlKemCompress.d10_constant_time using witness.assembly.d10_constant_time

/-- info: 'rind.x86_64.MlKemCompress.d10_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCompress.d10_constant_time

/-- info: rind.x86_64.witness.assembly.d11_constant_time witnesses rind.x86_64.MlKemCompress.d11_constant_time; outside facts: [] -/
#guard_msgs in
#check_witness MlKemCompress.d11_constant_time using witness.assembly.d11_constant_time

/-- info: 'rind.x86_64.MlKemCompress.d11_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemCompress.d11_constant_time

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

/-- info: rind.x86_64.witness.mlKemAvx2.portableNtt witnesses rind.x86_64.MlKemPortable.mlkem_ntt_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemPortable.mlkem_ntt_spec using witness.mlKemAvx2.portableNtt

/-- info: 'rind.x86_64.MlKemPortable.mlkem_ntt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemPortable.mlkem_ntt_spec

/-- info: rind.x86_64.witness.mlKemAvx2.portableIntt witnesses rind.x86_64.MlKemPortable.mlkem_intt_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemPortable.mlkem_intt_spec using witness.mlKemAvx2.portableIntt

/-- info: 'rind.x86_64.MlKemPortable.mlkem_intt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemPortable.mlkem_intt_spec

/-- info: rind.x86_64.witness.mlKemAvx2.portableCache witnesses rind.x86_64.MlKemPortable.mlkem_mulcache_compute_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemPortable.mlkem_mulcache_compute_spec using witness.mlKemAvx2.portableCache

/-- info: 'rind.x86_64.MlKemPortable.mlkem_mulcache_compute_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemPortable.mlkem_mulcache_compute_spec

/-- info: rind.x86_64.witness.mlKemAvx2.portableBase2 witnesses rind.x86_64.MlKemPortable.mlkem_basemul_k2_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemPortable.mlkem_basemul_k2_spec using witness.mlKemAvx2.portableBase2

/-- info: 'rind.x86_64.MlKemPortable.mlkem_basemul_k2_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemPortable.mlkem_basemul_k2_spec

/-- info: rind.x86_64.witness.mlKemAvx2.portableBase3 witnesses rind.x86_64.MlKemPortable.mlkem_basemul_k3_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemPortable.mlkem_basemul_k3_spec using witness.mlKemAvx2.portableBase3

/-- info: 'rind.x86_64.MlKemPortable.mlkem_basemul_k3_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemPortable.mlkem_basemul_k3_spec

/-- info: rind.x86_64.witness.mlKemAvx2.portableBase4 witnesses rind.x86_64.MlKemPortable.mlkem_basemul_k4_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemPortable.mlkem_basemul_k4_spec using witness.mlKemAvx2.portableBase4

/-- info: 'rind.x86_64.MlKemPortable.mlkem_basemul_k4_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemPortable.mlkem_basemul_k4_spec

/-- info: rind.x86_64.witness.mlKemAvx2.portableBytes witnesses rind.x86_64.MlKemPortable.mlkem_tobytes_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemPortable.mlkem_tobytes_spec using witness.mlKemAvx2.portableBytes

/-- info: 'rind.x86_64.MlKemPortable.mlkem_tobytes_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemPortable.mlkem_tobytes_spec

/-- info: rind.x86_64.witness.mlKemAvx2.portableReject witnesses rind.x86_64.MlKemPortable.mlkem_rej_uniform_vartime_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemPortable.mlkem_rej_uniform_vartime_spec using witness.mlKemAvx2.portableReject

/-- info: 'rind.x86_64.MlKemPortable.mlkem_rej_uniform_vartime_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemPortable.mlkem_rej_uniform_vartime_spec

/-- info: rind.x86_64.witness.mlkemFromBytes witnesses rind.x86_64.MlKemGeneric.mlkem_frombytes_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemGeneric.mlkem_frombytes_spec using witness.mlkemFromBytes

/-- info: 'rind.x86_64.MlKemGeneric.mlkem_frombytes_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemGeneric.mlkem_frombytes_spec

/-- info: rind.x86_64.witness.mlKemAvx2.reject witnesses rind.x86_64.MlKemRoutines.mlkem_rej_uniform_vartime_spec; outside facts: [∃
   t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_rej_uniform_vartime_spec using witness.mlKemAvx2.reject

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_rej_uniform_vartime_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_rej_uniform_vartime_unchecked_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_rej_uniform_vartime_spec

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
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemCbd.sample_poly_cbd_spec

/-- info: rind.x86_64.witness.mlKemAvx2.qData witnesses rind.x86_64.MlKemRoutines.q_data_eq; outside facts: [] -/
#guard_msgs in
#check_witness MlKemRoutines.q_data_eq using witness.mlKemAvx2.qData

/-- info: 'rind.x86_64.MlKemRoutines.q_data_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemRoutines.q_data_eq

/-- info: rind.x86_64.witness.assembly.mlkem_ntt_ct witnesses rind.x86_64.s2n.mlkem_ntt_ct; outside facts: [] -/
#guard_msgs in
#check_witness s2n.mlkem_ntt_ct using witness.assembly.mlkem_ntt_ct

/-- info: 'rind.x86_64.s2n.mlkem_ntt_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s2n.mlkem_ntt_ct

/-- info: rind.x86_64.witness.assembly.mlkem_intt_ct witnesses rind.x86_64.s2n.mlkem_intt_ct; outside facts: [] -/
#guard_msgs in
#check_witness s2n.mlkem_intt_ct using witness.assembly.mlkem_intt_ct

/-- info: 'rind.x86_64.s2n.mlkem_intt_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s2n.mlkem_intt_ct

/-- info: rind.x86_64.witness.assembly.mlkem_basemul_k2_ct witnesses rind.x86_64.s2n.mlkem_basemul_k2_ct; outside facts: [] -/
#guard_msgs in
#check_witness s2n.mlkem_basemul_k2_ct using witness.assembly.mlkem_basemul_k2_ct

/-- info: 'rind.x86_64.s2n.mlkem_basemul_k2_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s2n.mlkem_basemul_k2_ct

/-- info: rind.x86_64.witness.assembly.mlkem_basemul_k3_ct witnesses rind.x86_64.s2n.mlkem_basemul_k3_ct; outside facts: [] -/
#guard_msgs in
#check_witness s2n.mlkem_basemul_k3_ct using witness.assembly.mlkem_basemul_k3_ct

/-- info: 'rind.x86_64.s2n.mlkem_basemul_k3_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s2n.mlkem_basemul_k3_ct

/-- info: rind.x86_64.witness.assembly.mlkem_basemul_k4_ct witnesses rind.x86_64.s2n.mlkem_basemul_k4_ct; outside facts: [] -/
#guard_msgs in
#check_witness s2n.mlkem_basemul_k4_ct using witness.assembly.mlkem_basemul_k4_ct

/-- info: 'rind.x86_64.s2n.mlkem_basemul_k4_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s2n.mlkem_basemul_k4_ct

/-- info: rind.x86_64.witness.assembly.mlkem_mulcache_compute_ct witnesses rind.x86_64.s2n.mlkem_mulcache_compute_ct; outside facts: [] -/
#guard_msgs in
#check_witness s2n.mlkem_mulcache_compute_ct using witness.assembly.mlkem_mulcache_compute_ct

/-- info: 'rind.x86_64.s2n.mlkem_mulcache_compute_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s2n.mlkem_mulcache_compute_ct

/-- info: rind.x86_64.witness.assembly.mlkem_tomont_ct witnesses rind.x86_64.s2n.mlkem_tomont_ct; outside facts: [] -/
#guard_msgs in
#check_witness s2n.mlkem_tomont_ct using witness.assembly.mlkem_tomont_ct

/-- info: 'rind.x86_64.s2n.mlkem_tomont_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s2n.mlkem_tomont_ct

/-- info: rind.x86_64.witness.assembly.mlkem_frombytes_ct witnesses rind.x86_64.s2n.mlkem_frombytes_ct; outside facts: [] -/
#guard_msgs in
#check_witness s2n.mlkem_frombytes_ct using witness.assembly.mlkem_frombytes_ct

/-- info: 'rind.x86_64.s2n.mlkem_frombytes_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s2n.mlkem_frombytes_ct

/-- info: rind.x86_64.witness.assembly.mlkem_tobytes_ct witnesses rind.x86_64.s2n.mlkem_tobytes_ct; outside facts: [] -/
#guard_msgs in
#check_witness s2n.mlkem_tobytes_ct using witness.assembly.mlkem_tobytes_ct

/-- info: 'rind.x86_64.s2n.mlkem_tobytes_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s2n.mlkem_tobytes_ct

/-- info: rind.x86_64.witness.assembly.mlkem_unpack_ct witnesses rind.x86_64.s2n.mlkem_unpack_ct; outside facts: [] -/
#guard_msgs in
#check_witness s2n.mlkem_unpack_ct using witness.assembly.mlkem_unpack_ct

/-- info: 'rind.x86_64.s2n.mlkem_unpack_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s2n.mlkem_unpack_ct

/-- info: rind.x86_64.witness.assembly.sha3_keccak4_f1600_alt_ct witnesses rind.x86_64.s2n.sha3_keccak4_f1600_alt_ct; outside facts: [] -/
#guard_msgs in
#check_witness s2n.sha3_keccak4_f1600_alt_ct using witness.assembly.sha3_keccak4_f1600_alt_ct

/-- info: 'rind.x86_64.s2n.sha3_keccak4_f1600_alt_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s2n.sha3_keccak4_f1600_alt_ct

/-- info: rind.x86_64.witness.assembly.sha3_keccak_f1600_ct witnesses rind.x86_64.s2n.sha3_keccak_f1600_ct; outside facts: [] -/
#guard_msgs in
#check_witness s2n.sha3_keccak_f1600_ct using witness.assembly.sha3_keccak_f1600_ct

/-- info: 'rind.x86_64.s2n.sha3_keccak_f1600_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s2n.sha3_keccak_f1600_ct

/-- info: rind.x86_64.witness.mlKemAvx2.ntt witnesses rind.x86_64.MlKemRoutines.mlkem_ntt_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_ntt_spec using witness.mlKemAvx2.ntt

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_ntt_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_ntt_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_ntt_spec

/-- info: rind.x86_64.witness.mlKemAvx2.intt witnesses rind.x86_64.MlKemRoutines.mlkem_intt_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_intt_spec using witness.mlKemAvx2.intt

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_intt_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_intt_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_intt_spec

/-- info: rind.x86_64.witness.mlKemAvx2.mulcacheCompute witnesses rind.x86_64.MlKemRoutines.mlkem_mulcache_compute_spec; outside facts: [∃
   t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_mulcache_compute_spec using witness.mlKemAvx2.mulcacheCompute

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_mulcache_compute_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_mulcache_compute_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_mulcache_compute_spec

/-- info: rind.x86_64.witness.mlKemAvx2.basemulK3 witnesses rind.x86_64.MlKemRoutines.mlkem_basemul_k3_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_basemul_k3_spec using witness.mlKemAvx2.basemulK3

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_basemul_k3_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_basemul_k3_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_basemul_k3_spec

/-- info: rind.x86_64.witness.mlKemAvx2.reduce witnesses rind.x86_64.MlKemRoutines.mlkem_reduce_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_reduce_spec using witness.mlKemAvx2.reduce

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_reduce_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_reduce_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_reduce_spec

/-- info: rind.x86_64.witness.mlKemAvx2.unpack witnesses rind.x86_64.MlKemRoutines.mlkem_unpack_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_unpack_spec using witness.mlKemAvx2.unpack

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_unpack_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_unpack_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_unpack_spec

/-- info: rind.x86_64.witness.mlKemAvx2.frombytes witnesses rind.x86_64.MlKemRoutines.mlkem_frombytes_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_frombytes_spec using witness.mlKemAvx2.frombytes

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_frombytes_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_frombytes_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_frombytes_spec

/-- info: rind.x86_64.witness.mlKemAvx2.tobytes witnesses rind.x86_64.MlKemRoutines.mlkem_tobytes_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_tobytes_spec using witness.mlKemAvx2.tobytes

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_tobytes_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_tobytes_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_tobytes_spec

/-- info: rind.x86_64.witness.mlKemAvx2.compressD10 witnesses rind.x86_64.MlKemRoutines.mlkem_compress_d10_spec; outside facts: [∃
   t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_compress_d10_spec using witness.mlKemAvx2.compressD10

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_compress_d10_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_compress_d10_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_compress_d10_spec

/-- info: rind.x86_64.witness.mlKemAvx2.compressD4 witnesses rind.x86_64.MlKemRoutines.mlkem_compress_d4_spec; outside facts: [∃
   t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_compress_d4_spec using witness.mlKemAvx2.compressD4

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_compress_d4_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_compress_d4_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_compress_d4_spec

/-- info: rind.x86_64.witness.mlKemAvx2.tomont witnesses rind.x86_64.MlKemRoutines.mlkem_tomont_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlKemRoutines.mlkem_tomont_spec using witness.mlKemAvx2.tomont

/-- info: 'rind.x86_64.MlKemRoutines.mlkem_tomont_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_tomont_generated] -/
#guard_msgs in
#print axioms MlKemRoutines.mlkem_tomont_spec

/-- info: rind.x86_64.witness.kem.decrypt witnesses rind.x86_64.MlKemPke.kpke_decrypt_fips; outside facts: [∃ o,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness MlKemPke.kpke_decrypt_fips using witness.kem.decrypt

/-- info: 'rind.x86_64.MlKemPke.kpke_decrypt_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_frombytes_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated] -/
#guard_msgs in
#print axioms MlKemPke.kpke_decrypt_fips

/-- info: rind.x86_64.witness.kem.encrypt witnesses rind.x86_64.MlKemEncrypt.kpke_encrypt_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t,
         low.x86_64.cpu.HaveAvx512Vl.check =
           Aeneas.Std.Result.ok
             t]; additional axioms: [rind.x86_64.mlkem_frombytes_generated,
 rind.x86_64.mlkem_rej_uniform_vartime_unchecked_generated,
 rind.x86_64.mlkem_unpack_generated] -/
#guard_msgs in
#check_witness MlKemEncrypt.kpke_encrypt_fips using witness.kem.encrypt with [
  rind.x86_64.mlkem_frombytes_generated, rind.x86_64.mlkem_rej_uniform_vartime_unchecked_generated,
  rind.x86_64.mlkem_unpack_generated]

/-- info: 'rind.x86_64.MlKemEncrypt.kpke_encrypt_fips' depends on axioms: [propext,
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
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemEncrypt.kpke_encrypt_fips

/-- info: rind.x86_64.witness.kem.decoded witnesses rind.x86_64.MlKemSample.decoded_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemSample.decoded_new_spec using witness.kem.decoded

/-- info: 'rind.x86_64.MlKemSample.decoded_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_frombytes_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemSample.decoded_new_spec

/-- info: rind.x86_64.witness.kem.kpke witnesses rind.x86_64.MlKemKeygen.kpke_keygen_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemKeygen.kpke_keygen_fips using witness.kem.kpke

/-- info: 'rind.x86_64.MlKemKeygen.kpke_keygen_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_tobytes_generated,
 mlkem_tomont_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemKeygen.kpke_keygen_fips

/-- info: rind.x86_64.witness.kem.encapsRind witnesses rind.x86_64.MlKemKem.encaps_rind_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t,
         low.x86_64.cpu.HaveAvx512Vl.check =
           Aeneas.Std.Result.ok
             t]; additional axioms: [rind.x86_64.mlkem_frombytes_generated,
 rind.x86_64.mlkem_rej_uniform_vartime_unchecked_generated,
 rind.x86_64.mlkem_unpack_generated] -/
#guard_msgs in
#check_witness MlKemKem.encaps_rind_fips using witness.kem.encapsRind with [
  rind.x86_64.mlkem_frombytes_generated, rind.x86_64.mlkem_rej_uniform_vartime_unchecked_generated,
  rind.x86_64.mlkem_unpack_generated]

/-- info: 'rind.x86_64.MlKemKem.encaps_rind_fips' depends on axioms: [propext,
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
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemKem.encaps_rind_fips

/-- info: rind.x86_64.witness.kem.decapsRind witnesses rind.x86_64.MlKemKem.decaps_rind_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t,
         low.x86_64.cpu.HaveAvx512Vl.check =
           Aeneas.Std.Result.ok
             t]; additional axioms: [rind.x86_64.mlkem_rej_uniform_vartime_unchecked_generated,
 rind.x86_64.mlkem_unpack_generated] -/
#guard_msgs in
#check_witness MlKemKem.decaps_rind_fips using witness.kem.decapsRind with [
  rind.x86_64.mlkem_rej_uniform_vartime_unchecked_generated, rind.x86_64.mlkem_unpack_generated]

/-- info: 'rind.x86_64.MlKemKem.decaps_rind_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_frombytes_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemKem.decaps_rind_fips

/-- info: rind.x86_64.witness.kem.decaps witnesses rind.x86_64.MlKemKem.decaps_mitigated_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t,
         low.x86_64.cpu.HaveAvx512Vl.check =
           Aeneas.Std.Result.ok
             t]; additional axioms: [rind.x86_64.mlkem_rej_uniform_vartime_unchecked_generated,
 rind.x86_64.mlkem_unpack_generated] -/
#guard_msgs in
#check_witness MlKemKem.decaps_mitigated_fips using witness.kem.decaps with [
  rind.x86_64.mlkem_rej_uniform_vartime_unchecked_generated, rind.x86_64.mlkem_unpack_generated]

/-- info: 'rind.x86_64.MlKemKem.decaps_mitigated_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_frombytes_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemKem.decaps_mitigated_fips

/-- info: rind.x86_64.witness.kem.encap witnesses rind.x86_64.MlKemKem.encaps_mitigated_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemKem.encaps_mitigated_fips using witness.kem.encap

/-- info: 'rind.x86_64.MlKemKem.encaps_mitigated_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_frombytes_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_encaps_spec] -/
#guard_msgs in
#print axioms MlKemKem.encaps_mitigated_fips

/-- info: rind.x86_64.witness.kem.parse witnesses rind.x86_64.MlKemKem.parse_mitigated_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemKem.parse_mitigated_fips using witness.kem.parse

/-- info: 'rind.x86_64.MlKemKem.parse_mitigated_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_frombytes_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_tobytes_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_check_ek_spec] -/
#guard_msgs in
#print axioms MlKemKem.parse_mitigated_fips

/-- info: rind.x86_64.witness.kem.load witnesses rind.x86_64.MlKemDecapKey.from_bytes_mitigated_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemDecapKey.from_bytes_mitigated_fips using witness.kem.load

/-- info: 'rind.x86_64.MlKemDecapKey.from_bytes_mitigated_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_frombytes_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemDecapKey.from_bytes_mitigated_fips

/-- info: rind.x86_64.witness.kem.parseDk witnesses rind.x86_64.MlKemDecapKey.parse_mitigated_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemDecapKey.parse_mitigated_fips using witness.kem.parseDk

/-- info: 'rind.x86_64.MlKemDecapKey.parse_mitigated_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mlkem_frombytes_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_tobytes_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemDecapKey.parse_mitigated_fips

/-- info: rind.x86_64.witness.kem.keygen witnesses rind.x86_64.MlKemDecapKey.keygen_mitigated_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemDecapKey.keygen_mitigated_fips using witness.kem.keygen

/-- info: 'rind.x86_64.MlKemDecapKey.keygen_mitigated_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_frombytes_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_tobytes_generated,
 mlkem_tomont_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_keygen_spec] -/
#guard_msgs in
#print axioms MlKemDecapKey.keygen_mitigated_fips

/-- info: rind.x86_64.witness.kem.undecoded witnesses rind.x86_64.MlKemDecapKey.decaps_undecoded_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemDecapKey.decaps_undecoded_fips using witness.kem.undecoded

/-- info: 'rind.x86_64.MlKemDecapKey.decaps_undecoded_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_frombytes_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_decaps_spec] -/
#guard_msgs in
#print axioms MlKemDecapKey.decaps_undecoded_fips

/-- info: rind.x86_64.witness.kem.parsed witnesses rind.x86_64.MlKemDecapKey.decaps_parsed_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemDecapKey.decaps_parsed_fips using witness.kem.parsed

/-- info: 'rind.x86_64.MlKemDecapKey.decaps_parsed_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_frombytes_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_decaps_spec] -/
#guard_msgs in
#print axioms MlKemDecapKey.decaps_parsed_fips

/-- info: rind.x86_64.witness.kem.encode witnesses rind.x86_64.MlKemDecapKey.encode_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlKemDecapKey.encode_spec using witness.kem.encode

/-- info: 'rind.x86_64.MlKemDecapKey.encode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlKemDecapKey.encode_spec

/-- info: rind.x86_64.witness.kem.fromSeed witnesses rind.x86_64.MlKemApi.from_seed_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemApi.from_seed_fips using witness.kem.fromSeed

/-- info: 'rind.x86_64.MlKemApi.from_seed_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_frombytes_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_tobytes_generated,
 mlkem_tomont_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_keygen_spec] -/
#guard_msgs in
#print axioms MlKemApi.from_seed_fips

/-- info: rind.x86_64.witness.kem.generate witnesses rind.x86_64.MlKemApi.generate_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 64#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlKemApi.generate_fips using witness.kem.generate

/-- info: 'rind.x86_64.MlKemApi.generate_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_frombytes_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_tobytes_generated,
 mlkem_tomont_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_keygen_spec] -/
#guard_msgs in
#print axioms MlKemApi.generate_fips

/-- info: rind.x86_64.witness.kem.decapsulate witnesses rind.x86_64.MlKemApi.decapsulate_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemApi.decapsulate_fips using witness.kem.decapsulate

/-- info: 'rind.x86_64.MlKemApi.decapsulate_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_frombytes_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_decaps_spec] -/
#guard_msgs in
#print axioms MlKemApi.decapsulate_fips

/-- info: rind.x86_64.witness.kem.newKey witnesses rind.x86_64.MlKemApi.new_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemApi.new_fips using witness.kem.newKey

/-- info: 'rind.x86_64.MlKemApi.new_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mlkem_frombytes_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_tobytes_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemApi.new_fips

/-- info: rind.x86_64.witness.kem.newKey witnesses rind.x86_64.MlKemApi.encapsulation_key_new_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemApi.encapsulation_key_new_fips using witness.kem.newKey

/-- info: 'rind.x86_64.MlKemApi.encapsulation_key_new_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_frombytes_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_tobytes_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_check_ek_spec] -/
#guard_msgs in
#print axioms MlKemApi.encapsulation_key_new_fips

/-- info: rind.x86_64.witness.kem.encapsulate witnesses rind.x86_64.MlKemApi.encapsulate_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlKemApi.encapsulate_fips using witness.kem.encapsulate

/-- info: 'rind.x86_64.MlKemApi.encapsulate_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_frombytes_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_encaps_spec] -/
#guard_msgs in
#print axioms MlKemApi.encapsulate_fips

/-- info: rind.x86_64.witness.kem.message witnesses rind.x86_64.MlKemApi.message_encapsulate_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlKemApi.message_encapsulate_fips using witness.kem.message

/-- info: 'rind.x86_64.MlKemApi.message_encapsulate_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_frombytes_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_encaps_spec] -/
#guard_msgs in
#print axioms MlKemApi.message_encapsulate_fips

/-- info: rind.x86_64.witness.mlKemAvx2.sample witnesses rind.x86_64.MlKemSample8x.sample_ntt_fips; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ t, low.x86_64.cpu.HaveAvx512ForMlKem.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlKemSample8x.sample_ntt_fips using witness.mlKemAvx2.sample

/-- info: 'rind.x86_64.MlKemSample8x.sample_ntt_fips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlKemSample8x.sample_ntt_fips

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
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated] -/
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
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated] -/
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
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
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
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 sha512_block_data_order_avx2_generated] -/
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
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 compress_avx_spec,
 p521_jadd_alt_spec_generated,
 p521_jadd_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms P521.Swu.hash_to_key

/-- info: rind.x86_64.witness.p521AffineOfJacobian witnesses rind.x86_64.P521.Swu.as_affine_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness P521.Swu.as_affine_spec using witness.p521AffineOfJacobian

/-- info: 'rind.x86_64.P521.Swu.as_affine_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_inv_p521_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated] -/
#guard_msgs in
#print axioms P521.Swu.as_affine_spec

/-- info: rind.x86_64.witness.p521Agree witnesses rind.x86_64.p521_agree; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p521_agree using witness.p521Agree

/-- info: 'rind.x86_64.p521_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jscalarmul_alt_spec_generated,
 p521_jscalarmul_spec_generated] -/
#guard_msgs in
#print axioms p521_agree

/-- info: rind.x86_64.witness.p521Secret witnesses rind.x86_64.p521_shared_secret; outside facts: [] -/
#guard_msgs in
#check_witness p521_shared_secret using witness.p521Secret

/-- info: 'rind.x86_64.p521_shared_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p521_shared_secret

/-- info: rind.x86_64.witness.p521Generate witnesses rind.x86_64.p521_generate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 ∀ (i : ℕ), ∃ p, mid.p521.PrivateKey.draw i (Aeneas.Std.Array.repeat 66#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness p521_generate using witness.p521Generate

/-- info: 'rind.x86_64.p521_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_generate

/-- info: rind.x86_64.witness.p521FromScalar witnesses rind.x86_64.p521_from_scalar; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p521_from_scalar using witness.p521FromScalar

/-- info: 'rind.x86_64.p521_from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_from_scalar

/-- info: rind.x86_64.witness.p521FromScalar witnesses rind.x86_64.p521_from_pkcs8; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p521_from_pkcs8 using witness.p521FromScalar

/-- info: 'rind.x86_64.p521_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_from_pkcs8

/-- info: rind.x86_64.witness.p521FromScalar witnesses rind.x86_64.p521_from_sec1; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p521_from_sec1 using witness.p521FromScalar

/-- info: 'rind.x86_64.p521_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_from_sec1

/-- info: rind.x86_64.witness.p521Public witnesses rind.x86_64.p521_public_key; outside facts: [] -/
#guard_msgs in
#check_witness p521_public_key using witness.p521Public

/-- info: 'rind.x86_64.p521_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p521_public_key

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
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated] -/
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
 bignum_add_p25519_spec_generated,
 bignum_invsqrt_p25519_alt_spec_generated,
 bignum_invsqrt_p25519_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated] -/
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
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 edwards25519_scalarmulbase_alt_spec_generated,
 edwards25519_scalarmulbase_spec_generated] -/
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
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated] -/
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
 bignum_mod_n25519_spec_generated,
 compress_avx_spec,
 sha512_block_data_order_avx2_generated] -/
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
 bignum_add_p25519_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p25519_spec_generated,
 bignum_sqr_p25519_alt_spec_generated,
 bignum_sqr_p25519_spec_generated,
 bignum_sub_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 sha512_block_data_order_avx2_generated] -/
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
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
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
 bignum_mod_n256_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated] -/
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
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 sha512_block_data_order_avx2_generated] -/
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
 bignum_mod_n384_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 compress_avx_spec,
 sha512_block_data_order_avx2_generated] -/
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
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 compress_avx_spec,
 p521_jadd_alt_spec_generated,
 p521_jadd_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 sha512_block_data_order_avx2_generated] -/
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
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_modadd_unchecked_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 compress_avx_spec,
 sha512_block_data_order_avx2_generated] -/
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

/-- info: 'rind.x86_64.XWing.combiner_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms XWing.combiner_spec

/-- info: rind.x86_64.witness.xwingExpand witnesses rind.x86_64.XWing.expand_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness XWing.expand_spec using witness.xwingExpand

/-- info: 'rind.x86_64.XWing.expand_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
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
 sha3_keccak_f1600_spec_generated,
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
 sha3_keccak_f1600_spec_generated,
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
 sha3_keccak_f1600_spec_generated,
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
 sha3_keccak_f1600_spec_generated,
 vg_x25519_exchange_spec] -/
#guard_msgs in
#print axioms XWing.xwing_decapsulate

/-- info: rind.x86_64.witness.xwingApi.generate witnesses rind.x86_64.XWingApi.keygen; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ o, low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok o,
 ∃ o, low.x86_64.mlkem768_vg.KeyPair.check = Aeneas.Std.Result.ok o,
 ∃ o, low.x86_64.mlkem768_vg.Encaps.check = Aeneas.Std.Result.ok o,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness XWingApi.keygen using witness.xwingApi.generate

/-- info: 'rind.x86_64.XWingApi.keygen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_alt_spec_generated,
 curve25519_x25519base_spec_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_frombytes_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_tobytes_generated,
 mlkem_tomont_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_keygen_spec,
 vg_x25519_base_spec] -/
#guard_msgs in
#print axioms XWingApi.keygen

/-- info: rind.x86_64.witness.xwingApi.encapsulate witnesses rind.x86_64.XWingApi.encapsulate; outside facts: [(∃ e,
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
 ∃ o, low.x86_64.mlkem768_vg.KeyPair.check = Aeneas.Std.Result.ok o,
 ∃ o, low.x86_64.mlkem768_vg.Encaps.check = Aeneas.Std.Result.ok o,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 64#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok
       p]; additional axioms: [rind.x86_64.mlkem_tomont_generated, rind.x86_64.vg_mlkem768_keygen_spec] -/
#guard_msgs in
#check_witness XWingApi.encapsulate using witness.xwingApi.encapsulate with [
  rind.x86_64.mlkem_tomont_generated, rind.x86_64.vg_mlkem768_keygen_spec]

/-- info: 'rind.x86_64.XWingApi.encapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx_ifma_x25519_spec,
 curve25519_x25519_alt_spec_generated,
 curve25519_x25519_spec_generated,
 curve25519_x25519base_alt_spec_generated,
 curve25519_x25519base_spec_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_frombytes_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_tobytes_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_check_ek_spec,
 vg_mlkem768_encaps_spec,
 vg_x25519_base_spec,
 vg_x25519_exchange_spec] -/
#guard_msgs in
#print axioms XWingApi.encapsulate

/-- info: rind.x86_64.witness.xwingApi.decapsulate witnesses rind.x86_64.XWingApi.decapsulate; outside facts: [(∃ e,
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
 ∃ o, low.x86_64.mlkem768_vg.KeyPair.check = Aeneas.Std.Result.ok o,
 ∃ o,
   low.x86_64.mlkem768_vg.Encaps.check =
     Aeneas.Std.Result.ok
       o]; additional axioms: [rind.x86_64.curve25519_x25519base_alt_spec_generated,
 rind.x86_64.curve25519_x25519base_spec_generated,
 rind.x86_64.mlkem_tobytes_generated,
 rind.x86_64.mlkem_tomont_generated,
 rind.x86_64.vg_mlkem768_keygen_spec,
 rind.x86_64.vg_x25519_base_spec] -/
#guard_msgs in
#check_witness XWingApi.decapsulate using witness.xwingApi.decapsulate with [
  rind.x86_64.curve25519_x25519base_alt_spec_generated, rind.x86_64.curve25519_x25519base_spec_generated,
  rind.x86_64.mlkem_tobytes_generated, rind.x86_64.mlkem_tomont_generated, rind.x86_64.vg_mlkem768_keygen_spec,
  rind.x86_64.vg_x25519_base_spec]

/-- info: 'rind.x86_64.XWingApi.decapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx_ifma_x25519_spec,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 curve25519_x25519_alt_spec_generated,
 curve25519_x25519_spec_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_frombytes_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_decaps_spec,
 vg_x25519_exchange_spec] -/
#guard_msgs in
#print axioms XWingApi.decapsulate

/-- info: rind.x86_64.witness.xwingApi.fromSeed witnesses rind.x86_64.XWingApi.from_seed; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ o, low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok o,
 ∃ o, low.x86_64.mlkem768_vg.KeyPair.check = Aeneas.Std.Result.ok o,
 ∃ o, low.x86_64.mlkem768_vg.Encaps.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness XWingApi.from_seed using witness.xwingApi.fromSeed

/-- info: 'rind.x86_64.XWingApi.from_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_alt_spec_generated,
 curve25519_x25519base_spec_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_frombytes_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_tobytes_generated,
 mlkem_tomont_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_keygen_spec,
 vg_x25519_base_spec] -/
#guard_msgs in
#print axioms XWingApi.from_seed

/-- info: rind.x86_64.witness.xwingApi.parse witnesses rind.x86_64.XWingApi.parse_encapsulation_key; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ o, low.x86_64.mlkem768_vg.Encaps.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness XWingApi.parse_encapsulation_key using witness.xwingApi.parse

/-- info: 'rind.x86_64.XWingApi.parse_encapsulation_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_frombytes_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_tobytes_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_check_ek_spec] -/
#guard_msgs in
#print axioms XWingApi.parse_encapsulation_key

/-- info: rind.x86_64.witness.xwingApi.fromSeed witnesses rind.x86_64.XWingApi.from_seed_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ o, low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok o,
 ∃ o, low.x86_64.mlkem768_vg.KeyPair.check = Aeneas.Std.Result.ok o,
 ∃ o, low.x86_64.mlkem768_vg.Encaps.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness XWingApi.from_seed_panic_free using witness.xwingApi.fromSeed

/-- info: 'rind.x86_64.XWingApi.from_seed_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_x25519base_alt_spec_generated,
 curve25519_x25519base_spec_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_frombytes_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_tobytes_generated,
 mlkem_tomont_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_keygen_spec,
 vg_x25519_base_spec] -/
#guard_msgs in
#print axioms XWingApi.from_seed_panic_free

/-- info: rind.x86_64.witness.xwingApi.parse witnesses rind.x86_64.XWingApi.encapsulation_key_new_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ o, low.x86_64.mlkem768_vg.Encaps.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness XWingApi.encapsulation_key_new_panic_free using witness.xwingApi.parse

/-- info: 'rind.x86_64.XWingApi.encapsulation_key_new_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_frombytes_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_tobytes_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_check_ek_spec] -/
#guard_msgs in
#print axioms XWingApi.encapsulation_key_new_panic_free

/-- info: rind.x86_64.witness.xwingApi.decapsulate witnesses rind.x86_64.XWingApi.decapsulate_panic_free; outside facts: [(∃ e,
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
 ∃ o, low.x86_64.mlkem768_vg.KeyPair.check = Aeneas.Std.Result.ok o,
 ∃ o,
   low.x86_64.mlkem768_vg.Encaps.check =
     Aeneas.Std.Result.ok
       o]; additional axioms: [rind.x86_64.curve25519_x25519base_alt_spec_generated,
 rind.x86_64.curve25519_x25519base_spec_generated,
 rind.x86_64.mlkem_tobytes_generated,
 rind.x86_64.mlkem_tomont_generated,
 rind.x86_64.vg_mlkem768_keygen_spec,
 rind.x86_64.vg_x25519_base_spec] -/
#guard_msgs in
#check_witness XWingApi.decapsulate_panic_free using witness.xwingApi.decapsulate with [
  rind.x86_64.curve25519_x25519base_alt_spec_generated, rind.x86_64.curve25519_x25519base_spec_generated,
  rind.x86_64.mlkem_tobytes_generated, rind.x86_64.mlkem_tomont_generated, rind.x86_64.vg_mlkem768_keygen_spec,
  rind.x86_64.vg_x25519_base_spec]

/-- info: 'rind.x86_64.XWingApi.decapsulate_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx_ifma_x25519_spec,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 curve25519_x25519_alt_spec_generated,
 curve25519_x25519_spec_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_frombytes_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_decaps_spec,
 vg_x25519_exchange_spec] -/
#guard_msgs in
#print axioms XWingApi.decapsulate_panic_free

/-- info: rind.x86_64.witness.assembly.ntt_ct witnesses rind.x86_64.MlDsaCt.ntt_ct; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaCt.ntt_ct using witness.assembly.ntt_ct

/-- info: 'rind.x86_64.MlDsaCt.ntt_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaCt.ntt_ct

/-- info: rind.x86_64.witness.assembly.intt_ct witnesses rind.x86_64.MlDsaCt.intt_ct; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaCt.intt_ct using witness.assembly.intt_ct

/-- info: 'rind.x86_64.MlDsaCt.intt_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaCt.intt_ct

/-- info: rind.x86_64.witness.assembly.reduce_ct witnesses rind.x86_64.MlDsaCt.reduce_ct; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaCt.reduce_ct using witness.assembly.reduce_ct

/-- info: 'rind.x86_64.MlDsaCt.reduce_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaCt.reduce_ct

/-- info: rind.x86_64.witness.assembly.pointwise_ct witnesses rind.x86_64.MlDsaCt.pointwise_ct; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaCt.pointwise_ct using witness.assembly.pointwise_ct

/-- info: 'rind.x86_64.MlDsaCt.pointwise_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaCt.pointwise_ct

/-- info: rind.x86_64.witness.assembly.pointwise_acc_l4_ct witnesses rind.x86_64.MlDsaCt.pointwise_acc_l4_ct; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaCt.pointwise_acc_l4_ct using witness.assembly.pointwise_acc_l4_ct

/-- info: 'rind.x86_64.MlDsaCt.pointwise_acc_l4_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaCt.pointwise_acc_l4_ct

/-- info: rind.x86_64.witness.assembly.pointwise_acc_l5_ct witnesses rind.x86_64.MlDsaCt.pointwise_acc_l5_ct; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaCt.pointwise_acc_l5_ct using witness.assembly.pointwise_acc_l5_ct

/-- info: 'rind.x86_64.MlDsaCt.pointwise_acc_l5_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaCt.pointwise_acc_l5_ct

/-- info: rind.x86_64.witness.assembly.pointwise_acc_l7_ct witnesses rind.x86_64.MlDsaCt.pointwise_acc_l7_ct; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaCt.pointwise_acc_l7_ct using witness.assembly.pointwise_acc_l7_ct

/-- info: 'rind.x86_64.MlDsaCt.pointwise_acc_l7_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaCt.pointwise_acc_l7_ct

/-- info: rind.x86_64.witness.mlDsa.decompose32 witnesses rind.x86_64.MlDsaRoutines.decompose32_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlDsaRoutines.decompose32_spec using witness.mlDsa.decompose32

/-- info: 'rind.x86_64.MlDsaRoutines.decompose32_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_decompose_32_generated] -/
#guard_msgs in
#print axioms MlDsaRoutines.decompose32_spec

/-- info: rind.x86_64.witness.mlDsa.decompose88 witnesses rind.x86_64.MlDsaRoutines.decompose88_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlDsaRoutines.decompose88_spec using witness.mlDsa.decompose88

/-- info: 'rind.x86_64.MlDsaRoutines.decompose88_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_decompose_88_generated] -/
#guard_msgs in
#print axioms MlDsaRoutines.decompose88_spec

/-- info: rind.x86_64.witness.mlDsa.useHint32 witnesses rind.x86_64.MlDsaRoutines.useHint32_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlDsaRoutines.useHint32_spec using witness.mlDsa.useHint32

/-- info: 'rind.x86_64.MlDsaRoutines.useHint32_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_poly_use_hint_32_generated] -/
#guard_msgs in
#print axioms MlDsaRoutines.useHint32_spec

/-- info: rind.x86_64.witness.mlDsa.useHint88 witnesses rind.x86_64.MlDsaRoutines.useHint88_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlDsaRoutines.useHint88_spec using witness.mlDsa.useHint88

/-- info: 'rind.x86_64.MlDsaRoutines.useHint88_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_poly_use_hint_88_generated] -/
#guard_msgs in
#print axioms MlDsaRoutines.useHint88_spec

/-- info: rind.x86_64.witness.mlDsa.pointwiseAcc witnesses rind.x86_64.MlDsaRoutines.pointwiseAcc_spec; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness MlDsaRoutines.pointwiseAcc_spec using witness.mlDsa.pointwiseAcc

/-- info: 'rind.x86_64.MlDsaRoutines.pointwiseAcc_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated] -/
#guard_msgs in
#print axioms MlDsaRoutines.pointwiseAcc_spec

/-- info: rind.x86_64.witness.mlDsa.rejUniformTable witnesses rind.x86_64.MlDsaRoutines.rej_uniform_table_spec; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaRoutines.rej_uniform_table_spec using witness.mlDsa.rejUniformTable

/-- info: 'rind.x86_64.MlDsaRoutines.rej_uniform_table_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaRoutines.rej_uniform_table_spec

/-- info: rind.x86_64.witness.dsa.keygen44 witnesses rind.x86_64.MlDsaKeygen.keygen_44; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaKeygen.keygen_44 using witness.dsa.keygen44

/-- info: 'rind.x86_64.MlDsaKeygen.keygen_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeygen.keygen_44

/-- info: rind.x86_64.witness.dsa.keygen65 witnesses rind.x86_64.MlDsaKeygen.keygen_65; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaKeygen.keygen_65 using witness.dsa.keygen65

/-- info: 'rind.x86_64.MlDsaKeygen.keygen_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeygen.keygen_65

/-- info: rind.x86_64.witness.dsa.keygen87 witnesses rind.x86_64.MlDsaKeygen.keygen_87; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaKeygen.keygen_87 using witness.dsa.keygen87

/-- info: 'rind.x86_64.MlDsaKeygen.keygen_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeygen.keygen_87

/-- info: rind.x86_64.witness.dsa.seeded44 witnesses rind.x86_64.MlDsaKeyPair.from_seed_44; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaKeyPair.from_seed_44 using witness.dsa.seeded44

/-- info: 'rind.x86_64.MlDsaKeyPair.from_seed_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_44

/-- info: rind.x86_64.witness.dsa.seeded65 witnesses rind.x86_64.MlDsaKeyPair.from_seed_65; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaKeyPair.from_seed_65 using witness.dsa.seeded65

/-- info: 'rind.x86_64.MlDsaKeyPair.from_seed_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_65

/-- info: rind.x86_64.witness.dsa.seeded87 witnesses rind.x86_64.MlDsaKeyPair.from_seed_87; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaKeyPair.from_seed_87 using witness.dsa.seeded87

/-- info: 'rind.x86_64.MlDsaKeyPair.from_seed_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_87

/-- info: rind.x86_64.witness.dsa.generateExact44 witnesses rind.x86_64.MlDsaKeyPair.generate_44; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaKeyPair.generate_44 using witness.dsa.generateExact44

/-- info: 'rind.x86_64.MlDsaKeyPair.generate_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_44

/-- info: rind.x86_64.witness.dsa.generateExact65 witnesses rind.x86_64.MlDsaKeyPair.generate_65; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaKeyPair.generate_65 using witness.dsa.generateExact65

/-- info: 'rind.x86_64.MlDsaKeyPair.generate_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_65

/-- info: rind.x86_64.witness.dsa.generateExact87 witnesses rind.x86_64.MlDsaKeyPair.generate_87; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaKeyPair.generate_87 using witness.dsa.generateExact87

/-- info: 'rind.x86_64.MlDsaKeyPair.generate_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_87

/-- info: rind.x86_64.witness.dsa.fromSeed44 witnesses rind.x86_64.MlDsaKeyPair.from_seed_44_returns; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaKeyPair.from_seed_44_returns using witness.dsa.fromSeed44

/-- info: 'rind.x86_64.MlDsaKeyPair.from_seed_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_44_returns

/-- info: rind.x86_64.witness.dsa.fromSeed65 witnesses rind.x86_64.MlDsaKeyPair.from_seed_65_returns; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaKeyPair.from_seed_65_returns using witness.dsa.fromSeed65

/-- info: 'rind.x86_64.MlDsaKeyPair.from_seed_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_65_returns

/-- info: rind.x86_64.witness.dsa.fromSeed87 witnesses rind.x86_64.MlDsaKeyPair.from_seed_87_returns; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaKeyPair.from_seed_87_returns using witness.dsa.fromSeed87

/-- info: 'rind.x86_64.MlDsaKeyPair.from_seed_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.from_seed_87_returns

/-- info: rind.x86_64.witness.dsa.generate44 witnesses rind.x86_64.MlDsaKeyPair.generate_44_returns; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaKeyPair.generate_44_returns using witness.dsa.generate44

/-- info: 'rind.x86_64.MlDsaKeyPair.generate_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_44_returns

/-- info: rind.x86_64.witness.dsa.generate65 witnesses rind.x86_64.MlDsaKeyPair.generate_65_returns; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaKeyPair.generate_65_returns using witness.dsa.generate65

/-- info: 'rind.x86_64.MlDsaKeyPair.generate_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_65_returns

/-- info: rind.x86_64.witness.dsa.generate87 witnesses rind.x86_64.MlDsaKeyPair.generate_87_returns; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness MlDsaKeyPair.generate_87_returns using witness.dsa.generate87

/-- info: 'rind.x86_64.MlDsaKeyPair.generate_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mldsa_caddq_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaKeyPair.generate_87_returns

/-- info: rind.x86_64.witness.dsa.loadSecret44 witnesses rind.x86_64.MlDsaLoad.from_secret_key_44; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e,
   low.entry.Entry.new_secret =
     Aeneas.Std.Result.ok
       e]; additional axioms: [rind.x86_64.mldsa_rej_uniform_eta2_vartime_generated,
 rind.x86_64.mldsa_rej_uniform_eta4_vartime_generated] -/
#guard_msgs in
#check_witness MlDsaLoad.from_secret_key_44 using witness.dsa.loadSecret44 with [
  rind.x86_64.mldsa_rej_uniform_eta2_vartime_generated, rind.x86_64.mldsa_rej_uniform_eta4_vartime_generated]

/-- info: 'rind.x86_64.MlDsaLoad.from_secret_key_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_44

/-- info: rind.x86_64.witness.dsa.loadSecret65 witnesses rind.x86_64.MlDsaLoad.from_secret_key_65; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e,
   low.entry.Entry.new_secret =
     Aeneas.Std.Result.ok
       e]; additional axioms: [rind.x86_64.mldsa_rej_uniform_eta2_vartime_generated,
 rind.x86_64.mldsa_rej_uniform_eta4_vartime_generated] -/
#guard_msgs in
#check_witness MlDsaLoad.from_secret_key_65 using witness.dsa.loadSecret65 with [
  rind.x86_64.mldsa_rej_uniform_eta2_vartime_generated, rind.x86_64.mldsa_rej_uniform_eta4_vartime_generated]

/-- info: 'rind.x86_64.MlDsaLoad.from_secret_key_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_65

/-- info: rind.x86_64.witness.dsa.loadSecret87 witnesses rind.x86_64.MlDsaLoad.from_secret_key_87; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e,
   low.entry.Entry.new_secret =
     Aeneas.Std.Result.ok
       e]; additional axioms: [rind.x86_64.mldsa_rej_uniform_eta2_vartime_generated,
 rind.x86_64.mldsa_rej_uniform_eta4_vartime_generated] -/
#guard_msgs in
#check_witness MlDsaLoad.from_secret_key_87 using witness.dsa.loadSecret87 with [
  rind.x86_64.mldsa_rej_uniform_eta2_vartime_generated, rind.x86_64.mldsa_rej_uniform_eta4_vartime_generated]

/-- info: 'rind.x86_64.MlDsaLoad.from_secret_key_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_87

/-- info: rind.x86_64.witness.dsa.fromSecret44 witnesses rind.x86_64.MlDsaLoad.from_secret_key_44_returns; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaLoad.from_secret_key_44_returns using witness.dsa.fromSecret44

/-- info: 'rind.x86_64.MlDsaLoad.from_secret_key_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_44_returns

/-- info: rind.x86_64.witness.dsa.fromSecret65 witnesses rind.x86_64.MlDsaLoad.from_secret_key_65_returns; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaLoad.from_secret_key_65_returns using witness.dsa.fromSecret65

/-- info: 'rind.x86_64.MlDsaLoad.from_secret_key_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_65_returns

/-- info: rind.x86_64.witness.dsa.fromSecret87 witnesses rind.x86_64.MlDsaLoad.from_secret_key_87_returns; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaLoad.from_secret_key_87_returns using witness.dsa.fromSecret87

/-- info: 'rind.x86_64.MlDsaLoad.from_secret_key_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaLoad.from_secret_key_87_returns

/-- info: rind.x86_64.witness.dsa.loadsKey witnesses rind.x86_64.MlDsaLoad.keyGen_loads; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaLoad.keyGen_loads using witness.dsa.loadsKey

/-- info: 'rind.x86_64.MlDsaLoad.keyGen_loads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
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

/-- info: rind.x86_64.witness.dsa.wrongLength witnesses rind.x86_64.MlDsaStream.wrong_length; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness MlDsaStream.wrong_length using witness.dsa.wrongLength

/-- info: 'rind.x86_64.MlDsaStream.wrong_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaStream.wrong_length

/-- info: rind.x86_64.witness.dsa.streamSign witnesses rind.x86_64.MlDsaStream.sign_mu; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e,
   low.entry.Entry.new_secret =
     Aeneas.Std.Result.ok
       e]; additional axioms: [rind.x86_64.mldsa_caddq_generated,
 rind.x86_64.mldsa_intt_generated,
 rind.x86_64.mldsa_ntt_generated,
 rind.x86_64.mldsa_nttunpack_generated,
 rind.x86_64.mldsa_pointwise_acc_l4_generated,
 rind.x86_64.mldsa_pointwise_acc_l5_generated,
 rind.x86_64.mldsa_pointwise_acc_l7_generated,
 rind.x86_64.mldsa_reduce_generated,
 rind.x86_64.mldsa_rej_uniform_eta2_vartime_generated,
 rind.x86_64.mldsa_rej_uniform_eta4_vartime_generated,
 rind.x86_64.mldsa_rej_uniform_vartime_generated,
 rind.x86_64.sha3_keccak4_f1600_spec_generated] -/
#guard_msgs in
#check_witness MlDsaStream.sign_mu using witness.dsa.streamSign with [
  rind.x86_64.mldsa_caddq_generated, rind.x86_64.mldsa_intt_generated, rind.x86_64.mldsa_ntt_generated,
  rind.x86_64.mldsa_nttunpack_generated, rind.x86_64.mldsa_pointwise_acc_l4_generated,
  rind.x86_64.mldsa_pointwise_acc_l5_generated, rind.x86_64.mldsa_pointwise_acc_l7_generated,
  rind.x86_64.mldsa_reduce_generated, rind.x86_64.mldsa_rej_uniform_eta2_vartime_generated,
  rind.x86_64.mldsa_rej_uniform_eta4_vartime_generated, rind.x86_64.mldsa_rej_uniform_vartime_generated,
  rind.x86_64.sha3_keccak4_f1600_spec_generated]

/-- info: 'rind.x86_64.MlDsaStream.sign_mu' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaStream.sign_mu

/-- info: rind.x86_64.witness.dsa.streamVerify witnesses rind.x86_64.MlDsaStream.verify_mu; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaStream.verify_mu using witness.dsa.streamVerify

/-- info: 'rind.x86_64.MlDsaStream.verify_mu' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaStream.verify_mu

/-- info: rind.x86_64.witness.dsa.streamSignEq witnesses rind.x86_64.MlDsaStream.sign_eq; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e,
   low.entry.Entry.new_secret =
     Aeneas.Std.Result.ok
       e]; additional axioms: [rind.x86_64.mldsa_caddq_generated,
 rind.x86_64.mldsa_intt_generated,
 rind.x86_64.mldsa_ntt_generated,
 rind.x86_64.mldsa_nttunpack_generated,
 rind.x86_64.mldsa_pointwise_acc_l4_generated,
 rind.x86_64.mldsa_pointwise_acc_l5_generated,
 rind.x86_64.mldsa_pointwise_acc_l7_generated,
 rind.x86_64.mldsa_reduce_generated,
 rind.x86_64.mldsa_rej_uniform_eta2_vartime_generated,
 rind.x86_64.mldsa_rej_uniform_eta4_vartime_generated,
 rind.x86_64.mldsa_rej_uniform_vartime_generated,
 rind.x86_64.sha3_keccak4_f1600_spec_generated] -/
#guard_msgs in
#check_witness MlDsaStream.sign_eq using witness.dsa.streamSignEq with [
  rind.x86_64.mldsa_caddq_generated, rind.x86_64.mldsa_intt_generated, rind.x86_64.mldsa_ntt_generated,
  rind.x86_64.mldsa_nttunpack_generated, rind.x86_64.mldsa_pointwise_acc_l4_generated,
  rind.x86_64.mldsa_pointwise_acc_l5_generated, rind.x86_64.mldsa_pointwise_acc_l7_generated,
  rind.x86_64.mldsa_reduce_generated, rind.x86_64.mldsa_rej_uniform_eta2_vartime_generated,
  rind.x86_64.mldsa_rej_uniform_eta4_vartime_generated, rind.x86_64.mldsa_rej_uniform_vartime_generated,
  rind.x86_64.sha3_keccak4_f1600_spec_generated]

/-- info: 'rind.x86_64.MlDsaStream.sign_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaStream.sign_eq

/-- info: rind.x86_64.witness.dsa.streamEq witnesses rind.x86_64.MlDsaStream.verify_eq; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaStream.verify_eq using witness.dsa.streamEq

/-- info: 'rind.x86_64.MlDsaStream.verify_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaStream.verify_eq

/-- info: rind.x86_64.witness.dsa.pkcs44 witnesses rind.x86_64.MlDsaPkcs8.from_pkcs8_44; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaPkcs8.from_pkcs8_44 using witness.dsa.pkcs44

/-- info: 'rind.x86_64.MlDsaPkcs8.from_pkcs8_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaPkcs8.from_pkcs8_44

/-- info: rind.x86_64.witness.dsa.pkcs65 witnesses rind.x86_64.MlDsaPkcs8.from_pkcs8_65; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaPkcs8.from_pkcs8_65 using witness.dsa.pkcs65

/-- info: 'rind.x86_64.MlDsaPkcs8.from_pkcs8_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaPkcs8.from_pkcs8_65

/-- info: rind.x86_64.witness.dsa.pkcs87 witnesses rind.x86_64.MlDsaPkcs8.from_pkcs8_87; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaPkcs8.from_pkcs8_87 using witness.dsa.pkcs87

/-- info: 'rind.x86_64.MlDsaPkcs8.from_pkcs8_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_eta2_vartime_generated,
 mldsa_rej_uniform_eta4_vartime_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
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

/-- info: rind.x86_64.witness.dsa.spki44 witnesses rind.x86_64.MlDsaSpki.from_spki_44; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaSpki.from_spki_44 using witness.dsa.spki44

/-- info: 'rind.x86_64.MlDsaSpki.from_spki_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSpki.from_spki_44

/-- info: rind.x86_64.witness.dsa.spki65 witnesses rind.x86_64.MlDsaSpki.from_spki_65; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaSpki.from_spki_65 using witness.dsa.spki65

/-- info: 'rind.x86_64.MlDsaSpki.from_spki_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSpki.from_spki_65

/-- info: rind.x86_64.witness.dsa.spki87 witnesses rind.x86_64.MlDsaSpki.from_spki_87; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaSpki.from_spki_87 using witness.dsa.spki87

/-- info: 'rind.x86_64.MlDsaSpki.from_spki_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSpki.from_spki_87

/-- info: rind.x86_64.witness.dsa.loadsDer witnesses rind.x86_64.MlDsaSpki.loads_der; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaSpki.loads_der using witness.dsa.loadsDer

/-- info: 'rind.x86_64.MlDsaSpki.loads_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaSpki.loads_der

/-- info: rind.x86_64.witness.dsa.holdsVerifies witnesses rind.x86_64.MlDsaSpki.holds_verifies; outside facts: [] -/
#guard_msgs in
#check_witness MlDsaSpki.holds_verifies using witness.dsa.holdsVerifies

/-- info: 'rind.x86_64.MlDsaSpki.holds_verifies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MlDsaSpki.holds_verifies

/-- info: rind.x86_64.witness.dsa.signMuExact44 witnesses rind.x86_64.MlDsaSignFips.sign_mu_44; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e,
   low.entry.Entry.new_secret =
     Aeneas.Std.Result.ok
       e]; additional axioms: [rind.x86_64.mldsa_nttunpack_generated,
 rind.x86_64.mldsa_rej_uniform_eta2_vartime_generated,
 rind.x86_64.mldsa_rej_uniform_eta4_vartime_generated,
 rind.x86_64.mldsa_rej_uniform_vartime_generated] -/
#guard_msgs in
#check_witness MlDsaSignFips.sign_mu_44 using witness.dsa.signMuExact44 with [
  rind.x86_64.mldsa_nttunpack_generated, rind.x86_64.mldsa_rej_uniform_eta2_vartime_generated,
  rind.x86_64.mldsa_rej_uniform_eta4_vartime_generated, rind.x86_64.mldsa_rej_uniform_vartime_generated]

/-- info: 'rind.x86_64.MlDsaSignFips.sign_mu_44' depends on axioms: [propext,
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
 mldsa_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_44

/-- info: rind.x86_64.witness.dsa.signMuExact65 witnesses rind.x86_64.MlDsaSignFips.sign_mu_65; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e,
   low.entry.Entry.new_secret =
     Aeneas.Std.Result.ok
       e]; additional axioms: [rind.x86_64.mldsa_nttunpack_generated,
 rind.x86_64.mldsa_rej_uniform_eta2_vartime_generated,
 rind.x86_64.mldsa_rej_uniform_eta4_vartime_generated,
 rind.x86_64.mldsa_rej_uniform_vartime_generated] -/
#guard_msgs in
#check_witness MlDsaSignFips.sign_mu_65 using witness.dsa.signMuExact65 with [
  rind.x86_64.mldsa_nttunpack_generated, rind.x86_64.mldsa_rej_uniform_eta2_vartime_generated,
  rind.x86_64.mldsa_rej_uniform_eta4_vartime_generated, rind.x86_64.mldsa_rej_uniform_vartime_generated]

/-- info: 'rind.x86_64.MlDsaSignFips.sign_mu_65' depends on axioms: [propext,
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
 mldsa_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_65

/-- info: rind.x86_64.witness.dsa.signMuExact87 witnesses rind.x86_64.MlDsaSignFips.sign_mu_87; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e,
   low.entry.Entry.new_secret =
     Aeneas.Std.Result.ok
       e]; additional axioms: [rind.x86_64.mldsa_nttunpack_generated,
 rind.x86_64.mldsa_rej_uniform_eta2_vartime_generated,
 rind.x86_64.mldsa_rej_uniform_eta4_vartime_generated,
 rind.x86_64.mldsa_rej_uniform_vartime_generated] -/
#guard_msgs in
#check_witness MlDsaSignFips.sign_mu_87 using witness.dsa.signMuExact87 with [
  rind.x86_64.mldsa_nttunpack_generated, rind.x86_64.mldsa_rej_uniform_eta2_vartime_generated,
  rind.x86_64.mldsa_rej_uniform_eta4_vartime_generated, rind.x86_64.mldsa_rej_uniform_vartime_generated]

/-- info: 'rind.x86_64.MlDsaSignFips.sign_mu_87' depends on axioms: [propext,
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
 mldsa_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_87

/-- info: rind.x86_64.witness.dsa.signMuReturns44 witnesses rind.x86_64.MlDsaSignFips.sign_mu_44_returns; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e,
   low.entry.Entry.new_secret =
     Aeneas.Std.Result.ok
       e]; additional axioms: [rind.x86_64.mldsa_nttunpack_generated,
 rind.x86_64.mldsa_rej_uniform_eta2_vartime_generated,
 rind.x86_64.mldsa_rej_uniform_eta4_vartime_generated,
 rind.x86_64.mldsa_rej_uniform_vartime_generated] -/
#guard_msgs in
#check_witness MlDsaSignFips.sign_mu_44_returns using witness.dsa.signMuReturns44 with [
  rind.x86_64.mldsa_nttunpack_generated, rind.x86_64.mldsa_rej_uniform_eta2_vartime_generated,
  rind.x86_64.mldsa_rej_uniform_eta4_vartime_generated, rind.x86_64.mldsa_rej_uniform_vartime_generated]

/-- info: 'rind.x86_64.MlDsaSignFips.sign_mu_44_returns' depends on axioms: [propext,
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
 mldsa_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_44_returns

/-- info: rind.x86_64.witness.dsa.signMuReturns65 witnesses rind.x86_64.MlDsaSignFips.sign_mu_65_returns; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e,
   low.entry.Entry.new_secret =
     Aeneas.Std.Result.ok
       e]; additional axioms: [rind.x86_64.mldsa_nttunpack_generated,
 rind.x86_64.mldsa_rej_uniform_eta2_vartime_generated,
 rind.x86_64.mldsa_rej_uniform_eta4_vartime_generated,
 rind.x86_64.mldsa_rej_uniform_vartime_generated] -/
#guard_msgs in
#check_witness MlDsaSignFips.sign_mu_65_returns using witness.dsa.signMuReturns65 with [
  rind.x86_64.mldsa_nttunpack_generated, rind.x86_64.mldsa_rej_uniform_eta2_vartime_generated,
  rind.x86_64.mldsa_rej_uniform_eta4_vartime_generated, rind.x86_64.mldsa_rej_uniform_vartime_generated]

/-- info: 'rind.x86_64.MlDsaSignFips.sign_mu_65_returns' depends on axioms: [propext,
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
 mldsa_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_65_returns

/-- info: rind.x86_64.witness.dsa.signMuReturns87 witnesses rind.x86_64.MlDsaSignFips.sign_mu_87_returns; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e,
   low.entry.Entry.new_secret =
     Aeneas.Std.Result.ok
       e]; additional axioms: [rind.x86_64.mldsa_nttunpack_generated,
 rind.x86_64.mldsa_rej_uniform_eta2_vartime_generated,
 rind.x86_64.mldsa_rej_uniform_eta4_vartime_generated,
 rind.x86_64.mldsa_rej_uniform_vartime_generated] -/
#guard_msgs in
#check_witness MlDsaSignFips.sign_mu_87_returns using witness.dsa.signMuReturns87 with [
  rind.x86_64.mldsa_nttunpack_generated, rind.x86_64.mldsa_rej_uniform_eta2_vartime_generated,
  rind.x86_64.mldsa_rej_uniform_eta4_vartime_generated, rind.x86_64.mldsa_rej_uniform_vartime_generated]

/-- info: 'rind.x86_64.MlDsaSignFips.sign_mu_87_returns' depends on axioms: [propext,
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
 mldsa_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignFips.sign_mu_87_returns

/-- info: rind.x86_64.witness.dsa.signContext44 witnesses rind.x86_64.MlDsaSignApi.sign_44; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok
       p]; additional axioms: [rind.x86_64.mldsa_nttunpack_generated,
 rind.x86_64.mldsa_rej_uniform_eta2_vartime_generated,
 rind.x86_64.mldsa_rej_uniform_eta4_vartime_generated,
 rind.x86_64.mldsa_rej_uniform_vartime_generated] -/
#guard_msgs in
#check_witness MlDsaSignApi.sign_44 using witness.dsa.signContext44 with [
  rind.x86_64.mldsa_nttunpack_generated, rind.x86_64.mldsa_rej_uniform_eta2_vartime_generated,
  rind.x86_64.mldsa_rej_uniform_eta4_vartime_generated, rind.x86_64.mldsa_rej_uniform_vartime_generated]

/-- info: 'rind.x86_64.MlDsaSignApi.sign_44' depends on axioms: [propext,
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
 mldsa_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_44

/-- info: rind.x86_64.witness.dsa.signContext65 witnesses rind.x86_64.MlDsaSignApi.sign_65; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok
       p]; additional axioms: [rind.x86_64.mldsa_nttunpack_generated,
 rind.x86_64.mldsa_rej_uniform_eta2_vartime_generated,
 rind.x86_64.mldsa_rej_uniform_eta4_vartime_generated,
 rind.x86_64.mldsa_rej_uniform_vartime_generated] -/
#guard_msgs in
#check_witness MlDsaSignApi.sign_65 using witness.dsa.signContext65 with [
  rind.x86_64.mldsa_nttunpack_generated, rind.x86_64.mldsa_rej_uniform_eta2_vartime_generated,
  rind.x86_64.mldsa_rej_uniform_eta4_vartime_generated, rind.x86_64.mldsa_rej_uniform_vartime_generated]

/-- info: 'rind.x86_64.MlDsaSignApi.sign_65' depends on axioms: [propext,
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
 mldsa_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_65

/-- info: rind.x86_64.witness.dsa.signContext87 witnesses rind.x86_64.MlDsaSignApi.sign_87; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok
       p]; additional axioms: [rind.x86_64.mldsa_nttunpack_generated,
 rind.x86_64.mldsa_rej_uniform_eta2_vartime_generated,
 rind.x86_64.mldsa_rej_uniform_eta4_vartime_generated,
 rind.x86_64.mldsa_rej_uniform_vartime_generated] -/
#guard_msgs in
#check_witness MlDsaSignApi.sign_87 using witness.dsa.signContext87 with [
  rind.x86_64.mldsa_nttunpack_generated, rind.x86_64.mldsa_rej_uniform_eta2_vartime_generated,
  rind.x86_64.mldsa_rej_uniform_eta4_vartime_generated, rind.x86_64.mldsa_rej_uniform_vartime_generated]

/-- info: 'rind.x86_64.MlDsaSignApi.sign_87' depends on axioms: [propext,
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
 mldsa_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_87

/-- info: rind.x86_64.witness.dsa.signReturns44 witnesses rind.x86_64.MlDsaSignApi.sign_44_returns; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok
       p]; additional axioms: [rind.x86_64.mldsa_nttunpack_generated,
 rind.x86_64.mldsa_rej_uniform_eta2_vartime_generated,
 rind.x86_64.mldsa_rej_uniform_eta4_vartime_generated,
 rind.x86_64.mldsa_rej_uniform_vartime_generated] -/
#guard_msgs in
#check_witness MlDsaSignApi.sign_44_returns using witness.dsa.signReturns44 with [
  rind.x86_64.mldsa_nttunpack_generated, rind.x86_64.mldsa_rej_uniform_eta2_vartime_generated,
  rind.x86_64.mldsa_rej_uniform_eta4_vartime_generated, rind.x86_64.mldsa_rej_uniform_vartime_generated]

/-- info: 'rind.x86_64.MlDsaSignApi.sign_44_returns' depends on axioms: [propext,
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
 mldsa_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_44_returns

/-- info: rind.x86_64.witness.dsa.signReturns65 witnesses rind.x86_64.MlDsaSignApi.sign_65_returns; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok
       p]; additional axioms: [rind.x86_64.mldsa_nttunpack_generated,
 rind.x86_64.mldsa_rej_uniform_eta2_vartime_generated,
 rind.x86_64.mldsa_rej_uniform_eta4_vartime_generated,
 rind.x86_64.mldsa_rej_uniform_vartime_generated] -/
#guard_msgs in
#check_witness MlDsaSignApi.sign_65_returns using witness.dsa.signReturns65 with [
  rind.x86_64.mldsa_nttunpack_generated, rind.x86_64.mldsa_rej_uniform_eta2_vartime_generated,
  rind.x86_64.mldsa_rej_uniform_eta4_vartime_generated, rind.x86_64.mldsa_rej_uniform_vartime_generated]

/-- info: 'rind.x86_64.MlDsaSignApi.sign_65_returns' depends on axioms: [propext,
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
 mldsa_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_65_returns

/-- info: rind.x86_64.witness.dsa.signReturns87 witnesses rind.x86_64.MlDsaSignApi.sign_87_returns; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e,
 ∃ p,
   getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice =
     Aeneas.Std.Result.ok
       p]; additional axioms: [rind.x86_64.mldsa_nttunpack_generated,
 rind.x86_64.mldsa_rej_uniform_eta2_vartime_generated,
 rind.x86_64.mldsa_rej_uniform_eta4_vartime_generated,
 rind.x86_64.mldsa_rej_uniform_vartime_generated] -/
#guard_msgs in
#check_witness MlDsaSignApi.sign_87_returns using witness.dsa.signReturns87 with [
  rind.x86_64.mldsa_nttunpack_generated, rind.x86_64.mldsa_rej_uniform_eta2_vartime_generated,
  rind.x86_64.mldsa_rej_uniform_eta4_vartime_generated, rind.x86_64.mldsa_rej_uniform_vartime_generated]

/-- info: 'rind.x86_64.MlDsaSignApi.sign_87_returns' depends on axioms: [propext,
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
 mldsa_reduce_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaSignApi.sign_87_returns

/-- info: rind.x86_64.witness.dsa.verifyMu44 witnesses rind.x86_64.MlDsaVerifyFips.verify_mu_44; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_mu_44 using witness.dsa.verifyMu44

/-- info: 'rind.x86_64.MlDsaVerifyFips.verify_mu_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_mu_44

/-- info: rind.x86_64.witness.dsa.verifyMu65 witnesses rind.x86_64.MlDsaVerifyFips.verify_mu_65; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_mu_65 using witness.dsa.verifyMu65

/-- info: 'rind.x86_64.MlDsaVerifyFips.verify_mu_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_mu_65

/-- info: rind.x86_64.witness.dsa.verifyMu87 witnesses rind.x86_64.MlDsaVerifyFips.verify_mu_87; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_mu_87 using witness.dsa.verifyMu87

/-- info: 'rind.x86_64.MlDsaVerifyFips.verify_mu_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_mu_87

/-- info: rind.x86_64.witness.dsa.internal44 witnesses rind.x86_64.MlDsaVerifyFips.verify_internal_44; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_internal_44 using witness.dsa.internal44

/-- info: 'rind.x86_64.MlDsaVerifyFips.verify_internal_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_44

/-- info: rind.x86_64.witness.dsa.internalReturns44 witnesses rind.x86_64.MlDsaVerifyFips.verify_internal_44_returns; outside facts: [∃
   t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_internal_44_returns using witness.dsa.internalReturns44

/-- info: 'rind.x86_64.MlDsaVerifyFips.verify_internal_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_44_returns

/-- info: rind.x86_64.witness.dsa.internal65 witnesses rind.x86_64.MlDsaVerifyFips.verify_internal_65; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_internal_65 using witness.dsa.internal65

/-- info: 'rind.x86_64.MlDsaVerifyFips.verify_internal_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_65

/-- info: rind.x86_64.witness.dsa.internalReturns65 witnesses rind.x86_64.MlDsaVerifyFips.verify_internal_65_returns; outside facts: [∃
   t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_internal_65_returns using witness.dsa.internalReturns65

/-- info: 'rind.x86_64.MlDsaVerifyFips.verify_internal_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_65_returns

/-- info: rind.x86_64.witness.dsa.internal87 witnesses rind.x86_64.MlDsaVerifyFips.verify_internal_87; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_internal_87 using witness.dsa.internal87

/-- info: 'rind.x86_64.MlDsaVerifyFips.verify_internal_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_87

/-- info: rind.x86_64.witness.dsa.internalReturns87 witnesses rind.x86_64.MlDsaVerifyFips.verify_internal_87_returns; outside facts: [∃
   t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g] -/
#guard_msgs in
#check_witness MlDsaVerifyFips.verify_internal_87_returns using witness.dsa.internalReturns87

/-- info: 'rind.x86_64.MlDsaVerifyFips.verify_internal_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaVerifyFips.verify_internal_87_returns

/-- info: rind.x86_64.witness.dsa.verify44 witnesses rind.x86_64.MlDsaApi.verify_44; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.verify_44 using witness.dsa.verify44

/-- info: 'rind.x86_64.MlDsaApi.verify_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaApi.verify_44

/-- info: rind.x86_64.witness.dsa.verifyReturns44 witnesses rind.x86_64.MlDsaApi.verify_44_returns; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.verify_44_returns using witness.dsa.verifyReturns44

/-- info: 'rind.x86_64.MlDsaApi.verify_44_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaApi.verify_44_returns

/-- info: rind.x86_64.witness.dsa.verify65 witnesses rind.x86_64.MlDsaApi.verify_65; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.verify_65 using witness.dsa.verify65

/-- info: 'rind.x86_64.MlDsaApi.verify_65' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaApi.verify_65

/-- info: rind.x86_64.witness.dsa.verifyReturns65 witnesses rind.x86_64.MlDsaApi.verify_65_returns; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.verify_65_returns using witness.dsa.verifyReturns65

/-- info: 'rind.x86_64.MlDsaApi.verify_65_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaApi.verify_65_returns

/-- info: rind.x86_64.witness.dsa.verify87 witnesses rind.x86_64.MlDsaApi.verify_87; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.verify_87 using witness.dsa.verify87

/-- info: 'rind.x86_64.MlDsaApi.verify_87' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaApi.verify_87

/-- info: rind.x86_64.witness.dsa.verifyReturns87 witnesses rind.x86_64.MlDsaApi.verify_87_returns; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.verify_87_returns using witness.dsa.verifyReturns87

/-- info: 'rind.x86_64.MlDsaApi.verify_87_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaApi.verify_87_returns

/-- info: rind.x86_64.witness.dsa.newKey witnesses rind.x86_64.MlDsaApi.new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness MlDsaApi.new_spec using witness.dsa.newKey

/-- info: 'rind.x86_64.MlDsaApi.new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms MlDsaApi.new_spec

/-- info: rind.x86_64.witness.slh.verify witnesses rind.x86_64.SlhDsaApi.api_verify_spec; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
       ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t)) ∧
   ∃ t, low.x86_64.cpu.HaveSha256.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t)),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness SlhDsaApi.api_verify_spec using witness.slh.verify

/-- info: 'rind.x86_64.SlhDsaApi.api_verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sha512_block_data_order_avx2_generated,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.majority_V._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.permutehi_V._native.bv_decide.ax_1_8,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.permutelo_V._native.bv_decide.ax_1_8,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.shuffle_spec._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpackhi32_V._native.bv_decide.ax_1_8,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpackhi64_V._native.bv_decide.ax_1_8,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpacklo32_V._native.bv_decide.ax_1_8,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpacklo64_V._native.bv_decide.ax_1_8] -/
#guard_msgs in
#print axioms SlhDsaApi.api_verify_spec

/-- info: rind.x86_64.witness.slh.sign witnesses rind.x86_64.SlhDsaSign.api_sign_spec; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
       ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t)) ∧
   ∃ t, low.x86_64.cpu.HaveSha256.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t)),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 16#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness SlhDsaSign.api_sign_spec using witness.slh.sign

/-- info: 'rind.x86_64.SlhDsaSign.api_sign_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sha512_block_data_order_avx2_generated,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.majority_V._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.permutehi_V._native.bv_decide.ax_1_8,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.permutelo_V._native.bv_decide.ax_1_8,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.shuffle_spec._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpackhi32_V._native.bv_decide.ax_1_8,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpackhi64_V._native.bv_decide.ax_1_8,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpacklo32_V._native.bv_decide.ax_1_8,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpacklo64_V._native.bv_decide.ax_1_8] -/
#guard_msgs in
#print axioms SlhDsaSign.api_sign_spec

/-- info: rind.x86_64.witness.slh.generate witnesses rind.x86_64.SlhDsaSign.api_generate_spec; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
       ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t)) ∧
   ∃ t, low.x86_64.cpu.HaveSha256.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t)),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 48#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness SlhDsaSign.api_generate_spec using witness.slh.generate

/-- info: 'rind.x86_64.SlhDsaSign.api_generate_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sha512_block_data_order_avx2_generated,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.majority_V._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.permutehi_V._native.bv_decide.ax_1_8,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.permutelo_V._native.bv_decide.ax_1_8,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.shuffle_spec._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpackhi32_V._native.bv_decide.ax_1_8,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpackhi64_V._native.bv_decide.ax_1_8,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpacklo32_V._native.bv_decide.ax_1_8,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpacklo64_V._native.bv_decide.ax_1_8] -/
#guard_msgs in
#print axioms SlhDsaSign.api_generate_spec

/-- info: rind.x86_64.witness.slh.load witnesses rind.x86_64.SlhDsaSign.from_secret_key_spec; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
       ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t)) ∧
   ∃ t, low.x86_64.cpu.HaveSha256.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t)),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness SlhDsaSign.from_secret_key_spec using witness.slh.load

/-- info: 'rind.x86_64.SlhDsaSign.from_secret_key_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sha512_block_data_order_avx2_generated,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.majority_V._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.permutehi_V._native.bv_decide.ax_1_8,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.permutelo_V._native.bv_decide.ax_1_8,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.shuffle_spec._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpackhi32_V._native.bv_decide.ax_1_8,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpackhi64_V._native.bv_decide.ax_1_8,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpacklo32_V._native.bv_decide.ax_1_8,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpacklo64_V._native.bv_decide.ax_1_8] -/
#guard_msgs in
#print axioms SlhDsaSign.from_secret_key_spec

/-! Panic freedom: each hostile-input entry point's `PanicFree` corollary,
which rests on its total-correctness theorem's axioms and nothing more. -/

/-- info: rind.x86_64.witness.p256FromScalar witnesses rind.x86_64.p256_from_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p256_from_pkcs8_panic_free using witness.p256FromScalar

/-- info: 'rind.x86_64.p256_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 affine_spec_generated,
 affinex_spec_generated,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_from_pkcs8_panic_free

/-- info: rind.x86_64.witness.p256FromScalar witnesses rind.x86_64.p256_from_sec1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p256_from_sec1_panic_free using witness.p256FromScalar

/-- info: 'rind.x86_64.p256_from_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 affine_spec_generated,
 affinex_spec_generated,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_from_sec1_panic_free

/-- info: rind.x86_64.witness.p384FromScalar witnesses rind.x86_64.p384_from_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p384_from_pkcs8_panic_free using witness.p384FromScalar

/-- info: 'rind.x86_64.p384_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_from_pkcs8_panic_free

/-- info: rind.x86_64.witness.p384FromScalar witnesses rind.x86_64.p384_from_sec1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p384_from_sec1_panic_free using witness.p384FromScalar

/-- info: 'rind.x86_64.p384_from_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_from_sec1_panic_free

/-- info: rind.x86_64.witness.p521FromScalar witnesses rind.x86_64.p521_from_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p521_from_pkcs8_panic_free using witness.p521FromScalar

/-- info: 'rind.x86_64.p521_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_from_pkcs8_panic_free

/-- info: rind.x86_64.witness.p521FromScalar witnesses rind.x86_64.p521_from_sec1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p521_from_sec1_panic_free using witness.p521FromScalar

/-- info: 'rind.x86_64.p521_from_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_from_sec1_panic_free

/-- info: rind.x86_64.witness.p256EcdsaLoad witnesses rind.x86_64.p256_ecdsa_from_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p256_ecdsa_from_pkcs8_panic_free using witness.p256EcdsaLoad

/-- info: 'rind.x86_64.p256_ecdsa_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 affine_spec_generated,
 affinex_spec_generated,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_from_pkcs8_panic_free

/-- info: rind.x86_64.witness.p256EcdsaLoad witnesses rind.x86_64.p256_ecdsa_from_sec1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p256_ecdsa_from_sec1_panic_free using witness.p256EcdsaLoad

/-- info: 'rind.x86_64.p256_ecdsa_from_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 affine_spec_generated,
 affinex_spec_generated,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 vg_p256_public_key_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_from_sec1_panic_free

/-- info: rind.x86_64.witness.p384EcdsaLoad witnesses rind.x86_64.p384_ecdsa_from_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p384_ecdsa_from_pkcs8_panic_free using witness.p384EcdsaLoad

/-- info: 'rind.x86_64.p384_ecdsa_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_from_pkcs8_panic_free

/-- info: rind.x86_64.witness.p384EcdsaLoad witnesses rind.x86_64.p384_ecdsa_from_sec1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p384_ecdsa_from_sec1_panic_free using witness.p384EcdsaLoad

/-- info: 'rind.x86_64.p384_ecdsa_from_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 vg_p384_public_key_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_from_sec1_panic_free

/-- info: rind.x86_64.witness.p521EcdsaLoad witnesses rind.x86_64.p521_ecdsa_from_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p521_ecdsa_from_pkcs8_panic_free using witness.p521EcdsaLoad

/-- info: 'rind.x86_64.p521_ecdsa_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_from_pkcs8_panic_free

/-- info: rind.x86_64.witness.p521EcdsaLoad witnesses rind.x86_64.p521_ecdsa_from_sec1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness p521_ecdsa_from_sec1_panic_free using witness.p521EcdsaLoad

/-- info: 'rind.x86_64.p521_ecdsa_from_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_from_sec1_panic_free

/-- info: rind.x86_64.witness.p256EcdsaNew witnesses rind.x86_64.p256_ecdsa_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t)] -/
#guard_msgs in
#check_witness p256_ecdsa_verify_panic_free using witness.p256EcdsaNew

/-- info: 'rind.x86_64.p256_ecdsa_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 vg_p256_verify_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_verify_panic_free

/-- info: rind.x86_64.witness.p256EcdsaNew witnesses rind.x86_64.p256_ecdsa_verify_asn1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t)] -/
#guard_msgs in
#check_witness p256_ecdsa_verify_asn1_panic_free using witness.p256EcdsaNew

/-- info: 'rind.x86_64.p256_ecdsa_verify_asn1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p256_spec_generated,
 bignum_mod_n256_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_montjadd_alt_spec_generated,
 p256_montjadd_spec_generated,
 p256_montjdouble_alt_spec_generated,
 p256_montjdouble_spec_generated,
 p256_montjmixadd_alt_same_x_generated,
 p256_montjmixadd_alt_spec_generated,
 p256_montjmixadd_same_x_generated,
 p256_montjmixadd_spec_generated,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 vg_p256_verify_spec] -/
#guard_msgs in
#print axioms p256_ecdsa_verify_asn1_panic_free

/-- info: rind.x86_64.witness.p384EcdsaNew witnesses rind.x86_64.p384_ecdsa_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness p384_ecdsa_verify_panic_free using witness.p384EcdsaNew

/-- info: 'rind.x86_64.p384_ecdsa_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 sha512_block_data_order_avx2_generated,
 vg_p384_verify_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_verify_panic_free

/-- info: rind.x86_64.witness.p384EcdsaNew witnesses rind.x86_64.p384_ecdsa_verify_asn1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p384_vg.MulBase.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p384_vg.Verify.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness p384_ecdsa_verify_asn1_panic_free using witness.p384EcdsaNew

/-- info: 'rind.x86_64.p384_ecdsa_verify_asn1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_mod_n384_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 compress_avx_spec,
 p384_montjadd_alt_spec_generated,
 p384_montjadd_spec_generated,
 p384_montjdouble_alt_spec_generated,
 p384_montjdouble_spec_generated,
 p384_montjmixadd_alt_same_x_generated,
 p384_montjmixadd_alt_spec_generated,
 p384_montjmixadd_same_x_generated,
 p384_montjmixadd_spec_generated,
 sha512_block_data_order_avx2_generated,
 vg_p384_verify_spec] -/
#guard_msgs in
#print axioms p384_ecdsa_verify_asn1_panic_free

/-- info: rind.x86_64.witness.p521EcdsaNew witnesses rind.x86_64.p521_ecdsa_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness p521_ecdsa_verify_panic_free using witness.p521EcdsaNew

/-- info: 'rind.x86_64.p521_ecdsa_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 compress_avx_spec,
 p521_jadd_alt_spec_generated,
 p521_jadd_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_verify_panic_free

/-- info: rind.x86_64.witness.p521EcdsaNew witnesses rind.x86_64.p521_ecdsa_verify_asn1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t))] -/
#guard_msgs in
#check_witness p521_ecdsa_verify_asn1_panic_free using witness.p521EcdsaNew

/-- info: 'rind.x86_64.p521_ecdsa_verify_asn1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_demont_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mod_n521_alt_spec_generated,
 bignum_mod_n521_spec_generated,
 bignum_modinv_unchecked_spec_generated,
 bignum_montmul_unchecked_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_mux_unchecked_spec_generated,
 bignum_neg_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 compress_avx_spec,
 p521_jadd_alt_spec_generated,
 p521_jadd_spec_generated,
 p521_jdouble_alt_spec_generated,
 p521_jdouble_spec_generated,
 p521_jmixadd_alt_spec_generated,
 p521_jmixadd_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms p521_ecdsa_verify_asn1_panic_free

/-- info: rind.x86_64.witness.ed25519Parse witnesses rind.x86_64.ed25519_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ o, low.x86_64.cpu.HaveAvx2.check_ed25519_verify = Aeneas.Std.Result.ok o) ∧
   ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t)),
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness ed25519_verify_panic_free using witness.ed25519Parse

/-- info: 'rind.x86_64.ed25519_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_eq_spec_generated,
 bignum_madd_n25519_alt_spec_generated,
 bignum_madd_n25519_spec_generated,
 bignum_mod_n25519_spec_generated,
 bignum_mul_p25519_alt_spec_generated,
 bignum_mul_p25519_spec_generated,
 bignum_neg_p25519_spec_generated,
 compress_avx_spec,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 edwards25519_epadd_alt_spec_generated,
 edwards25519_epadd_spec_generated,
 edwards25519_epdouble_alt_spec_generated,
 edwards25519_epdouble_spec_generated,
 edwards25519_pdouble_alt_spec_generated,
 edwards25519_pdouble_spec_generated,
 sha512_block_data_order_avx2_generated] -/
#guard_msgs in
#print axioms ed25519_verify_panic_free

/-- info: rind.x86_64.witness.ed25519ParseIfma witnesses rind.x86_64.ed25519_verify_ifma_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness ed25519_verify_ifma_panic_free using witness.ed25519ParseIfma

/-- info: 'rind.x86_64.ed25519_verify_ifma_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_eq_spec_generated,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated,
 vg_ed25519_verify_spec] -/
#guard_msgs in
#print axioms ed25519_verify_ifma_panic_free

/-- info: rind.x86_64.witness.ed25519ParseAvxIfma witnesses rind.x86_64.ed25519_verify_avx_ifma_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 ∃ t, low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check = Aeneas.Std.Result.ok (some t)] -/
#guard_msgs in
#check_witness ed25519_verify_avx_ifma_panic_free using witness.ed25519ParseAvxIfma

/-- info: 'rind.x86_64.ed25519_verify_avx_ifma_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx_ifma_ed25519_verify_spec,
 bignum_eq_spec_generated,
 edwards25519_decode_alt_spec_generated,
 edwards25519_decode_spec_generated] -/
#guard_msgs in
#print axioms ed25519_verify_avx_ifma_panic_free

/-- info: rind.x86_64.witness.x25519Agree witnesses rind.x86_64.x25519_agree_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.x86_64.curve25519_ifma.Curve25519Ifma.check = Aeneas.Std.Result.ok none,
 low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check = Aeneas.Std.Result.ok none] -/
#guard_msgs in
#check_witness x25519_agree_panic_free using witness.x25519Agree

/-- info: 'rind.x86_64.x25519_agree_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx_ifma_x25519_spec,
 bignum_eq_spec_generated,
 curve25519_x25519_alt_spec_generated,
 curve25519_x25519_spec_generated,
 vg_x25519_exchange_spec] -/
#guard_msgs in
#print axioms x25519_agree_panic_free

/-- info: rind.x86_64.witness.p256Agree witnesses rind.x86_64.p256_agree_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ t, low.x86_64.p256_vg.P256.check = Aeneas.Std.Result.ok t) ∧
   ∃ t, low.x86_64.p256_vg.P256.check_public_key = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p256_agree_panic_free using witness.p256Agree

/-- info: 'rind.x86_64.p256_agree_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p256_spec_generated,
 bignum_demont_p256_alt_spec_generated,
 bignum_demont_p256_spec_generated,
 bignum_eq_spec_generated,
 bignum_montmul_p256_alt_spec_generated,
 bignum_montmul_p256_spec_generated,
 bignum_montsqr_p256_alt_spec_generated,
 bignum_montsqr_p256_spec_generated,
 bignum_tomont_p256_alt_spec_generated,
 bignum_tomont_p256_spec_generated,
 p256_scalarmul_alt_spec_generated,
 p256_scalarmul_spec_generated,
 vg_p256_ecdh_spec] -/
#guard_msgs in
#print axioms p256_agree_panic_free

/-- info: rind.x86_64.witness.p384Agree witnesses rind.x86_64.p384_agree_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p384_agree_panic_free using witness.p384Agree

/-- info: 'rind.x86_64.p384_agree_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p384_spec_generated,
 bignum_demont_p384_alt_spec_generated,
 bignum_demont_p384_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p384_spec_generated,
 bignum_montmul_p384_alt_spec_generated,
 bignum_montmul_p384_spec_generated,
 bignum_montsqr_p384_alt_spec_generated,
 bignum_montsqr_p384_spec_generated,
 bignum_tomont_p384_alt_spec_generated,
 bignum_tomont_p384_spec_generated,
 p384_montjscalarmul_alt_spec_generated,
 p384_montjscalarmul_spec_generated] -/
#guard_msgs in
#print axioms p384_agree_panic_free

/-- info: rind.x86_64.witness.p521Agree witnesses rind.x86_64.p521_agree_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness p521_agree_panic_free using witness.p521Agree

/-- info: 'rind.x86_64.p521_agree_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_add_p521_spec_generated,
 bignum_eq_spec_generated,
 bignum_inv_p521_spec_generated,
 bignum_mul_p521_alt_spec_generated,
 bignum_mul_p521_hol,
 bignum_mul_p521_models,
 bignum_mul_p521_spec_generated,
 bignum_sqr_p521_alt_spec_generated,
 bignum_sqr_p521_spec_generated,
 p521_jscalarmul_alt_spec_generated,
 p521_jscalarmul_spec_generated] -/
#guard_msgs in
#print axioms p521_agree_panic_free

/-- info: rind.x86_64.witness.rsaLoad witnesses rind.x86_64.rsa_signature_from_pkcs1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_signature_from_pkcs1_panic_free using witness.rsaLoad

/-- info: 'rind.x86_64.rsa_signature_from_pkcs1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_vg_precompute_spec] -/
#guard_msgs in
#print axioms rsa_signature_from_pkcs1_panic_free

/-- info: rind.x86_64.witness.rsaLoad witnesses rind.x86_64.rsa_signature_from_spki_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_signature_from_spki_panic_free using witness.rsaLoad

/-- info: 'rind.x86_64.rsa_signature_from_spki_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_negmodinv_unchecked_spec_generated,
 rsa_vg_precompute_spec] -/
#guard_msgs in
#print axioms rsa_signature_from_spki_panic_free

/-- info: rind.x86_64.witness.rsaLoadPrivate witnesses rind.x86_64.rsa_key_pair_from_pkcs8_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 build.isLinuxGnu = Aeneas.Std.Result.ok true] -/
#guard_msgs in
#check_witness rsa_key_pair_from_pkcs8_panic_free using witness.rsaLoadPrivate

/-- info: 'rind.x86_64.rsa_key_pair_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_bitsize_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_emontredc_8n_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_kmul_16_32_unchecked_spec_generated,
 bignum_kmul_32_64_unchecked_spec_generated,
 bignum_ksqr_16_32_unchecked_spec_generated,
 bignum_ksqr_32_64_unchecked_spec_generated,
 bignum_montifier_unchecked_spec_generated,
 bignum_montredc_unchecked_spec_generated,
 bignum_mul_unchecked_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 bignum_optsub_unchecked_spec_generated,
 mul4x_spec_generated,
 mulx4x_spec_generated,
 nohw_spec_generated,
 rsa_vg_precompute_spec,
 sqr8x_spec_generated,
 sqrx8x_spec_generated,
 word_recip_spec_generated] -/
#guard_msgs in
#print axioms rsa_key_pair_from_pkcs8_panic_free

/-- info: rind.x86_64.witness.rsaLoadPrivate witnesses rind.x86_64.rsa_key_pair_from_pkcs1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 build.isLinuxGnu = Aeneas.Std.Result.ok true] -/
#guard_msgs in
#check_witness rsa_key_pair_from_pkcs1_panic_free using witness.rsaLoadPrivate

/-- info: 'rind.x86_64.rsa_key_pair_from_pkcs1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_bitsize_spec_generated,
 bignum_cmp_lt_spec_generated,
 bignum_emontredc_8n_unchecked_spec_generated,
 bignum_eq_spec_generated,
 bignum_kmul_16_32_unchecked_spec_generated,
 bignum_kmul_32_64_unchecked_spec_generated,
 bignum_ksqr_16_32_unchecked_spec_generated,
 bignum_ksqr_32_64_unchecked_spec_generated,
 bignum_montifier_unchecked_spec_generated,
 bignum_montredc_unchecked_spec_generated,
 bignum_mul_unchecked_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 bignum_optsub_unchecked_spec_generated,
 mul4x_spec_generated,
 mulx4x_spec_generated,
 nohw_spec_generated,
 rsa_vg_precompute_spec,
 sqr8x_spec_generated,
 sqrx8x_spec_generated,
 word_recip_spec_generated] -/
#guard_msgs in
#print axioms rsa_key_pair_from_pkcs1_panic_free

/-- info: rind.x86_64.witness.rsaVerifySafe witnesses rind.x86_64.rsa_sha256_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 build.isLinuxGnu = Aeneas.Std.Result.ok true] -/
#guard_msgs in
#check_witness rsa_sha256_verify_panic_free using witness.rsaVerifySafe

/-- info: 'rind.x86_64.rsa_sha256_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_emontredc_8n_unchecked_spec_generated,
 bignum_kmul_16_32_unchecked_spec_generated,
 bignum_kmul_32_64_unchecked_spec_generated,
 bignum_ksqr_16_32_unchecked_spec_generated,
 bignum_ksqr_32_64_unchecked_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 bignum_optsub_unchecked_spec_generated,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mul4x_spec_generated,
 mulx4x_spec_generated,
 nohw_spec_generated,
 rsa_ifma_public_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sqr8x_spec_generated,
 sqrx8x_spec_generated] -/
#guard_msgs in
#print axioms rsa_sha256_verify_panic_free

/-- info: rind.x86_64.witness.rsaLoadVerifySafe witnesses rind.x86_64.rsa_spki_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 build.isLinuxGnu = Aeneas.Std.Result.ok true] -/
#guard_msgs in
#check_witness rsa_spki_verify_panic_free using witness.rsaLoadVerifySafe

/-- info: 'rind.x86_64.rsa_spki_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_emontredc_8n_unchecked_spec_generated,
 bignum_kmul_16_32_unchecked_spec_generated,
 bignum_kmul_32_64_unchecked_spec_generated,
 bignum_ksqr_16_32_unchecked_spec_generated,
 bignum_ksqr_32_64_unchecked_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 bignum_optsub_unchecked_spec_generated,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mul4x_spec_generated,
 mulx4x_spec_generated,
 nohw_spec_generated,
 rsa_ifma_public_spec,
 rsa_vg_precompute_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sqr8x_spec_generated,
 sqrx8x_spec_generated] -/
#guard_msgs in
#print axioms rsa_spki_verify_panic_free

/-- info: rind.x86_64.witness.rsaLoadVerifySafe witnesses rind.x86_64.rsa_pkcs1_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok (some t)) ∧
       (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
         low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
           ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t),
 ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = Aeneas.Std.Result.ok t,
 build.isLinuxGnu = Aeneas.Std.Result.ok true] -/
#guard_msgs in
#check_witness rsa_pkcs1_verify_panic_free using witness.rsaLoadVerifySafe

/-- info: 'rind.x86_64.rsa_pkcs1_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bignum_cmp_lt_spec_generated,
 bignum_emontredc_8n_unchecked_spec_generated,
 bignum_kmul_16_32_unchecked_spec_generated,
 bignum_kmul_32_64_unchecked_spec_generated,
 bignum_ksqr_16_32_unchecked_spec_generated,
 bignum_ksqr_32_64_unchecked_spec_generated,
 bignum_negmodinv_unchecked_spec_generated,
 bignum_optsub_unchecked_spec_generated,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mul4x_spec_generated,
 mulx4x_spec_generated,
 nohw_spec_generated,
 rsa_ifma_public_spec,
 rsa_vg_precompute_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sqr8x_spec_generated,
 sqrx8x_spec_generated] -/
#guard_msgs in
#print axioms rsa_pkcs1_verify_panic_free

/-- info: rind.x86_64.witness.aesGcmOpen witnesses rind.x86_64.aes_gcm_open_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       symmetric.low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         symmetric.low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           symmetric.low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness aes_gcm_open_panic_free using witness.aesGcmOpen
#bv_axioms aes_gcm_open_panic_free avx2_update_spec avx512_update_spec counter_block_spec
  ct_compare_16_generated ct_compare_bytes_generated gcm128_decrypt_opt_spec gcm256_decrypt_opt_spec
  vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_spec vg_aes_gcm_prepare_vpclmul_avx512_spec

/-- info: rind.x86_64.witness.aesGcmOpenTag witnesses rind.x86_64.aes_gcm_open_separate_tag_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       symmetric.low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         symmetric.low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           symmetric.low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness aes_gcm_open_separate_tag_panic_free using witness.aesGcmOpenTag
#bv_axioms aes_gcm_open_separate_tag_panic_free avx2_update_spec avx512_update_spec counter_block_spec
  ct_compare_16_generated ct_compare_bytes_generated gcm128_decrypt_opt_spec gcm256_decrypt_opt_spec
  vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_spec vg_aes_gcm_prepare_vpclmul_avx512_spec

/-- info: rind.x86_64.witness.gcmOpen witnesses rind.x86_64.gcm_key_open_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       symmetric.low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         symmetric.low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           symmetric.low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness gcm_key_open_panic_free using witness.gcmOpen
#bv_axioms gcm_key_open_panic_free avx2_update_spec avx512_update_spec counter_block_spec
  ct_compare_16_generated ct_compare_bytes_generated gcm128_decrypt_opt_spec gcm256_decrypt_opt_spec
  vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_spec vg_aes_gcm_prepare_vpclmul_avx512_spec

/-- info: rind.x86_64.witness.gcmOpenTag witnesses rind.x86_64.gcm_key_open_separate_tag_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ hw, symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
     (∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∧
       symmetric.low.x86_64.cpu.HaveAvx512ForAesGcm.check = Aeneas.Std.Result.ok none ∧
         symmetric.low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = Aeneas.Std.Result.ok none ∧
           symmetric.low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = Aeneas.Std.Result.ok none ∧
             low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness gcm_key_open_separate_tag_panic_free using witness.gcmOpenTag
#bv_axioms gcm_key_open_separate_tag_panic_free avx2_update_spec avx512_update_spec counter_block_spec
  ct_compare_16_generated ct_compare_bytes_generated gcm128_decrypt_opt_spec gcm256_decrypt_opt_spec
  vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_spec vg_aes_gcm_prepare_vpclmul_avx512_spec

/-- info: rind.x86_64.witness.chachaOpen witnesses rind.x86_64.chacha20_poly1305_open_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ s, symmetric.low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok s) ∧
     ∃ t,
       symmetric.low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open 0#usize =
         Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.x86_64.vg_chacha20_poly1305_open_ifma_spec] -/
#guard_msgs in
#check_witness chacha20_poly1305_open_panic_free using witness.chachaOpen
  with [vg_chacha20_poly1305_open_ifma_spec]

/-- info: 'rind.x86_64.chacha20_poly1305_open_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_open_panic_free

/-- info: rind.x86_64.witness.chachaOpenTag witnesses rind.x86_64.chacha20_poly1305_open_separate_tag_panic_free; outside facts: [(∃
     e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ s, symmetric.low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok s) ∧
     ∃ t,
       symmetric.low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open 0#usize =
         Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.x86_64.vg_chacha20_poly1305_open_ifma_spec] -/
#guard_msgs in
#check_witness chacha20_poly1305_open_separate_tag_panic_free using witness.chachaOpenTag
  with [vg_chacha20_poly1305_open_ifma_spec]

/-- info: 'rind.x86_64.chacha20_poly1305_open_separate_tag_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_poly1305_open_separate_tag_panic_free

/-- info: rind.x86_64.witness.randomNonceOpen witnesses rind.x86_64.randomized_nonce_key_open_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ s, symmetric.low.x86_64.cpu.HaveSse41.check = Aeneas.Std.Result.ok s) ∧
     ∃ t,
       symmetric.low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open 0#usize =
         Aeneas.Std.Result.ok (some t)]; additional axioms: [rind.x86_64.vg_chacha20_poly1305_open_ifma_spec] -/
#guard_msgs in
#check_witness randomized_nonce_key_open_panic_free using witness.randomNonceOpen
  with [vg_chacha20_poly1305_open_ifma_spec]

/-- info: 'rind.x86_64.randomized_nonce_key_open_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms randomized_nonce_key_open_panic_free

/-- info: rind.x86_64.witness.kekUnwrapKey witnesses rind.x86_64.kek_unwrap_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (((∃ hw, symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok (some hw)) ∧
       ∃ s, low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok s) ∨
     symmetric.low.x86_64.cpu.HaveAesHardware.check = Aeneas.Std.Result.ok none ∧
       low.x86_64.cpu.HaveSsse3.check = Aeneas.Std.Result.ok none),
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness kek_unwrap_panic_free using witness.kekUnwrapKey
#bv_axioms kek_unwrap_panic_free ct_compare_16_generated ct_compare_bytes_generated

/-- info: rind.x86_64.witness.kem.ciphertextNew witnesses rind.x86_64.mlkem_ciphertext_new_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness mlkem_ciphertext_new_panic_free using witness.kem.ciphertextNew

/-- info: 'rind.x86_64.mlkem_ciphertext_new_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mlkem_ciphertext_new_panic_free

/-- info: rind.x86_64.witness.kem.newKey witnesses rind.x86_64.mlkem_encapsulation_key_new_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness mlkem_encapsulation_key_new_panic_free using witness.kem.newKey

/-- info: 'rind.x86_64.mlkem_encapsulation_key_new_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mlkem_frombytes_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_tobytes_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_check_ek_spec] -/
#guard_msgs in
#print axioms mlkem_encapsulation_key_new_panic_free

/-- info: rind.x86_64.witness.kem.newKey witnesses rind.x86_64.mlkem_decapsulation_key_new_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness mlkem_decapsulation_key_new_panic_free using witness.kem.newKey

/-- info: 'rind.x86_64.mlkem_decapsulation_key_new_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mlkem_frombytes_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_tobytes_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms mlkem_decapsulation_key_new_panic_free

/-- info: rind.x86_64.witness.mlkemDecapPanicFree witnesses rind.x86_64.mlkem_decapsulate_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness mlkem_decapsulate_panic_free using witness.mlkemDecapPanicFree

/-- info: 'rind.x86_64.mlkem_decapsulate_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mlkem_basemul_k2_generated,
 mlkem_basemul_k3_generated,
 mlkem_basemul_k4_generated,
 mlkem_compress_d10_generated,
 mlkem_compress_d11_generated,
 mlkem_compress_d4_generated,
 mlkem_compress_d5_generated,
 mlkem_frombytes_generated,
 mlkem_intt_generated,
 mlkem_mulcache_compute_generated,
 mlkem_ntt_generated,
 mlkem_reduce_generated,
 mlkem_rej_uniform_vartime_unchecked_generated,
 mlkem_unpack_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_mlkem768_decaps_spec] -/
#guard_msgs in
#print axioms mlkem_decapsulate_panic_free

/-- info: rind.x86_64.witness.xwingCiphertext witnesses rind.x86_64.xwing_ciphertext_new_panic_free; outside facts: [] -/
#guard_msgs in
#check_witness xwing_ciphertext_new_panic_free using witness.xwingCiphertext

/-- info: 'rind.x86_64.xwing_ciphertext_new_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms xwing_ciphertext_new_panic_free

/-- info: rind.x86_64.witness.xwingParseKey witnesses rind.x86_64.xwing_encapsulation_key_new_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   (∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e) ∧
     (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness xwing_encapsulation_key_new_panic_free using witness.xwingParseKey

/-- info: 'rind.x86_64.xwing_encapsulation_key_new_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms xwing_encapsulation_key_new_panic_free

/-- info: rind.x86_64.witness.xwingDecapsulate witnesses rind.x86_64.xwing_decapsulate_panic_free; outside facts: [(∃ e,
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
#check_witness xwing_decapsulate_panic_free using witness.xwingDecapsulate

/-- info: 'rind.x86_64.xwing_decapsulate_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx_ifma_x25519_spec,
 curve25519_x25519_alt_spec_generated,
 curve25519_x25519_spec_generated,
 sha3_keccak_f1600_spec_generated,
 vg_x25519_exchange_spec] -/
#guard_msgs in
#print axioms xwing_decapsulate_panic_free

/-- info: rind.x86_64.witness.dsa.newKey witnesses rind.x86_64.mldsa_public_key_new_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa_public_key_new_panic_free using witness.dsa.newKey

/-- info: 'rind.x86_64.mldsa_public_key_new_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms mldsa_public_key_new_panic_free

/-- info: rind.x86_64.witness.dsa.spkiPanicFree witnesses rind.x86_64.mldsa_public_key_from_spki_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa_public_key_from_spki_panic_free using witness.dsa.spkiPanicFree

/-- info: 'rind.x86_64.mldsa_public_key_from_spki_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms mldsa_public_key_from_spki_panic_free

/-- info: rind.x86_64.witness.dsa.verifyReturns44 witnesses rind.x86_64.mldsa44_verify_panic_free; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa44_verify_panic_free using witness.dsa.verifyReturns44

/-- info: 'rind.x86_64.mldsa44_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms mldsa44_verify_panic_free

/-- info: rind.x86_64.witness.dsa.verifyReturns65 witnesses rind.x86_64.mldsa65_verify_panic_free; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa65_verify_panic_free using witness.dsa.verifyReturns65

/-- info: 'rind.x86_64.mldsa65_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms mldsa65_verify_panic_free

/-- info: rind.x86_64.witness.dsa.verifyReturns87 witnesses rind.x86_64.mldsa87_verify_panic_free; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa87_verify_panic_free using witness.dsa.verifyReturns87

/-- info: 'rind.x86_64.mldsa87_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_pointwise_generated,
 mldsa_poly_use_hint_32_generated,
 mldsa_poly_use_hint_88_generated,
 mldsa_polyz_unpack_17_generated,
 mldsa_polyz_unpack_19_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms mldsa87_verify_panic_free

/-- info: rind.x86_64.witness.dsa.fromSecret44 witnesses rind.x86_64.mldsa44_from_secret_key_panic_free; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa44_from_secret_key_panic_free using witness.dsa.fromSecret44

/-- info: 'rind.x86_64.mldsa44_from_secret_key_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms mldsa44_from_secret_key_panic_free

/-- info: rind.x86_64.witness.dsa.fromSecret65 witnesses rind.x86_64.mldsa65_from_secret_key_panic_free; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa65_from_secret_key_panic_free using witness.dsa.fromSecret65

/-- info: 'rind.x86_64.mldsa65_from_secret_key_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms mldsa65_from_secret_key_panic_free

/-- info: rind.x86_64.witness.dsa.fromSecret87 witnesses rind.x86_64.mldsa87_from_secret_key_panic_free; outside facts: [∃ t,
   low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok (some t),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ g, low.mcdt.Mcdt.enter = Aeneas.Std.Result.ok g,
 ∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness mldsa87_from_secret_key_panic_free using witness.dsa.fromSecret87

/-- info: 'rind.x86_64.mldsa87_from_secret_key_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated,
 mldsa_caddq_generated,
 mldsa_chknorm_generated,
 mldsa_intt_generated,
 mldsa_ntt_generated,
 mldsa_nttunpack_generated,
 mldsa_pointwise_acc_l4_generated,
 mldsa_pointwise_acc_l5_generated,
 mldsa_pointwise_acc_l7_generated,
 mldsa_reduce_generated,
 mldsa_rej_uniform_vartime_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated] -/
#guard_msgs in
#print axioms mldsa87_from_secret_key_panic_free

/-- info: rind.x86_64.witness.slh.verify witnesses rind.x86_64.slhdsa_verify_panic_free; outside facts: [((∃ e,
       low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
     low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
       ∃ t, low.x86_64.sha256_mux.path = Aeneas.Std.Result.ok (low.x86_64.sha256_mux.Path.Shaext t)) ∧
   ∃ t, low.x86_64.cpu.HaveSha256.check = Aeneas.Std.Result.ok t,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ((∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx t)) ∨
       ∃ t, low.x86_64.sha512.path = Aeneas.Std.Result.ok (low.x86_64.sha512.Path.Avx2 t)),
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.x86_64.cpu.HaveAvx2.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.x86_64.cpu.HaveAvx512Vl.check = Aeneas.Std.Result.ok t,
 ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness slhdsa_verify_panic_free using witness.slh.verify

/-- info: 'rind.x86_64.slhdsa_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compress_avx_spec,
 sha256_block_data_order_avx2_generated,
 sha256_compress_blocks_shaext_generated,
 sha256_finish_shaext_generated,
 sha3_keccak4_f1600_spec_generated,
 sha3_keccak_f1600_spec_generated,
 sha512_block_data_order_avx2_generated,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.majority_V._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.permutehi_V._native.bv_decide.ax_1_8,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.permutelo_V._native.bv_decide.ax_1_8,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.shuffle_spec._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpackhi32_V._native.bv_decide.ax_1_8,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpackhi64_V._native.bv_decide.ax_1_8,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpacklo32_V._native.bv_decide.ax_1_8,
 _private.Rind.X86_64.Sha256x8.0.rind.x86_64.sha256x8.unpacklo64_V._native.bv_decide.ax_1_8] -/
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

/-- info: rind.x86_64.witness.md5Digest witnesses rind.x86_64.md5_digest_api_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness md5_digest_api_spec using witness.md5Digest

/-- info: 'rind.x86_64.md5_digest_api_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms md5_digest_api_spec

/-- info: rind.x86_64.witness.md5Context witnesses rind.x86_64.md5_context_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness md5_context_spec using witness.md5Context

/-- info: 'rind.x86_64.md5_context_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms md5_context_spec

/-- info: rind.witness.noArguments witnesses Rind.Argon2.X86_64.dispatch_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.X86_64.dispatch_spec using rind.witness.noArguments

/-- info: 'Rind.Argon2.X86_64.dispatch_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.X86_64.dispatch_spec

/-- info: Rind.Argon2.apiWitness witnesses Rind.Argon2.X86_64.derive_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.X86_64.derive_spec using Rind.Argon2.apiWitness

/-- info: 'Rind.Argon2.X86_64.derive_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.X86_64.derive_spec

/-- info: Rind.Argon2.apiWitness witnesses Rind.Argon2.X86_64.verify_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.X86_64.verify_spec using Rind.Argon2.apiWitness

/-- info: 'Rind.Argon2.X86_64.verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_generated,
 ct_compare_bytes_generated] -/
#guard_msgs in
#print axioms Rind.Argon2.X86_64.verify_spec
