module
import Rind.Aarch64.Abi.Compare
import all Rind.Aarch64.Abi.VgMlKem
import Rind.Aarch64.Generated.S2nCurve25519
import Rind.Aarch64.WitnessMarks
import Rind.Aarch64.XWingWitnesses
import Rind.BvWitness
import all Rind.Aarch64.Checks.BvCertificates
import all Rind.Aarch64.Curve25519.AssemblyExternal
import all Rind.Aarch64.FunsExternal
import all Rind.FunsExternal

open rind.aarch64

theorem rind.aarch64.witness.xwingEncapsulate (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt)
    (hc : NoCurveIfma) (hf : getrandom.Returns 64#usize) : hypotheses_of% XWing.xwing_encapsulate :=
  xwingEncapsulateOf (o := none) h h3 hm hc hc hf

#check_witness rind.aarch64.XWing.combiner_spec using rind.aarch64.witness.xwingCombiner
#check_witness rind.aarch64.XWing.xwing_generate using rind.aarch64.witness.xwingGenerate
#check_witness rind.aarch64.XWing.xwing_from_seed using rind.aarch64.witness.xwingFromSeed with [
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
    sha3_keccak4_f1600_spec_generated]
#check_witness rind.aarch64.XWing.xwing_encapsulation_key_bytes using rind.aarch64.witness.xwingKeyBytes
#bv_witness rind.aarch64.XWing.xwing_parse_encapsulation_key using rind.aarch64.witness.xwingParseKey with [
    mlkem_reduce_generated,
    mlkem_rej_uniform_vartime_generated,
    mlkem_tobytes_generated,
    sha3_keccak2_f1600_spec_generated,
    sha3_keccak4_f1600_alt_spec_generated,
    sha3_keccak4_f1600_spec_generated,
    sha3_keccak_f1600_alt_spec_generated,
    sha3_keccak_f1600_spec_generated,
    rind.aarch64.aapcs64_call.vgmlkem]
#check_witness rind.aarch64.XWing.xwing_parse_ciphertext using rind.aarch64.witness.xwingParseCiphertext
#bv_witness rind.aarch64.XWing.xwing_encapsulate using rind.aarch64.witness.xwingEncapsulate with [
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
    mlkem_tomont_generated,
    sha3_keccak2_f1600_spec_generated,
    sha3_keccak4_f1600_alt_spec_generated,
    sha3_keccak4_f1600_spec_generated,
    rind.aarch64.aapcs64_call.vgmlkem]
#bv_witness rind.aarch64.XWing.xwing_decapsulate using rind.aarch64.witness.xwingDecapsulate with [
    aapcs64_call.compare,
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
    mlkem_tomont_generated,
    sha3_keccak2_f1600_spec_generated,
    sha3_keccak4_f1600_alt_spec_generated,
    sha3_keccak4_f1600_spec_generated]
#check_witness rind.aarch64.XWingApi.keygen using rind.aarch64.witness.xwingApi.generate
#check_witness rind.aarch64.XWingApi.encapsulate using rind.aarch64.witness.xwingApi.encapsulate with [rind.aarch64.mlkem_tomont_generated]
#check_witness rind.aarch64.XWingApi.decapsulate using rind.aarch64.witness.xwingApi.decapsulate with [
  rind.aarch64.curve25519_x25519base_spec_generated, rind.aarch64.mlkem_tobytes_generated,
  rind.aarch64.mlkem_tomont_generated]
#check_witness rind.aarch64.XWingApi.from_seed using rind.aarch64.witness.xwingApi.fromSeed
#check_witness rind.aarch64.XWingApi.parse_encapsulation_key using rind.aarch64.witness.xwingApi.parse
#check_witness rind.aarch64.XWingApi.from_seed_panic_free using rind.aarch64.witness.xwingApi.fromSeed
#check_witness rind.aarch64.XWingApi.encapsulation_key_new_panic_free using rind.aarch64.witness.xwingApi.parse
#check_witness rind.aarch64.XWingApi.decapsulate_panic_free using rind.aarch64.witness.xwingApi.decapsulate with [
  rind.aarch64.curve25519_x25519base_spec_generated, rind.aarch64.mlkem_tobytes_generated,
  rind.aarch64.mlkem_tomont_generated]
#check_witness rind.aarch64.mlkem_decapsulate_panic_free using rind.aarch64.witness.mlkemDecapPanicFree
#check_witness rind.aarch64.xwing_ciphertext_new_panic_free using rind.aarch64.witness.xwingCiphertext
#bv_witness rind.aarch64.xwing_encapsulation_key_new_panic_free using rind.aarch64.witness.xwingParseKey with [
    mlkem_reduce_generated,
    mlkem_rej_uniform_vartime_generated,
    mlkem_tobytes_generated,
    sha3_keccak2_f1600_spec_generated,
    sha3_keccak4_f1600_alt_spec_generated,
    sha3_keccak4_f1600_spec_generated,
    sha3_keccak_f1600_alt_spec_generated,
    sha3_keccak_f1600_spec_generated,
    rind.aarch64.aapcs64_call.vgmlkem]
#bv_witness rind.aarch64.xwing_decapsulate_panic_free using rind.aarch64.witness.xwingDecapsulate with [
    aapcs64_call.compare,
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
    mlkem_tomont_generated,
    sha3_keccak2_f1600_spec_generated,
    sha3_keccak4_f1600_alt_spec_generated,
    sha3_keccak4_f1600_spec_generated]
