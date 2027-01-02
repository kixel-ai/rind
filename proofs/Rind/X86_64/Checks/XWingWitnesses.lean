module
import Rind.X86_64.Abi.Compare
import Rind.X86_64.Abi.Keccak
import Rind.X86_64.Generated.S2nMlKem
import Rind.X86_64.Generated.S2nSha3
import Rind.X86_64.WitnessMarks
import Rind.X86_64.XWingWitnesses
import all Rind.FunsExternal
import all Rind.X86_64.Curve25519.AssemblyExternal
import all Rind.X86_64.FunsExternal
import all Rind.X86_64.MlKem.AssemblyExternal

open rind.x86_64

theorem rind.x86_64.witness.xwingEncapsulate (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt)
    (hc : NoCurveIfma) (ha : NoAvxIfma) (hk : xwingApi.KeyProbe) (he : xwingApi.EncapsProbe)
    (hf : getrandom.Returns 64#usize) : hypotheses_of% XWing.xwing_encapsulate :=
  xwingEncapsulateOf (o := none) h h3 hm hc ⟨hc, fun _ => ⟨none, ha⟩⟩ (xwingApi.checks hk)
    (xwingApi.encapsChecks he) hf

#check_witness rind.x86_64.XWing.combiner_spec using rind.x86_64.witness.xwingCombiner
#check_witness rind.x86_64.XWing.xwing_generate using rind.x86_64.witness.xwingGenerate
#check_witness rind.x86_64.XWing.xwing_from_seed using rind.x86_64.witness.xwingFromSeed with [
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
    sysv_x86_64_call.keccak,
    sysv_x86_64_call.vgmlkem]
#check_witness rind.x86_64.XWing.xwing_encapsulation_key_bytes using rind.x86_64.witness.xwingKeyBytes
#check_witness rind.x86_64.XWing.xwing_parse_encapsulation_key using rind.x86_64.witness.xwingParseKey with [
    mlkem_frombytes_generated,
    mlkem_reduce_generated,
    mlkem_rej_uniform_vartime_unchecked_generated,
    mlkem_tobytes_generated,
    mlkem_unpack_generated,
    sha3_keccak4_f1600_spec_generated,
    sha3_keccak_f1600_spec_generated,
    sysv_x86_64_call.keccak,
    sysv_x86_64_call.vgmlkem]
#check_witness rind.x86_64.XWing.xwing_parse_ciphertext using rind.x86_64.witness.xwingParseCiphertext
#check_witness rind.x86_64.XWing.xwing_encapsulate using rind.x86_64.witness.xwingEncapsulate with [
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
    mlkem_tomont_generated,
    mlkem_unpack_generated,
    sha3_keccak4_f1600_spec_generated,
    sysv_x86_64_call.keccak,
    sysv_x86_64_call.vgmlkem]
#check_witness rind.x86_64.XWing.xwing_decapsulate using rind.x86_64.witness.xwingDecapsulate with [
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
    mlkem_tomont_generated,
    mlkem_unpack_generated,
    sha3_keccak4_f1600_spec_generated,
    sysv_x86_64_call.compare,
    sysv_x86_64_call.keccak,
    sysv_x86_64_call.vgmlkem]
#check_witness rind.x86_64.XWingApi.keygen using rind.x86_64.witness.xwingApi.generate
#check_witness rind.x86_64.XWingApi.encapsulate using rind.x86_64.witness.xwingApi.encapsulate with [
  rind.x86_64.mlkem_tomont_generated]
#check_witness rind.x86_64.XWingApi.decapsulate using rind.x86_64.witness.xwingApi.decapsulate with [
  rind.x86_64.curve25519_x25519base_alt_spec_generated, rind.x86_64.curve25519_x25519base_spec_generated,
  rind.x86_64.mlkem_tobytes_generated, rind.x86_64.mlkem_tomont_generated]
#check_witness rind.x86_64.XWingApi.from_seed using rind.x86_64.witness.xwingApi.fromSeed
#check_witness rind.x86_64.XWingApi.parse_encapsulation_key using rind.x86_64.witness.xwingApi.parse
#check_witness rind.x86_64.XWingApi.from_seed_panic_free using rind.x86_64.witness.xwingApi.fromSeed
#check_witness rind.x86_64.XWingApi.encapsulation_key_new_panic_free using rind.x86_64.witness.xwingApi.parse
#check_witness rind.x86_64.XWingApi.decapsulate_panic_free using rind.x86_64.witness.xwingApi.decapsulate with [
  rind.x86_64.curve25519_x25519base_alt_spec_generated, rind.x86_64.curve25519_x25519base_spec_generated,
  rind.x86_64.mlkem_tobytes_generated, rind.x86_64.mlkem_tomont_generated]
#check_witness rind.x86_64.mlkem_decapsulate_panic_free using rind.x86_64.witness.mlkemDecapPanicFree
#check_witness rind.x86_64.xwing_ciphertext_new_panic_free using rind.x86_64.witness.xwingCiphertext
#check_witness rind.x86_64.xwing_encapsulation_key_new_panic_free using rind.x86_64.witness.xwingParseKey with [
    mlkem_frombytes_generated,
    mlkem_reduce_generated,
    mlkem_rej_uniform_vartime_unchecked_generated,
    mlkem_tobytes_generated,
    mlkem_unpack_generated,
    sha3_keccak4_f1600_spec_generated,
    sha3_keccak_f1600_spec_generated,
    sysv_x86_64_call.keccak,
    sysv_x86_64_call.vgmlkem]
#check_witness rind.x86_64.xwing_decapsulate_panic_free using rind.x86_64.witness.xwingDecapsulate with [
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
    mlkem_tomont_generated,
    mlkem_unpack_generated,
    sha3_keccak4_f1600_spec_generated,
    sysv_x86_64_call.compare,
    sysv_x86_64_call.keccak,
    sysv_x86_64_call.vgmlkem]

theorem rind.x86_64.witness.keyPairProbeOfCheck (h : xwingApi.KeyProbe) :
    hypotheses_of% rind.x86_64.MlKemLayout.keyPairProbe_of_check := ⟨rfl, ⟨h, trivial⟩⟩
#check_witness rind.x86_64.MlKemLayout.keyPairProbe_of_check using rind.x86_64.witness.keyPairProbeOfCheck

theorem rind.x86_64.witness.encapsProbeOfChecks (h : xwingApi.EncapsProbe) :
    hypotheses_of% rind.x86_64.MlKemLayout.encapsProbe_of_checks := ⟨rfl, ⟨h, trivial⟩⟩
#check_witness rind.x86_64.MlKemLayout.encapsProbe_of_checks using rind.x86_64.witness.encapsProbeOfChecks
