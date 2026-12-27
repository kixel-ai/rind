module
public meta import Rind.HypothesisWitness
public import Rind.WitnessMarks
import all Rind.WitnessMarks
public import Rind.X86_64.FunsExternal
import all Rind.X86_64.FunsExternal
public import Rind.X86_64.Aes.FunsExternal
import all Rind.X86_64.Aes.FunsExternal
public import Rind.X86_64.ChaCha20.FunsExternal
import all Rind.X86_64.ChaCha20.FunsExternal
public import Rind.X86_64.Rsa.AssemblyExternal
import all Rind.X86_64.Rsa.AssemblyExternal
import all Rind.X86_64.Sha256Witnesses
public import Rind.X86_64.AnyKey.FunsExternal
import all Rind.X86_64.AnyKey.FunsExternal
import all Rind.X86_64.AnyKeyWitness

-- These proof-only commands record witness assumptions without entering executable imports.
rind_external rind.x86_64.build.isLinuxGnu
rind_external rind.x86_64.low.x86_64.cpu.HaveAvx512Vl.check
rind_external rind.x86_64.low.mcdt.Mcdt.enter
rind_external rind.x86_64.low.entry.Entry.new_secret
rind_external rind.x86_64.low.entry.Entry.new_public
rind_external rind.x86_64.low.entry.Entry.assert_held
rind_external rind.x86_64.low.entry.Entry.assert_secret_held
rind_external rind.x86_64.low.x86_64.sha512.path
rind_external rind.x86_64.low.x86_64.cpu.HaveBmi2Adx.check
rind_external rind.x86_64.low.x86_64.mlkem768_vg.Encaps.check
rind_external rind.x86_64.low.x86_64.mlkem768_vg.KeyPair.check
rind_external rind.x86_64.low.x86_64.cpu.HaveAvx2.check
rind_external rind.x86_64.low.x86_64.cpu.HaveSha256.check
rind_external rind.x86_64.low.x86_64.cpu.HaveSsse3.check
rind_external rind.x86_64.low.x86_64.sha1_mux.path
rind_external rind.x86_64.low.x86_64.sha256_mux.path
rind_dispatch_model rind.x86_64.low.x86_64.sha1.sha1_compress_blocks_shaext := rind.x86_64.witness.sha1Model
rind_dispatch_model rind.x86_64.low.x86_64.sha1.sha1_compress_blocks_avx2 := rind.x86_64.witness.sha1Model
rind_dispatch_model rind.x86_64.low.x86_64.sha1.sha1_compress_blocks_avx := rind.x86_64.witness.sha1Model
rind_dispatch_model rind.x86_64.low.x86_64.sha1.sha1_compress_blocks_ssse3 := rind.x86_64.witness.sha1Model
rind_dispatch_model rind.x86_64.low.x86_64.sha1.sha1_compress_padded_shaext := rind.x86_64.witness.sha1PaddedModel
rind_dispatch_model rind.x86_64.anykey.mid.mldsa.MlDsa44.Insts.RindMidMldsaParamsArrayU81312ArrayU82560ArrayU82420.keygen := rind.x86_64.witness.mldsa44Keygen
rind_dispatch_model rind.x86_64.anykey.mid.mldsa.MlDsa44.Insts.RindMidMldsaParamsArrayU81312ArrayU82560ArrayU82420.public_key_from_secret := rind.x86_64.witness.mldsa44Load
rind_dispatch_model rind.x86_64.anykey.mid.mldsa.MlDsa65.Insts.RindMidMldsaParamsArrayU81952ArrayU84032ArrayU83309.keygen := rind.x86_64.witness.mldsa65Keygen
rind_dispatch_model rind.x86_64.anykey.mid.mldsa.MlDsa65.Insts.RindMidMldsaParamsArrayU81952ArrayU84032ArrayU83309.public_key_from_secret := rind.x86_64.witness.mldsa65Load
rind_dispatch_model rind.x86_64.anykey.mid.mldsa.MlDsa87.Insts.RindMidMldsaParamsArrayU82592ArrayU84896ArrayU84627.keygen := rind.x86_64.witness.mldsa87Keygen
rind_dispatch_model rind.x86_64.anykey.mid.mldsa.MlDsa87.Insts.RindMidMldsaParamsArrayU82592ArrayU84896ArrayU84627.public_key_from_secret := rind.x86_64.witness.mldsa87Load
rind_external rind.x86_64.low.x86_64.p384_vg.MulBase.check
rind_external rind.x86_64.low.x86_64.p384_vg.Verify.check
rind_external rind.x86_64.low.x86_64.p256_vg.P256.check
rind_external rind.x86_64.low.x86_64.p256_vg.P256.check_public_key
rind_external rind.x86_64.low.x86_64.curve25519_ifma.Curve25519Ifma.check
rind_external rind.x86_64.low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check
rind_external rind.x86_64.aes.low.x86_64.cpu.HaveAesHardware.check
rind_external rind.x86_64.aes.low.x86_64.cpu.HaveAvxMovbeForAesGcm.check
rind_external rind.x86_64.aes.low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check
rind_external rind.x86_64.aes.low.x86_64.cpu.HaveAvx512ForAesGcm.check
rind_external rind.x86_64.chacha20.low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal
rind_external rind.x86_64.chacha20.low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open
rind_external rind.x86_64.chacha20.low.x86_64.cpu.HaveSse41.check
rind_external rind.x86_64.chacha20.low.x86_64.cpu.HaveIfmaForVgPoly1305.check
rind_external rind.x86_64.low.x86_64.cpu.HaveAvx512ForRsa.check
rind_external rind.x86_64.low.x86_64.cpu.HaveBmi1Bmi2Adx.check
