module
public meta import Rind.HypothesisWitness
public import Rind.WitnessMarks
import all Rind.WitnessMarks
public import Rind.X86_64.FunsExternal
import all Rind.X86_64.FunsExternal
public import Rind.X86_64.Nist.AssemblyExternal
import all Rind.X86_64.Nist.AssemblyExternal
public import Rind.X86_64.MlKem.AssemblyExternal
import all Rind.X86_64.MlKem.AssemblyExternal
public import Rind.X86_64.Hash.FunsExternal
import all Rind.X86_64.Hash.FunsExternal
public import Rind.X86_64.Curve25519.AssemblyExternal
import all Rind.X86_64.Curve25519.AssemblyExternal
public import Rind.X86_64.Aes.FunsExternal
import all Rind.X86_64.Aes.FunsExternal
public import Rind.X86_64.ChaCha20.FunsExternal
import all Rind.X86_64.ChaCha20.FunsExternal
public import Rind.X86_64.Rsa.AssemblyExternal
import all Rind.X86_64.Rsa.AssemblyExternal
import all Rind.X86_64.Sha256Witnesses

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
rind_dispatch_model rind.x86_64.low.x86_64.sha1.sha1_compress_padded_shaext := rind.x86_64.witness.sha1PaddedModel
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
