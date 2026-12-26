module
-- This proof-only module registers witness assumptions after the executable externals compile.
import Rind.Aarch64.ChaCha20.FunsExternal
import Rind.Aarch64.FunsExternal
import Rind.Argon2.FunsExternal
import Rind.Armv7.FunsExternal
import Rind.FunsExternal
import Rind.Mcu.FunsExternal
import Rind.Portable.FunsExternal
import Rind.X86_64.Aes.FunsExternal
import Rind.X86_64.ChaCha20.FunsExternal
import Rind.X86_64.FunsExternal
import Rind.X86_64.Rsa.AssemblyExternal
import Rind.HypothesisWitness

attribute [rind_external]
  getrandom.fillBorrowed
  rind.aarch64.chacha20.low.aarch64.cpu.HaveSve2.check
  rind.aarch64.low.aarch64.cpu.HaveCryptoExt.check
  rind.aarch64.low.aarch64.cpu.HaveSha3.check
  rind.aarch64.low.aarch64.cpu.HaveSha3.check_fast
  rind.aarch64.low.aarch64.curve25519_avx_ifma.Curve25519AvxIfma.check
  rind.aarch64.low.aarch64.curve25519_ifma.Curve25519Ifma.check
  rind.aarch64.low.aarch64.p256_vg.P256.check
  rind.aarch64.low.aarch64.p256_vg.P256.check_public_key
  rind.aarch64.low.aarch64.p384_vg.MulBase.check
  rind.aarch64.low.aarch64.p384_vg.Verify.check
  rind.aarch64.low.entry.Entry.assert_held
  rind.aarch64.low.entry.Entry.assert_secret_held
  rind.aarch64.low.entry.Entry.new_public
  rind.aarch64.low.entry.Entry.new_secret
  rind.aarch64.low.mcdt.Mcdt.enter
  rind.argon2.low.argon2Allocates
  rind.argon2.reserveSucceeds
  rind.armv7.low.arm.cpu.HaveCryptoExt.check
  rind.armv7.low.arm.cpu.HaveNeon.check
  rind.armv7.low.entry.Entry.assert_held
  rind.armv7.low.entry.Entry.assert_secret_held
  rind.armv7.low.entry.Entry.new_public
  rind.armv7.low.entry.Entry.new_secret
  rind.armv7.low.mcdt.Mcdt.enter
  rind.mcu.low.entry.Entry.assert_held
  rind.mcu.low.entry.Entry.new_public
  rind.mcu.low.entry.Entry.new_secret
  rind.portable.low.entry.Entry.assert_held
  rind.portable.low.entry.Entry.assert_secret_held
  rind.portable.low.entry.Entry.new_public
  rind.portable.low.entry.Entry.new_secret
  rind.portable.low.mcdt.Mcdt.enter
  rind.x86_64.aes.low.x86_64.cpu.HaveAesHardware.check
  rind.x86_64.aes.low.x86_64.cpu.HaveAvx512ForAesGcm.check
  rind.x86_64.aes.low.x86_64.cpu.HaveAvxMovbeForAesGcm.check
  rind.x86_64.aes.low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check
  rind.x86_64.build.isLinuxGnu
  rind.x86_64.chacha20.low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open
  rind.x86_64.chacha20.low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal
  rind.x86_64.chacha20.low.x86_64.cpu.HaveIfmaForVgPoly1305.check
  rind.x86_64.chacha20.low.x86_64.cpu.HaveSse41.check
  rind.x86_64.low.entry.Entry.assert_held
  rind.x86_64.low.entry.Entry.assert_secret_held
  rind.x86_64.low.entry.Entry.new_public
  rind.x86_64.low.entry.Entry.new_secret
  rind.x86_64.low.mcdt.Mcdt.enter
  rind.x86_64.low.x86_64.cpu.HaveAvx2.check
  rind.x86_64.low.x86_64.cpu.HaveAvx512ForRsa.check
  rind.x86_64.low.x86_64.cpu.HaveAvx512Vl.check
  rind.x86_64.low.x86_64.cpu.HaveBmi1Bmi2Adx.check
  rind.x86_64.low.x86_64.cpu.HaveBmi2Adx.check
  rind.x86_64.low.x86_64.cpu.HaveSha256.check
  rind.x86_64.low.x86_64.cpu.HaveSsse3.check
  rind.x86_64.low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check
  rind.x86_64.low.x86_64.curve25519_ifma.Curve25519Ifma.check
  rind.x86_64.low.x86_64.mlkem768_vg.Encaps.check
  rind.x86_64.low.x86_64.mlkem768_vg.KeyPair.check
  rind.x86_64.low.x86_64.p256_vg.P256.check
  rind.x86_64.low.x86_64.p256_vg.P256.check_public_key
  rind.x86_64.low.x86_64.p384_vg.MulBase.check
  rind.x86_64.low.x86_64.p384_vg.Verify.check
  rind.x86_64.low.x86_64.sha1_mux.path
  rind.x86_64.low.x86_64.sha256_mux.path
  rind.x86_64.low.x86_64.sha512.path
attribute [rind_dispatch_model rind.x86_64.witness.sha1Model] rind.x86_64.low.x86_64.sha1.sha1_compress_blocks_avx
attribute [rind_dispatch_model rind.x86_64.witness.sha1Model] rind.x86_64.low.x86_64.sha1.sha1_compress_blocks_avx2
attribute [rind_dispatch_model rind.x86_64.witness.sha1Model] rind.x86_64.low.x86_64.sha1.sha1_compress_blocks_shaext
attribute [rind_dispatch_model rind.x86_64.witness.sha1Model] rind.x86_64.low.x86_64.sha1.sha1_compress_blocks_ssse3
attribute [rind_dispatch_model rind.x86_64.witness.sha1PaddedModel] rind.x86_64.low.x86_64.sha1.sha1_compress_padded_shaext
