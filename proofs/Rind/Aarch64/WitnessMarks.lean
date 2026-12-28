module
public meta import Rind.HypothesisWitness
public import Rind.WitnessMarks
import all Rind.WitnessMarks
public import Rind.Aarch64.FunsExternal
import all Rind.Aarch64.FunsExternal
public import Rind.Aarch64.Nist.AssemblyExternal
import all Rind.Aarch64.Nist.AssemblyExternal
public import Rind.Aarch64.Curve25519.AssemblyExternal
import all Rind.Aarch64.Curve25519.AssemblyExternal
public import Rind.Aarch64.ChaCha20.FunsExternal
import all Rind.Aarch64.ChaCha20.FunsExternal

-- These proof-only commands record witness assumptions without entering executable imports.
rind_external rind.aarch64.low.mcdt.Mcdt.enter
rind_external rind.aarch64.low.entry.Entry.new_secret
rind_external rind.aarch64.low.entry.Entry.new_public
rind_external rind.aarch64.low.entry.Entry.assert_held
rind_external rind.aarch64.low.entry.Entry.assert_secret_held
rind_external rind.aarch64.low.aarch64.cpu.HaveSha3.check
rind_external rind.aarch64.low.aarch64.cpu.HaveSha3.check_fast
rind_external rind.aarch64.low.aarch64.cpu.HaveCryptoExt.check
rind_external rind.aarch64.low.aarch64.p384_vg.MulBase.check
rind_external rind.aarch64.low.aarch64.p384_vg.Verify.check
rind_external rind.aarch64.low.aarch64.p256_vg.P256.check
rind_external rind.aarch64.low.aarch64.p256_vg.P256.check_public_key
rind_external rind.aarch64.low.aarch64.curve25519_ifma.Curve25519Ifma.check
rind_external rind.aarch64.low.aarch64.curve25519_avx_ifma.Curve25519AvxIfma.check
rind_external rind.aarch64.chacha20.low.aarch64.cpu.HaveSve2.check
