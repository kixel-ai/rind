module
public meta import Rind.HypothesisWitness
public import Rind.WitnessMarks
import all Rind.WitnessMarks
public import Rind.Armv7.FunsExternal
import all Rind.Armv7.FunsExternal

-- These proof-only commands record witness assumptions without entering executable imports.
rind_external rind.armv7.low.entry.Entry.new_secret
rind_external rind.armv7.low.entry.Entry.new_public
rind_external rind.armv7.low.mcdt.Mcdt.enter
rind_external rind.armv7.low.entry.Entry.assert_held
rind_external rind.armv7.low.entry.Entry.assert_secret_held
rind_external rind.armv7.low.arm.cpu.HaveCryptoExt.check
rind_external rind.armv7.low.arm.cpu.HaveNeon.check
