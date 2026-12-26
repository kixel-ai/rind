module
public meta import Rind.HypothesisWitness
public import Rind.WitnessMarks
import all Rind.WitnessMarks
public import Rind.Portable.FunsExternal
import all Rind.Portable.FunsExternal

-- These proof-only commands record witness assumptions without entering executable imports.
rind_external rind.portable.low.entry.Entry.new_secret
rind_external rind.portable.low.entry.Entry.assert_held
rind_external rind.portable.low.entry.Entry.assert_secret_held
rind_external rind.portable.low.entry.Entry.new_public
rind_external rind.portable.low.mcdt.Mcdt.enter
