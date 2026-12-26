module
public meta import Rind.HypothesisWitness
public import Rind.WitnessMarks
import all Rind.WitnessMarks
public import Rind.Mcu.FunsExternal
import all Rind.Mcu.FunsExternal

-- These proof-only commands record witness assumptions without entering executable imports.
rind_external rind.mcu.low.entry.Entry.new_secret
rind_external rind.mcu.low.entry.Entry.new_public
rind_external rind.mcu.low.entry.Entry.assert_held
