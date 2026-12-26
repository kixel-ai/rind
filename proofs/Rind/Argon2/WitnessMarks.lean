module
public meta import Rind.HypothesisWitness
public import Rind.WitnessMarks
import all Rind.WitnessMarks
public import Rind.Argon2.FunsExternal
import all Rind.Argon2.FunsExternal

-- These proof-only commands record witness assumptions without entering executable imports.
rind_external rind.argon2.reserveSucceeds
rind_external rind.argon2.low.argon2Allocates
