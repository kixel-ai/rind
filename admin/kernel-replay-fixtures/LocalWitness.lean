module
public import Rind.HypothesisWitness

public theorem rind.test.contract : True := trivial
#check_witness rind.test.contract using rind.witness.noArguments
