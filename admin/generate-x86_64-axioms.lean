import Rind.X86_64.RsaMontBinding

#assembly_axiom "../.tmp/prove/assembly-axioms/X86_64/Mul4x.lean"
  "Rind.X86_64.RsaMontBinding" "rind.x86_64.mul4x_spec_generated"
  rind.x86_64.mul4x.bn_mul4x_mont_correct
  rind.x86_64.montBinding.mul4xRun rind.x86_64.montBinding.mul4xCall rind.x86_64.montBinding.mul4xBinding

#assembly_axiom "../.tmp/prove/assembly-axioms/X86_64/Mulx4x.lean"
  "Rind.X86_64.RsaMontBinding" "rind.x86_64.mulx4x_spec_generated"
  rind.x86_64.mulx4x.bn_mulx4x_mont_correct
  rind.x86_64.montBinding.mulx4xRun rind.x86_64.montBinding.mulx4xCall rind.x86_64.montBinding.mulx4xBinding

#assembly_axiom "../.tmp/prove/assembly-axioms/X86_64/Sqr8x.lean"
  "Rind.X86_64.RsaMontBinding" "rind.x86_64.sqr8x_spec_generated"
  rind.x86_64.sqr8xmont.bn_sqr8x_mont_correct
  rind.x86_64.montBinding.sqr8xRun rind.x86_64.montBinding.sqr8xCall rind.x86_64.montBinding.sqr8xBinding

#assembly_axiom "../.tmp/prove/assembly-axioms/X86_64/Sqrx8x.lean"
  "Rind.X86_64.RsaMontBinding" "rind.x86_64.sqrx8x_spec_generated"
  rind.x86_64.sqrx8xmont.bn_sqrx8x_mont_correct
  rind.x86_64.montBinding.sqrx8xRun rind.x86_64.montBinding.sqrx8xCall rind.x86_64.montBinding.sqrx8xBinding
