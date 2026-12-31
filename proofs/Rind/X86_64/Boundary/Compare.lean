module
import all Rind.X86_64.Abi.Compare
import all Rind.X86_64.CtEqualBindings
import Rind.X86_64.Kraken.Boundary

theorem rind.x86_64.compare_possible {c : rind.x86_64.kraken.Block} :
    rind.x86_64.CompareLinked c → c.Possible := by
  have ok : Rind.X86_64.Ground.links "" rind.x86_64.kraken.Compare.code = true := by decide +kernel
  rintro ⟨⟩; exact rind.x86_64.kraken.Block.possible (by simp [rind.x86_64.compare16Call]) ok

-- Comparing 16 bytes, all in registers, has one trace.
theorem rind.x86_64.compare.ct_compare_16_timed : kraken.Block.Timed kraken.Compare.code FixedPre fun _ _ => True :=
  ⟨_, _, ct_compare_16_binds, Rind.X86_64.Ground.ct_compare_16_oblivious⟩

#check_spec_boundary rind.x86_64.sysv_x86_64_call.compare using rind.x86_64.compare_possible
  timed [rind.x86_64.compare.ct_compare_16_timed]
