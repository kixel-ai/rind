module
import all Rind.X86_64.Abi.Sha1
import Rind.X86_64.Kraken.Boundary
import all Rind.X86_64.Sha1Bridge
import all Rind.X86_64.Sha1Proof

theorem rind.x86_64.sha1_possible {α} [rind.abi.Layout α] {c : rind.x86_64.kraken.Call α} :
    rind.x86_64.Sha1Linked c → rind.x86_64.kraken.Possible c := by
  -- The code names no symbol, so any name will do.
  have ok : Rind.X86_64.Ground.links "" rind.x86_64.kraken.Sha1Nohw.code = true := by decide +kernel
  rintro ⟨⟩; exact Rind.X86_64.Ground.possible "" (by simp [rind.x86_64.sha1NohwCall]) ok

-- SHA-1's timing depends on its pointers, the block count and RSP.
theorem rind.x86_64.sha1.nohw_timed : kraken.Timed kraken.Sha1Nohw.code Pre Pub :=
  ⟨_, _, nohw_binds, Rind.X86_64.Ground.sha1_block_data_order_nohw_oblivious⟩

#check_spec_boundary rind.x86_64.sysv_x86_64_call.sha1 using rind.x86_64.sha1_possible
  timed [rind.x86_64.sha1.nohw_timed]
#check_spec_boundary rind.x86_64.sha1.correct
