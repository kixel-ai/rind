module
import all Rind.X86_64.Abi.Sha512
import Rind.X86_64.Kraken.Boundary
import all Rind.X86_64.Sha512Bridge

theorem rind.x86_64.sha512_possible {α} [rind.abi.Layout α] {c : rind.x86_64.kraken.Call α} :
    rind.x86_64.Sha512Linked c → rind.x86_64.kraken.Possible c := by
  have ok : Rind.X86_64.Ground.links "K512" rind.x86_64.kraken.Sha512Nohw.code = true := by decide +kernel
  rintro ⟨⟩; exact Rind.X86_64.Ground.possible "K512" (by simp [rind.x86_64.sha512NohwCall]) ok

theorem rind.x86_64.sha2asm.sha512_nohw_timed :
    kraken.Timed kraken.Sha512Nohw.code (Pre .scalar512) (Pub .scalar512) :=
  ⟨_, _, sha512_binds, Rind.X86_64.Ground.sha512_block_data_order_nohw_oblivious⟩

#check_spec_boundary rind.x86_64.sysv_x86_64_call.sha512 using rind.x86_64.sha512_possible
  timed [rind.x86_64.sha2asm.sha512_nohw_timed]
