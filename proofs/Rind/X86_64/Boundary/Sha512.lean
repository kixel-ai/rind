module
import all Rind.X86_64.Abi.Sha512
import Rind.X86_64.Boundary
import all Rind.X86_64.Kraken.Calls
import all Rind.X86_64.Kraken.Oblivious
import all Rind.X86_64.Sha512Bridge

theorem rind.x86_64.sha512_possible {α} [rind.abi.Layout α] {c : rind.x86_64.kraken.Call α} :
    rind.x86_64.Sha512Linked c → rind.x86_64.kraken.Possible c := by
  have ok : Rind.X86_64.Ground.links "K512" rind.x86_64.kraken.Sha512Nohw.code = true := by decide +kernel
  rintro ⟨⟩; exact Rind.X86_64.Ground.possible "K512" (by simp [rind.x86_64.sha512NohwCall]) ok

-- Kraken's calls name the release's code, which `binds` holds to the text of the proof.
def rind.x86_64.kraken.Timed (code : List kraken.Line) (Pre : Rind.X86_64.State → Prop)
    (Pub : Rind.X86_64.State → Rind.X86_64.State → Prop) : Prop :=
  ∃ N prog, Rind.X86_64.Ground.binds N prog code = true ∧ Rind.X86_64.Ground.ObliviousCall N prog Pre Pub
theorem rind.x86_64.sha2asm.sha512_nohw_timed :
    kraken.Timed kraken.Sha512Nohw.code (Pre .scalar512) (Pub .scalar512) :=
  ⟨_, _, sha512_binds, Rind.X86_64.Ground.sha512_block_data_order_nohw_oblivious⟩

instance : rind.abi.CallModel @rind.x86_64.kraken.Call.mk @rind.x86_64.kraken.Timed 0 := ⟨⟩

#check_spec_boundary rind.x86_64.sysv_x86_64_call.sha512 using rind.x86_64.sha512_possible
  timed [rind.x86_64.sha2asm.sha512_nohw_timed]
