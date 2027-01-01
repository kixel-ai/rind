module
import all Rind.X86_64.Abi.MixAdd
import all Rind.X86_64.MixAddBridge
import Rind.X86_64.Kraken.Boundary
import Rind.X86_64.Kraken.MixAdd

open Rind.X86_64.Ground (links)

namespace rind.x86_64

theorem mixadd_possible {α} [rind.abi.Layout α] {c : kraken.MemoryBlock α} : MixAddLinked c → c.Possible := by
  have p256 : links "" kraken.P256MixAdd.code = true := by decide +kernel
  have p256_alt : links "" kraken.P256MixAddAlt.code = true := by decide +kernel
  have p384 : links "" kraken.P384MixAdd.code = true := by decide +kernel
  have p384_alt : links "" kraken.P384MixAddAlt.code = true := by decide +kernel
  rintro ⟨⟩
  exacts [kraken.MemoryBlock.possible p256, kraken.MemoryBlock.possible p256_alt, kraken.MemoryBlock.possible p384,
    kraken.MemoryBlock.possible p384_alt]

-- The mixed additions' timing depends on their pointers and RSP.
namespace mixAdd
theorem p256_timed : kraken.Block.Timed kraken.P256MixAdd.code (Pre false) pub :=
  ⟨_, _, p256_binds, Rind.X86_64.Ground.p256_montjmixadd_oblivious⟩
theorem p256_alt_timed : kraken.Block.Timed kraken.P256MixAddAlt.code (Pre false) pub :=
  ⟨_, _, p256_alt_binds, Rind.X86_64.Ground.p256_montjmixadd_alt_oblivious⟩
theorem p384_timed : kraken.Block.Timed kraken.P384MixAdd.code (Pre true) pub :=
  ⟨_, _, p384_binds, Rind.X86_64.Ground.p384_montjmixadd_oblivious⟩
theorem p384_alt_timed : kraken.Block.Timed kraken.P384MixAddAlt.code (Pre true) pub :=
  ⟨_, _, p384_alt_binds, Rind.X86_64.Ground.p384_montjmixadd_alt_oblivious⟩
end mixAdd

end rind.x86_64

#check_spec_boundary rind.x86_64.sysv_x86_64_call.mixadd using rind.x86_64.mixadd_possible
  timed [rind.x86_64.mixAdd.p256_timed, rind.x86_64.mixAdd.p256_alt_timed,
    rind.x86_64.mixAdd.p384_timed, rind.x86_64.mixAdd.p384_alt_timed]
