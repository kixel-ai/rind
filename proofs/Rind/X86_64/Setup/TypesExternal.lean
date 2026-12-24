module
public import Rind.X86_64.Kdf.Types
public import Rind.X86_64.Curves.Types
public import Rind.X86_64.XWingApi
@[expose] public section

/-! The live keys inside the eight concrete handles quoted in FunsExternal.
Each alias retains the algorithm's actual key type and private seed slot. -/
namespace rind.x86_64.setup

abbrev high.hpke.MlKem512Private := MlKemApi.DecapsulationKey .ML_KEM_512
abbrev high.hpke.MlKem512Public := MlKemApi.EncapsulationKey .ML_KEM_512
abbrev high.hpke.MlKem768Private := MlKemApi.DecapsulationKey .ML_KEM_768
abbrev high.hpke.MlKem768Public := MlKemApi.EncapsulationKey .ML_KEM_768
abbrev high.hpke.MlKem1024Private := MlKemApi.DecapsulationKey .ML_KEM_1024
abbrev high.hpke.MlKem1024Public := MlKemApi.EncapsulationKey .ML_KEM_1024
abbrev high.hpke.XWingPrivate := XWing.DecapsulationKey
abbrev high.hpke.XWingPublic := XWing.EncapsulationKey

end rind.x86_64.setup
