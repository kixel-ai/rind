module
public import Rind.X86_64.Kdf.Types
public import Rind.X86_64.Curves.Types
-- BEGIN assembly
public import Rind.X86_64.XWingApi
-- END assembly
@[expose] public section

-- BEGIN assembly
/-! The live keys inside the eight concrete handles quoted in FunsExternal.
Each alias retains the algorithm's actual key type and private seed slot. -/
-- END assembly
-- armv7: /-! The eight concrete post-quantum handles, opaque here: this target proves
-- armv7: only the DHKEM, whose dispatch the translated enum matches select. -/
namespace rind.x86_64.setup

-- BEGIN assembly
abbrev high.hpke.MlKem512Private := high.kem.Impl.DecapsulationKey (MlKemApi.alg .ML_KEM_512)
abbrev high.hpke.MlKem512Public := high.kem.Impl.EncapsulationKey (MlKemApi.alg .ML_KEM_512)
abbrev high.hpke.MlKem768Private := high.kem.Impl.DecapsulationKey (MlKemApi.alg .ML_KEM_768)
abbrev high.hpke.MlKem768Public := high.kem.Impl.EncapsulationKey (MlKemApi.alg .ML_KEM_768)
abbrev high.hpke.MlKem1024Private := high.kem.Impl.DecapsulationKey (MlKemApi.alg .ML_KEM_1024)
abbrev high.hpke.MlKem1024Public := high.kem.Impl.EncapsulationKey (MlKemApi.alg .ML_KEM_1024)
abbrev high.hpke.XWingPrivate := high.kem.Impl.DecapsulationKey XWingApi.xwing
abbrev high.hpke.XWingPublic := high.kem.Impl.EncapsulationKey XWingApi.xwing
-- END assembly
-- armv7: opaque high.hpke.MlKem512Private : Type
-- armv7: opaque high.hpke.MlKem512Public : Type
-- armv7: opaque high.hpke.MlKem768Private : Type
-- armv7: opaque high.hpke.MlKem768Public : Type
-- armv7: opaque high.hpke.MlKem1024Private : Type
-- armv7: opaque high.hpke.MlKem1024Public : Type
-- armv7: opaque high.hpke.XWingPrivate : Type
-- armv7: opaque high.hpke.XWingPublic : Type

end rind.x86_64.setup
