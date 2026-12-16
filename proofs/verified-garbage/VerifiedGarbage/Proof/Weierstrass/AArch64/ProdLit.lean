module

public import VerifiedGarbage.Impl.Weierstrass.AArch64
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Impl.Weierstrass.AArch64
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit

/-! Literals of the Brainpool fields' shared products. -/

@[expose] public section
namespace VG.Proof.Weierstrass.AArch64.ProdLit
open VG.Impl.Weierstrass.AArch64

materialize_code brainpoolp224r1 := prodBody ⟨4, 16306726568708391169, 64, "vg_brainpoolp224r1_prod"⟩
materialize_code brainpoolp256r1 := prodBody ⟨4, 14314504021056784825, 64, "vg_brainpoolp256r1_prod"⟩
materialize_code brainpoolp320r1 := prodBody ⟨5, 4404128606415658601, 64, "vg_brainpoolp320r1_prod"⟩
materialize_code brainpoolp384r1 := prodBody ⟨6, 11128018014536910885, 64, "vg_brainpoolp384r1_prod"⟩
materialize_code brainpoolp512r1 := prodBody ⟨8, 9483228555485245381, 64, "vg_brainpoolp512r1_prod"⟩
materialize_code brainpoolp320r1n := prodBody ⟨5, 7873107118627373583, 104, "vg_brainpoolp320r1_prod_n"⟩

end VG.Proof.Weierstrass.AArch64.ProdLit
