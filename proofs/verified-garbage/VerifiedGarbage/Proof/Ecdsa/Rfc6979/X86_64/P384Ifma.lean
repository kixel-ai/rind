module

public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.P384Adx
public import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.VerifiedIfma
import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.LitIfma
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.P384Adx
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.VerifiedIfma
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.LitIfma
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit

/-!
# Deterministic ECDSA on x86-64: P-384 with AVX512_IFMA

As `P384Adx.lean`, with `vg_ecdsa_p384_sign_k_ifma`, the same signature with
`[k]G` in vectors.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Rfc6979.X86_64

open VG VG.X86_64

/-- The tests of the instructions of `signP384Ifma`. -/
theorem p384i_bits : Impl.Ecdsa.X86_64.signP384Ifma.allInstrs (hasBits (bMx + bSp + bNs)) = true := by
  lit_decide

/-- P-384 with AVX512_IFMA, with the group law `hL`, the comb's tables `hT`
and the inversions' soundness `hI`. -/
def p384i (hL : Weierstrass.Law Spec.P384.curve)
    (hT : Weierstrass.CombOkW Spec.P384.curve 7 55 Impl.P384.p384Comb7 Impl.P384.p384Comb7Start)
    (hI : Weierstrass.X86_64.InvSounds) : RfcCurve where
  E := Impl.Ecdsa.X86_64.p384x
  inst := Spec.Ecdsa.P384.inst
  curve := rfl
  big := false
  sizes := ⟨.inr (.inl rfl), .inl rfl, p384_nBits, by decide +kernel⟩
  n_lt := by decide +kernel
  sh := 0
  sh_eq := Proof.Ecdsa.X86_64.P384.p384x_sh
  coreN := "vg_ecdsa_p384_sign_k" ++ "_ifma"
  coreC := Impl.Ecdsa.X86_64.signP384Ifma
  coreX := by rw [coreK_p384x]; exact Proof.Ecdsa.X86_64.P384.sign_call_x86_ifma hL hT hI
  coreCT := by rw [coreK_p384x]; exact Proof.Ecdsa.X86_64.P384.sign_ct_ifma
  coreNs := Code.noRsp_of_bits rfl p384i_bits
  coreSp := Code.sp_of_bits rfl p384i_bits
  coreMx := Code.noMx_of_bits rfl p384i_bits
  coreD := by lit_decide
  blk := by exact p384_blk

/-- `vg_ecdsa_p384_sign_ifma`, with the tables of `vs`. -/
theorem p384Ti_verified (hL : Weierstrass.Law Spec.P384.curve)
    (hT : Weierstrass.CombOkW Spec.P384.curve 7 55 Impl.P384.p384Comb7 Impl.P384.p384Comb7Start)
    (hI : Weierstrass.X86_64.InvSounds)
    (vs : List Proof.Pbkdf2.Md.X86_64.MdHash) (h : OK vs ∧ "VG_P384_COMB" ∉ Proof.HmacTable.X86_64.names vs) :
    Verified X86_64.target (signCodeT (p384i hL hT hI) Spec.Ecdsa.Rfc6979.Curves.p384.tries vs)
      (specK Spec.Ecdsa.Rfc6979.Curves.p384 Impl.Ecdsa.X86_64.p384.combConsts vs) := by
  have hsat := sat_one (T := Spec.Ecdsa.Rfc6979.Curves.p384) h.1 Proof.Ecdsa.X86_64.P384.satMem h.2
    (by rw [Proof.Ecdsa.X86_64.P384.p384W_length]; decide) Proof.Ecdsa.X86_64.P384.satMem_held (by decide) rfl
  exact signT_verified ⟨rfl, by decide, by decide⟩ rfl h.1 hsat

theorem p384i_stub (hL : Weierstrass.Law Spec.P384.curve) (hT : Weierstrass.CombOkW Spec.P384.curve 7 55 Impl.P384.p384Comb7 Impl.P384.p384Comb7Start)
    (hI : Weierstrass.X86_64.InvSounds) : SignStubE (p384i hL hT hI) Spec.Ecdsa.Rfc6979.Curves.p384.tries := by
  dsimp only [SignStubE, SignStubV, cfgS, cfgT, p384i]; exact ⟨by lit_decide, by lit_decide⟩

/-- `vg_ecdsa_p384_sign_ifma`, with the tables of `vs`, as emitted (`Impl.Ecdsa.Rfc6979.X86_64.Fn.signEvex`), its
cleanup included, meets its contract in constant time and returns without secret residue. -/
theorem p384Ti_scrubbed (hL : Weierstrass.Law Spec.P384.curve) (hT : Weierstrass.CombOkW Spec.P384.curve 7 55 Impl.P384.p384Comb7 Impl.P384.p384Comb7Start)
    (hI : Weierstrass.X86_64.InvSounds) (vs : List Proof.Pbkdf2.Md.X86_64.MdHash) (h : OK vs ∧ "VG_P384_COMB" ∉ Proof.HmacTable.X86_64.names vs)
    (hu : ∀ w ∈ vs, Proof.HmacTable.X86_64.HmacUp w) :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.Rfc6979.X86_64.Fn.signEvex (cfgT (p384i hL hT hI) Spec.Ecdsa.Rfc6979.Curves.p384.tries vs))
      (specK Spec.Ecdsa.Rfc6979.Curves.p384 Impl.Ecdsa.X86_64.p384.combConsts vs) 32 :=
  signEvex_scrubbed (api := Spec.Ecdsa.Rfc6979.Curves.p384SignApi)
    { tables := [("hmac", Proof.HmacTable.X86_64.tables vs)]
      code := signCodeT (p384i hL hT hI) Spec.Ecdsa.Rfc6979.Curves.p384.tries vs
      verified := p384Ti_verified hL hT hI vs h
      spSafe := signCode_sp _ _ _ }
    (signOut _ Impl.Ecdsa.X86_64.p384.combConsts _ _) rfl rfl hu (p384i_stub hL hT hI)

theorem p384Ti_spSafe (hL : Weierstrass.Law Spec.P384.curve) (hT : Weierstrass.CombOkW Spec.P384.curve 7 55 Impl.P384.p384Comb7 Impl.P384.p384Comb7Start)
    (hI : Weierstrass.X86_64.InvSounds) (vs : List Proof.Pbkdf2.Md.X86_64.MdHash) :
    (Impl.Ecdsa.Rfc6979.X86_64.Fn.signEvex (cfgT (p384i hL hT hI) Spec.Ecdsa.Rfc6979.Curves.p384.tries vs)).all
      (fun i => !VG.X86_64.isa.writesSp i) = true :=
  X86_64.Scrub.scrubKs_spSafe (signCode_sp _ _ _)

end VG.Proof.Ecdsa.Rfc6979.X86_64
