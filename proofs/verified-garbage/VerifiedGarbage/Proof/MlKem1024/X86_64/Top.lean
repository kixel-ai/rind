module

public import VerifiedGarbage.Proof.MlKem.Scrubbed
public import VerifiedGarbage.Impl.MlKem1024.X86_64.Kem
public import VerifiedGarbage.Proof.MlKem.X86_64.Narrow
meta import VerifiedGarbage.Proof.MlKem.X86_64.Narrow
import VerifiedGarbage.Proof.MlKem1024.X86_64.Calls
public import VerifiedGarbage.Spec.MlKem.Contract1024
public import VerifiedGarbage.Spec.MlKem.EncapsH
public import VerifiedGarbage.Proof.MlKem.X86_64.DjP16
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlKem.X86_64.NttR.RunA16
meta import VerifiedGarbage.Impl.MlKem1024.X86_64.Kem
meta import VerifiedGarbage.Proof.MlKem1024.X86_64.Calls
meta import VerifiedGarbage.Spec.MlKem.Contract1024
meta import VerifiedGarbage.Spec.MlKem.EncapsH
meta import VerifiedGarbage.Proof.MlKem.X86_64.DjP16
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.MlKem.X86_64.NttR.RunA16
public import VerifiedGarbage.Proof.MlKem.X86_64.FragKpke
import VerifiedGarbage.Proof.MlKem1024.X86_64.KpkeKgV
import VerifiedGarbage.Proof.MlKem1024.X86_64.KpkeEncV
import VerifiedGarbage.Proof.MlKem1024.X86_64.KpkeDecV
import VerifiedGarbage.Proof.MlKem.X86_64.NttR.Lit
public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
meta import VerifiedGarbage.Proof.MlKem.X86_64.FragKpke
meta import VerifiedGarbage.Proof.MlKem1024.X86_64.KpkeKgV
meta import VerifiedGarbage.Proof.MlKem1024.X86_64.KpkeEncV
meta import VerifiedGarbage.Proof.MlKem1024.X86_64.KpkeDecV
meta import VerifiedGarbage.Proof.MlKem.X86_64.NttR.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.InstrBits

/-! ### `MlKem1024.X86_64.KpkeOk`, which only this module used -/

section

/-! # ML-KEM-1024 on x86-64: the K-PKE functions, safe to call -/

@[expose] public section

namespace VG.Proof.MlKem1024.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64 VG.Impl.MlKem1024.X86_64
open VG.Proof.MlKem.X86_64

/-- `CalleeOk` from its proofs and the checks of every instruction, which
the kernel evaluates at once, building the code once. -/
theorem calleeOk_of {k : Contract isa} {c : Prog isa}
    (ok : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (ct : ConstantTime isa k.pre k.pub c)
    (h : (c.allInstrs (fun i => !Taint.clobbers i .rsp) && c.depth == 0 && ctlOk c &&
      c.allInstrs (fun i => !isa.writesSp i)) = true) : CalleeOk k c := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨ok, ct, nosp_of h.1.1.1, h.1.1.2, h.1.2, Code.all_of_allInstrs h.2⟩

/-- `calleeOk_of`, from the tests of every instruction in one walk of the
code, with one match for each instruction
(`Proof/Framework/X86_64/InstrBits.lean`). -/
theorem calleeOk_of_bits {k : Contract isa} {c : Prog isa}
    (ok : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (ct : ConstantTime isa k.pre k.pub c)
    (h : (c.allInstrs (hasBits (bSp + bNs)) && c.depth == 0 && ctlOk c) = true) : CalleeOk k c := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨ok, ct, nosp_of (Code.noRsp_of_bits (m := bSp + bNs) rfl h.1.1), h.1.2, h.2,
    Code.spSafe_of_bits (m := bSp + bNs) rfl h.1.1⟩

/-- The three functions' checks, in one declaration: the kernel evaluates the
code they share once. -/
theorem kpke1024_checks :
    ((KMul.avx2.kg kem1024).allInstrs (hasBits (bSp + bNs)) &&
      (KMul.avx2.kg kem1024).depth == 0 && ctlOk (KMul.avx2.kg kem1024)) = true ∧
    ((KMul.avx512.kg kem1024).allInstrs (hasBits (bSp + bNs)) &&
      (KMul.avx512.kg kem1024).depth == 0 && ctlOk (KMul.avx512.kg kem1024)) = true ∧
    ((KMul.avx2.enc kem1024).allInstrs (hasBits (bSp + bNs)) &&
      (KMul.avx2.enc kem1024).depth == 0 && ctlOk (KMul.avx2.enc kem1024)) = true ∧
    ((KMul.avx512.enc kem1024).allInstrs (hasBits (bSp + bNs)) &&
      (KMul.avx512.enc kem1024).depth == 0 && ctlOk (KMul.avx512.enc kem1024)) = true ∧
    ((KMul.avx2.dec kem1024).allInstrs (hasBits (bSp + bNs)) &&
      (KMul.avx2.dec kem1024).depth == 0 && ctlOk (KMul.avx2.dec kem1024)) = true ∧
    ((KMul.avx512.dec kem1024).allInstrs (hasBits (bSp + bNs)) &&
      (KMul.avx512.dec kem1024).depth == 0 && ctlOk (KMul.avx512.dec kem1024)) = true := by
  lit_decide

theorem KpkeOk.k1024 : KpkeOk kem1024 where
  kg := fun {M} => calleeOk_of_bits (kpkeKg1024_correct M) (kpkeKg1024_ct M) (match M with
    | .avx2 => kpke1024_checks.1
    | .avx512 => kpke1024_checks.2.1)
  enc := fun {M} => calleeOk_of_bits (kpkeEnc1024_correct M) (kpkeEnc1024_ct M) (match M with
    | .avx2 => kpke1024_checks.2.2.1
    | .avx512 => kpke1024_checks.2.2.2.1)
  dec := fun {M} => calleeOk_of_bits (kpkeDec1024_correct M) (kpkeDec1024_ct M) (match M with
    | .avx2 => kpke1024_checks.2.2.2.2.1
    | .avx512 => kpke1024_checks.2.2.2.2.2)

end VG.Proof.MlKem1024.X86_64

end

end

/-!
# ML-KEM-1024 on x86-64: `vg_mlkem1024_keygen`, `vg_mlkem1024_encaps_h` and `vg_mlkem1024_decaps`

The proofs for any parameter set (`Proof/MlKem/X86_64/EncTop.lean`,
`EcTop.lean`, `DcTop.lean`) for ML-KEM-1024 (`kem1024`): its layout passes
their checks, evaluated here, it calls `vg_mlkem1024_compress_encode` and
`vg_mlkem1024_decode_decompress` for its widths (or their AVX2
implementations, with the codecs `Codecs.avx2` of its other primitives), and
the shared contracts imply the contracts the proofs are written against.
-/

@[expose] public section

namespace VG.Proof.MlKem1024.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64 VG.Impl.MlKem1024.X86_64
open VG.Proof.MlKem VG.Proof.MlKem.X86_64
open VG.Spec.MlKem

theorem kemWf1024 : KemWf kem1024 := by kem_wf

theorem kgWf1024 : KeyGen.KgWf kem1024 := by kem_wf kemWf1024
theorem ecWf1024 : Encaps.EcWf kem1024 := by kem_wf kemWf1024
theorem dcWf1024 : Decaps.DcWf kem1024 := by kem_wf kemWf1024
theorem kpke1024 : KpkeOk kem1024w.L := KpkeOk.k1024
/-- What the functions with 16-bit polynomials write of `scratch`: its first
37376 bytes (`kem1024w`'s K-PKE working space ends there). -/
abbrev scr16 : Nat := 37376

theorem kemWf1024n : KemWf (narrowL kem1024 scr16) := by kem_wf
theorem kg16Wf1024 : KeyGen16.Kg16Wf (narrowK kem1024w scr16) := by kem_wf kemWf1024n
theorem ec16Wf1024 : Encaps16.Ec16Wf (narrowK kem1024w scr16) := by kem_wf kemWf1024n
theorem dc16Wf1024 : Decaps16.Dc16Wf (narrowK kem1024w scr16) := by kem_wf kemWf1024n
theorem ekWf1024 : Ek.EkWf kem1024 := by kem_wf ecWf1024

theorem ek16FWf1024 : EkF16.Ek16FWf (narrowK kem1024w scr16) := by kem_wf ec16Wf1024.toEcWfB
theorem ek16HWf1024 : EkF16.Ek16HWf (narrowK kem1024w scr16) := by kem_wf ek16FWf1024
theorem djFWf1024 : DjF16.DjFWf (narrowK kem1024w scr16) := by kem_wf dc16Wf1024
theorem djHWf1024 : DjF16.DjHWf (narrowK kem1024w scr16) := by kem_wf djFWf1024

/-- The taint checks of the pieces of the decapsulation hashing `z ‖ c` in the fragments. -/
theorem djtWf1024 : DjF16.DjTWf (narrowK kem1024w scr16) where
  rbpIn := by decide
  zT := ⟨_, by taint_decide⟩
  jT := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by rw [show Encaps.nb (narrowK kem1024w scr16).L = 4 by decide] at hi; omega_using [hi]
    rcases this with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩
  kT := ⟨_, by taint_decide⟩
  ij := by decide +kernel

/-- The layout of the decapsulation with eight Keccak states. -/
theorem d8Ok1024 : DjP16.D8Ok (narrowK kem1024w scr16) where
  wf := by kem_wf dc16Wf1024
  snd _ := by kem_wf dc16Wf1024
  jT := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by rw [show Encaps.nb (narrowK kem1024w scr16).L = 4 by decide] at hi; omega_using [hi]
    rcases this with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

/-- The layout of the encapsulation with eight Keccak states. -/
theorem e8Ok1024 : DjP16.E8Ok (narrowK kem1024w scr16) where
  wf := by kem_wf ek16FWf1024
  hT := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by rw [show Encaps.nb (narrowK kem1024w scr16).L = 4 by decide] at hi; omega_using [hi]
    rcases this with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

/-- The taint checks of the fused encapsulation's pieces, with 16-bit polynomials. -/
theorem ekt16Wf1024 : EkF16.EkT16Wf (narrowK kem1024w scr16) where
  rT := ⟨_, by taint_decide⟩
  zT := ⟨_, by taint_decide⟩
  hT := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by rw [show Encaps.nb (narrowK kem1024w scr16).L = 4 by decide] at hi; omega_using [hi]
    rcases this with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩
  hcT := ⟨_, by taint_decide⟩
  ij := by decide +kernel

theorem ce1024_ctl : ∀ cs : Codecs, ctlOk (ce1024 cs) = true
  | .base => by decide +kernel
  | .avx2 => by decide +kernel

theorem dd1024_ctl : ∀ cs : Codecs, ctlOk (dd1024 cs) = true
  | .base => by decide +kernel
  | .avx2 => by decide +kernel

theorem ce1024_sp : ∀ cs : Codecs, (ce1024 cs).all (fun i => !isa.writesSp i) = true
  | .base => Code.all_of_spTest (by decide +kernel)
  | .avx2 => Code.all_of_spTest (by decide +kernel)

theorem dd1024_sp : ∀ cs : Codecs, (dd1024 cs).all (fun i => !isa.writesSp i) = true
  | .base => Code.all_of_spTest (by decide +kernel)
  | .avx2 => Code.all_of_spTest (by decide +kernel)

/-- States satisfying the shared contracts' preconditions. -/
def keyGen1024Sat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rdx => 0x3000 | .rcx => 0x10000 | .rsp => 0x80000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, 64⟩]
  wr := [⟨0x2000, 1568⟩, ⟨0x3000, 3168⟩, ⟨0x10000, 49152⟩]

def decaps1024Sat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rdx => 0x3000 | .rcx => 0x10000 | .rsp => 0x80000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, 3168⟩, ⟨0x2000, 1568⟩]
  wr := [⟨0x3000, 32⟩, ⟨0x10000, 49152⟩]

/-! The control flow and the stack pointer of the functions with 16-bit
polynomials, for any 16-bit sampler `c`: `Top` proves the functions, and
`Written` what they write, from these. -/

/-- The matrix, eight entries at a time. -/
abbrev mat8 (cm : Bool) : Prog isa :=
  .seq (oct16 4 0 kem1024w.oA kem1024w.oW cm) (oct16 4 8 (kem1024w.oA + 4096) kem1024w.oW cm)

theorem mat1024_ctl (v : Sample4Impl) (m : String) {c : Prog isa} (S : S16Ok c) :
    ctlOk (Top16.mat kem1024w v.callee.s8 (m, c) v.callee.cmp) = true := by
  generalize v.callee.s8 = s8
  cases s8
  · s16_ctl v c S kpke1024
  · exact (by decide +kernel : ∀ cm, ctlOk (mat8 cm) = true) _

theorem mat1024_sp (v : Sample4Impl) (m : String) {c : Prog isa} (S : S16Ok c) :
    (Top16.mat kem1024w v.callee.s8 (m, c) v.callee.cmp).all (fun i => !isa.writesSp i) = true := by
  generalize v.callee.s8 = s8
  cases s8
  · s16_sp v c S kpke1024
  · generalize v.callee.cmp = cm
    exact (Code.all_of_spTest (by cases cm <;> decide +kernel) : (mat8 cm).all (fun i => !isa.writesSp i) = true)

theorem mat1024_xd (v : Sample4Impl) (m : String) {c : Prog isa} (S : S16Ok c) :
    xdLe 32 (Top16.mat kem1024w v.callee.s8 (m, c) v.callee.cmp) = true := by
  generalize v.callee.s8 = s8
  cases s8
  · s16_xd v c S kpke1024
  · exact (by decide +kernel : ∀ cm, xdLe 32 (mat8 cm) = true) _

theorem keyGen16_1024_ctl (v : Sample4Impl) (m : String) {c : Prog isa} (S : S16Ok c) :
    ctlOk (kemKeyGen16 kem1024w v.callee (m, c)) = true := by
  s16_ctl v c S kpke1024
  exact mat1024_ctl v m S

theorem keyGen16_1024_sp (v : Sample4Impl) (m : String) {c : Prog isa} (S : S16Ok c) :
    (kemKeyGen16 kem1024w v.callee (m, c)).all (fun i => !isa.writesSp i) = true := by
  s16_sp v c S kpke1024
  exact mat1024_sp v m S

theorem encapsH16_1024_ctl (v : Sample4Impl) (m : String) {c : Prog isa} (S : S16Ok c) :
    ctlOk (kemEncapsH16 kem1024w v.callee (m, c)) = true := by
  s16_ctl v c S kpke1024
  exact mat1024_ctl v m S

theorem encapsH16_1024_sp (v : Sample4Impl) (m : String) {c : Prog isa} (S : S16Ok c) :
    (kemEncapsH16 kem1024w v.callee (m, c)).all (fun i => !isa.writesSp i) = true := by
  s16_sp v c S kpke1024
  exact mat1024_sp v m S

theorem encaps16_1024_ctl (v : Sample4Impl) (m : String) {c b : Prog isa} (S : S16Ok c) (B : BatchHOk16 b) :
    ctlOk (kemEncapsE kem1024w v.callee (m, c) b) = true :=
  encapsE_of (P := fun c => ctlOk c = true) (fun _ => by ek16_ctl v b b B B kpke1024) (by ek16_ctl v c b S B kpke1024)

theorem encaps8_1024_sp (v : Sample4Impl) {b : Prog isa} (B : BatchHOk16 b) :
    (kemEncaps8 kem1024w v.callee b).all (fun i => !isa.writesSp i) = true := by ek16_sp v b b B B kpke1024

theorem encaps16_1024_sp (v : Sample4Impl) (m : String) {c b : Prog isa} (S : S16Ok c) (B : BatchHOk16 b) :
    (kemEncaps16 kem1024w v.callee (m, c) b).all (fun i => !isa.writesSp i) = true := by
  ek16_sp v c b S B kpke1024

theorem encapsE_1024_sp (v : Sample4Impl) (m : String) {c b : Prog isa} (S : S16Ok c) (B : BatchHOk16 b) :
    (kemEncapsE kem1024w v.callee (m, c) b).all (fun i => !isa.writesSp i) = true :=
  encapsE_of (P := fun c => c.all (fun i => !isa.writesSp i) = true) (fun _ => encaps8_1024_sp v B) (encaps16_1024_sp v m S B)

theorem decaps16_1024_ctl (v : Sample4Impl) (m : String) {c b : Prog isa} (S : S16Ok c) (B : BatchHOk16 b) :
    ctlOk (kemDecapsJ kem1024w v.callee (m, c) b) = true :=
  decapsJ_of (P := fun c => ctlOk c = true) (by ek16_ctl v b b B B kpke1024) (by ek16_ctl v c b S B kpke1024)

theorem decapsJ8_1024_sp (v : Sample4Impl) {b : Prog isa} (B : BatchHOk16 b) :
    (kemDecapsJ8 kem1024w v.callee b).all (fun i => !isa.writesSp i) = true := by ek16_sp v b b B B kpke1024

theorem decapsJ16_1024_sp (v : Sample4Impl) (m : String) {c b : Prog isa} (S : S16Ok c) (B : BatchHOk16 b) :
    (kemDecapsJ16 kem1024w v.callee (m, c) b).all (fun i => !isa.writesSp i) = true := by ek16_sp v c b S B kpke1024

theorem decaps16_1024_sp (v : Sample4Impl) (m : String) {c b : Prog isa} (S : S16Ok c) (B : BatchHOk16 b) :
    (kemDecapsJ kem1024w v.callee (m, c) b).all (fun i => !isa.writesSp i) = true :=
  decapsJ_of (P := fun c => c.all (fun i => !isa.writesSp i) = true) (decapsJ8_1024_sp v B) (decapsJ16_1024_sp v m S B)

/-- The shared contract of `keyGen1024`, from the contract its proofs are written against. -/
theorem keyGenImp1024 : (keyGenK kem1024).Implies (Proof.MlKem.Scrubbed.keyGen1024BodyContract X86_64.abi 32) :=
    { pre := by sig_implies_pre [Proof.MlKem.Scrubbed.keyGen1024BodyContract, Spec.MlKem1024.keyGenSig, keyGenK, X86_64.abi, VG.X86_64.argRegs, kem1024, Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, mlKem1024]
      post := by sig_implies_post [Proof.MlKem.Scrubbed.keyGen1024BodyContract, Spec.MlKem1024.keyGenSig, keyGenK, X86_64.abi, VG.X86_64.argRegs, kem1024, Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, mlKem1024]
      pub := by
        intro s₁ s₂ _ _ h
        sig_pub [Proof.MlKem.Scrubbed.keyGen1024BodyContract, Spec.MlKem1024.keyGenSig, keyGenK, X86_64.abi, VG.X86_64.argRegs] at h
        obtain ⟨hsp, hb, hdi, hsi, hdx, hcx⟩ := h
        exact ⟨hdi, hsi, hdx, hcx, hsp, map_toNat_inj hb⟩
      sat := by sig_implies_sat [Proof.MlKem.Scrubbed.keyGen1024BodyContract, Spec.MlKem1024.keyGenSig, keyGenK, X86_64.abi, VG.X86_64.argRegs, kem1024, Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, mlKem1024] [keyGen1024Sat]
        using keyGen1024Sat }

theorem keyGen1024_verified (v : Sample4Impl) :
    Verified X86_64.target (keyGen1024 v.callee) (Proof.MlKem.Scrubbed.keyGen1024BodyContract X86_64.abi 32) :=
  keyGenSel_verified (n := scr16) (by decide) kpke1024 v kg16Wf1024 kgWf1024 keyGenImp1024
    (fun m _ S => keyGen16_1024_ctl v m S)
    (by s4_ctl v; all_goals first | exact ce1024_ctl _ | exact dd1024_ctl _)

/-- The shared contract of `encapsH1024`, from the contract its proofs are written against. -/
theorem encapsHImp1024 : (encapsK kem1024).Implies (Proof.MlKem.Scrubbed.encapsH1024BodyContract X86_64.abi 32) :=
    { pre := by sig_implies_pre [Proof.MlKem.Scrubbed.encapsH1024BodyContract, Spec.MlKem1024.encapsHSig, Spec.MlKem.encapsHSigOf, encapsK, X86_64.abi, VG.X86_64.argRegs, kem1024, Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, mlKem1024]
      post := by sig_implies_post [Proof.MlKem.Scrubbed.encapsH1024BodyContract, Spec.MlKem1024.encapsHSig, Spec.MlKem.encapsHSigOf, encapsK, X86_64.abi, VG.X86_64.argRegs, kem1024, Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, mlKem1024]
      pub := by
        intro s₁ s₂ _ _ h
        sig_pub [Proof.MlKem.Scrubbed.encapsH1024BodyContract, Spec.MlKem1024.encapsHSig, Spec.MlKem.encapsHSigOf, encapsK, X86_64.abi, VG.X86_64.argRegs] at h
        obtain ⟨hsp, hb, hdi, hsi, hdx, hcx, h8, h9⟩ := h
        exact ⟨hdi, hsi, hdx, hcx, h8, h9, hsp, map_toNat_inj hb⟩
      sat := by
        refine ⟨encapsHSat 1568 1568 49152, ?_⟩
        sig_pre [Proof.MlKem.Scrubbed.encapsH1024BodyContract, Spec.MlKem1024.encapsHSig, Spec.MlKem.encapsHSigOf, encapsK, X86_64.abi, VG.X86_64.argRegs, kem1024, Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, mlKem1024]
        sig_and_intros
        all_goals first
          | exact encapsHSat_h (ekLen := 1568) (ctLen := 1568) (scr := 49152) (by decide)
          | rfl
          | decide
          | exact Region.disjoint_of_sep (by decide) }

theorem encapsH1024_verified (v : Sample4Impl) :
    Verified X86_64.target (encapsH1024 v.callee) (Proof.MlKem.Scrubbed.encapsH1024BodyContract X86_64.abi 32) :=
  encapsHSel_verified (n := scr16) (by decide) kpke1024 v ec16Wf1024 ecWf1024 calls1024 encapsHImp1024
    (fun m _ S => encapsH16_1024_ctl v m S)
    (by s4_ctl v; all_goals first | exact ce1024_ctl _ | exact dd1024_ctl _)

theorem encaps1024_ctl (v : Sample4Impl) : ctlOk (kemEncaps kem1024 v.callee) = true := by
  s4_ctl v
  all_goals first | exact ce1024_ctl _ | exact dd1024_ctl _

/-- The shared contract of `encaps1024`, from the contract its proofs are written against. -/
theorem encapsImp1024 : (encK kem1024).Implies (Proof.MlKem.Scrubbed.encaps1024BodyContract X86_64.abi 32) :=
    { pre := by sig_implies_pre [Proof.MlKem.Scrubbed.encaps1024BodyContract, Spec.MlKem1024.encapsSig, encK, X86_64.abi, VG.X86_64.argRegs, kem1024, Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, mlKem1024]
      post := by sig_implies_post [Proof.MlKem.Scrubbed.encaps1024BodyContract, Spec.MlKem1024.encapsSig, encK, X86_64.abi, VG.X86_64.argRegs, kem1024, Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, mlKem1024]
      pub := by
        intro s₁ s₂ _ _ h
        sig_pub [Proof.MlKem.Scrubbed.encaps1024BodyContract, Spec.MlKem1024.encapsSig, encK, X86_64.abi, VG.X86_64.argRegs] at h
        obtain ⟨hsp, hb, hdi, hsi, hdx, hcx, h8⟩ := h
        exact ⟨hdi, hsi, hdx, hcx, h8, hsp, map_toNat_inj hb⟩
      sat := by sig_implies_sat [Proof.MlKem.Scrubbed.encaps1024BodyContract, Spec.MlKem1024.encapsSig, encK, X86_64.abi, VG.X86_64.argRegs, kem1024, Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, mlKem1024] [encapsSat]
        using encapsSat 1568 1568 49152 }

theorem encaps1024_verified (v : Sample4Impl) :
    Verified X86_64.target (encaps1024 v.callee) (Proof.MlKem.Scrubbed.encaps1024BodyContract X86_64.abi 32) :=
  encapsSel_verified (n := scr16) (by decide) kpke1024 v ek16HWf1024 ekt16Wf1024 (fun _ => e8Ok1024) ekWf1024 calls1024 encapsImp1024
    (fun m _ _ S B => encaps16_1024_ctl v m S B) (encaps1024_ctl v)

/-- The shared contract of `decaps1024`, from the contract its proofs are written against. -/
theorem decapsImp1024 : (decapsK kem1024).Implies (Proof.MlKem.Scrubbed.decaps1024BodyContract X86_64.abi 32) :=
    { pre := by sig_implies_pre [Proof.MlKem.Scrubbed.decaps1024BodyContract, Spec.MlKem1024.decapsSig, decapsK, X86_64.abi, VG.X86_64.argRegs, kem1024, Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, mlKem1024]
      post := by sig_implies_post [Proof.MlKem.Scrubbed.decaps1024BodyContract, Spec.MlKem1024.decapsSig, decapsK, X86_64.abi, VG.X86_64.argRegs, kem1024, Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, mlKem1024]
      pub := by
        intro s₁ s₂ _ _ h
        sig_pub [Proof.MlKem.Scrubbed.decaps1024BodyContract, Spec.MlKem1024.decapsSig, decapsK, X86_64.abi, VG.X86_64.argRegs] at h
        obtain ⟨hsp, hb, hdi, hsi, hdx, hcx⟩ := h
        exact ⟨hdi, hsi, hdx, hcx, hsp, map_toNat_inj hb⟩
      sat := by sig_implies_sat [Proof.MlKem.Scrubbed.decaps1024BodyContract, Spec.MlKem1024.decapsSig, decapsK, X86_64.abi, VG.X86_64.argRegs, kem1024, Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, mlKem1024] [decaps1024Sat]
        using decaps1024Sat }

theorem decaps1024_verified (v : Sample4Impl) :
    Verified X86_64.target (decaps1024 v.callee) (Proof.MlKem.Scrubbed.decaps1024BodyContract X86_64.abi 32) :=
  decapsSel_verified (n := scr16) (by decide) kpke1024 v djHWf1024 djtWf1024 d8Ok1024 dcWf1024 calls1024 decapsImp1024
    (fun m _ _ S B => decaps16_1024_ctl v m S B)
    (by s4_ctl v; all_goals first | exact ce1024_ctl _ | exact dd1024_ctl _)

end VG.Proof.MlKem1024.X86_64
