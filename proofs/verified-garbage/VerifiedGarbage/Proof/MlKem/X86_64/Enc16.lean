module

public import VerifiedGarbage.Impl.MlKem.X86_64.Kem16
public import VerifiedGarbage.Proof.MlKem.X86_64.FragKpke
public import VerifiedGarbage.Proof.MlKem.X86_64.Kg16
import VerifiedGarbage.Proof.MlKem.X86_64.EncTop

/-! ### `MlKem.X86_64.Enc16Tail`, which only this module used -/

section

/-!
# ML-KEM on x86-64: K-PKE.Encrypt with 16-bit polynomials, after the samples

When `Â` and `y ‖ e₁ ‖ e₂` are sampled as `u16`s (`ER16`), in the layout of
encapsulation or decapsulation (`Ctx`), `vg_mlkem*_kpke_encrypt` writes the
ciphertext (`encCt_eq`: as `K-PKE.Encrypt` states it) to `Cp`: `tail_ok`,
and its constant time, `tail_tr`.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)

/-- What `vg_mlkem*_kpke_encrypt` writes, as `K-PKE.Encrypt` states it. -/
theorem encCt_eq {L : Kem} {m : Mem} {aP tP rP mP : Addr} {a : Nat → Nat → Poly} {ek msg r : List Byte}
    (hA : ∀ i < L.k, ∀ j < L.k, polyAtW 16 m (aP + BitVec.ofNat 64 (512 * (L.k * i + j))) = a i j)
    (hT : bytesAt m tP (384 * L.k) = ek.take (384 * L.k))
    (hR : ∀ N < 2 * L.k + 1, polyAtW 16 m (rP + BitVec.ofNat 64 (512 * N)) = cbd r N)
    (hM : bytesAt m mP 32 = msg) :
    encCt L m aP tP rP mP = KPke.ct L.p a ek msg r := by
  have eY : (vecAtW 16 m rP L.k).map ntt = (List.range L.k).map (encY r) := by
    simp only [vecAtW, List.map_map]
    refine List.map_congr_left fun j hj => ?_
    simp only [Function.comp, encY]
    rw [show 32 * 16 * j = 512 * j by omega_using [], hR j (by have := List.mem_range.mp hj; omega_using [this])]
  have eE : vecAtW 16 m (rP + BitVec.ofNat 64 (512 * L.k)) L.k = (List.range L.k).map fun i => cbd r (L.k + i) := by
    simp only [vecAtW]
    refine List.map_congr_left fun j hj => ?_
    rw [w16_off, ← Nat.mul_add, hR _ (by have := List.mem_range.mp hj; omega_using [this])]
  have e2 : polyAtW 16 m (rP + BitVec.ofNat 64 (1024 * L.k)) = cbd r (2 * L.k) := by
    rw [show 1024 * L.k = 512 * (2 * L.k) by omega_using [], hR _ (by omega_using [])]
  simp only [encCt]
  rw [matAtW_eq hA, hT, hM, eY, eE, e2, KPke.decodeVec_take, KPke.mulMatTVec_matrix, List.map_map,
    KPke.addVec_map, KPke.dot_eq_dotK, KPke.ct, KPke.catK_eq, List.flatMap_map]
  simp only [Function.comp, KPke.encU, KPke.encV]

namespace Enc16

open Enc VG.Impl.MlKem.X86_64.Top16

variable {rbs wbs : List (Reg × Nat)} (K : Kem16)

/-- After the outputs of `PRF₂` and the first `n` of `y ‖ e₁ ‖ e₂`, as `u16`s,
when every `SampleNTT` succeeded. -/
structure ER16 (C : Ctx rbs wbs) (E : Ptr) (ek m r : List Byte) (n : Nat) (s : State) : Prop where
  i : EIn K.L C E ek m r s
  r15 : s.gpr .r15 = 1
  ok : allOk K.L.k (rhoE K.L ek) (K.L.k * K.L.k)
  mat : ∀ e < K.L.k * K.L.k, PolyIsW 16 s.mem (pa s (aP K e)) (aHat (rhoE K.L ek) (e / K.L.k) (e % K.L.k))
  prf : ∀ N < 2 * K.L.k + 1, bytesAt s.mem (pa s (prfO K N)) 128 = prf 2 r (BitVec.ofNat 8 N)
  rr : ∀ N < n, PolyIsW 16 s.mem (pa s (rP K N)) (cbd r N)

/-- What `vg_mlkem*_kpke_encrypt` needs: `ER16` with all of `y ‖ e₁ ‖ e₂`,
wherever the outputs of `PRF₂` were. -/
structure ERT16 (C : Ctx rbs wbs) (E : Ptr) (ek m r : List Byte) (s : State) : Prop where
  i : EIn K.L C E ek m r s
  r15 : s.gpr .r15 = 1
  ok : allOk K.L.k (rhoE K.L ek) (K.L.k * K.L.k)
  mat : ∀ e < K.L.k * K.L.k, PolyIsW 16 s.mem (pa s (aP K e)) (aHat (rhoE K.L ek) (e / K.L.k) (e % K.L.k))
  rr : ∀ N < 2 * K.L.k + 1, PolyIsW 16 s.mem (pa s (rP K N)) (cbd r N)

/-- What `vg_mlkem*_kpke_encrypt` writes. -/
abbrev keW (Cp : Ptr) : List (Ptr × Nat) :=
  [(Cp, K.L.ctLen), (sc K.oR, 512 * (2 * K.L.k + 1)), (sc K.oZ, kScrE)]

/-- The call of `vg_mlkem*_kpke_encrypt`, in the layout, keeping the context. -/
def tailChk (bs wbs : List (Reg × Nat)) (chk : List (Ptr × Nat) → Bool) (E Cp : Ptr) : Bool :=
  keChk bs wbs K.L Cp (sc K.oA) E (sc K.oR) (sc oM) (sc K.oZ) && chk (keW K Cp)

variable {K}

theorem ER16.toT {C : Ctx rbs wbs} {E : Ptr} {ek m r : List Byte} {s : State} (h : ER16 K C E ek m r (2 * K.L.k + 1) s) :
    ERT16 K C E ek m r s :=
  ⟨h.i, h.r15, h.ok, h.mat, h.rr⟩

theorem ERT16.redA {C : Ctx rbs wbs} {E : Ptr} {ek m r : List Byte} {s : State} (h : ERT16 K C E ek m r s) :
    VecReducedW 16 s.mem (pa s (sc K.oA)) (K.L.k * K.L.k) := fun e he => by
  rw [KeyGen16.sc_w16]; exact (h.mat e he).1

theorem ERT16.redR {C : Ctx rbs wbs} {E : Ptr} {ek m r : List Byte} {s : State} (h : ERT16 K C E ek m r s) :
    VecReducedW 16 s.mem (pa s (sc K.oR)) (2 * K.L.k + 1) := fun N hN => by
  rw [KeyGen16.sc_w16]; exact (h.rr N hN).1

/-- The ciphertext, to `Cp`. -/
theorem tail_okT (hK : KpkeOk K.L) {C : Ctx rbs wbs} {M : KMul} {E Cp : Ptr} (hE : NA E)
    (hCp : Cp.1 ∈ calleeSaved)
    (hc : tailChk K (rbs ++ wbs) wbs C.chk E Cp = true) {ek m r : List Byte} {s : State}
    (h : ERT16 K C E ek m r s) :
    WP isa (K.L.kpkeEncAt M Cp (sc K.oA) E (sc K.oR) (sc oM) (sc K.oZ)) s fun s' => PPostB s s' (keW K Cp) ∧
      C.Out s' ∧ s'.gpr .r15 = 1 ∧
      bytesAt s'.mem (pa s' Cp) K.L.ctLen = KPke.ct K.L.p (aHat (rhoE K.L ek)) ek m r := by
  simp only [tailChk, Bool.and_eq_true] at hc
  have L₀ := C.lay h.i.out
  refine WP.mono (kpkeEncAt_okL hK L₀ rbx_na hE rbx_na rbx_na rbx_na hc.1 h.redA h.redR) fun s' ⟨hP, hct⟩ =>
    ⟨hP.b, C.step h.i.out hP.b hc.2, by rw [hP.cs .r15 (by decide)]; exact h.r15, ?_⟩
  rw [hP.pa hCp, hct]
  refine encCt_eq (fun i hi j hj => ?_) ?_ (fun N hN => ?_) h.i.m
  · have := (h.mat (K.L.k * i + j) (ij_lt hi hj)).2
    rw [(divmod_ij hj).1, (divmod_ij hj).2, aP, ← KeyGen16.sc_512] at this
    exact this
  · rw [← bytesAt_take _ _ (show 384 * K.L.p.k ≤ 384 * K.L.p.k + 32 from Nat.le_add_right _ _)]
    exact congrArg (List.take (384 * K.L.k)) h.i.ek
  · have := (h.rr N hN).2
    rw [rP, ← KeyGen16.sc_512] at this
    exact this

theorem tail_ok (hK : KpkeOk K.L) {C : Ctx rbs wbs} {M : KMul} {E Cp : Ptr} (hE : NA E)
    (hCp : Cp.1 ∈ calleeSaved)
    (hc : tailChk K (rbs ++ wbs) wbs C.chk E Cp = true) {ek m r : List Byte} {s : State}
    (h : ER16 K C E ek m r (2 * K.L.k + 1) s) :
    WP isa (K.L.kpkeEncAt M Cp (sc K.oA) E (sc K.oR) (sc oM) (sc K.oZ)) s fun s' => PPostB s s' (keW K Cp) ∧
      C.Out s' ∧ s'.gpr .r15 = 1 ∧
      bytesAt s'.mem (pa s' Cp) K.L.ctLen = KPke.ct K.L.p (aHat (rhoE K.L ek)) ek m r :=
  tail_okT hK hE hCp hc h.toT

/-- The end of K-PKE.Encrypt: `r15` as `allOk`, and the ciphertext at `Cp` if it is 1. -/
structure EOut16 (K : Kem16) (C : Ctx rbs wbs) (Cp : Ptr) (ek m r : List Byte) (s : State) : Prop where
  out : C.Out s
  r15 : s.gpr .r15 = if allOk K.L.k (rhoE K.L ek) (K.L.k * K.L.k) then 1 else 0
  ct : allOk K.L.k (rhoE K.L ek) (K.L.k * K.L.k) →
    bytesAt s.mem (pa s Cp) K.L.ctLen = KPke.ct K.L.p (aHat (rhoE K.L ek)) ek m r

/-- The end, for the `ρ` of `ek`. -/
abbrev EO16ρ (K : Kem16) (C : Ctx rbs wbs) (Cp : Ptr) (ρ : List Byte) (s : State) : Prop :=
  ∃ ek m r, rhoE K.L ek = ρ ∧ EOut16 K C Cp ek m r s

/-- What `vg_mlkem*_kpke_encrypt` needs, for the `ρ` of `ek`. -/
abbrev ERT16ρ (K : Kem16) (C : Ctx rbs wbs) (E : Ptr) (ρ : List Byte) (s : State) : Prop :=
  ∃ ek m r, rhoE K.L ek = ρ ∧ ERT16 K C E ek m r s

/-- After the samples, for the `ρ` of `ek`. -/
abbrev ER16ρ (K : Kem16) (C : Ctx rbs wbs) (E : Ptr) (ρ : List Byte) (n : Nat) (s : State) : Prop :=
  ∃ ek m r, rhoE K.L ek = ρ ∧ ER16 K C E ek m r n s

theorem tail_trT (hK : KpkeOk K.L) {C : Ctx rbs wbs} {M : KMul} {E Cp : Ptr} (hE : NA E)
    (hCp : Cp.1 ∈ calleeSaved)
    (hc : tailChk K (rbs ++ wbs) wbs C.chk E Cp = true) {ρ : List Byte} :
    RelCT isa (fun x y => LRel rbs wbs x y ∧ ERT16ρ K C E ρ x ∧ ERT16ρ K C E ρ y)
      (K.L.kpkeEncAt M Cp (sc K.oA) E (sc K.oR) (sc oM) (sc K.oZ))
      (fun x y => LRel rbs wbs x y ∧ EO16ρ K C Cp ρ x ∧ EO16ρ K C Cp ρ y) := by
  have hc' := hc
  simp only [tailChk, Bool.and_eq_true] at hc'
  refine RelCT.stepL C.bs (RelCT.mono (kpkeEncAt_trL hK rbx_na hE rbx_na rbx_na rbx_na hc'.1)
    (fun _ _ ⟨hl, ⟨_, _, _, _, h₁⟩, ⟨_, _, _, _, h₂⟩⟩ => ⟨hl, ⟨h₁.redA, h₁.redR⟩, ⟨h₂.redA, h₂.redR⟩⟩)
    fun _ _ h => h) fun x ⟨ek, m, r, eρ, hx⟩ => ?_
  exact WP.mono (tail_okT hK hE hCp hc hx) fun x' ⟨hP, ho, h15, hct⟩ =>
    ⟨⟨_, hP⟩, ek, m, r, eρ, ho, by rw [h15, ifp hx.ok], fun _ => hct⟩

theorem tail_tr (hK : KpkeOk K.L) {C : Ctx rbs wbs} {M : KMul} {E Cp : Ptr} (hE : NA E)
    (hCp : Cp.1 ∈ calleeSaved)
    (hc : tailChk K (rbs ++ wbs) wbs C.chk E Cp = true) {ρ : List Byte} :
    RelCT isa (fun x y => LRel rbs wbs x y ∧ ER16ρ K C E ρ (2 * K.L.k + 1) x ∧ ER16ρ K C E ρ (2 * K.L.k + 1) y)
      (K.L.kpkeEncAt M Cp (sc K.oA) E (sc K.oR) (sc oM) (sc K.oZ))
      (fun x y => LRel rbs wbs x y ∧ EO16ρ K C Cp ρ x ∧ EO16ρ K C Cp ρ y) :=
  RelCT.mono (tail_trT hK hE hCp hc)
    (fun _ _ ⟨hl, ⟨ek, m, r, e, h₁⟩, ⟨ek', m', r', e', h₂⟩⟩ => ⟨hl, ⟨ek, m, r, e, h₁.toT⟩, ⟨ek', m', r', e', h₂.toT⟩⟩)
    fun _ _ h => h

end Enc16

end VG.Proof.MlKem.X86_64

end

end


/-!
# ML-KEM on x86-64: K-PKE.Encrypt with 16-bit polynomials

`Top16.encrypt K c E Cp` in the layout of encapsulation or decapsulation
(`Ctx`): `Â` from `ρ` (the last 32 bytes of the key at `E`), as `u16`s, and
if every `SampleNTT` succeeded, the outputs of `PRF₂`, `y ‖ e₁ ‖ e₂` from
them as `u16`s, and the ciphertext to `Cp` (`Enc16Tail.lean`):
`encrypt_ok`, and its constant time, `encrypt_tr`.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)

namespace Enc16

open Enc VG.Impl.MlKem.X86_64.Top16

variable {rbs wbs : List (Reg × Nat)} {K : Kem16}

/-- After the first `e` entries of `Â`. -/
structure EB16 (K : Kem16) (C : Ctx rbs wbs) (E : Ptr) (ek m r : List Byte) (e : Nat) (s : State) : Prop where
  i : EIn K.L C E ek m r s
  sb : bytesAt s.mem (pa s (sc oSB)) 32 = rhoE K.L ek
  m : MatB16 K.L.k K.oA (rhoE K.L ek) e s

variable (K) in
/-- Entry `e` of `Â`. -/
def sampEChk (bs wbs : List (Reg × Nat)) (chk : List (Ptr × Nat) → Bool) (E : Ptr) (e : Nat) : Bool :=
  ij16Chk bs wbs (aP K e) (sc K.oW) && inKeep K.L bs chk E (KeyGen16.ijW K e) &&
    keepB bs (KeyGen16.ijW K e) (sc oSB) 32 && (List.range e).all fun e' => keepB bs (KeyGen16.ijW K e) (aP K e') 512

variable (K) in
/-- Entries `e, …, e + 3` of `Â`. -/
def quadEChk (bs wbs : List (Reg × Nat)) (chk : List (Ptr × Nat) → Bool) (E : Ptr) (e : Nat) : Bool :=
  quad16Chk bs wbs (K.oA + 512 * e) K.oW && inKeep K.L bs chk E (quad16W (K.oA + 512 * e) K.oW) &&
    keepB bs (quad16W (K.oA + 512 * e) K.oW) (sc oSB) 32 &&
    (List.range e).all fun e' => keepB bs (quad16W (K.oA + 512 * e) K.oW) (aP K e') 512

variable (K) in
/-- Entries `e, …, e + 7` of `Â`. -/
def octEChk (bs wbs : List (Reg × Nat)) (chk : List (Ptr × Nat) → Bool) (E : Ptr) (e : Nat) : Bool :=
  oct16Chk bs wbs (K.oA + 512 * e) K.oW && inKeep K.L bs chk E (octW (K.oA + 512 * e) K.oW) &&
    keepB bs (octW (K.oA + 512 * e) K.oW) (sc oSB) 32 &&
    (List.range e).all fun e' => keepB bs (octW (K.oA + 512 * e) K.oW) (aP K e') 512

theorem sampE_step {C : Ctx rbs wbs} {E : Ptr} {ek m r : List Byte} {e : Nat} (hk : K.L.k ≤ 4)
    (he : e < K.L.k * K.L.k) (hc : sampEChk K (rbs ++ wbs) wbs C.chk E e = true) {s : State}
    (h : EB16 K C E ek m r e s) :
    WP isa (sampleIJ16 (sc (K.oA + 512 * e)) (e / K.L.k) (e % K.L.k) (sc K.oW)) s fun s' =>
      PPostB s s' (KeyGen16.ijW K e) ∧ EB16 K C E ek m r (e + 1) s' := by
  simp only [sampEChk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨hij, hkc⟩, kB⟩, kA⟩ := hc
  have L₀ := C.lay h.i.out
  refine WP.mono (sampleIJ16_ok L₀ C.bs rbx_na rbx_na (by have := div_lt_k he; omega_using [hk, this])
    (by have := mod_lt_k he; omega_using [hk, this]) hij) fun s' ⟨hP, h15, hres⟩ => ⟨hP, h.i.keep hP hkc,
      by rw [L₀.keepBytes hP kB]; exact h.sb, h.m.single h.sb L₀ hP kA h15 hres⟩

theorem quadE_step {n : String} {c : Prog isa} (v : S16Ok c) {C : Ctx rbs wbs} {E : Ptr} {ek m r : List Byte}
    {e : Nat} (he : e + 4 ≤ 256) (hc : quadEChk K (rbs ++ wbs) wbs C.chk E e = true) {s : State}
    (h : EB16 K C E ek m r e s) :
    WP isa (quad16 (n, c) K.L.k e (sc (K.oA + 512 * e)) (sc K.oW)) s fun s' =>
      PPostB s s' (quad16W (K.oA + 512 * e) K.oW) ∧ EB16 K C E ek m r (e + 4) s' := by
  simp only [quadEChk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨hq, hkc⟩, kB⟩, kA⟩ := hc
  have L₀ := C.lay h.i.out
  refine WP.mono (quad16_ok v L₀ C.bs he hq) fun s' ⟨hP, h15, hres⟩ =>
    ⟨hP, h.i.keep hP hkc, by rw [L₀.keepBytes hP kB]; exact h.sb, h.m.four h.sb L₀ hP kA h15 hres⟩

theorem octE_step {cm : Bool} (hk : K.L.k = 4) {C : Ctx rbs wbs} {E : Ptr} {ek m r : List Byte}
    {e : Nat} (he : e + 8 ≤ 256) (hc : octEChk K (rbs ++ wbs) wbs C.chk E e = true) {s : State}
    (h : EB16 K C E ek m r e s) : WP isa (oct16 4 e (K.oA + 512 * e) K.oW cm) s fun s' =>
      PPostB s s' (octW (K.oA + 512 * e) K.oW) ∧ EB16 K C E ek m r (e + 8) s' := by
  simp only [octEChk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨hq, hkc⟩, kB⟩, kA⟩ := hc
  have L₀ := C.lay h.i.out
  have m := h.m
  rw [hk] at m
  exact WP.mono (oct16_ok L₀ C.bs he (.of hq) h.sb) fun s' ⟨_, hP, h15, hB, hA⟩ =>
    ⟨hP, h.i.keep hP hkc, by rw [L₀.keepBytes hP kB]; exact h.sb, by rw [hk]; exact m.eight L₀ hP kA h15 hB hA⟩

variable (K) in
/-- Every check of `Top16.encrypt`, but the call of the K-PKE function (`tailChk`). -/
structure EncChks (bs wbs : List (Reg × Nat)) (chk : List (Ptr × Nat) → Bool) (E : Ptr) : Prop where
  mat : matChk K.L bs wbs chk E = true
  q : ∀ q < K.L.k * K.L.k / 4, quadEChk K bs wbs chk E (4 * q) = true
  s : ∀ e < K.L.k * K.L.k, 4 * (K.L.k * K.L.k / 4) ≤ e → sampEChk K bs wbs chk E e = true
  o : K.L.k = 4 → ∀ q < 2, octEChk K bs wbs chk E (8 * q) = true
  inK : inKeep K.L bs chk E [] = true
  aK : ∀ e < K.L.k * K.L.k, keepB bs [] (aP K e) 512 = true
  sbK : keepB bs [] (sc oSB) 32 = true
  prfs : prfsChk bs wbs (2 * K.L.k + 1) K.oPR (K.oW / 32) = true
  prfsK : inKeep K.L bs chk E (prfsW (2 * K.L.k + 1) K.oPR (K.oW / 32)) = true
  prfsA : ∀ e < K.L.k * K.L.k, keepB bs (prfsW (2 * K.L.k + 1) K.oPR (K.oW / 32)) (aP K e) 512 = true
  y : ∀ N < 2 * K.L.k + 1, twoChk bs wbs (prfO K N) 128 (rP K N) 512 = true
  yK : ∀ N < 2 * K.L.k + 1, inKeep K.L bs chk E [(rP K N, 512)] = true
  yA : ∀ N < 2 * K.L.k + 1, ∀ e < K.L.k * K.L.k, keepB bs [(rP K N, 512)] (aP K e) 512 = true
  yP : ∀ N < 2 * K.L.k + 1, ∀ N' < 2 * K.L.k + 1, keepB bs [(rP K N, 512)] (prfO K N') 128 = true
  yR : ∀ N < 2 * K.L.k + 1, ∀ N' < N, keepB bs [(rP K N, 512)] (rP K N') 512 = true

theorem mat_ok {cm : Bool} (s8 : Bool) {n : String} {c : Prog isa} (v : S16Ok c) {C : Ctx rbs wbs} {E : Ptr} (hk : K.L.k ≤ 4)
    (hc : EncChks K (rbs ++ wbs) wbs C.chk E) {ek m r : List Byte} {s : State} (h : EIn K.L C E ek m r s)
    (h15 : s.gpr .r15 = 1) : WP isa (encMat K s8 (n, c) E cm) s (EB16 K C E ek m r (K.L.k * K.L.k)) := by
  have hc₁ := hc.mat
  simp only [matChk, Bool.and_eq_true, decide_eq_true_eq] at hc₁
  have L₀ := C.lay h.out
  unfold encMat
  refine WP.seq (WP.mono (copy_okL L₀ hc₁.1.2 hc₁.1.1) fun s₁ ⟨hP₁, hb₁⟩ => ?_)
  have h₁ := h.keep hP₁.b hc₁.2
  refine KeyGen16.mat_ok' s8 (n, c) (I := EB16 K C E ek m r)
    (fun e he he' s hs' => WP.mono (sampE_step hk he (hc.s e he he') hs') fun _ h => h.2)
    (fun q hq' s hs' => WP.mono (quadE_step v (by
      have : K.L.k * K.L.k ≤ 16 := Nat.mul_le_mul hk hk
      omega_using [hq', this]) (hc.q q hq') hs') fun _ h => h.2)
    (fun h4 q hq' s hs' => WP.mono (octE_step h4 (by omega_using [hq']) (hc.o h4 q hq') hs') fun _ h => h.2)
    ⟨h₁, ?_, MatB16.zero _ _ _ (by rw [hP₁.cs .r15 (by decide), h15])⟩
  rw [show pa s₁ (sc oSB) = pa s (sc oSB) from hP₁.pa rbx_cs, hb₁]
  exact h.rho

theorem EB16.flag {C : Ctx rbs wbs} {E : Ptr} {ek m r : List Byte} {s s' : State}
    (h : EB16 K C E ek m r (K.L.k * K.L.k) s) (hP : PPost s s' []) (hc : EncChks K (rbs ++ wbs) wbs C.chk E) :
    EB16 K C E ek m r (K.L.k * K.L.k) s' := by
  have L₀ := C.lay h.i.out
  exact ⟨h.i.keep hP.b hc.inK, by rw [L₀.keepBytes hP.b hc.sbK]; exact h.sb, by rw [hP.cs .r15 (by decide)]; exact h.m.r15,
    fun e he f hf => L₀.keepPoly16 hP.b (hc.aK e he) (h.m.mat e he f hf)⟩

/-- After the matrix, when every `SampleNTT` succeeded. -/
structure ER0 (K : Kem16) (C : Ctx rbs wbs) (E : Ptr) (ek m r : List Byte) (s : State) : Prop where
  ok : allOk K.L.k (rhoE K.L ek) (K.L.k * K.L.k)
  i : EIn K.L C E ek m r s
  r15 : s.gpr .r15 = 1
  mat : ∀ e < K.L.k * K.L.k, PolyIsW 16 s.mem (pa s (aP K e)) (aHat (rhoE K.L ek) (e / K.L.k) (e % K.L.k))

theorem ER0.start {C : Ctx rbs wbs} {E : Ptr} {ek m r : List Byte} {s : State}
    (h : EB16 K C E ek m r (K.L.k * K.L.k) s) (ho : allOk K.L.k (rhoE K.L ek) (K.L.k * K.L.k)) : ER0 K C E ek m r s :=
  ⟨ho, h.i, by rw [h.m.r15, ifp ho], fun e he => h.m.mat e he _ (aHat_eq ho (div_lt_k he) (mod_lt_k he))⟩

theorem prfs_ok (v : Sample4Impl) {C : Ctx rbs wbs} {E : Ptr} (hk : K.L.k ≤ 4) (hc : EncChks K (rbs ++ wbs) wbs C.chk E)
    {ek m r : List Byte} {s : State} (h : ER0 K C E ek m r s) :
    WP isa (v.callee.prfs 0 (2 * K.L.k + 1) K.oPR (K.oW / 32)) s fun s' =>
      PPost s s' (prfsW (2 * K.L.k + 1) K.oPR (K.oW / 32)) ∧ ER16 K C E ek m r 0 s' := by
  have L₀ := C.lay h.i.out
  refine WP.mono (v.prfs_ok L₀ C.bs (by omega_using [hk]) hc.prfs) fun s' ⟨hP, hb⟩ => ⟨hP, h.i.keep hP.b hc.prfsK,
    by rw [hP.cs .r15 (by decide)]; exact h.r15, h.ok, fun e he => L₀.keepPoly16 hP.b (hc.prfsA e he) (h.mat e he),
    fun N hN => ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  rw [Top16.prfO, hP.pa rbx_cs, hb N hN, h.i.r, Nat.zero_add]

theorem y_ok {A : Arith} (hA : ArithOk A) {C : Ctx rbs wbs} {E : Ptr} (hc : EncChks K (rbs ++ wbs) wbs C.chk E)
    {N : Nat} (hN : N < 2 * K.L.k + 1) {ek m r : List Byte} {s : State} (h : ER16 K C E ek m r N s) :
    WP isa (cbdN K A N) s fun s' => PPost s s' [(rP K N, 512)] ∧ ER16 K C E ek m r (N + 1) s' := by
  have L₀ := C.lay h.i.out
  refine WP.mono (cbd2_16At_okL hA L₀ rbx_na (hc.y N hN)) fun s' ⟨hP, hp'⟩ => ⟨hP, h.i.keep hP.b (hc.yK N hN),
    by rw [hP.cs .r15 (by decide)]; exact h.r15, h.ok, fun e he => L₀.keepPoly16 hP.b (hc.yA N hN e he) (h.mat e he),
    fun N' hN' => by rw [L₀.keepBytes hP.b (hc.yP N hN N' hN')]; exact h.prf N' hN', fun N' hN' => ?_⟩
  rcases (by omega_using [hN'] : N' < N ∨ N' = N) with hN'' | rfl
  · exact L₀.keepPoly16 hP.b (hc.yR N hN N' hN'') (h.rr N' hN'')
  · rw [h.prf N' hN, ← hP.pa rbx_cs] at hp'; exact hp'

theorem rest_ok (hK : KpkeOk K.L) (v : Sample4Impl) {C : Ctx rbs wbs} {E Cp : Ptr} (hE : NA E)
    (hCp : Cp.1 ∈ calleeSaved) (hk : K.L.k ≤ 4) (hc : EncChks K (rbs ++ wbs) wbs C.chk E)
    (ht : tailChk K (rbs ++ wbs) wbs C.chk E Cp = true) {ek m r : List Byte} {s : State} (h : ER0 K C E ek m r s) :
    WP isa (encRest K v.callee E Cp) s (EOut16 K C Cp ek m r) := by
  unfold encRest noise
  refine WP.seq (WP.seq (WP.mono (prfs_ok v hk hc h) fun s₀ h₀ => WP.mono (seqR_ok (I := fun k => ER16 K C E ek m r k)
    (2 * K.L.k + 1) 0 (fun k _ hk' s hs => WP.mono (y_ok v.arith hc (by omega_using [hk']) hs) fun _ h => h.2) s₀ h₀.2)
    fun s₁ h₁ => ?_))
  rw [Nat.zero_add] at h₁
  exact WP.mono (tail_ok hK hE hCp ht h₁) fun _ ⟨_, ho, h15, hct⟩ => ⟨ho, by rw [h15, ifp h₁.ok], fun _ => hct⟩

theorem encrypt_ok (hK : KpkeOk K.L) (v : Sample4Impl) {n : String} {c : Prog isa} (hs : v.callee.s16 = some (n, c))
    {C : Ctx rbs wbs} {E Cp : Ptr} (hE : NA E) (hCp : Cp.1 ∈ calleeSaved) (hk : K.L.k ≤ 4)
    (hc : EncChks K (rbs ++ wbs) wbs C.chk E) (ht : tailChk K (rbs ++ wbs) wbs C.chk E Cp = true)
    {ek m r : List Byte} {s : State} (h : EIn K.L C E ek m r s) (h15 : s.gpr .r15 = 1) :
    WP isa (Top16.encrypt K v.callee (n, c) E Cp) s (EOut16 K C Cp ek m r) := by
  unfold Top16.encrypt
  refine WP.seq (WP.mono (mat_ok v.callee.s8 (v.s16 n c hs) hk hc h h15) fun s₁ h₁ => ?_)
  refine ifOk_ok (fun s₂ hP hne => ?_) fun s₂ hP he => ?_
  · exact rest_ok hK v hE hCp hk hc ht (ER0.start (h₁.flag hP hc) (KeyGen.r15_ne h₁.m.r15 hne))
  · have h₂ := h₁.flag hP hc
    exact ⟨h₂.i.out, h₂.m.r15, fun ho => absurd ho (KeyGen.r15_eq h₁.m.r15 he)⟩

/-! ## Constant time, for a given `ρ` -/

/-- The entries of `Â` sampled so far, for the `ρ` of `ek`. -/
abbrev EBρ (K : Kem16) (C : Ctx rbs wbs) (E : Ptr) (ρ : List Byte) (e : Nat) (s : State) : Prop :=
  ∃ ek m r, rhoE K.L ek = ρ ∧ EB16 K C E ek m r e s

theorem sampE_tr {C : Ctx rbs wbs} {E : Ptr} {ρ : List Byte} {e : Nat} (hk : K.L.k ≤ 4) (he : e < K.L.k * K.L.k)
    (hc : sampEChk K (rbs ++ wbs) wbs C.chk E e = true)
    (ht : (taint.check (X86_64.Taint.ofRegs [.rbx])
      (.block (setB (sc (oSB + 32)) (e % K.L.k) ++ setB (sc (oSB + 33)) (e / K.L.k))) (.block [])).isSome = true) :
    RelCT isa (fun x y => LRel rbs wbs x y ∧ EBρ K C E ρ e x ∧ EBρ K C E ρ e y)
      (sampleIJ16 (sc (K.oA + 512 * e)) (e / K.L.k) (e % K.L.k) (sc K.oW))
      (fun x y => LRel rbs wbs x y ∧ EBρ K C E ρ (e + 1) x ∧ EBρ K C E ρ (e + 1) y) := by
  have hc' := hc
  simp only [sampEChk, Bool.and_eq_true] at hc'
  refine RelCT.stepL C.bs (RelCT.mono (sampleIJ16_tr C.bs rbx_na rbx_na (by have := div_lt_k he; omega_using [hk, this])
      (by have := mod_lt_k he; omega_using [hk, this]) hc'.1.1.1 ht)
    (fun x y ⟨hl, ⟨_, _, _, e₁, h₁⟩, ⟨_, _, _, e₂, h₂⟩⟩ => ⟨hl, by rw [h₁.sb, h₂.sb, e₁, e₂]⟩) fun _ _ h => h)
    fun x ⟨ek, m, r, eρ, hx⟩ => WP.mono (sampE_step hk he hc hx) fun x' hx' => ⟨⟨_, hx'.1⟩, ek, m, r, eρ, hx'.2⟩

theorem quadE_tr {n : String} {c : Prog isa} (v : S16Ok c) {C : Ctx rbs wbs} {E : Ptr} {ρ : List Byte} {e : Nat}
    (hk : K.L.k ≤ 4) (he : e + 4 ≤ K.L.k * K.L.k) (hc : quadEChk K (rbs ++ wbs) wbs C.chk E e = true) :
    RelCT isa (fun x y => LRel rbs wbs x y ∧ EBρ K C E ρ e x ∧ EBρ K C E ρ e y)
      (quad16 (n, c) K.L.k e (sc (K.oA + 512 * e)) (sc K.oW))
      (fun x y => LRel rbs wbs x y ∧ EBρ K C E ρ (e + 4) x ∧ EBρ K C E ρ (e + 4) y) := by
  have hc' := hc
  simp only [quadEChk, Bool.and_eq_true] at hc'
  have h16 : K.L.k * K.L.k ≤ 16 := Nat.mul_le_mul hk hk
  refine RelCT.stepL C.bs (RelCT.mono (quad16_tr (ρ := ρ) v C.bs (by omega_using [he, h16])
      (fun t ht => ⟨by have := div_lt_k (show e + t < K.L.k * K.L.k by omega_using [he, ht]); omega_using [hk, this],
        by have := mod_lt_k (show e + t < K.L.k * K.L.k by omega_using [he, ht]); omega_using [hk, this]⟩) hc'.1.1.1)
    (fun x y ⟨hl, ⟨_, _, _, e₁, h₁⟩, ⟨_, _, _, e₂, h₂⟩⟩ => ⟨hl, ⟨by rw [h₁.sb, e₁], fun _ h => absurd h (Nat.not_lt_zero _)⟩,
      ⟨by rw [h₂.sb, e₂], fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩) fun _ _ h => h)
    fun x ⟨ek, m, r, eρ, hx⟩ => WP.mono (quadE_step v (by omega_using [he, h16]) hc hx) fun x' hx' =>
      ⟨⟨_, hx'.1⟩, ek, m, r, eρ, hx'.2⟩

theorem octE_tr {cm : Bool} (hk : K.L.k = 4) {C : Ctx rbs wbs} {E : Ptr} {ρ : List Byte} {e : Nat}
    (he : e + 8 ≤ 16) (hc : octEChk K (rbs ++ wbs) wbs C.chk E e = true) :
    RelCT isa (fun x y => LRel rbs wbs x y ∧ EBρ K C E ρ e x ∧ EBρ K C E ρ e y) (oct16 4 e (K.oA + 512 * e) K.oW cm)
      (fun x y => LRel rbs wbs x y ∧ EBρ K C E ρ (e + 8) x ∧ EBρ K C E ρ (e + 8) y) := by
  have hc' := hc
  simp only [octEChk, Bool.and_eq_true] at hc'
  refine RelCT.stepL C.bs (RelCT.mono (oct16_tr C.bs (.of hc'.1.1.1) (by omega_using [he])
      (fun t ht => by omega_using [he, ht]))
    (fun x y ⟨hl, ⟨_, _, _, e₁, h₁⟩, ⟨_, _, _, e₂, h₂⟩⟩ => ⟨hl, ⟨by rw [h₁.sb, e₁], fun _ h => absurd h (Nat.not_lt_zero _)⟩,
      ⟨by rw [h₂.sb, e₂], fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩) fun _ _ h => h)
    fun x ⟨ek, m, r, eρ, hx⟩ => WP.mono (octE_step hk (by omega_using [he]) hc hx) fun x' hx' =>
      ⟨⟨_, hx'.1⟩, ek, m, r, eρ, hx'.2⟩

theorem mat_tr {cm : Bool} (s8 : Bool) {n : String} {c : Prog isa} (v : S16Ok c) {C : Ctx rbs wbs} {E : Ptr} (hk : K.L.k ≤ 4)
    (hc : EncChks K (rbs ++ wbs) wbs C.chk E)
    (hij : ∀ e < K.L.k * K.L.k, (taint.check (X86_64.Taint.ofRegs [.rbx])
      (.block (setB (sc (oSB + 32)) (e % K.L.k) ++ setB (sc (oSB + 33)) (e / K.L.k))) (.block [])).isSome = true)
    {h : VG.Taint.Hint X86_64.Taint.T}
    (ht : (taint.check (X86_64.Taint.ofRegs [.rbx, E.1]) (copy (sc oSB) (E.1, E.2 + 384 * K.L.k) 32) h).isSome = true)
    {ρ : List Byte} :
    RelCT isa (fun x y => LRel rbs wbs x y ∧ EIρ K.L C E ρ x ∧ EIρ K.L C E ρ y) (encMat K s8 (n, c) E cm)
      (fun x y => LRel rbs wbs x y ∧ EBρ K C E ρ (K.L.k * K.L.k) x ∧ EBρ K C E ρ (K.L.k * K.L.k) y) := by
  have hc₁ := hc.mat
  have hc₁' := hc₁
  simp only [matChk, copyChk, wrOk, rdOk, Bool.and_eq_true] at hc₁'
  have hin₁ : inB (rbs ++ wbs) (sc oSB) 32 = true := hc₁'.1.1.1.1.1.1.1.1.2
  have hin₂ : inB (rbs ++ wbs) (E.1, E.2 + 384 * K.L.k) 32 = true := hc₁'.1.1.1.1.1.1.2.2
  unfold encMat
  refine RelCT.seq (RelCT.stepL (J := EBρ K C E ρ 0) C.bs (taintRel [.rbx, E.1] (fun x y h =>
      fa2 (h.1.eq hin₁) (h.1.eq (p := (E.1, E.2 + 384 * K.L.k)) hin₂)) ht) fun x ⟨ek, m, r, eρ, hx, h15⟩ => ?_)
    (KeyGen16.mat_tr' s8 (n, c) (R := fun e x y => LRel rbs wbs x y ∧ EBρ K C E ρ e x ∧ EBρ K C E ρ e y)
      (fun e he he' => sampE_tr hk he (hc.s e he he') (hij e he))
      (fun q hq' => quadE_tr v hk (by omega_using [hq']) (hc.q q hq'))
      (fun h4 q hq' => octE_tr h4 (by omega_using [hq']) (hc.o h4 q hq')))
  simp only [matChk, Bool.and_eq_true, decide_eq_true_eq] at hc₁
  have L₀ := C.lay hx.out
  refine WP.mono (copy_okL L₀ hc₁.1.2 hc₁.1.1) fun x₁ ⟨hP₁, hb₁⟩ => ⟨⟨_, hP₁.b⟩, ek, m, r, eρ, ?_⟩
  refine ⟨hx.keep hP₁.b hc₁.2, ?_, MatB16.zero _ _ _ (by rw [hP₁.cs .r15 (by decide), h15])⟩
  rw [show pa x₁ (sc oSB) = pa x (sc oSB) from hP₁.pa rbx_cs, hb₁]
  exact hx.rho

abbrev ER0ρ (K : Kem16) (C : Ctx rbs wbs) (E : Ptr) (ρ : List Byte) (s : State) : Prop :=
  ∃ ek m r, rhoE K.L ek = ρ ∧ ER0 K C E ek m r s

theorem prfs_tr (v : Sample4Impl) {C : Ctx rbs wbs} {E : Ptr} (hk : K.L.k ≤ 4) (hc : EncChks K (rbs ++ wbs) wbs C.chk E)
    {ρ : List Byte} :
    RelCT isa (fun x y => LRel rbs wbs x y ∧ ER0ρ K C E ρ x ∧ ER0ρ K C E ρ y)
      (v.callee.prfs 0 (2 * K.L.k + 1) K.oPR (K.oW / 32))
      (fun x y => LRel rbs wbs x y ∧ ER16ρ K C E ρ 0 x ∧ ER16ρ K C E ρ 0 y) :=
  RelCT.stepL C.bs (RelCT.mono (v.prfs_tr C.bs (by omega_using [hk]) hc.prfs) (fun _ _ h => h.1) fun _ _ h => h)
    fun _ ⟨ek, m, r, eρ, hx⟩ => WP.mono (prfs_ok v hk hc hx) fun _ h => ⟨⟨_, h.1.b⟩, ek, m, r, eρ, h.2⟩

theorem y_tr {A : Arith} (hA : ArithOk A) {C : Ctx rbs wbs} {E : Ptr} (hc : EncChks K (rbs ++ wbs) wbs C.chk E)
    {N : Nat} (hN : N < 2 * K.L.k + 1) {ρ : List Byte} :
    RelCT isa (fun x y => LRel rbs wbs x y ∧ ER16ρ K C E ρ N x ∧ ER16ρ K C E ρ N y) (cbdN K A N)
      (fun x y => LRel rbs wbs x y ∧ ER16ρ K C E ρ (N + 1) x ∧ ER16ρ K C E ρ (N + 1) y) :=
  RelCT.stepL C.bs (RelCT.mono (cbd2_16At_trL hA rbx_na (hc.y N hN)) (fun _ _ h => h.1) fun _ _ h => h)
    fun _ ⟨ek, m, r, eρ, hx⟩ => WP.mono (y_ok hA hc hN hx) fun _ h => ⟨⟨_, h.1.b⟩, ek, m, r, eρ, h.2⟩

theorem rest_tr (hK : KpkeOk K.L) (v : Sample4Impl) {C : Ctx rbs wbs} {E Cp : Ptr} (hE : NA E)
    (hCp : Cp.1 ∈ calleeSaved) (hk : K.L.k ≤ 4) (hc : EncChks K (rbs ++ wbs) wbs C.chk E)
    (ht : tailChk K (rbs ++ wbs) wbs C.chk E Cp = true) {ρ : List Byte} :
    RelCT isa (fun x y => LRel rbs wbs x y ∧ ER0ρ K C E ρ x ∧ ER0ρ K C E ρ y) (encRest K v.callee E Cp)
      (fun x y => LRel rbs wbs x y ∧ EO16ρ K C Cp ρ x ∧ EO16ρ K C Cp ρ y) := by
  unfold encRest noise
  refine RelCT.seq (RelCT.seq (prfs_tr v hk hc) ?_) (tail_tr hK hE hCp ht)
  have := seqR_tr (R := fun k x y => LRel rbs wbs x y ∧ ER16ρ K C E ρ k x ∧ ER16ρ K C E ρ k y) (2 * K.L.k + 1) 0
    fun k _ hk' => y_tr v.arith hc (by omega_using [hk'])
  rwa [Nat.zero_add] at this

theorem encrypt_tr (hK : KpkeOk K.L) (v : Sample4Impl) {n : String} {c : Prog isa} (hs : v.callee.s16 = some (n, c))
    {C : Ctx rbs wbs} {E Cp : Ptr} (hE : NA E) (hCp : Cp.1 ∈ calleeSaved) (hk : K.L.k ≤ 4)
    (hc : EncChks K (rbs ++ wbs) wbs C.chk E) (htl : tailChk K (rbs ++ wbs) wbs C.chk E Cp = true)
    (hij : ∀ e < K.L.k * K.L.k, (taint.check (X86_64.Taint.ofRegs [.rbx])
      (.block (setB (sc (oSB + 32)) (e % K.L.k) ++ setB (sc (oSB + 33)) (e / K.L.k))) (.block [])).isSome = true)
    {h : VG.Taint.Hint X86_64.Taint.T}
    (ht : (taint.check (X86_64.Taint.ofRegs [.rbx, E.1]) (copy (sc oSB) (E.1, E.2 + 384 * K.L.k) 32) h).isSome = true)
    {ρ : List Byte} :
    RelCT isa (fun x y => LRel rbs wbs x y ∧ EIρ K.L C E ρ x ∧ EIρ K.L C E ρ y) (Top16.encrypt K v.callee (n, c) E Cp)
      (fun x y => LRel rbs wbs x y ∧ EO16ρ K C Cp ρ x ∧ EO16ρ K C Cp ρ y) := by
  unfold Top16.encrypt
  refine RelCT.seq (mat_tr v.callee.s8 (v.s16 n c hs) hk hc hij ht) (ifOk_tr
    (fun x y ⟨_, ⟨_, _, _, e₁, h₁⟩, ⟨_, _, _, e₂, h₂⟩⟩ => by rw [h₁.m.r15, h₂.m.r15, e₁, e₂])
    (RelCT.mono (rest_tr hK v hE hCp hk hc htl) ?_ fun _ _ h => h) ?_)
  · rintro x y ⟨x₀, y₀, ⟨hl, ⟨ek₁, m₁, r₁, e₁, h₁⟩, ⟨ek₂, m₂, r₂, e₂, h₂⟩⟩, hx, hy, hne⟩
    have o₁ := KeyGen.r15_ne h₁.m.r15 hne
    have o₂ : allOk K.L.k (rhoE K.L ek₂) (K.L.k * K.L.k) := by rw [e₂, ← e₁]; exact o₁
    exact ⟨hl.post C.bs hx.b hy.b, ⟨ek₁, m₁, r₁, e₁, ER0.start (h₁.flag hx hc) o₁⟩,
      ⟨ek₂, m₂, r₂, e₂, ER0.start (h₂.flag hy hc) o₂⟩⟩
  · rintro x y ⟨x₀, y₀, ⟨hl, ⟨ek₁, m₁, r₁, e₁, h₁⟩, ⟨ek₂, m₂, r₂, e₂, h₂⟩⟩, hx, hy, he⟩
    have o₁ := KeyGen.r15_eq h₁.m.r15 he
    have o₂ : ¬ allOk K.L.k (rhoE K.L ek₂) (K.L.k * K.L.k) := by rw [e₂, ← e₁]; exact o₁
    have k₁ := h₁.flag hx hc
    have k₂ := h₂.flag hy hc
    exact ⟨hl.post C.bs hx.b hy.b, ⟨ek₁, m₁, r₁, e₁, k₁.i.out, k₁.m.r15, fun h => absurd h o₁⟩,
      ⟨ek₂, m₂, r₂, e₂, k₂.i.out, k₂.m.r15, fun h => absurd h o₂⟩⟩

end Enc16

end VG.Proof.MlKem.X86_64
