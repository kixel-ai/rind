module

public import VerifiedGarbage.Proof.MlKem.AArch64.Kem16.VRest
public import VerifiedGarbage.Impl.MlKem.AArch64.Kem16P
import VerifiedGarbage.Proof.Framework.AArch64.Syms
public import VerifiedGarbage.Impl.MlKem.AArch64.Kem16
public import VerifiedGarbage.Proof.MlKem.AArch64.Noise.Layout
public import VerifiedGarbage.Proof.MlKem.AArch64.Dot.Table
public import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.DotSpec
public import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.Matrix
public import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.TransformTables
import VerifiedGarbage.Proof.MlKem.AArch64.Noise.Cbd16Call
import VerifiedGarbage.Proof.MlKem.AArch64.Noise.Output
import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.TableApart
import VerifiedGarbage.Proof.MlKem.AArch64.Ntt16.Call
import VerifiedGarbage.Proof.Framework.RelCTAssoc
public import VerifiedGarbage.Proof.MlKem.AArch64.KemOps

/-! ### `MlKem.AArch64.Kem16P.Noise`, which this module and modules that import it used -/

section

/-!
# The noise from the matrix's PRF outputs

`outBuf_ok`: `SamplePolyCBD₂` of buffer `N` into its polynomial (`target`:
`ŷ[N]`, `e₁[N - k]` or `e₂`), transformed for `ŷ`.
-/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.Kem16P

open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KEM VG.Proof.MlKem.AArch64
open VG.Proof.MlKem.AArch64.Kem
open VG.Spec.Sha3 (bytesAt)
open VG.Spec.MlKem
open VG.Proof.MlKem

variable {P : KemLay} {L : Layout}

/-- Where the polynomial of PRF output `N ≤ 2k` goes. -/
theorem target_ok (hw : P.Wf) (hr : Noise.Room P) {N : Nat} (hN : N ≤ 2 * P.k) :
    NS + 1024 ≤ Impl.MlKem.AArch64.Kem16P.target P N ∧
    Impl.MlKem.AArch64.Kem16P.target P N + 1024 ≤ P.scl ∧
    Impl.MlKem.AArch64.Kem16P.target P N < 65536 ∧
    (Impl.MlKem.AArch64.Kem16P.target P N + 1024 ≤ TP P ∨ SV P + 48 ≤ Impl.MlKem.AArch64.Kem16P.target P N) ∧
    YH P ≤ Impl.MlKem.AArch64.Kem16P.target P N := by
  have := hw.facts
  unfold Impl.MlKem.AArch64.Kem16P.target
  split
  · rename_i h; refine ⟨by lom, by lom, by lom, .inl (by lom), by lom⟩
  · split
    · rename_i h h'
      have hf := Noise.noise_fits hr (i := N - P.k) (by omega_arith)
      have hs := Noise.noise_past_kem hr (N - P.k)
      refine ⟨by lom, hf, by omega_arith, .inr hs, by lom⟩
    · refine ⟨by lom, by lom, by lom, .inl (by lom), by lom⟩

/-- Two PRF outputs' polynomials are apart. -/
theorem target_apart (hw : P.Wf) (hr : Noise.Room P) {N N' : Nat} (hN : N ≤ 2 * P.k) (hN' : N' ≤ 2 * P.k)
    (hne : N ≠ N') :
    Impl.MlKem.AArch64.Kem16P.target P N + 1024 ≤ Impl.MlKem.AArch64.Kem16P.target P N' ∨
    Impl.MlKem.AArch64.Kem16P.target P N' + 1024 ≤ Impl.MlKem.AArch64.Kem16P.target P N := by
  have := hw.facts
  have hs := hr.kem
  have hz := hr.size
  unfold Impl.MlKem.AArch64.Kem16P.target Impl.MlKem.AArch64.Noise.noiseOff
  split <;> split <;> (try split) <;> (try split) <;> lom

/-- `outBuf`: `SamplePolyCBD₂` of buffer `N` into its polynomial, transformed for `ŷ`. -/
theorem outBuf_ok {s₀ s : State} (hp : Pre P L s₀) (hr : Noise.Room P) (h : KB P L s₀ s)
    (htr : Optimized.TransformTables s) {N : Nat} (hN : N ≤ 2 * P.k) :
    WP isa (Impl.MlKem.AArch64.Kem16P.outBuf P N) s fun t => KB P L s₀ t ∧
      Frame [R (kA s₀) L.sc (Impl.MlKem.AArch64.Kem16P.target P N) 1024, R (kA s₀) L.sc NS 1024]
        s.mem t.mem ∧ t.gpr .x24 = s.gpr .x24 ∧ t.syms = s.syms ∧
      PolyIsW 16 t.mem (sA L s₀ (Impl.MlKem.AArch64.Kem16P.target P N))
        (if N < P.k then ntt (samplePolyCBD 2 (bytesAt s.mem (sA L s₀ (Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N)) 128))
          else samplePolyCBD 2 (bytesAt s.mem (sA L s₀ (Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N)) 128)) := by
  have hw := hp.wf
  obtain ⟨tN, tS, t64, tB, tY⟩ := target_ok hw hr hN
  generalize ht : Impl.MlKem.AArch64.Kem16P.target P N = T at tN tS t64 tB tY
  have hN9 : N ≤ 8 := by have := hw.facts; omega_arith
  have hbo : Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N < 65536 := by
    simp only [Impl.MlKem.AArch64.Kem16P.bufOff]; lom
  have hfs : T + 1024 ≤ L.len L.sc := by rw [hp.scl]; exact tS
  -- The buffer, its polynomial and the working space.
  have bR : ∀ {l : Nat}, l ≤ 504 → Region.mk (sA L s₀ (Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N)) l =
      R (kA s₀) L.sc (TP P + 168 * N) l := fun _ => rfl
  have dBT : (Region.mk (sA L s₀ (Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N)) 128).Disjoint
      (Region.mk (sA L s₀ T) 1024) := by
    rw [bR (by decide)]
    exact hp.args.rdisj hp.scb hp.scb (hp.fs (by lom)) hfs (.inl rfl) (.inr (by
      rcases tB with h | h
      · exact .inr (by omega_arith)
      · exact .inl (by lom)))
  have dTN : (polyRegion (sA L s₀ T)).Disjoint (polyRegion (sA L s₀ NS)) :=
    hp.args.rdisj hp.scb hp.scb hfs (hp.fs (by lom)) (.inl rfl) (.inr (.inr tN))
  have cT : Covers [R (kA s₀) L.sc T 1024] s.wr := cov_w hp h ⟨hp.scw, hp.scb⟩ hfs
  have cN : Covers [R (kA s₀) L.sc NS 1024] s.wr := cov_s hp h (by lom)
  have cB : Covers [R (kA s₀) L.sc (TP P + 168 * N) 128] (s.rd ++ s.wr) := cov_sr hp h (by lom)
  have sT : Safe P L s₀ (R (kA s₀) L.sc T 1024) := safe_R hp ⟨hp.scw, hp.scb⟩ hfs (.inr (by
    rcases tB with h | h
    · exact .inr (by lom)
    · exact .inl h))
  have sN : Safe P L s₀ (R (kA s₀) L.sc NS 1024) := safe_scr hp (by lom)
  unfold Impl.MlKem.AArch64.Kem16P.outBuf
  rw [ht]
  simp only [seqs]
  -- The pointers and `SamplePolyCBD₂`.
  have sample : WP isa (.seq (.block (Impl.MlKem.AArch64.ptrTo .x0 .x28 (Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N) ++
      Impl.MlKem.AArch64.ptrTo .x1 .x28 T)) Impl.MlKem.AArch64.Noise.cbdCall) s fun v =>
      Kept [R (kA s₀) L.sc T 1024] s v ∧
      PolyIsW (cw true) v.mem (sA L s₀ T)
        (samplePolyCBD 2 (bytesAt s.mem (sA L s₀ (Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N)) 128)) := by
    refine WP.seq (wp_ptrTo (by decide) hbo fun a ha ea => wp_ptrTo' (by decide) t64 fun u hu eu => ?_)
    have ou : Only [.x0, .x1] s u := (ha.trans hu).mono (by simp)
    have ku : Kept [R (kA s₀) L.sc T 1024] s u := Kept.of_keep ou.keep ou.mem (by decide)
    exact cbdW_call (by rw [hu.get .x0 (by decide), ea, e28 h])
      (by rw [eu, ha.get .x28 (by decide), e28 h]) dBT
      (by rw [ou.rd, ou.wr, bR (by decide)]; exact Covers.cons (Covers.head cB) (Covers.right cT))
      (by rw [ou.wr]; exact cT)
      (fun v kv pv => ⟨ku.trans kv, by simpa only [ou.mem] using pv⟩)
  apply WP.assoc
  refine WP.seq (WP.mono_syms sample fun v ⟨kv, pv⟩ sv => ?_)
  have kbv := h.call kv (fun r hr => by rw [List.mem_singleton.mp hr]; exact sT)
  by_cases hk : N < P.k
  · rw [ite_eq_left hk, ite_eq_left hk]
    have tv := htr.frame sv kv.rd kv.wr kv.sp kv.frame cT
    have cv : Covers [polyRegion (sA L s₀ T), polyRegion (sA L s₀ NS)] v.wr := by
      rw [kv.wr]; exact Covers.cons (Covers.head cT) (Covers.cons (Covers.head cN) Covers.nil)
    refine WP.mono_syms (Ntt16.nttAtWithW_ok t64 (e28 kbv T) pv (covers_prefix (by decide : 512 ≤ 1024) (Covers.head cv))
      (tv.forward.ready cv)) fun t ⟨kt, pt⟩ st => ?_
    have kt' : Kept [R (kA s₀) L.sc T 1024, R (kA s₀) L.sc NS 1024] v t := kt.sub fun x hx => by
      rw [List.mem_singleton.1 hx]
      exact ⟨_, List.mem_cons_self .., Region.sub_prefix (by decide : 512 ≤ 1024)⟩
    refine ⟨kbv.call kt' fun r hr => ?_, (kv.frame.mono (by simp)).trans kt'.frame,
      (kt'.cs .x24 (by decide) (by decide)).trans (kv.cs .x24 (by decide) (by decide)), st.trans sv, pt⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact sT
      · exact sN
  · rw [ite_eq_right hk, ite_eq_right hk]
    refine wp_nil ⟨kbv, kv.frame.mono (by simp), kv.cs .x24 (by decide) (by decide), sv, pv⟩

/-! ## The noise -/

/-- What the noise writes: `ŷ` and `e₂`, the NTT's working space, and `e₁`. -/
abbrev noiseW (P : KemLay) (L : Layout) (s₀ : State) : List Region :=
  [R (kA s₀) L.sc (YH P) (1024 * P.k + 1024), R (kA s₀) L.sc NS 1024,
    R (kA s₀) L.sc (Impl.MlKem.AArch64.Noise.noiseOff P 0) (1024 * P.k)]

/-- The polynomial of PRF output `N`: `ŷ[N]`, `e₁[N - k]` or `e₂`. -/
def tPoly (P : KemLay) (rv : List Byte) (N : Nat) : Poly := if N < P.k then encY rv N else cbd rv N

/-- After the polynomials of the first `j` PRF outputs. -/
structure NInv (P : KemLay) (L : Layout) (s₀ s : State) (rv : List Byte) (j : Nat) (t : State) : Prop where
  kb : KB P L s₀ t
  x24 : t.gpr .x24 = s.gpr .x24
  syms : t.syms = s.syms
  fr : Frame (noiseW P L s₀) s.mem t.mem
  done : ∀ N < j, PolyIsW 16 t.mem (sA L s₀ (Impl.MlKem.AArch64.Kem16P.target P N)) (tPoly P rv N)
  ep : ∀ f, j ≤ 2 * P.k → PolyIsW 16 s.mem (sA L s₀ (EP P)) f → PolyIsW 16 t.mem (sA L s₀ (EP P)) f

theorem target_sub (hw : P.Wf) (hr : Noise.Room P) {s₀ : State} {N : Nat} (hN : N ≤ 2 * P.k) :
    ∃ r' ∈ noiseW P L s₀, Region.Sub (R (kA s₀) L.sc (Impl.MlKem.AArch64.Kem16P.target P N) 1024) r' := by
  have := hw.facts
  unfold Impl.MlKem.AArch64.Kem16P.target
  split
  · exact ⟨_, List.mem_cons_self .., R.sub2 (by lom) (by lom)⟩
  · split
    · rename_i h h'
      have := hr.size
      refine ⟨R (kA s₀) L.sc (Impl.MlKem.AArch64.Noise.noiseOff P 0) (1024 * P.k), by simp, R.sub2 ?_ ?_⟩ <;>
        simp only [Impl.MlKem.AArch64.Noise.noiseOff] <;> omega_arith
    · exact ⟨_, List.mem_cons_self .., R.sub2 (by lom) (by lom)⟩

/-- What the noise writes misses a region below `YH` or between `TP` and `SV`. -/
theorem noiseW_far {s₀ : State} (hp : Pre P L s₀) (hr : Noise.Room P) {o l : Nat} (hf : o + l ≤ SV P + 48)
    (ho : o + l ≤ NS ∨ (NS + 1024 ≤ o ∧ o + l ≤ YH P) ∨ TP P ≤ o) :
    ∀ r ∈ noiseW P L s₀, (R (kA s₀) L.sc o l).Disjoint r := by
  have hw := hp.wf
  intro r hr'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl | rfl
  · exact sdisj hp hf (by lom) (by rcases ho with h | h | h <;> lom)
  · exact sdisj hp hf (by lom) (by rcases ho with h | h | h <;> lom)
  · have hs := Noise.noise_past_kem hr 0
    have hz := Noise.noise_fits (P := P) hr (i := P.k - 1) (by have := hw.facts; omega_arith)
    refine hp.args.rdisj hp.scb hp.scb (hp.fs hf) ?_ (.inl rfl) (.inr (.inl (by omega_arith)))
    rw [hp.scl]; simp only [Impl.MlKem.AArch64.Noise.noiseOff] at hz ⊢; have := hw.facts; omega_arith

/-- **The noise** from the buffers of the first `n ≥ 2k` PRF outputs. -/
theorem noiseP_ok {s₀ s : State} (hp : Pre P L s₀) (hr : Noise.Room P)
    (h : KB P L s₀ s) (htr : Optimized.TransformTables s) {n : Nat} (hn : 2 * P.k ≤ n) {rv : List Byte}
    (hrv : bytesAt s.mem (sA L s₀ RB) 32 = rv)
    (hprf : ∀ N < min n (Impl.MlKem.AArch64.Kem16P.prfs P), PrfAt P L s₀ s.mem s.mem N) :
    WP isa (Impl.MlKem.AArch64.Kem16P.noiseP P n) s
      (NInv P L s₀ s rv (min n (Impl.MlKem.AArch64.Kem16P.prfs P))) := by
  have hw := hp.wf
  have hc : min n (Impl.MlKem.AArch64.Kem16P.prfs P) ≤ 2 * P.k + 1 := by
    simp only [Impl.MlKem.AArch64.Kem16P.prfs]; omega_arith
  unfold Impl.MlKem.AArch64.Kem16P.noiseP
  have hne : 0 < min n (Impl.MlKem.AArch64.Kem16P.prfs P) := by
    simp only [Impl.MlKem.AArch64.Kem16P.prfs]; have := hw.facts; omega_arith
  apply WPs.seqs (map_range_ne_nil hne _)
  refine WPs.range (fun j hj t ht => ?_) ⟨h, rfl, rfl, Frame.refl _ _, fun N hN => absurd hN (Nat.not_lt_zero _), fun _ _ h => h⟩
  have hjk : j ≤ 2 * P.k := by omega_arith
  have cW : Covers (noiseW P L s₀) s.wr := by
    refine Covers.cons (cov_s hp h (by lom)) (Covers.cons (cov_s hp h (by lom)) (Covers.cons ?_ Covers.nil))
    refine cov_w hp h ⟨hp.scw, hp.scb⟩ ?_
    rw [hp.scl]; have := Noise.noise_fits (P := P) hr (i := P.k - 1) (by have := hw.facts; omega_arith)
    simp only [Impl.MlKem.AArch64.Noise.noiseOff] at this ⊢; have := hw.facts; omega_arith
  have tt := htr.frame ht.syms (ht.kb.rd.trans h.rd.symm) (ht.kb.wr.trans h.wr.symm) (ht.kb.sp.trans h.sp.symm)
    ht.fr cW
  refine WP.mono (outBuf_ok hp hr ht.kb tt hjk) fun u ⟨ku, fu, xu, su, pu⟩ => ?_
  obtain ⟨tN, tS, t64, tB, tY⟩ := target_ok hw hr hjk
  have dS : ∀ r ∈ [R (kA s₀) L.sc (Impl.MlKem.AArch64.Kem16P.target P j) 1024, R (kA s₀) L.sc NS 1024],
      ∃ r' ∈ noiseW P L s₀, Region.Sub r r' := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl
    · exact target_sub hw hr hjk
    · exact ⟨_, by simp, fun _ h => h⟩
  -- The buffer is as the matrix left it.
  have hb : bytesAt t.mem (sA L s₀ (Impl.MlKem.AArch64.Kem16P.bufOff (TP P) j)) 128 = VG.Spec.MlKem.prf 2 rv (BitVec.ofNat 8 j) := by
    rw [show sA L s₀ (Impl.MlKem.AArch64.Kem16P.bufOff (TP P) j) = sA L s₀ (TP P + 168 * j) from rfl,
      bytesAt_frame ht.fr (noiseW_far hp hr (o := TP P + 168 * j) (l := 128) (by lom) (.inr (.inr (by lom))))
        (by decide), ← hrv]
    exact Noise.output_prf (by have := hw.facts; omega_arith) (hprf j hj)
  have hfs : ∀ {M : Nat}, M ≤ 2 * P.k →
      Impl.MlKem.AArch64.Kem16P.target P M + 1024 ≤ L.len L.sc := fun hM => by
    rw [hp.scl]; exact (target_ok hw hr hM).2.1
  have keep : ∀ {N : Nat}, N ≤ 2 * P.k → N ≠ j → ∀ {f}, PolyIsW 16 t.mem (sA L s₀ (Impl.MlKem.AArch64.Kem16P.target P N)) f →
      PolyIsW 16 u.mem (sA L s₀ (Impl.MlKem.AArch64.Kem16P.target P N)) f := fun {N} hN hne {f} hf => by
    refine polyIsW_frame_poly (w16 := true) fu (fun r hr' => ?_) hf
    obtain ⟨tN', tS', t64', tB', tY'⟩ := target_ok hw hr hN
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl
    · exact hp.args.rdisj hp.scb hp.scb (hfs hN) (hfs hjk) (.inl rfl) (.inr (target_apart hw hr hN hjk hne))
    · exact hp.args.rdisj hp.scb hp.scb (hfs hN) (hp.fs (by lom)) (.inl rfl) (.inr (.inr tN'))
  refine ⟨ku, xu.trans ht.x24, su.trans ht.syms, ht.fr.trans (fu.sub dS), fun N hN => ?_, fun f hj2 hf => ?_⟩
  · rcases (by omega_arith : N < j ∨ N = j) with hN | rfl
    · exact keep (by omega_arith) (by omega_arith) (ht.done N hN)
    · rw [hb] at pu
      exact pu
  · have e2 : Impl.MlKem.AArch64.Kem16P.target P (2 * P.k) = EP P := by
      simp only [Impl.MlKem.AArch64.Kem16P.target, ite_eq_right (show ¬ 2 * P.k < P.k by omega_arith), Nat.lt_irrefl, ite_false]
    have := keep (N := 2 * P.k) (Nat.le_refl _) (by omega_arith) (f := f) (by rw [e2]; exact ht.ep f (by omega_arith) hf)
    rwa [e2] at this

end VG.Proof.MlKem.AArch64.Kem16P

end

end

/-! ### `MlKem.AArch64.Kem16P.VRest`, which only this module used -/

section

/-! # `v`

`v_restE`: `Kem16P.vRestP` decodes `t̂` from `ek` with 16 bits into the consumed
first row of the matrix (`v_decodeW`), takes its fused dot product with `ŷ`,
the inverse transform and the sum with `e₂`, at `EP`, in 16 bits, widens the sum
into `PP` and adds the decompressed message there with 32 bits. -/

@[expose] public section
namespace VG.Proof.MlKem.AArch64.Kem
open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KEM VG.Proof.MlKem.AArch64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)
variable {P : KemLay} {L : Layout}

theorem v_tailE {s₀ s : State} (hp : Pre P L s₀)
    (hc : Calls P) {kE eo kC co : Nat} (A : EncArgs P L kE eo kC co)
    {mE mB : Mem} {v : BitVec 64} {rv mv : List Byte} {T : Nat → Poly}
    (B : EncPtr L s₀ kE eo kC co v)
    (e₀ : VInvW P L s₀ kC co mE mB v rv mv P.k P.k s)
    (ht : Optimized.TransformTables s)
    (t₀ : PolyIsW 16 s.mem (sA L s₀ (TP P)) (KPke.dotK T (encY rv) P.k))
    (e2 : PolyIsW 16 s.mem (sA L s₀ (EP P)) (cbd rv (2 * P.k))) :
    WPs [Ntt16.Readonly.nttInvAtWithW (TP P) NS,Kem16.addWAt (TP P) (EP P),
      Kem16.widenAt (TP P) (PP P),ddAt .x28 MB 1 (EP P),addAt (PP P) (EP P),
      P.ceLAt (PP P) P.dv .x24 (0+32*P.du*P.k)] s
      (fun t => VInvW P L s₀ kC co mE mB v rv mv P.k P.k t ∧
        bytesAt t.mem (kA s₀ (L.slot kC)+BitVec.ofNat 64 (co+32*P.du*P.k)) (32*P.dv)=
          compressEncode P.dv (vPoly P T rv mv)) := by
  have hw := hp.wf
  refine WPs.cons (WP.mono (invW_ok hp (po_TP hw) e₀.kb t₀.1 ht) fun s₁ ⟨kb₁, f₁, t₁, x₁⟩ => ?_)
  obtain e₁ := e₀.frame_far hp kb₁ x₁ f₁ (far_mul hp A (Nat.le_refl _) (Nat.le_refl _) (by lom) (by lom))
  rw [t₀.2] at t₁
  obtain p₂ : PolyIsW 16 s₁.mem (sA L s₀ (EP P)) (cbd rv (2 * P.k)) :=
    polyIsW_frame_poly (w16 := true) f₁ (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact papart hp (po_EP hw) (po_TP hw) (by lom)
      · exact sdisj hp (po_EP hw).le (by lom) (by lom)) e2
  have kb₂ := kb₁
  have e₂ := e₁
  have t₂ := t₁
  refine WPs.cons (WP.mono (addW_read_ok hp (po_TP hw) (by lom) (.inr (by lom)) kb₂ t₂.1 p₂.1)
    fun s₃ ⟨kb₃, f₃, t₃, x₃⟩ => ?_)
  obtain e₃ := e₂.frame_far hp kb₃ x₃ f₃ (far_one hp A (Nat.le_refl _) (Nat.le_refl _) (by lom) (by lom))
  rw [t₂.2, p₂.2] at t₃
  refine WPs.cons (WP.mono (widenW_ok hp (po_TP hw) (po_PP hw) (.inl (by lom)) e₃.kb t₃)
    fun s₄ ⟨kb₄, f₄, t₄, x₄⟩ => ?_)
  obtain e₄ := e₃.frame_far hp kb₄ x₄ f₄ (far_one hp A (Nat.le_refl _) (Nat.le_refl _) (by lom) (by lom))
  refine WPs.cons (WP.mono (dd_ok hp (k := 3) (o := MB) (d := 1) (off := EP P) (by decide)
    (hp.fs (by lom)) (by decide) (po_EP hw) (.inr (.inl (by lom))) e₄.kb)
    fun s₅ ⟨kb₅, f₅, p₅, x₅⟩ => ?_)
  obtain e₅ := e₄.frame_far hp kb₅ x₅ f₅ (far_one hp A (Nat.le_refl _) (Nat.le_refl _) (by lom) (by lom))
  obtain t₅ := polyIs_frame f₅ (fun r hr => by
    rw [List.mem_singleton.mp hr]; exact papart hp (po_PP hw) (po_EP hw) (by lom)) t₄
  have hm : bytesAt s₄.mem (kA s₀ (L.slot 3) + BitVec.ofNat 64 MB) (32 * 1) = mv := e₄.m
  rw [hm] at p₅
  refine WPs.cons (WP.mono (add_ok hp (po_PP hw) (po_EP hw) (.inr (by lom)) e₅.kb t₅.1 p₅.1)
    fun s₆ ⟨kb₆, f₆, t₆, x₆⟩ => ?_)
  obtain e₆ := e₅.frame_far hp kb₆ x₆ f₆ (far_one hp A (Nat.le_refl _) (Nat.le_refl _) (by lom) (by lom))
  rw [t₅.2, p₅.2] at t₆
  have fC := A.fC
  obtain hmk := Nat.mul_assoc 32 P.du P.k
  refine WPs.single (WP.mono (ceL_at hp hc (off := PP P) (d := P.dv) (k := kC) (o := co + 32 * P.du * P.k)
    (po_PP hw) (.inr rfl) A.hkC A.wC (by lom) (by
      rcases A.sC with hC | hC
      · exact .inl hC
      · exact .inr ⟨by subst hC; lom, .inr (by subst hC; lom)⟩)
    e₆.kb t₆.1 (by decide) (by have := hp.args.len _ (hp.lt A.hkC); lom)
    (by rw [e₆.x24, B.x24, ptr_add, Nat.zero_add])) fun s₇ ⟨kb₇, f₇, b₇, x₇⟩ => ?_)
  refine ⟨e₆.frame_far hp kb₇ x₇ f₇ fun r hr => by
    rw [List.mem_singleton.mp hr]; exact far_ct hp A (Nat.le_refl _) (by lom), ?_⟩
  rw [b₇, t₆.2]

theorem v_restE {s₀ s : State} (hp : Pre P L s₀)
    (hc : Calls P) {kE eo kC co : Nat} (A : EncArgs P L kE eo kC co)
    {mE mB : Mem} {v : BitVec 64} {rv mv : List Byte} {T : Nat → Poly}
    (B : EncPtr L s₀ kE eo kC co v)
    (hT : ∀j<P.k, decode12 (bytesAt s₀.mem (kA s₀ (L.slot kE)+BitVec.ofNat 64 (eo+384*j)) 384)=T j)
    (htr : Optimized.TransformTables s)
    (h : VInvW P L s₀ kC co mE mB v rv mv P.k P.k s)
    (ht : Dot.GammaArtifact s.mem (s.syms "VG_MLKEM_GAMMA"))
    (hcT : Covers [⟨s.syms "VG_MLKEM_GAMMA",512⟩] (s.rd++s.wr))
    (ha : ∀r∈encW P L s₀ kC co, (⟨s.syms "VG_MLKEM_GAMMA",512⟩ : Region).Disjoint r)
    (e2 : PolyIsW 16 s.mem (sA L s₀ (EP P)) (cbd rv (2 * P.k))) :
    WP isa (Impl.MlKem.AArch64.Kem16P.vRestP P .x19 0 .x28 MB .x24 0) s
      (fun t => VInvW P L s₀ kC co mE mB v rv mv P.k P.k t ∧
        bytesAt t.mem (kA s₀ (L.slot kC)+BitVec.ofNat 64 (co+32*P.du*P.k)) (32*P.dv)=
          compressEncode P.dv (vPoly P T rv mv)) := by
  have hw := hp.wf
  apply WPs.seqs (by simp)
  apply WPs.append
  refine WPs.mono_syms (v_decodeW hp A B hT h) fun t ⟨vt,dt⟩ hs => ?_
  obtain ga : ∀r∈[R (kA s₀) L.sc AH (1024*P.k)],
      (⟨s.syms "VG_MLKEM_GAMMA",512⟩ : Region).Disjoint r := by
    intro r hh
    rw [List.mem_singleton.mp hh]
    obtain ⟨r',hm,hh'⟩ := (firstRow_vfar hp A).2.2.2.2
    exact (ha r' hm).sub_right hh'
  obtain gt : Dot.GammaArtifact t.mem (t.syms "VG_MLKEM_GAMMA") := by
    rw [hs]; exact gamma_frame ht dt.frame ga
  obtain ct : Covers [⟨t.syms "VG_MLKEM_GAMMA",512⟩] (t.rd++t.wr) := by
    simpa only [hs,dt.kb.rd,dt.kb.wr,←h.kb.rd,←h.kb.wr] using hcT
  obtain da : (polyRegion (sA L s₀ (TP P))).Disjoint ⟨t.syms "VG_MLKEM_GAMMA",512⟩ := by
    rw [hs]
    exact ((ha (R (kA s₀) L.sc PB (SV P-PB)) (by simp [encW])).sub_right
      (R.sub2 (by lom) (by lom))).symm
  obtain trt := htr.frame hs (dt.kb.rd.trans h.kb.rd.symm) (dt.kb.wr.trans h.kb.wr.symm)
    (dt.kb.sp.trans h.kb.sp.symm) dt.frame (cov_w hp h.kb ⟨hp.scw,hp.scb⟩ (hp.fs (by lom)))
  refine WPs.cons (WP.mono_syms (fusedW_ok hp (po_TP hw) dt.kb (decodedTerms P)
    (decoded_readyW hp dt gt ct da).data) fun u ⟨ku,fu,pu,xu⟩ hsu => ?_)
  rw [decoded_sum] at pu
  obtain vu := vt.frame_far hp ku xu fu (far_one hp A (Nat.le_refl _) (Nat.le_refl _) (by lom) (by lom))
  obtain tru := trt.frame hsu (ku.rd.trans dt.kb.rd.symm) (ku.wr.trans dt.kb.wr.symm)
    (ku.sp.trans dt.kb.sp.symm) fu (cov_w hp dt.kb ⟨hp.scw,hp.scb⟩ (hp.fs (by lom)))
  obtain e2t : PolyIsW 16 t.mem (sA L s₀ (EP P)) (cbd rv (2 * P.k)) :=
    polyIsW_frame_poly (w16 := true) dt.frame (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact sdisj hp (po_EP hw).le (by lom) (by lom)) e2
  obtain e2u : PolyIsW 16 u.mem (sA L s₀ (EP P)) (cbd rv (2 * P.k)) :=
    polyIsW_frame_poly (w16 := true) fu (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact papart hp (po_EP hw) (po_TP hw) (by lom)) e2t
  exact v_tailE hp hc A B vu tru pu e2u

end VG.Proof.MlKem.AArch64.Kem

end

end

/-! ### `MlKem.AArch64.Kem16P.URow`, which only this module used -/

section

/-! # The rows of `u`, keeping `e₂`

`u_rowsE`: each row of `u` is the fused dot product, the inverse transform and the
sum with `e₁[i]` in 16 bits, widened into `PP` for the compression, with a polynomial
at `EP` (`e₂`) kept through the rows. -/

@[expose] public section
namespace VG.Proof.MlKem.AArch64.Kem
open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KEM VG.Proof.MlKem.AArch64
open VG.Spec.MlKem
open VG.Impl.MlKem.AArch64.Noise (noiseOff)
variable {P : KemLay} {L : Layout}

theorem fused_u_rowE {s₀ s : State} (hp : Pre P L s₀) (hr : Noise.Room P) (hc : Calls P)
    {kE eo kC co : Nat} (A : EncArgs P L kE eo kC co)
    {mE mB : Mem} {v : BitVec 64} {rv mv : List Byte} {i : Nat}
    (B : EncPtr L s₀ kE eo kC co v) (hi : i<P.k)
    (h : EInvW true P L s₀ kC co mE mB v rv mv P.k i s)
    {F G : (Nat × Nat) → Poly}
    (hd : DotW.LoopDataW s .x28 .x28 (s.gpr .x28+BitVec.ofNat 64 (TP P)) (s.syms "VG_MLKEM_GAMMA")
      (uTerms P i) (Dot.polyValues F) (Dot.polyValues G) Dot.gammaValues)
    (hsum : Dot.polySum (uTerms P i) F G = KPke.dotK (fun j => aMW true P L s₀ mB j i) (encY rv) P.k)
    (ht : Optimized.TransformTables s)
    (he : PolyIsW 16 s.mem (sA L s₀ (noiseOff P i)) (cbd rv (P.k+i)))
    {E : Poly} (hE : PolyIsW 16 s.mem (sA L s₀ (EP P)) E) :
    WP isa (Kem16.uRow P .x24 0 i) s
      (fun t => EInvW true P L s₀ kC co mE mB v rv mv P.k (i+1) t ∧ PolyIsW 16 t.mem (sA L s₀ (EP P)) E) := by
  have hw := hp.wf
  obtain hn : i≤P.k := Nat.le_of_lt hi
  obtain ef : noiseOff P i+1024≤L.len L.sc := by rw [hp.scl]; exact Noise.noise_fits hr hi
  obtain ep := Noise.noise_past_kem hr i
  obtain far : ∀r∈[R (kA s₀) L.sc (TP P) 1024,R (kA s₀) L.sc NS 1024],
      (polyRegion (sA L s₀ (noiseOff P i))).Disjoint r := by
    intro r hh
    rcases mem2' hh with rfl | rfl <;>
      exact hp.args.rdisj hp.scb hp.scb ef (hp.fs (by lom)) (.inl rfl) (.inr (.inr (by lom)))
  simp only [Kem16.uRow, seqs]
  refine WP.seq (WP.mono_syms (WP.mono (fusedW_ok hp (po_TP hw) h.kb (uTerms P i) hd)
    fun t ⟨kt,ft,pt,xt⟩ => (⟨h.frame hp kt xt ft (far_one hp A (Nat.le_refl _) hn (by lom) (by lom)),ft,pt⟩ :
      EInvW true P L s₀ kC co mE mB v rv mv P.k i t ∧ _ ∧ _)) fun s₁ ⟨e₁,f₁,t₁⟩ sy₁ => ?_)
  obtain p₁ : PolyIsW 16 s₁.mem _ _ := polyIsW_frame_poly (w16 := true) f₁
    (fun r hh => far r (by rw [List.mem_singleton.mp hh]; exact List.mem_cons_self ..)) he
  rw [hsum] at t₁
  obtain q₁ : PolyIsW 16 s₁.mem _ _ := polyIsW_frame_poly (w16 := true) f₁ (fun r hh => by
    rw [List.mem_singleton.mp hh]; exact papart hp (po_EP hw) (po_TP hw) (by lom)) hE
  obtain ht₁ := ht.frame sy₁ (e₁.kb.rd.trans h.kb.rd.symm) (e₁.kb.wr.trans h.kb.wr.symm) (e₁.kb.sp.trans h.kb.sp.symm)
    f₁ (cov_w hp h.kb ⟨hp.scw,hp.scb⟩ (o:=TP P) (l:=1024) (hp.fs (by lom)))
  refine WP.seq (WP.mono (invW_ok hp (po_TP hw) e₁.kb t₁.1 ht₁) fun s₂ ⟨kb₂,f₂,t₂,x₂⟩ => ?_)
  obtain e₂ := e₁.frame hp kb₂ x₂ f₂ (far_mul hp A (Nat.le_refl _) hn (by lom) (by lom))
  obtain p₂ : PolyIsW 16 s₂.mem _ _ := polyIsW_frame_poly (w16 := true) f₂ far p₁
  rw [t₁.2] at t₂
  obtain q₂ : PolyIsW 16 s₂.mem _ _ := polyIsW_frame_poly (w16 := true) f₂ (fun r hh => by
    rcases mem2' hh with rfl | rfl
    · exact papart hp (po_EP hw) (po_TP hw) (by lom)
    · exact sdisj hp (po_EP hw).le (by lom) (by lom)) q₁
  refine WP.seq (WP.mono (addW_read_ok hp (po_TP hw) (Noise.noise_fits hr hi)
    (.inl (by lom)) e₂.kb t₂.1 p₂.1) fun s₃ ⟨kb₃,f₃,t₃,x₃⟩ => ?_)
  obtain e₃ := e₂.frame hp kb₃ x₃ f₃ (far_one hp A (Nat.le_refl _) hn (by lom) (by lom))
  rw [t₂.2,p₂.2] at t₃
  obtain q₃ : PolyIsW 16 s₃.mem _ _ := polyIsW_frame_poly (w16 := true) f₃ (fun r hh => by
    rw [List.mem_singleton.mp hh]; exact papart hp (po_EP hw) (po_TP hw) (by lom)) q₂
  refine WP.seq (WP.mono (widenW_ok hp (po_TP hw) (po_PP hw) (.inl (by lom)) e₃.kb t₃)
    fun s₄ ⟨kb₄,f₄,t₄,x₄⟩ => ?_)
  obtain e₄ := e₃.frame hp kb₄ x₄ f₄ (far_one hp A (Nat.le_refl _) hn (by lom) (by lom))
  obtain q₄ : PolyIsW 16 s₄.mem _ _ := polyIsW_frame_poly (w16 := true) f₄ (fun r hh => by
    rw [List.mem_singleton.mp hh]; exact papart hp (po_EP hw) (po_PP hw) (by lom)) q₃
  have fC := A.fC
  obtain hu := du_le hi
  refine WP.mono (ceL_at hp hc (off := PP P) (d := P.du) (k := kC) (o := co+32*P.du*i)
    (po_PP hw) (.inl rfl) A.hkC A.wC (by lom) (by
      rcases A.sC with hC | hC
      · exact .inl hC
      · exact .inr ⟨by subst hC; lom,.inr (by subst hC; lom)⟩)
    e₄.kb t₄.1 (by decide) (by have := hp.args.len _ (hp.lt A.hkC); lom)
    (by rw [e₄.x24, B.x24, ptr_add, Nat.zero_add])) fun s₅ ⟨kb₅,f₅,b₅,x₅⟩ => ?_
  obtain e₅ := e₄.frame hp kb₅ x₅ f₅ fun r hh => by
    rw [List.mem_singleton.mp hh]; exact far_ct hp A (Nat.le_refl _) (by lom)
  obtain q₅ : PolyIsW 16 s₅.mem _ _ := polyIsW_frame_poly (w16 := true) f₅ (fun r hh => by
    rw [List.mem_singleton.mp hh]
    refine hp.args.rdisj hp.scb (hp.lt A.hkC) (hp.fs (po_EP hw).le) (by lom) (.inr (.inr A.wC)) ?_
    rcases A.sC with hC | hC
    · exact .inl (Ne.symm hC)
    · subst hC; exact .inr (.inl (by lom))) q₄
  refine ⟨⟨e₅.kb,e₅.x24,e₅.r,e₅.m,e₅.a,e₅.y,fun j hj => ?_,e₅.fr⟩, q₅⟩
  rcases (by omega_using [hj] : j<i ∨ j=i) with hj | rfl
  · exact e₅.u j hj
  · rw [b₅,t₄.2]; rfl

theorem u_rowsE {s₀ s : State} (hp : Pre P L s₀) (hr : Noise.Room P) (hc : Calls P)
    {kE eo kC co : Nat} (A : EncArgs P L kE eo kC co)
    {mB : Mem} {v : BitVec 64} {rv mv : List Byte}
    (B : EncPtr L s₀ kE eo kC co v)
    (htr : Optimized.TransformTables s)
    (h : EInvW true P L s₀ kC co s.mem mB v rv mv P.k 0 s) (he : ErrorsW P L s₀ rv s)
    (ht : Dot.GammaArtifact s.mem (s.syms "VG_MLKEM_GAMMA"))
    (hcT : Covers [⟨s.syms "VG_MLKEM_GAMMA",512⟩] (s.rd++s.wr))
    (ha : ∀r∈encW P L s₀ kC co, (⟨s.syms "VG_MLKEM_GAMMA",512⟩ : Region).Disjoint r)
    {E : Poly} (hE : PolyIsW 16 s.mem (sA L s₀ (EP P)) E) :
    WPs ((List.range P.k).map (Kem16.uRow P .x24 0)) s
      (fun t => EInvW true P L s₀ kC co s.mem mB v rv mv P.k P.k t ∧ t.syms=s.syms ∧
        PolyIsW 16 t.mem (sA L s₀ (EP P)) E) := by
  apply WPs.range (I := fun i t => EInvW true P L s₀ kC co s.mem mB v rv mv P.k i t ∧ t.syms=s.syms ∧
    PolyIsW 16 t.mem (sA L s₀ (EP P)) E)
  · intro i hi t ⟨ei,hs,qi⟩
    obtain et := he.frame_enc hp hr A ei.fr
    obtain gt : Dot.GammaArtifact t.mem (t.syms "VG_MLKEM_GAMMA") := by
      rw [hs]; exact gamma_frame ht ei.fr ha
    obtain ct : Covers [⟨t.syms "VG_MLKEM_GAMMA",512⟩] (t.rd++t.wr) := by
      simpa only [hs,ei.kb.rd,ei.kb.wr,←h.kb.rd,←h.kb.wr] using hcT
    obtain da : (polyRegion (sA L s₀ (TP P))).Disjoint ⟨t.syms "VG_MLKEM_GAMMA",512⟩ := by
      rw [hs]
      have hw := hp.wf
      obtain hsub : Region.Sub (R (kA s₀) L.sc (TP P) 1024) (R (kA s₀) L.sc PB (SV P-PB)) :=
        R.sub2 (by lom) (by lom)
      exact ((ha _ (by simp [encW])).sub_right hsub).symm
    exact WP.mono_syms (fused_u_rowE hp hr hc A B hi ei (u_readyW hp hi ei gt ct da).data
      (u_sumW hi ei) (transform_enc_frame hp A h.kb ei.kb htr hs ei.fr) (et i hi) qi)
      fun u ⟨hu,qu⟩ hsu => ⟨hu,hsu.trans hs,qu⟩
  · exact ⟨h,rfl,hE⟩

end VG.Proof.MlKem.AArch64.Kem

end

end


/-! # The 16-bit encryption after the matrix computed PRF outputs

`encrypt_restP`: `Kem16P.encryptRestP`, the noise from the buffers (`noiseP_ok`), then the
rows of `u` and `v` (`after_noiseP`). `encrypt_rest_call`: `Kem16P.encryptRestCall`, which
computes `e₂` if it has to, and calls the shared function (`encryptRestBody`). It keeps `x19`
and `x24`, in which it has `ek` and the ciphertext, and `x30`, in `scratch`; its proof is
`encrypt_restP`'s, from an entry state with `ek` in `x19` (`atX19`). -/

@[expose] public section
namespace VG.Proof.MlKem.AArch64.Kem16P
open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KEM VG.Proof.MlKem.AArch64
open VG.Proof.MlKem.AArch64.Kem
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlKem
variable {P : KemLay} {L : Layout}
variable {prf : Nat→Nat→Prog isa}

/-- The rows of `u` and `v`, `e₂` at `EP`. -/
theorem after_noiseP {s₀ s : State} (hp : Pre P L s₀) (hr : Noise.Room P)
    (hc : Calls P) {kE eo kC co : Nat} (A : EncArgs P L kE eo kC co)
    {mB : Mem} {v : BitVec 64} {rv mv : List Byte} {T : Nat → Poly}
    (B : EncPtr L s₀ kE eo kC co v)
    (hT : ∀j<P.k, decode12 (bytesAt s₀.mem (kA s₀ (L.slot kE)+BitVec.ofNat 64 (eo+384*j)) 384)=T j)
    (htr : Optimized.TransformTables s)
    (h : EInvW true P L s₀ kC co s.mem mB v rv mv P.k 0 s) (he : ErrorsW P L s₀ rv s)
    (ht : Dot.GammaArtifact s.mem (s.syms "VG_MLKEM_GAMMA"))
    (hcT : Covers [⟨s.syms "VG_MLKEM_GAMMA",512⟩] (s.rd++s.wr))
    (ha : ∀r∈encW P L s₀ kC co, (⟨s.syms "VG_MLKEM_GAMMA",512⟩ : Region).Disjoint r)
    (hE : PolyIsW 16 s.mem (sA L s₀ (EP P)) (cbd rv (2 * P.k))) :
    WP isa (seqs (((List.range P.k).map (Kem16.uRow P .x24 0)) ++
      [Impl.MlKem.AArch64.Kem16P.vRestP P .x19 0 .x28 MB .x24 0])) s
      (fun t => VInvW P L s₀ kC co s.mem mB v rv mv P.k P.k t ∧
        bytesAt t.mem (kA s₀ (L.slot kC)+BitVec.ofNat 64 (co+32*P.du*P.k)) (32*P.dv)=
          compressEncode P.dv (vPoly P T rv mv)) := by
  apply WPs.seqs (by simp)
  apply WPs.append
  refine WPs.mono (u_rowsE hp hr hc A B htr h he ht hcT ha hE) fun t ⟨et,hs,qt⟩ => ?_
  obtain gt : Dot.GammaArtifact t.mem (t.syms "VG_MLKEM_GAMMA") := by
    rw [hs]; exact gamma_frame ht et.fr ha
  obtain ct : Covers [⟨t.syms "VG_MLKEM_GAMMA",512⟩] (t.rd++t.wr) := by
    simpa only [hs,et.kb.rd,et.kb.wr,←h.kb.rd,←h.kb.wr] using hcT
  exact WPs.single (v_restE hp hc A B hT (transform_enc_frame hp A h.kb et.kb htr hs et.fr)
    et.vinv gt ct (by simpa only [hs] using ha) qt)

/-- What the noise writes, `scratch` may be written. -/
theorem noiseW_cov {s₀ s : State} (hp : Pre P L s₀) (hr : Noise.Room P) (h : KB P L s₀ s) :
    Covers (noiseW P L s₀) s.wr := by
  have hw := hp.wf
  refine Covers.cons (cov_s hp h (by lom)) (Covers.cons (cov_s hp h (by lom)) (Covers.cons ?_ Covers.nil))
  refine cov_w hp h ⟨hp.scw, hp.scb⟩ ?_
  rw [hp.scl]; have := Noise.noise_fits (P := P) hr (i := P.k - 1) (by have := hw.facts; omega_using [this])
  simp only [Impl.MlKem.AArch64.Noise.noiseOff] at this ⊢; have := hw.facts; omega_arith

/-- **The noise, `u` and `v`**, the first `n ≥ 2k` PRF outputs in their buffers. -/
theorem encrypt_restP {s₀ s : State} (hp : Pre P L s₀) (hr : Noise.Room P)
    (hc : Calls P) {kE eo kC co : Nat} (A : EncArgs P L kE eo kC co) {n : Nat} (hn : 2 * P.k ≤ n)
    {mE mB : Mem} {v : BitVec 64} {rv mv : List Byte} {T : Nat → Poly}
    (B : EncPtr L s₀ kE eo kC co v)
    (hT : ∀j<P.k, decode12 (bytesAt s₀.mem (kA s₀ (L.slot kE)+BitVec.ofNat 64 (eo+384*j)) 384)=T j)
    (htr : Optimized.TransformTables s)
    (h : EInvW true P L s₀ kC co mE mB v rv mv 0 0 s)
    (ht : Dot.GammaArtifact s.mem (s.syms "VG_MLKEM_GAMMA"))
    (hcT : Covers [⟨s.syms "VG_MLKEM_GAMMA",512⟩] (s.rd++s.wr))
    (ha : ∀r∈encW P L s₀ kC co, (⟨s.syms "VG_MLKEM_GAMMA",512⟩ : Region).Disjoint r)
    (hn' : ∀r∈noiseW P L s₀, (⟨s.syms "VG_MLKEM_GAMMA",512⟩ : Region).Disjoint r)
    (hprf : ∀ N < min n (Impl.MlKem.AArch64.Kem16P.prfs P), PrfAt P L s₀ s.mem s.mem N)
    (hE : min n (Impl.MlKem.AArch64.Kem16P.prfs P) ≤ 2 * P.k → PolyIsW 16 s.mem (sA L s₀ (EP P)) (cbd rv (2 * P.k))) :
    WP isa (Impl.MlKem.AArch64.Kem16P.encryptRestP P n) s
      (fun t => ∃mN, Frame (noiseW P L s₀) s.mem mN ∧
        VInvW P L s₀ kC co mN mB v rv mv P.k P.k t ∧
        bytesAt t.mem (kA s₀ (L.slot kC)+BitVec.ofNat 64 (co+32*P.du*P.k)) (32*P.dv)=
          compressEncode P.dv (vPoly P T rv mv)) := by
  have hw := hp.wf
  have hk := hw.facts
  refine WP.seq (WP.mono (noiseP_ok hp hr h.kb htr hn h.r hprf) fun t nt => ?_)
  obtain hcnt : 2 * P.k ≤ min n (Impl.MlKem.AArch64.Kem16P.prfs P) := by
    simp only [Impl.MlKem.AArch64.Kem16P.prfs]; omega_using [hn]
  obtain far : ∀ {o l : Nat}, o + l ≤ SV P + 48 →
      (o + l ≤ NS ∨ (NS + 1024 ≤ o ∧ o + l ≤ YH P) ∨ TP P ≤ o) →
      ∀ r ∈ noiseW P L s₀, (R (kA s₀) L.sc o l).Disjoint r := fun hf ho => noiseW_far hp hr hf ho
  obtain e0 : EInvW true P L s₀ kC co t.mem mB v rv mv P.k 0 t := by
    refine ⟨nt.kb, nt.x24.trans h.x24, ?_, ?_, fun i hi j hj => ?_, fun j hj => ?_,
      fun _ h => absurd h (Nat.not_lt_zero _), Frame.refl _ _⟩
    · rw [bytesAt_frame nt.fr (far (o := RB) (l := 32) (by lom) (.inl (by lom))) (by decide)]; exact h.r
    · rw [bytesAt_frame nt.fr (far (o := MB) (l := 32) (by lom) (.inl (by lom))) (by decide)]; exact h.m
    · have := ij_lt hi hj
      obtain fa := far (o := aOff P i j) (l := 1024) (by lom) (.inr (.inl ⟨by lom, by lom⟩))
      exact ⟨reducedW_frame nt.fr fa (h.a i hi j hj).1, (polyAtW_frame nt.fr fa).trans (h.a i hi j hj).2⟩
    · have d := nt.done j (by omega_using [hcnt, hj])
      simp only [Impl.MlKem.AArch64.Kem16P.target, tPoly, ite_eq_left hj] at d
      exact d
  obtain er : ErrorsW P L s₀ rv t := by
    intro j hj
    obtain d := nt.done (P.k + j) (by omega_using [hcnt, hj])
    simp only [Impl.MlKem.AArch64.Kem16P.target, tPoly, ite_eq_right (show ¬ P.k + j < P.k by omega_using []),
      ite_eq_left (show P.k + j < 2 * P.k by omega_using [hj]), Nat.add_sub_cancel_left] at d
    exact d
  have hE' : PolyIsW 16 t.mem (sA L s₀ (EP P)) (cbd rv (2 * P.k)) := by
    by_cases he : min n (Impl.MlKem.AArch64.Kem16P.prfs P) ≤ 2 * P.k
    · exact nt.ep _ he (hE he)
    · obtain d := nt.done (2 * P.k) (by omega_using [he])
      simp only [Impl.MlKem.AArch64.Kem16P.target, tPoly, ite_eq_right (show ¬ 2 * P.k < P.k by omega_using []),
        Nat.lt_irrefl, ite_false] at d
      exact d
  obtain gt : Dot.GammaArtifact t.mem (t.syms "VG_MLKEM_GAMMA") := by
    rw [nt.syms]; exact gamma_frame ht nt.fr hn'
  obtain ct : Covers [⟨t.syms "VG_MLKEM_GAMMA",512⟩] (t.rd++t.wr) := by
    simpa only [nt.syms, nt.kb.rd, nt.kb.wr, ← h.kb.rd, ← h.kb.wr] using hcT
  obtain tt := htr.frame nt.syms (nt.kb.rd.trans h.kb.rd.symm) (nt.kb.wr.trans h.kb.wr.symm)
    (nt.kb.sp.trans h.kb.sp.symm) nt.fr (noiseW_cov hp hr h.kb)
  exact WP.mono (after_noiseP hp hr hc A B hT tt e0 er gt ct (by simpa only [nt.syms] using ha) hE')
    fun u ⟨eu, vu⟩ => ⟨t.mem, nt.fr, eu, vu⟩

/-! ## The shared function -/

/-- `s₀` with `v` in `x19`: the entry state whose callee-saved registers the shared function keeps. -/
def atX19 (s₀ : State) (v : BitVec 64) : State := { s₀ with gpr := fun r => if r = .x19 then v else s₀.gpr r }

theorem atX19_ne {s₀ : State} {v : BitVec 64} {r : Reg} (h : r ≠ .x19) : (atX19 s₀ v).gpr r = s₀.gpr r :=
  ite_eq_right h

theorem atX19_x19 (s₀ : State) (v : BitVec 64) : (atX19 s₀ v).gpr .x19 = v := by
  simp only [atX19, ite_true]

theorem kA_atX19 (s₀ : State) (v : BitVec 64) : kA (atX19 s₀ v) = kA s₀ := by
  funext b
  refine atX19_ne ?_
  rcases b with _ | _ | _ | _ | _ | b <;> simp [argReg]

theorem pre_atX19 {s₀ : State} (hp : Pre P L s₀) (v : BitVec 64) : Pre P L (atX19 s₀ v) :=
  ⟨by rw [kA_atX19]; exact hp.rd, by rw [kA_atX19]; exact hp.wr, by rw [kA_atX19]; exact hp.args, hp.sp16,
    hp.slots, hp.scw, hp.scl, hp.wf⟩

/-- The registers the shared function saves are at bytes `[restSave, restSave + 24)` of `scratch`. -/
abbrev restR (P : KemLay) (L : Layout) (s₀ : State) : Region :=
  R (kA s₀) L.sc (Impl.MlKem.AArch64.Kem16P.restSave P) 24

theorem rest_fits {s₀ : State} (hp : Pre P L s₀) (hr : Noise.Room P) :
    Impl.MlKem.AArch64.Kem16P.restSave P + 24 ≤ L.len L.sc := by
  have := hr.rest
  rw [hp.scl]; simp only [Impl.MlKem.AArch64.Kem16P.restSave]; omega_using [this]

theorem safe_rest {s₀ : State} (hp : Pre P L s₀) (hr : Noise.Room P) : Safe P L s₀ (restR P L s₀) :=
  safe_R hp ⟨hp.scw, hp.scb⟩ (rest_fits hp hr) (.inr (.inl (Nat.le_refl _)))

/-- A buffer of `scratch` before the saved registers is apart from them. -/
theorem rest_apart {s₀ : State} (hp : Pre P L s₀) (hr : Noise.Room P) {o l : Nat} (h : o + l ≤ SV P + 48) :
    (R (kA s₀) L.sc o l).Disjoint (restR P L s₀) :=
  hp.args.rdisj hp.scb hp.scb (hp.fs h) (rest_fits hp hr) (.inl rfl) (.inr (.inl h))

theorem rest_noise {s₀ : State} (hp : Pre P L s₀) (hr : Noise.Room P) :
    ∀ r ∈ noiseW P L s₀, (restR P L s₀).Disjoint r := by
  have hw := hp.wf
  intro r hh
  have h1 := hr.rest
  have hs := hr.size
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl
  · exact (rest_apart hp hr (by lom)).symm
  · exact (rest_apart hp hr (by lom)).symm
  · refine hp.args.rdisj hp.scb hp.scb (rest_fits hp hr) (by
      rw [hp.scl]; simp only [Impl.MlKem.AArch64.Noise.noiseOff]; have := hw.facts; omega_arith) (.inl rfl)
      (.inr (.inl ?_))
    simp only [Impl.MlKem.AArch64.Kem16P.restSave, Impl.MlKem.AArch64.Noise.noiseOff]
    omega_using [h1]

theorem rest_enc {s₀ : State} (hp : Pre P L s₀) (hr : Noise.Room P) {kE eo kC co : Nat} (A : EncArgs P L kE eo kC co) :
    ∀ r ∈ encW P L s₀ kC co, (restR P L s₀).Disjoint r := by
  have hw := hp.wf
  intro r hh
  rcases mem5 hh with rfl | rfl | rfl | rfl | rfl
  · exact (rest_apart hp hr (by lom)).symm
  · exact (rest_apart hp hr (by lom)).symm
  · exact (rest_apart hp hr (by lom)).symm
  · exact below_R hp hp.scb (rest_fits hp hr)
  · refine hp.args.rdisj hp.scb (hp.lt A.hkC) (rest_fits hp hr) A.fC (.inr (.inl hp.scw)) ?_
    rcases A.sC with h | h
    · exact .inl (Ne.symm h)
    · refine .inr (.inr ?_)
      subst h
      simp only [Impl.MlKem.AArch64.Kem16P.restSave, KEM.SV]
      omega_arith

/-- What the shared function has saved of the registers of `s`. -/
def RestSaved (P : KemLay) (L : Layout) (s₀ s : State) (m : Mem) : Prop :=
  ∀ k < 3, m.readW (kA s₀ L.sc + BitVec.ofNat 64 (Impl.MlKem.AArch64.Kem16P.restSave P + 8 * k)) 64 =
    s.gpr (Impl.MlKem.AArch64.Kem16P.restOwn.getD k .x0)

theorem RestSaved.frame {s₀ s : State} {m m' : Mem} (h : RestSaved P L s₀ s m)
    {rs : List Region} (hf : Frame rs m m') (hd : ∀ r ∈ rs, (restR P L s₀).Disjoint r) : RestSaved P L s₀ s m' :=
  fun k hk => by
    rw [← h k hk]
    refine hf.readW (r := restR P L s₀) ?_ hd (by decide)
    rw [show kA s₀ L.sc + BitVec.ofNat 64 (Impl.MlKem.AArch64.Kem16P.restSave P + 8 * k) =
      kA s₀ L.sc + BitVec.ofNat 64 (Impl.MlKem.AArch64.Kem16P.restSave P) + BitVec.ofNat 64 (8 * k) by rw [ptr_add]]
    exact contains_off (by omega_arith) (by decide)

theorem rest_bounds (hw : P.Wf) (hr : Noise.Room P) : Impl.MlKem.AArch64.Kem16P.restSave P % 8 = 0 ∧
    Impl.MlKem.AArch64.Kem16P.restSave P + 24 ≤ 32768 := by
  have := hr.save
  simp only [Impl.MlKem.AArch64.Kem16P.restSave]; lom

/-- The shared function's entry. -/
theorem restEnter_ok {s₀ s : State} (hp : Pre P L s₀) (hr : Noise.Room P)
    (h : KB P L s₀ s) :
    WP isa (.block (((List.range 3).map fun k => .str .x (Impl.MlKem.AArch64.Kem16P.restOwn.getD k .x0) .x28
        (Impl.MlKem.AArch64.Kem16P.restSave P + 8 * k)) ++
      ([Impl.MlKem.AArch64.mov .x19 .x0, Impl.MlKem.AArch64.mov .x24 .x1] : List Instr))) s fun t =>
      KB P L (atX19 s₀ (s.gpr .x0)) t ∧ t.gpr .x24 = s.gpr .x1 ∧ Frame [restR P L s₀] s.mem t.mem ∧
      RestSaved P L s₀ s t.mem ∧ Keep [.x19, .x24] s t := by
  have hw := hp.wf
  obtain ⟨h8, h3⟩ := rest_bounds hw hr
  have hf := rest_fits hp hr
  rw [WP.block_append_iff]
  have hin : ∀ k < 3, InRegions s.wr (kA s₀ L.sc + BitVec.ofNat 64 (Impl.MlKem.AArch64.Kem16P.restSave P + 8 * k)) 8 :=
    fun k hk => in_R (cov_w hp h ⟨hp.scw, hp.scb⟩ hf) (k := 8 * k) (n := 8) (by omega_arith) (by decide)
  refine WP.mono (WP.preservedV (KeyGen.saves_ok (kA s₀ L.sc) .x28 (Impl.MlKem.AArch64.Kem16P.restSave P)
    Impl.MlKem.AArch64.Kem16P.restOwn (by simpa [Impl.MlKem.AArch64.Kem16P.restOwn] using h3) h8 3 (by decide) h.x28 hin) (hc := rfl))
    fun s₁ ⟨⟨g₁, r₁, w₁, p₁, z₁, f₁⟩, v₁⟩ => wp_mov fun s₂ h₂ e₂ => wp_mov fun s₃ h₃ e₃ => wp_nil ?_
  have k₁ : Keep [] s s₁ := ⟨fun r _ => by rw [g₁], r₁, w₁, p₁, v₁⟩
  have k₃ : Keep [.x19, .x24] s s₃ := (k₁.trans (h₂.keep.trans h₃.keep)).mono
  have m₃ : s₃.mem = s₁.mem := by rw [h₃.mem, h₂.mem]
  have f₃ : Frame [restR P L s₀] s.mem s₃.mem := by rw [m₃]; exact f₁
  have kb₁ := h.frame k₁ f₁ (by decide) fun r hh => by
    rw [List.mem_singleton.mp hh]; exact safe_rest hp hr
  have k₁₃ : Keep [.x19, .x24] s₁ s₃ := (h₂.keep.trans h₃.keep).mono
  refine ⟨⟨k₃.rd.trans h.rd, k₃.wr.trans h.wr, k₃.sp.trans h.sp, fun k hk => ?_, fun r hp' ho => ?_, fun k hk => ?_,
    fun b hb => ?_, h.lens, h.nrd, fun r hr' => (k₃.vcs r hr').trans (h.vcs r hr')⟩, ?_, f₃,
    fun k hk => by rw [m₃]; exact z₁ k hk, k₃⟩
  · rw [kA_atX19, k₃.gpr _ (by rcases (by omega_arith : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> decide)]
    exact h.ptr k hk
  · by_cases h19 : r = .x19
    · subst h19
      rw [h₃.get .x19 (by decide), e₂, g₁]
      exact (atX19_x19 _ _).symm
    · rw [atX19_ne h19, k₃.gpr r (by
        intro hh
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl
        · exact h19 rfl
        · exact ho (by decide))]
      exact h.cs r hp' ho
  · rw [kA_atX19, m₃, atX19_ne (by rcases (by omega_arith : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
    exact kb₁.sv k hk
  · rw [kA_atX19, m₃]
    exact kb₁.ro b hb
  · rw [e₃, h₂.get .x1 (by decide), g₁]

/-- The shared function's return. -/
theorem restLeave_ok {s₀ s u : State} {v : BitVec 64} (hp : Pre P L s₀) (hr : Noise.Room P)
    (hs : KB P L s₀ s)
    (h : KB P L (atX19 s₀ v) u) (hz : RestSaved P L s₀ s u.mem) :
    WP isa (.block ((List.range 3).map fun k => .ldr .x (Impl.MlKem.AArch64.Kem16P.restOwn.getD k .x0) .x28
        (Impl.MlKem.AArch64.Kem16P.restSave P + 8 * k))) u fun t =>
      KB P L s₀ t ∧ t.gpr .x24 = s.gpr .x24 ∧ t.gpr .x30 = s.gpr .x30 ∧ t.mem = u.mem := by
  have hw := hp.wf
  obtain ⟨h8, h3⟩ := rest_bounds hw hr
  have hf := rest_fits hp hr
  have h28 : u.gpr .x28 = kA s₀ L.sc := by rw [h.x28, kA_atX19]
  have cv : Covers [restR P L s₀] (u.rd ++ u.wr) := by
    have := cov_r (pre_atX19 hp v) h hp.scb hf
    rwa [kA_atX19] at this
  have ld : ∀ k < 3, ∀ {w : State}, w.rd = u.rd ∧ w.wr = u.wr ∧ w.mem = u.mem ∧ w.gpr .x28 = kA s₀ L.sc →
      w.gpr .x28 + BitVec.ofNat 64 (Impl.MlKem.AArch64.Kem16P.restSave P + 8 * k) =
        kA s₀ L.sc + BitVec.ofNat 64 (Impl.MlKem.AArch64.Kem16P.restSave P + 8 * k) ∧
      InRegions (w.rd ++ w.wr) (kA s₀ L.sc + BitVec.ofNat 64 (Impl.MlKem.AArch64.Kem16P.restSave P + 8 * k)) 8 ∧
      w.mem.readW (kA s₀ L.sc + BitVec.ofNat 64 (Impl.MlKem.AArch64.Kem16P.restSave P + 8 * k)) 64 =
        s.gpr (Impl.MlKem.AArch64.Kem16P.restOwn.getD k .x0) :=
    fun k hk {w} ⟨hr, hw, hm, h28⟩ =>
      ⟨by rw [h28], by rw [hr, hw]; exact in_R cv (by omega_arith) (by decide), by rw [hm]; exact hz k hk⟩
  have st : ∀ {w w' : State} {r : Reg}, Only [r] w w' → r ≠ .x28 →
      w.rd = u.rd ∧ w.wr = u.wr ∧ w.mem = u.mem ∧ w.gpr .x28 = kA s₀ L.sc →
      w'.rd = u.rd ∧ w'.wr = u.wr ∧ w'.mem = u.mem ∧ w'.gpr .x28 = kA s₀ L.sc :=
    fun h hr ⟨a, b, c, d⟩ => ⟨by rw [h.rd, a], by rw [h.wr, b], by rw [h.mem, c],
      by rw [h.get .x28 (by simpa using Ne.symm hr), d]⟩
  rw [show List.range 3 = [0, 1, 2] from rfl]
  simp only [List.map_cons, List.map_nil]
  have l₁ := ld 0 (by decide) (w := u) ⟨rfl, rfl, rfl, h28⟩
  refine wp_ldrx ⟨by omega_arith, by omega_arith⟩ l₁.1 l₁.2.1 fun s₁ h₁ e₁ => ?_
  have g₁ := st h₁ (by decide) ⟨rfl, rfl, rfl, h28⟩
  have l₂ := ld 1 (by decide) g₁
  refine wp_ldrx ⟨by omega_arith, by omega_arith⟩ l₂.1 l₂.2.1 fun s₂ h₂ e₂ => ?_
  have g₂ := st h₂ (by decide) g₁
  have l₃ := ld 2 (by decide) g₂
  refine wp_ldrx ⟨by omega_arith, by omega_arith⟩ l₃.1 l₃.2.1 fun s₃ h₃ e₃ => wp_nil ?_
  have o₃ : Only [.x30, .x24, .x19] u s₃ := ((h₁.trans h₂).trans h₃).mono
  have x19 : s₃.gpr .x19 = s.gpr .x19 := e₃.trans l₃.2.2
  refine ⟨⟨o₃.rd.trans h.rd, o₃.wr.trans h.wr, o₃.sp.trans h.sp, fun k hk => ?_, fun r hp' ho => ?_, fun k hk => ?_,
    fun b hb => ?_, h.lens, h.nrd, fun r hr' => (o₃.vcs r hr').trans (h.vcs r hr')⟩, ?_, ?_, o₃.mem⟩
  · have := h.ptr k hk
    rw [kA_atX19] at this
    rw [o₃.gpr _ (by rcases (by omega_arith : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> decide)]
    exact this
  · by_cases h19 : r = .x19
    · subst h19
      rw [x19]; exact hs.cs _ hp' ho
    · rw [o₃.gpr r (by
        intro hh
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl | rfl
        · exact ho (by decide)
        · exact ho (by decide)
        · exact h19 rfl), ← atX19_ne (s₀ := s₀) (v := v) h19]
      exact h.cs r hp' ho
  · have := h.sv k hk
    rw [kA_atX19, atX19_ne (by rcases (by omega_arith : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> decide)] at this
    rw [o₃.mem]; exact this
  · have := h.ro b hb
    rw [kA_atX19] at this
    rw [o₃.mem]; exact this
  · rw [h₃.get .x24 (by decide)]; exact e₂.trans l₂.2.2
  · rw [h₃.get .x30 (by decide), h₂.get .x30 (by decide)]; exact e₁.trans l₁.2.2

/-- What the shared function leaves. -/
structure RestPost (P : KemLay) (L : Layout) (s₀ : State) (kC co : Nat) (mB : Mem) (rv mv : List Byte)
    (T : Nat → Poly) (s t : State) : Prop where
  kb : KB P L s₀ t
  x24 : t.gpr .x24 = s.gpr .x24
  u : ∀ i < P.k, bytesAt t.mem (kA s₀ (L.slot kC) + BitVec.ofNat 64 (co + 32 * P.du * i)) (32 * P.du) =
    compressEncode P.du (KPke.encU P.params (aMW true P L s₀ mB) rv i)
  v : bytesAt t.mem (kA s₀ (L.slot kC) + BitVec.ofNat 64 (co + 32 * P.du * P.k)) (32 * P.dv) =
    compressEncode P.dv (vPoly P T rv mv)
  fr : Frame (restR P L s₀ :: (noiseW P L s₀ ++ encW P L s₀ kC co)) s.mem t.mem

/-- **The shared noise, `u` and `v`** (`encrypt_restP`). -/
theorem encrypt_rest_shared {s₀ s : State} (hp : Pre P L s₀) (hr : Noise.Room P)
    (hc : Calls P) {kE eo kC co : Nat} (A : EncArgs P L kE eo kC co) {n : Nat} (hn : 2 * P.k ≤ n)
    {mB : Mem} {rv mv : List Byte} {T : Nat → Poly}
    (hT : ∀j<P.k, decode12 (bytesAt s₀.mem (kA s₀ (L.slot kE)+BitVec.ofNat 64 (eo+384*j)) 384)=T j)
    (htr : Optimized.TransformTables s)
    {mE : Mem} (h : EInvW true P L s₀ kC co mE mB (s.gpr .x24) rv mv 0 0 s)
    (ht : Dot.GammaArtifact s.mem (s.syms "VG_MLKEM_GAMMA"))
    (hcT : Covers [⟨s.syms "VG_MLKEM_GAMMA",512⟩] (s.rd++s.wr))
    (hq : ∀ q ∈ s.wr, (⟨s.syms "VG_MLKEM_GAMMA",512⟩ : Region).Disjoint q)
    (hst : (⟨s.syms "VG_MLKEM_GAMMA",512⟩ : Region).Disjoint (below s.sp 16))
    (hprf : ∀ N < min n (Impl.MlKem.AArch64.Kem16P.prfs P), PrfAt P L s₀ s.mem s.mem N)
    (hE : min n (Impl.MlKem.AArch64.Kem16P.prfs P) ≤ 2 * P.k → PolyIsW 16 s.mem (sA L s₀ (EP P)) (cbd rv (2 * P.k))) :
    WP isa (.seq (.block (Impl.MlKem.AArch64.ptrTo .x0 (slotReg kE) eo ++ Impl.MlKem.AArch64.ptrTo .x1 (slotReg kC) co))
      (.call (s!"vg_mlkem{256 * P.k}_enc_rest_{n}") (Impl.MlKem.AArch64.Kem16P.encryptRestBody P n))) s
      (RestPost P L s₀ kC co mB rv mv T s) := by
  have hw := hp.wf
  have fC := A.fC
  have fE := A.fE
  have ek0 : Reg.x1 ≠ slotReg kC := slot_ne A.hkC .x1 (by decide)
  have c0 : slotReg kC ∉ [Reg.x0] := fun hh => slot_ne A.hkC .x0 (by decide) (List.mem_singleton.mp hh).symm
  refine WP.seq (WP.mono_syms (Q := fun t => t.gpr .x0 = kA s₀ (L.slot kE) + BitVec.ofNat 64 eo ∧
      t.gpr .x1 = kA s₀ (L.slot kC) + BitVec.ofNat 64 co ∧ Keep [.x0, .x1] s t ∧ t.mem = s.mem)
    (wp_ptrTo (slot_ne A.hkE .x0 (by decide)) (slot_off hp A.hkE fE) fun s₁ h₁ e₁ =>
      wp_ptrTo' ek0 (slot_off hp A.hkC fC) fun s₂ h₂ e₂ =>
        ⟨by rw [h₂.get .x0 (by decide), e₁, h.kb.ptr kE A.hkE], by rw [e₂, h₁.gpr _ c0, h.kb.ptr kC A.hkC],
          (h₁.keep.trans h₂.keep).mono, by rw [h₂.mem, h₁.mem]⟩) fun s₂ ⟨x0, x1, k₂, m₂⟩ sy₂ => ?_)
  have kb₂ : KB P L s₀ s₂ := h.kb.block k₂ m₂ (by decide)
  -- The call.
  have kc : KB P L s₀ s₂.callEntry := kb₂.callEntry
  have c0' : s₂.callEntry.gpr .x0 = kA s₀ (L.slot kE) + BitVec.ofNat 64 eo := by
    rw [State.callEntry_gpr s₂ (by decide), x0]
  have c1 : s₂.callEntry.gpr .x1 = kA s₀ (L.slot kC) + BitVec.ofNat 64 co := by
    rw [State.callEntry_gpr s₂ (by decide), x1]
  have c24 : s₂.callEntry.gpr .x24 = s.gpr .x24 := by
    rw [State.callEntry_gpr s₂ (by decide), k₂.get .x24 (by decide)]
  have body : WP isa (Impl.MlKem.AArch64.Kem16P.encryptRestBody P n) s₂.callEntry fun t =>
      RestPost P L s₀ kC co mB rv mv T s t ∧ t.gpr .x30 = s₂.callEntry.gpr .x30 := by
    refine WP.seq (WP.mono_syms (restEnter_ok hp hr kc) fun a ⟨kb, xa, fa, za, ka⟩ sa => ?_)
    rw [c0'] at kb
    rw [c1] at xa
    -- The state the shared function enters with, and the callee-saved `x19` it keeps.
    generalize hv : kA s₀ (L.slot kE) + BitVec.ofNat 64 eo = v at kb
    have hp' := pre_atX19 hp v
    have fs : Frame [restR P L s₀] s.mem a.mem := by rw [← m₂]; exact fa
    have kA' := kA_atX19 s₀ v
    have sA' : sA L (atX19 s₀ v) = sA L s₀ := by funext o; simp only [sA, kA']
    have eW : encW P L (atX19 s₀ v) kC co = encW P L s₀ kC co := by simp only [encW, kA']; rfl
    have nW : noiseW P L (atX19 s₀ v) = noiseW P L s₀ := by simp only [noiseW, kA']
    have aW : aMW true P L (atX19 s₀ v) mB = aMW true P L s₀ mB := by
      funext i j
      show polyAtW _ _ (sA L (atX19 s₀ v) _) = _
      rw [sA']
    have far : ∀ {o l : Nat}, o + l ≤ SV P + 48 → ∀ r ∈ [restR P L s₀], (R (kA s₀) L.sc o l).Disjoint r :=
      fun f r hh => by rw [List.mem_singleton.mp hh]; exact rest_apart hp hr f
    have hrd : a.rd = s.rd := kb.rd.trans h.kb.rd.symm
    have hwr : a.wr = s.wr := kb.wr.trans h.kb.wr.symm
    have hsp : a.sp = s.sp := kb.sp.trans h.kb.sp.symm
    have hsy : a.syms = s.syms := sa.trans sy₂
    have e0 : EInvW true P L (atX19 s₀ v) kC co a.mem mB (kA s₀ (L.slot kC) + BitVec.ofNat 64 co) rv mv 0 0 a := by
      refine ⟨kb, xa, ?_, ?_, fun i hi j hj => ?_, fun _ hh => absurd hh (Nat.not_lt_zero _),
        fun _ hh => absurd hh (Nat.not_lt_zero _), Frame.refl _ _⟩
      · rw [sA', bytesAt_frame fs (far (o := RB) (l := 32) (by lom)) (by decide)]; exact h.r
      · rw [sA', bytesAt_frame fs (far (o := MB) (l := 32) (by lom)) (by decide)]; exact h.m
      · have := ij_lt hi hj
        have fa' := far (o := aOff P i j) (l := 1024) (by lom)
        rw [aW, sA']
        exact ⟨reducedW_frame fs fa' (h.a i hi j hj).1, (polyAtW_frame fs fa').trans (h.a i hi j hj).2⟩
    have hq' : ∀ q ∈ a.wr, (⟨a.syms "VG_MLKEM_GAMMA",512⟩ : Region).Disjoint q := by rw [hwr, hsy]; exact hq
    have hnW : ∀ r ∈ noiseW P L (atX19 s₀ v), (⟨a.syms "VG_MLKEM_GAMMA",512⟩ : Region).Disjoint r := fun r hr' =>
      Optimized.apart_of_covers hq' fun x n ⟨q, hq, hc⟩ =>
        noiseW_cov hp' hr kb x n ⟨q, by rw [List.mem_singleton.mp hq]; exact hr', hc⟩
    have gA : Dot.GammaArtifact a.mem (a.syms "VG_MLKEM_GAMMA") := by
      have := gamma_frame ht fs fun r hh => by
        rw [List.mem_singleton.mp hh]
        exact Optimized.apart_of_covers hq (cov_w hp h.kb ⟨hp.scw, hp.scb⟩ (rest_fits hp hr))
      rwa [← hsy] at this
    have prfA : ∀ N < min n (Impl.MlKem.AArch64.Kem16P.prfs P), PrfAt P L (atX19 s₀ v) a.mem a.mem N := by
      intro N hN
      have hN9 : N < 12 := by
        simp only [Impl.MlKem.AArch64.Kem16P.prfs] at hN; have := hw.facts; omega_arith
      have p := (hprf N hN).frame fs fun r hh => far (o := TP P + 168 * N) (l := 128) (by lom) r hh
      show Noise.Rate128 _ (sA L (atX19 s₀ v) _) _
      rw [sA', seedState_frame fs fun r hh => far (o := RB) (l := 32) (by lom) r hh]
      exact p
    refine WP.seq (WP.mono (encrypt_restP hp' hr hc A hn (T := T) (mE := a.mem)
      ⟨by rw [atX19_x19, kA']; exact hv.symm, by rw [kA']⟩ (by rw [kA']; exact hT)
      (htr.frame hsy hrd hwr hsp fs (cov_w hp h.kb ⟨hp.scw, hp.scb⟩ (rest_fits hp hr))) e0 gA
      (by rw [hsy, hrd, hwr]; exact hcT)
      (readonly_enc hp' kb A hq' (by rw [hsy, hsp]; exact hst)) hnW prfA (fun he => by
        rw [sA']
        exact polyIsW_frame_poly (w16 := true) fs (far (o := EP P) (l := 1024) (by lom)) (hE he)))
      fun u ⟨mN, fN, eu, vu⟩ => ?_)
    rw [nW] at fN
    have fu := eu.fr
    rw [eW] at fu
    have zu := (za.frame fN (rest_noise hp hr)).frame fu (rest_enc hp hr A)
    refine WP.mono (restLeave_ok hp hr kc eu.kb zu) fun t ⟨kt, t24, t30, mt⟩ => ⟨⟨kt, t24.trans c24, fun i hi => ?_, ?_, ?_⟩, t30⟩
    · have := eu.u i hi
      rw [aW, kA'] at this
      rw [mt]; exact this
    · rw [kA'] at vu
      rw [mt]; exact vu
    · rw [mt]
      exact (fs.mono fun r hh => by rw [List.mem_singleton.mp hh]; exact List.mem_cons_self ..).trans
        ((fN.mono fun r hh => List.mem_cons_of_mem _ (List.mem_append_left _ hh)).trans
          (fu.mono fun r hh => List.mem_cons_of_mem _ (List.mem_append_right _ hh)))
  obtain ⟨tr, t, he, hpost, h30⟩ := body
  obtain hret : isa.ret s₂.callEntry t = some t := by
    simp only [isa, ret, h30, ite_true]
  exact ⟨_, t, Exec.call (call_callEntry s₂) he hret, hpost⟩

/-- **The encryption after the matrix**: `e₂` if it is not one of the first `n` PRF outputs, and the
shared noise, `u` and `v`. -/
theorem encrypt_rest_call {nm : String} (valid : PrfValidW P L prf nm) {s₀ s : State} (hp : Pre P L s₀) (hr : Noise.Room P)
    (hc : Calls P) {kE eo kC co : Nat} (A : EncArgs P L kE eo kC co) {n : Nat} (hn : 2 * P.k ≤ n)
    {mB : Mem} {rv mv : List Byte} {T : Nat → Poly}
    (hT : ∀j<P.k, decode12 (bytesAt s₀.mem (kA s₀ (L.slot kE)+BitVec.ofNat 64 (eo+384*j)) 384)=T j)
    (htr : Optimized.TransformTables s)
    (h : EInvW true P L s₀ kC co s.mem mB (s.gpr .x24) rv mv 0 0 s)
    (ht : Dot.GammaArtifact s.mem (s.syms "VG_MLKEM_GAMMA"))
    (hcT : Covers [⟨s.syms "VG_MLKEM_GAMMA",512⟩] (s.rd++s.wr))
    (hq : ∀ q ∈ s.wr, (⟨s.syms "VG_MLKEM_GAMMA",512⟩ : Region).Disjoint q)
    (hst : (⟨s.syms "VG_MLKEM_GAMMA",512⟩ : Region).Disjoint (below s.sp 16))
    (hprf : ∀ N < min n (Impl.MlKem.AArch64.Kem16P.prfs P), PrfAt P L s₀ s.mem s.mem N)
    (hd : Proof.Sha3.AArch64.D8 nm s) :
    WP isa (Impl.MlKem.AArch64.Kem16P.encryptRestCall prf P n (slotReg kE) eo (slotReg kC) co) s
      (RestPost P L s₀ kC co mB rv mv T s) := by
  have hw := hp.wf
  unfold Impl.MlKem.AArch64.Kem16P.encryptRestCall Impl.MlKem.AArch64.Kem16P.e2P
  by_cases he : Impl.MlKem.AArch64.Kem16P.prfs P ≤ n
  · rw [ite_eq_left he]
    refine WP.seq (wp_nil ?_)
    exact encrypt_rest_shared hp hr hc A hn hT htr h ht hcT hq hst hprf fun hh => by
      simp only [Impl.MlKem.AArch64.Kem16P.prfs] at he hh; omega_arith
  · rw [ite_eq_right he]
    refine WP.seq (WP.mono_syms (valid hp (N := 2 * P.k) (by lom) (po_EP hw) h.kb h.r hd)
      fun t ⟨kt, ft, pt, xt⟩ sy => ?_)
    have et := h.frame hp kt xt ft (far_pcW hp A (Nat.zero_le _) (Nat.zero_le _) (by lom) (by lom))
    have hrd : t.rd = s.rd := kt.rd.trans h.kb.rd.symm
    have hwr : t.wr = s.wr := kt.wr.trans h.kb.wr.symm
    have hsp : t.sp = s.sp := kt.sp.trans h.kb.sp.symm
    have far : ∀ {o l : Nat}, o + l ≤ SV P + 48 → (o + l ≤ RB + 32 ∨ PB ≤ o) → 840 ≤ o → (o + l ≤ PB ∨ TP P ≤ o) →
        ∀ r ∈ pcW L s₀ (EP P), (R (kA s₀) L.sc o l).Disjoint r := fun f h1 h2 h3 r hh => by
      rcases mem6 hh with rfl | rfl | rfl | rfl | rfl | rfl
      · exact sdisj hp f (by lom) (by lom)
      · exact sdisj hp f (by lom) (by lom)
      · exact below_R hp hp.scb (hp.fs f)
      · exact sdisj hp f (by lom) (by lom)
      · exact sdisj hp f (by lom) (by lom)
      · exact sdisj hp f (by lom) (by lom)
    refine encrypt_rest_shared hp hr hc A hn hT (transform_enc_frame hp A h.kb kt htr sy et.fr)
      (by rw [xt]; exact et) ?_ (by rw [sy, hrd, hwr]; exact hcT) (by rw [sy, hwr]; exact hq)
      (by rw [sy, hsp]; exact hst) (fun N hN => ?_) (fun _ => pt) |> fun w => WP.mono w fun u hu =>
        ⟨hu.kb, hu.x24.trans xt, hu.u, hu.v, ?_⟩
    · rw [sy]
      exact gamma_frame ht et.fr (readonly_enc hp h.kb A hq hst)
    · have hN9 : N < 6 + 3 := by
        simp only [Impl.MlKem.AArch64.Kem16P.prfs] at hN; have := hw.facts; omega_arith
      show Noise.Rate128 _ _ _
      rw [seedState_frame ft fun r hh => far (o := RB) (l := 32) (by lom) (by lom) (by decide) (by lom) r hh]
      exact (hprf N hN).frame ft fun r hh =>
        far (o := TP P + 168 * N) (l := 128) (by lom) (by lom) (by lom) (by lom) r hh
    · exact (et.fr.mono fun r hh => List.mem_cons_of_mem _ (List.mem_append_right _ hh)).trans hu.fr

end VG.Proof.MlKem.AArch64.Kem16P
