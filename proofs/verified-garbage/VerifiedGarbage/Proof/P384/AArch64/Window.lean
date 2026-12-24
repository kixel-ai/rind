module

public import VerifiedGarbage.Proof.P384.AArch64.Steps
public import VerifiedGarbage.Proof.P384.AArch64.Double
public import VerifiedGarbage.Impl.P384.AArch64.Window
public import VerifiedGarbage.Proof.Fe58.AArch64.P521
public import VerifiedGarbage.Proof.Weierstrass.OddWin
import VerifiedGarbage.Proof.Weierstrass.WinJacMath
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.AArch64.LaneRestore
import VerifiedGarbage.Proof.Framework.AArch64.Simd64
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.PlainSimp

/-! # `[k]P` on P-384 on AArch64 -/

-- separate module: the multiplication, which a change to the ECDH around it does not rebuild

@[expose] public section

set_option exponentiation.threshold 1024

namespace VG.Proof.P384.AArch64

open VG VG.AArch64 VG.Impl.P384.AArch64
open VG.Impl.Mont.AArch64.P384Field (tl th adds subs shl)
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Mont.AArch64.P384Field
open VG.Proof.Ed25519.AArch64 (Keeps read_x)
open VG.Proof.Fe58.AArch64 (T M Ar Fr look Kp Kv ex ix_at nW M.set M.setV M.put M.ln)
open Spec.Weierstrass VG.Proof.Weierstrass

/-- What the proofs need of P-384. -/
structure Crv (C : Curve) : Prop where
  law : Law C
  ord : PrimeOrder C
  am3 : AM3 C
  p : C.p = VG.Proof.Mont.AArch64.P384Field.p
  n : 34 ≤ C.n
  n1 : 128 ≤ C.n
  n2 : C.n % 2 = 1
  n3 : C.n % 64 = 51
  n4 : C.n < 2 ^ 384

variable {b : Addr} {C : Curve}

/-! ## Points -/

theorem upd_eq {q : Nat} (E : Nat → Fin q) (o : Nat) (x : Fin q) : upd E o x o = x := ite_eq_left rfl
theorem upd_ne {q : Nat} (E : Nat → Fin q) {o n : Nat} (x : Fin q) (h : n ≠ o) : upd E o x n = E n := ite_eq_right h

theorem dblS_ev {h : Fe C} (E : Nat → Fe C) : evs h E dblS 0 = 9 * h * h * ((E 0 - E 2 * E 2) * (E 0 + E 2 * E 2)) * ((E 0 - E 2 * E 2) * (E 0 + E 2 * E 2)) - 2 * (E 0 * (E 1 * E 1)) ∧
    evs h E dblS 1 = 3 * h * ((E 0 - E 2 * E 2) * (E 0 + E 2 * E 2)) * (evs h E dblS 0 - E 0 * (E 1 * E 1)) + E 1 * E 1 * (E 1 * E 1) ∧
    evs h E dblS 2 = - (E 1 * E 2) ∧ evs h E dblS 4 = E 1 * E 1 ∧ ∀ n, 10 ≤ n → evs h E dblS n = E n := by
  refine ⟨?_, ?_, ?_, ?_, fun n hn => ?_⟩
  · simp only [evs, dblS, upd, evS, Nat.reduceEqDiff, ite_true, ite_false]; grind
  · simp only [evs, dblS, upd, evS, Nat.reduceEqDiff, ite_true, ite_false]; grind
  · simp only [evs, dblS, upd, evS, Nat.reduceEqDiff, ite_true, ite_false]
  · simp only [evs, dblS, upd, evS, Nat.reduceEqDiff, ite_true, ite_false]
  · have h (k : Nat) (hk : k < 10) : ¬ n = k := by omega
    simp only [evs, dblS, upd, h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8, Nat.reduceLT, ite_false]

theorem dblS_pt (hC : Law C) (ha : AM3 C) {h : Fe C} (hh : 2 * h = 1) {E : Nat → Fe C} {Q : Point C} (hQ : onCurve C Q = true) (hj : InvJ C (E 0) (E 1) (E 2) Q) :
    InvJ C (evs h E dblS 0) (evs h E dblS 1) (evs h E dblS 2) (Spec.Weierstrass.add Q Q) := by
  obtain ⟨e0, e1, e2, -, -⟩ := dblS_ev (h := h) E
  refine (InvJ.dbl hC ha hQ hj).rescale hC (l := 1) (m := -2) hC.one_ne_zero (fun h0 => hC.one_ne_zero (by grind)) ?_ ?_ ?_
  · rw [e0]; simp only [dblJF]; grind
  · rw [e1, e0]; simp only [dblJF]; grind
  · rw [e2]; simp only [dblJF]; grind

theorem maddS_ev {h : Fe C} (E : Nat → Fe C) : (evs h E (maddS 10 11) 0, evs h E (maddS 10 11) 1, evs h E (maddS 10 11) 2) = maddJF (E 0) (E 1) (E 2) (E 10) (E 11) := by
  simp only [evs, maddS, upd, evS, maddJF, Nat.reduceEqDiff, ite_true, ite_false, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind

theorem zadduS_ev {h : Fe C} (E : Nat → Fe C) {i : Nat} (hi : i < 15) :
    ((evs h E (zadduS i) (34 + 2 * i), evs h E (zadduS i) (35 + 2 * i), evs h E (zadduS i) 2), (evs h E (zadduS i) 0, evs h E (zadduS i) 1)) = zadduF (E 0) (E 1) (E (32 + 2 * i)) (E (33 + 2 * i)) (E 2) ∧
      evs h E (zadduS i) (17 + i) = E 0 - E (32 + 2 * i) ∧ (∀ n, 12 ≤ n → n ≠ 17 + i → n ≠ 34 + 2 * i → n ≠ 35 + 2 * i → evs h E (zadduS i) n = E n) := by
  refine ⟨?_, ?_, fun n h1 h2 h3 h4 => ?_⟩
  · simp (disch := omega) only [evs, zadduS, upd_eq, upd_ne, evS, zadduF, Prod.mk.injEq]
    refine ⟨?_, ?_⟩ <;> grind
  · simp (disch := omega) only [evs, zadduS, upd_eq, upd_ne, evS]
  · simp (disch := omega) only [evs, zadduS, upd_ne]

theorem affS_ev {h : Fe C} (E : Nat → Fe C) {i : Nat} (hi : i < 16) : evs h E (affS i) (32 + 2 * i) = E (32 + 2 * i) * (E 12 * E 12) ∧
    evs h E (affS i) (33 + 2 * i) = E (33 + 2 * i) * (E 12 * (E 12 * E 12)) ∧ ∀ n, 10 ≤ n → n ≠ 32 + 2 * i → n ≠ 33 + 2 * i → evs h E (affS i) n = E n := by
  refine ⟨?_, ?_, fun n h1 h2 h3 => ?_⟩
  · simp (disch := omega) only [evs, affS, upd_eq, upd_ne, evS]
  · simp (disch := omega) only [evs, affS, upd_eq, upd_ne, evS]
  · simp (disch := omega) only [evs, affS, upd_ne]

theorem evs_app {q : Nat} [NeZero q] {h : Fin q} : ∀ (ss ts : List Step) {E : Nat → Fin q}, evs h E (ss ++ ts) = evs h (evs h E ss) ts
  | [], _, _ => rfl
  | _ :: ss, ts, _ => evs_app ss ts

/-! ## The table -/

/-- Entries 0 to `i`, the last one's `Z` being `f`. -/
def Chain (P : Point C) (E : Nat → Fe C) : Nat → Fe C → Prop
  | 0, f => InvJ C (E 32) (E 33) f (mul 1 P)
  | i + 1, f => InvJ C (E (34 + 2 * i)) (E (35 + 2 * i)) f (mul (2 * i + 3) P) ∧ ∃ z, f = z * E (17 + i) ∧ Chain P E i z

theorem Chain.congr {P : Point C} {E E' : Nat → Fe C} : ∀ {i : Nat} {f : Fe C}, (∀ n, 17 ≤ n → n < 17 + i ∨ 32 ≤ n ∧ n < 34 + 2 * i → E' n = E n) → Chain P E i f → Chain P E' i f
  | 0, _, h, c => by
    unfold Chain at c ⊢
    rw [h 32 (by decide) (by decide), h 33 (by decide) (by decide)]; exact c
  | i + 1, f, h, ⟨j, z, e, c⟩ => by
    refine ⟨?_, z, ?_, Chain.congr (fun n h1 h2 => h n h1 (by omega)) c⟩
    · rw [h _ (by omega) (by omega), h _ (by omega) (by omega)]; exact j
    · rw [h _ (by omega) (by omega)]; exact e

theorem Chain.last {P : Point C} {E : Nat → Fe C} : ∀ {i : Nat} {f : Fe C}, Chain P E i f → InvJ C (E (32 + 2 * i)) (E (33 + 2 * i)) f (mul (2 * i + 1) P)
  | 0, _, c => c
  | i + 1, _, ⟨j, _⟩ => by
    rw [show 32 + 2 * (i + 1) = 34 + 2 * i by omega, show 33 + 2 * (i + 1) = 35 + 2 * i by omega, show 2 * (i + 1) + 1 = 2 * i + 3 by omega]; exact j

/-- The doubled point in slots 0 to 2, and the entries to the `i`th. -/
structure CoZ (P : Point C) (E : Nat → Fe C) (i : Nat) : Prop where
  two : InvJ C (E 0) (E 1) (E 2) (mul 2 P)
  ch : Chain P E i (E 2)
  nz : E 2 ≠ 0

section
variable (H : Crv C) {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity)
include H hP hP0

theorem CoZ.next {h : Fe C} {E : Nat → Fe C} {i : Nat} (hi : i < 15) (c : CoZ P E i) : CoZ P (evs h E (zadduS i)) (i + 1) := by
  have hx := zadduO_x H.law H.ord hP hP0 H.n (m := i + 1) (by omega) (by omega) c.two (by rw [show 2 * (i + 1) - 1 = 2 * i + 1 by omega]; exact c.ch.last) c.nz
  obtain ⟨e, eh, en⟩ := zadduS_ev (h := h) E hi
  obtain ⟨js, jd⟩ := InvJ.zaddu H.law H.am3 (H.law.onCurve_mul hP 2) (H.law.onCurve_mul hP _) c.two c.ch.last c.nz hx
  rw [H.law.add_mul_mul hP, ← e] at js
  rw [← e] at jd
  have ez : evs h E (zadduS i) 2 = E 2 * (E 0 - E (32 + 2 * i)) := congrArg (fun x => x.1.2.2) e
  refine ⟨jd, ⟨js, E 2, by rw [eh]; exact ez, c.ch.congr fun n h1 h2 => en n (by omega) (by omega) (by omega) (by omega)⟩, by rw [ez]; exact H.law.mul_ne_zero c.nz hx⟩

theorem CoZ.iter {h : Fe C} {E : Nat → Fe C} (c : CoZ P E 0) : ∀ {i : Nat}, i ≤ 15 → CoZ P (evs h E ((List.range i).flatMap zadduS)) i
  | 0, _ => c
  | i + 1, hi => by
    rw [List.range_succ, List.flatMap_append, evs_app, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact (CoZ.iter c (Nat.le_of_succ_le hi)).next H hP hP0 (by omega)

/-- The point and its double, with the double's `Z`. -/
theorem CoZ.first {h : Fe C} (hh : 2 * h = 1) {E : Nat → Fe C} (hj : InvJ C (E 0) (E 1) (E 2) P) (hz : E 2 ≠ 0) (h32 : E 32 = E 0) : CoZ P (evs h (evs h E dblS) dbluS) 0 := by
  have jd := dblS_pt H.law H.am3 hh hP hj
  rw [show Spec.Weierstrass.add P P = mul 2 P by
    rw [show Spec.Weierstrass.add P P = Spec.Weierstrass.add (mul 1 P) (mul 1 P) by rw [mul_one_pt], H.law.add_mul_mul hP]] at jd
  have hz' : evs h E dblS 2 ≠ 0 := fun hh => Window5.mul_ne_infinity H.ord hP hP0 (m := 2) (by decide) (Nat.lt_of_lt_of_le (by decide) H.n) ((jd.z_zero_iff H.law).mp hh)
  obtain ⟨-, -, e2, e4, en⟩ := dblS_ev (h := h) E
  have u (n : Nat) (hn : n ≠ 32) (hn' : n ≠ 33) : evs h (evs h E dblS) dbluS n = evs h E dblS n := by
    simp only [evs, dbluS, upd, hn, hn', ite_false]
  refine ⟨by rw [u 0 (by decide) (by decide), u 1 (by decide) (by decide), u 2 (by decide) (by decide)]; exact jd, ?_, by rw [u 2 (by decide) (by decide)]; exact hz'⟩
  show InvJ C _ _ _ _
  rw [u 2 (by decide) (by decide), mul_one_pt]
  have u1 : evs h (evs h E dblS) dbluS 32 = E 0 * (E 1 * E 1) := by
    simp only [evs, dbluS, upd, evS, Nat.reduceEqDiff, ite_true, ite_false]; rw [← e4, ← h32, ← en 32 (by decide)]
  have u2 : evs h (evs h E dblS) dbluS 33 = - (E 1 * E 1 * (E 1 * E 1)) := by
    simp only [evs, dbluS, upd, evS, Nat.reduceEqDiff, ite_true, ite_false]; rw [← e4]
  refine hj.rescale H.law hz' hz ?_ ?_ ?_
  · rw [u1, e2]; grind
  · rw [u2, e2]; grind
  · grind

end

/-! ### In affine coordinates -/

/-- The affine entries after the `k`th up to the `w`th, and the inverse of that one's `Z`. -/
structure Aff (w : Nat) (P : Point C) (E : Nat → Fe C) (k : Nat) : Prop where
  f : ∃ f, E 12 * f = 1 ∧ Chain P E k f
  e : ∀ i, k < i → i ≤ w → InvJ C (E (32 + 2 * i)) (E (33 + 2 * i)) 1 (mul (2 * i + 1) P)

theorem aff_e (hC : Law C) {h : Fe C} {P : Point C} {E : Nat → Fe C} {k : Nat} (hk : k < 16) {f : Fe C} (hf : E 12 * f = 1) (c : Chain P E k f) :
    InvJ C (evs h E (affS k) (32 + 2 * k)) (evs h E (affS k) (33 + 2 * k)) 1 (mul (2 * k + 1) P) := by
  obtain ⟨e1, e2, -⟩ := affS_ev (h := h) E hk
  rw [e1, e2]
  have := aff_pt hC c.last hf
  rwa [show E 12 * E (33 + 2 * k) * (E 12 * E 12) = E (33 + 2 * k) * (E 12 * (E 12 * E 12)) by grind] at this

theorem Aff.next (hC : Law C) {w : Nat} {h : Fe C} {P : Point C} {E : Nat → Fe C} {k : Nat} (hk : k < 15) (a : Aff w P E (k + 1)) :
    Aff w P (evs h E (affS (k + 1) ++ ([⟨.mul, 12, 12, 17 + k⟩] : List Step))) k := by
  obtain ⟨f, hf, c⟩ := a.f
  have ht := aff_e hC (h := h) (by omega) hf c
  obtain ⟨-, -, en⟩ := affS_ev (h := h) E (i := k + 1) (by omega)
  obtain ⟨-, z, ez, c⟩ := c
  rw [evs_app]
  have u : ∀ n, n ≠ 12 → evs h (evs h E (affS (k + 1))) [⟨.mul, 12, 12, 17 + k⟩] n = evs h E (affS (k + 1)) n := fun n hn => upd_ne _ _ hn
  refine ⟨⟨z, ?_, c.congr fun n h1 h2 => (u n (by omega)).trans (en n (by omega) (by omega) (by omega))⟩, fun i h1 h2 => ?_⟩
  · rw [show evs h (evs h E (affS (k + 1))) [⟨.mul, 12, 12, 17 + k⟩] 12 = evs h E (affS (k + 1)) 12 * evs h E (affS (k + 1)) (17 + k) by simp only [evs, evS, upd, ite_true],
      en 12 (by decide) (by omega) (by omega), en (17 + k) (by omega) (by omega) (by omega), ← hf, ez]; grind
  · rw [u _ (by omega), u _ (by omega)]
    by_cases e : i = k + 1
    · rw [e]; exact ht
    · rw [en _ (by omega) (by omega) (by omega), en _ (by omega) (by omega) (by omega)]
      exact a.e i (by omega) h2

theorem Aff.iter (hC : Law C) {w : Nat} (hw : w ≤ 15) {h : Fe C} {P : Point C} {E : Nat → Fe C} (a : Aff w P E w) : ∀ {i : Nat}, i ≤ w →
    Aff w P (evs h E ((List.range i).flatMap fun i => affS (w - i) ++ ([⟨.mul, 12, 12, 16 + w - i⟩] : List Step))) (w - i)
  | 0, _ => a
  | i + 1, hi => by
    rw [List.range_succ, List.flatMap_append, evs_app, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have := Aff.iter hC hw a (h := h) (i := i) (by omega)
    obtain ⟨k, hk⟩ : ∃ k, k + i + 1 = w := ⟨w - i - 1, by omega⟩
    rw [show w - i = k + 1 by omega] at this ⊢
    rw [show 16 + w - i = 17 + k by omega, show w - (i + 1) = k by omega]
    exact this.next hC (by omega)

/-! ## Functions of steps -/

theorem rv_congr {g g' : Reg → BitVec 64} : ∀ {rs : List Reg}, (∀ r ∈ rs, g' r = g r) → rv g' rs = rv g rs
  | [], _ => rfl
  | r :: rs, h => by rw [rv, rv, h r List.mem_cons_self, rv_congr fun q hq => h q (List.mem_cons_of_mem _ hq)]

/-- The words below `n`. -/
abbrev blw (n : Nat) : Nat → Prop := fun i => i < n

theorem wrSs_blw {ss : List Step} {n : Nat} (h : ss.all (fun s => s.o + (if s.o = 8 then 2 else 1) ≤ n) = true) : ∀ i, wrSs ss i → blw (6 * n) i := fun i ⟨s, hs, h1, h2⟩ => by
  have := of_decide_eq_true (List.all_eq_true.mp h s hs)
  show i < 6 * n
  split at this <;> rename_i c
  · rw [ite_eq_left c] at h2; omega
  · rw [ite_eq_right c] at h2; omega

/-- Half of one. -/
def hf (C : Curve) : Fe C := Fin.ofNat C.p (2 ^ 383 - 2 ^ 127 - 2 ^ 95 + 2 ^ 31)

theorem half_ok (H : Crv C) : 2 * hf C = 1 := by
  rw [show (2 : Fe C) = Fin.ofNat C.p 2 from rfl, hf, ← fm]
  refine Fin.ext ?_
  show _ % C.p = 1 % C.p
  rw [H.p]
  decide +kernel

theorem sl_congr {m m' : M} {n : Nat} (h : m'.w = m.w) : sl m' n = sl m n := by unfold sl; rw [h]

section
variable (H : Crv C)
include H

theorem steps_fe (ss : List Step) {V : List Nat} {m : M} (h0 : m.g .x0 = b) (hB : Bd V m) (hs : (V.all okN && okSs V ss) = true) :
    T b (steps ss) m fun m' => Bd (outV V ss) m' ∧ (∀ n ∈ outV V ss, ev C.p m' n = evs (hf C) (ev C.p m) ss n) ∧ Kp stepR (wrSs ss) m m' :=
  steps_ev H.p (half_ok H) ss h0 hB hs

end

theorem rv_lt (g : Reg → BitVec 64) : ∀ rs : List Reg, rv g rs < 2 ^ (64 * rs.length)
  | [] => Nat.one_pos
  | r :: rs => by
    have h := rv_lt g rs
    have := (g r).isLt
    rw [rv, List.length_cons, Nat.mul_succ, Nat.add_comm (64 * rs.length), Nat.pow_add]
    omega

theorem rv6 (g : Reg → BitVec 64) (rs : List Reg) (h : rs.length = 6 := by decide) : rv g rs < 2 ^ 384 := by
  have := rv_lt g rs
  rwa [h] at this

theorem wv6 (w : Nat → BitVec 64) (u : Nat) : wv w u 6 < 2 ^ 384 := by
  simp only [wv]
  have := (w u).isLt
  have := (w (u + 1)).isLt
  have := (w (u + 1 + 1)).isLt
  have := (w (u + 1 + 1 + 1)).isLt
  have := (w (u + 1 + 1 + 1 + 1)).isLt
  have := (w (u + 1 + 1 + 1 + 1 + 1)).isLt
  omega

theorem at_ok {s : State} (r : Reg) {n : Nat} (hn : n < 85) : WP isa (.block [at_ r n]) s fun t => t.gpr r = s.gpr .x0 + BitVec.ofNat 64 (48 * n) ∧ Keeps [r] s t := by
  apply WP.of_runBlock
  simp only [at_, runBlock_cons, runStep_some, runBlock_nil, exec, show 48 * n < 4096 by omega, ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ⟨fun r' hr => RegUpd.gpr_write_of_ne _ _ _ (by simpa using hr), rfl, rfl, rfl, rfl⟩⟩
  rw [RegUpd.gpr_write_self]; simp only [BitVec.setWidth_eq, read_x]

/-- A slot in registers. -/
theorem lods_ok {s : State} (hs : Ar b s) (h0 : s.gpr .x0 = b) (rs : List Reg) {n : Nat} (hn : n < 85) (hr : rs.length = 6 ∧ rs.Nodup ∧ PA ∉ rs := by decide) :
    WP isa (.block (lod rs n)) s fun t => regsVal t rs = wv (look b s).w (6 * n) 6 ∧ Keeps (PA :: rs) s t := by
  obtain ⟨hl, hd, hp⟩ := hr
  rw [lod, ← List.singleton_append, WP.block_append_iff]
  refine WP.mono (at_ok PA hn) fun s1 ⟨e1, k1⟩ => ?_
  have e : b + BitVec.ofNat 64 (48 * n) = b + BitVec.ofNat 64 (8 * (6 * n)) := by rw [show 48 * n = 8 * (6 * n) by omega]
  have pt := ptr_at (n := 48) (hs.of ⟨k1.rd, k1.wr, k1.sp, k1.mem ▸ VG.Proof.Weierstrass.Unch.refl _ _ _⟩) (r := PA) (u := 6 * n) (by rw [e1, h0, e]) (by omega)
  refine WP.mono (ld2_ok rs (by omega) pt (by omega) rfl (by omega) hd hp) fun t ⟨e2, k2⟩ => ⟨?_, (k1.mono (by simp)).trans (k2.mono fun _ h => List.mem_cons_of_mem _ h)⟩
  rw [e2, hl, k1.mem, words_wv rfl 6 0 rfl (by omega)]
  rfl

/-- Registers to a slot. -/
theorem sto_ok {m : M} (h0 : m.g .x0 = b) (rs : List Reg) {n : Nat} (hn : n < 85) (hr : rs.length = 6 ∧ PO ∉ rs := by decide) :
    T b (.block (sto rs n)) m fun m' => wv m'.w (6 * n) 6 = rv m.g rs ∧ Kp [PO] (fun i => 6 * n ≤ i ∧ i < 6 * n + 6) m m' := by
  obtain ⟨hl, hp⟩ := hr
  refine T.cons (by simp only [at_, ex, show 48 * n < 4096 by omega, ite_true]; rfl) ?_
  have hg : (m.set PO (m.g .x0 + BitVec.ofNat 64 (48 * n))).g PO = b + BitVec.ofNat 64 (8 * (6 * n)) := by
    simp only [M.set, ite_true]; rw [h0, show 48 * n = 8 * (6 * n) by omega]
  refine T.mono (st2_ok rs (k := 0) (by omega) hg rfl (by omega) (by omega)) fun m' ⟨e, k⟩ => ⟨?_, ⟨fun r hr => ?_, k.v, fun i hi => ?_⟩⟩
  · rw [hl] at e; exact e.trans (rv_congr fun r hr => ite_eq_right fun (c : r = PO) => hp (c ▸ hr))
  · rw [k.g r (by simp)]; exact ite_eq_right (by simpa using hr)
  · rw [k.w i (by rw [hl]; exact hi)]; rfl

/-! ## The digits -/

theorem look_keeps {W : List Reg} {s t : State} (h : Keeps W s t) : (look b t).w = (look b s).w := by
  unfold look; rw [h.mem]

theorem ar_keeps {W : List Reg} {s t : State} (h : Keeps W s t) (hs : Ar b s) : Ar b t := hs.of ⟨h.rd, h.wr, h.sp, h.mem ▸ VG.Proof.Weierstrass.Unch.refl _ _ _⟩

theorem one_ok (s : State) : WP isa (.block [.movz .x .x20 1 0]) s fun t => (t.gpr .x20).toNat = 1 ∧ Keeps [.x20] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, show 16 * 0 < Size.x.bits from by decide, ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ⟨fun r hr => RegUpd.gpr_write_of_ne _ _ _ (by simpa using hr), rfl, rfl, rfl, rfl⟩⟩
  rw [RegUpd.gpr_write_self]; decide

theorem lt1_ok (s : State) (c : Reg) (hc : c ≠ .x20) : WP isa (.block [.movz .x .x20 1 0, .subs .x c c .x20]) s fun t => t.c = decide (1 ≤ (s.gpr c).toNat) ∧ Keeps [.x20, c] s t := by
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (one_ok s) fun s1 ⟨e1, k1⟩ => WP.mono (subs_ok true [c] [c] [.x20] (.inr (by simp)) rfl rfl (by simp [P384Field.ChainOk])) fun t ⟨e2, k2⟩ => ⟨?_, (k1.mono (by simp)).trans (k2.mono (by simp))⟩
  rw [regsVal_single, regsVal_single, regsVal_single, e1, k1.gpr c (by simpa using hc)] at e2
  have h1 := (s.gpr c).isLt
  have h2 := (t.gpr c).isLt
  have e2 : (t.gpr c).toNat + 1 = (s.gpr c).toNat + 2 ^ 64 * (!t.c).toNat := e2
  cases ht : t.c
  · rw [ht] at e2
    exact (decide_eq_false (by simp only [Bool.not_false, Bool.toNat_true] at e2; omega)).symm
  · rw [ht] at e2
    exact (decide_eq_true (by simp only [Bool.not_true, Bool.toNat_false] at e2; omega)).symm

theorem par_ok (s : State) : WP isa (.block [.movz .x .x3 1 0, .logic .and .x .x3 .x17 .x3]) s fun t => (t.gpr .x3).toNat = (s.gpr .x17).toNat % 2 ∧ Keeps [.x3] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, show 16 * 0 < Size.x.bits from by decide, ite_true, Option.some.injEq, exists_eq_left', read_x]
  refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
  · simp only [RegUpd.gpr_write, reduceCtorEq, ite_true, ite_false, BitVec.setWidth_eq, BitVec.toNat_and, Nat.mul_zero, BitVec.shiftLeft_zero]
    exact Nat.and_one_is_mod _
  · simp only [List.mem_singleton] at hr
    simp only [RegUpd.gpr_write, hr, ite_false]

theorem pick_ok {s : State} (c : Reg) (ts hs : List Reg) (h : c ∉ Reg.x20 :: (ts ++ hs) ∧ Reg.x20 ∉ ts ++ hs ∧ hs.length = ts.length ∧ ChainOk ts hs ts := by decide) :
    WP isa (.block (pick c ts hs)) s fun t => regsVal t ts = (if 1 ≤ (s.gpr c).toNat then regsVal s hs else regsVal s ts) ∧ Keeps (.x20 :: c :: ts) s t := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [pick, WP.block_append_iff]
  have q : ∀ r ∈ ts ++ hs, r ∉ [.x20, c] := fun r hr hc => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h2 hr
    · exact h1 (List.mem_cons_of_mem _ hr)
  refine WP.mono (lt1_ok s c fun e => h1 (e ▸ List.mem_cons_self)) fun s1 ⟨e1, k1⟩ => WP.mono (sel_ok ts hs h3 h4) fun t ⟨e2, k2⟩ => ⟨?_, (k1.mono (by simp)).trans (k2.mono fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))⟩
  rw [e2, e1, regsVal_keep k1 fun r hr => q r (List.mem_append_right _ hr), regsVal_keep k1 fun r hr => q r (List.mem_append_left _ hr)]
  simp only [decide_eq_true_eq]

theorem tl_par (s : State) : regsVal s tl % 2 = (s.gpr .x17).toNat % 2 := by
  rw [tl, regsVal]
  omega

/-- The scalar's bits that are left, the high six words in slot 12 and the low one at `LO`. -/
abbrev sv (m : M) : Nat := wv m.w 72 6 * 2 ^ 64 + (m.w 96).toNat

/-- The words that the digits are in. -/
abbrev dW : Nat → Prop := fun i => 72 ≤ i ∧ i < 78 ∨ i = 96

theorem dig_arith {k n b h c t w : Nat} (hk : k ≤ n) (hn : n < 2 ^ 384) (h1 : h + k = n + 2 ^ 384 * b) (hh : h < 2 ^ 384)
    (h2 : t + 2 ^ 384 * c = (if 1 ≤ k % 2 then h else k) + n) (h3 : w = 2 ^ 62 * (t + 2 ^ 384 * c)) : w = 2 ^ 62 * (n + if k % 2 = 1 then n - k else k) := by
  have hb : b = 0 := by omega
  subst hb
  split at h2 <;> split <;> omega

theorem LO_ix {m : M} (h0 : m.g .x0 = b) : m.ix b .x0 LO = some 96 := ix_at (b := b) (n := .x0) (u := 0) (o := 768) (h0.trans (BitVec.add_zero b).symm) 96 rfl (by decide)

theorem digits_ok {m : M} (h0 : m.g .x0 = b) : T b (.block digits) m fun m' =>
    (wv m.w 60 6 ≤ wv m.w 66 6 → sv m' = 2 ^ 62 * (wv m.w 66 6 + if wv m.w 60 6 % 2 = 1 then wv m.w 66 6 - wv m.w 60 6 else wv m.w 60 6)) ∧
      Kp (PO :: PA :: oR) dW m m' := by
  rw [digits]
  refine T.app (T.app (T.mono (T.keep (W := PA :: oR) (P := fun g => wv m.w 60 6 ≤ wv m.w 66 6 → rv g ds = 2 ^ 62 * (wv m.w 66 6 + if wv m.w 60 6 % 2 = 1 then wv m.w 66 6 - wv m.w 60 6 else wv m.w 60 6))
    (by decide +kernel) fun s hs hm => ?_) fun m1 ⟨e1, k1⟩ => T.mono (sto_ok ((k1.g _ (by decide)).trans h0) _ (by decide)) fun m2 ⟨e2, k2⟩ => ?_))
  · subst hm
    have x0 : s.gpr .x0 = b := h0
    generalize hw : (look b s).w = w
    simp only [List.append_assoc]
    rw [WP.block_append_iff]
    refine WP.mono (z7_ok s) fun s1 ⟨z1, k1⟩ => ?_
    have K1 : Keeps (PA :: oR) s s1 := k1.mono (by decide)
    rw [WP.block_append_iff]
    refine WP.mono (lods_ok (ar_keeps K1 hs) ((K1.gpr _ (by decide)).trans x0) tl (n := 10) (by decide)) fun s2 ⟨e2, k2⟩ => ?_
    have K2 := K1.trans (k2.mono (rs' := PA :: oR) (by decide))
    rw [WP.block_append_iff]
    refine WP.mono (lods_ok (ar_keeps K2 hs) ((K2.gpr _ (by decide)).trans x0) d6 (n := 11) (by decide)) fun s3 ⟨e3, k3⟩ => ?_
    have K3 := K2.trans (k3.mono (rs' := PA :: oR) (by decide))
    rw [look_keeps K1, hw] at e2
    rw [look_keeps K2, hw] at e3
    have z3 : s3.gpr .x7 = 0 := by rw [k3.gpr _ (by decide), k2.gpr _ (by decide), z1]
    have t3 : regsVal s3 tl = wv w 60 6 := (regsVal_keep k3 (by decide)).trans e2
    rw [WP.block_append_iff]
    refine WP.mono (sbn 384 th d6 tl) fun s4 ⟨e4, k4⟩ => ?_
    have K4 := K3.trans (k4.mono (rs' := PA :: oR) (by decide))
    rw [WP.block_append_iff]
    refine WP.mono (par_ok s4) fun s5 ⟨e5, k5⟩ => ?_
    have K5 := K4.trans (k5.mono (rs' := PA :: oR) (by decide))
    rw [WP.block_append_iff]
    refine WP.mono (pick_ok .x3 tl th) fun s6 ⟨e6, k6⟩ => ?_
    have K6 := K5.trans (k6.mono (rs' := PA :: oR) (by decide))
    rw [WP.block_append_iff]
    refine WP.mono (adn 384 tl tl d6) fun s7 ⟨e7, k7⟩ => ?_
    have K7 := K6.trans (k7.mono (rs' := PA :: oR) (by decide))
    have z7 : s7.gpr .x7 = 0 := by rw [k7.gpr _ (by decide), k6.gpr _ (by decide), k5.gpr _ (by decide), k4.gpr _ (by decide), z3]
    rw [WP.block_append_iff]
    refine WP.mono (adcz_ok z7 (u := .x7) (d := .x6) (by rw [z7]; decide)) fun s8 ⟨e8, k8⟩ => ?_
    have K8 := K7.trans (k8.mono (rs' := PA :: oR) (by decide))
    have c8 := Bool.toNat_le s7.c
    rw [z7, show (0 : BitVec 64).toNat = 0 from rfl, Nat.zero_add] at e8
    have v8 : regsVal s8 (tl ++ [.x6]) = regsVal s7 tl + 2 ^ 384 * s7.c.toNat := by
      rw [← e8, regsVal_append, regsVal_keep k8 (by decide), regsVal_single]; rfl
    refine WP.mono (shl_ok (k := 62) (d := .x1) (ds := [.x2, .x8, .x9, .x10, .x16, .x24]) (r := .x17) (ss := [.x22, .x23, .x11, .x12, .x13, .x6]) (s := s8) (by decide) (by decide) (by decide) (.inl rfl) ?_) fun s9 ⟨e9, k9⟩ => ?_
    · rw [show ([.x17, .x22, .x23, .x11, .x12, .x13, .x6] : List Reg) = tl ++ [.x6] from rfl, v8]
      have := rlt 384 s7 tl
      show _ < 2 ^ 448
      omega_using [this, c8]
    rw [show ([.x17, .x22, .x23, .x11, .x12, .x13, .x6] : List Reg) = tl ++ [.x6] from rfl, v8] at e9
    refine ⟨fun hk => ?_, K8.trans (k9.mono (by decide))⟩
    rw [← regsVal_rv]
    refine dig_arith hk (lt_of_eq_of_lt e3.symm (rlt 384 s3 d6)) (b := (!s4.c).toNat) ?_ (rlt 384 s4 th) ?_ e9
    · rw [← e3, ← t3]; exact e4
    · have p5 : (s5.gpr .x3).toNat = wv w 60 6 % 2 := by
        rw [e5, k4.gpr _ (by decide), ← t3, tl_par]
      rw [e7, e6, p5, regsVal_keep k5 (rs := th) (by decide), regsVal_keep k5 (rs := tl) (by decide), regsVal_keep k4 (rs := tl) (by decide), t3,
        regsVal_keep k6 (rs := d6) (by decide), regsVal_keep k5 (rs := d6) (by decide), regsVal_keep k4 (rs := d6) (by decide), e3]
  · have x2 : m2.g .x0 = b := (k2.g _ (by decide)).trans ((k1.g _ (by decide)).trans h0)
    refine T.cons (m' := m2.put 96 (m2.g .x1)) (by simp only [ex, LO_ix x2, Option.map_some]) (T.nil ⟨fun hk => ?_, ?_⟩)
    · have w96 : (m2.put 96 (m2.g .x1)).w 96 = m1.g .x1 := (show (if (96 : Nat) = 96 then m2.g .x1 else m2.w 96) = m2.g .x1 from ite_eq_left rfl).trans (k2.g _ (by decide))
      have w72 : wv (m2.put 96 (m2.g .x1)).w 72 6 = wv m2.w 72 6 := wv_congr fun i h1 h2 => ite_eq_right (by omega)
      have e2 : wv m2.w 72 6 = rv m1.g [.x2, .x8, .x9, .x10, .x16, .x24] := e2
      have e1 := e1 hk
      rw [sv, w72, w96, e2, ← e1]
      simp only [rv]
      omega
    · have k3 : Kp [] (fun i => i = 96) m2 (m2.put 96 (m2.g .x1)) := ⟨fun _ _ => rfl, rfl, fun i hi => ite_eq_right hi⟩
      exact (((k1.mono (by decide) fun _ h => h.elim).trans k2 (by decide) fun _ h => .inl h).trans k3 (by simp) fun _ h => .inr h)

abbrev dup2 := VG.Proof.Fe58.AArch64.dup2
/-- The registers that a digit and its entry change. -/
abbrev dgR : List Reg := [PO, PA, .x20, .x1, .x2, .x3, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x21, .x22, .x23, .x24]
abbrev dgR5 : List Reg := .x6 :: dgR

theorem sgn_bv : ∀ e < 32, (BitVec.ofNat 64 e >>> 4 - 1#64) >>> 63 = if 16 ≤ e then 0 else 1#64 := by decide
theorem ixd_bv : ∀ e < 32, (BitVec.ofNat 64 e ^^^ (BitVec.ofNat 64 e >>> 4 - 1#64)) &&& 15#64 = BitVec.ofNat 64 (OddWin.ix e) := by decide

theorem sv_lt (m : M) : sv m < 2 ^ 448 := by
  have := wv6 m.w 72
  have := (m.w 96).isLt
  simp only [sv]
  omega

theorem digit_ok {m : M} (h0 : m.g .x0 = b) :
    T b (.block digit) m fun m' => m'.g .x3 = (if 16 ≤ sv m / 2 ^ 443 then 0 else 1#64) ∧ m'.v .v24 = dup2 (BitVec.ofNat 64 (OddWin.ix (sv m / 2 ^ 443))) ∧
      sv m' + sv m / 2 ^ 443 * 2 ^ 448 = sv m * 32 ∧ Kv dgR5 [.v24] dW m m' := by
  unfold digit
  refine T.app (T.cons (m' := m.set .x6 (m.w 96)) (by simp only [ex, LO_ix h0, Option.map_some]) ?_)
  refine T.mono (T.keep (W := dgR5) (P := fun g => rv g (.x14 :: ds) = 32 * sv m) (by decide +kernel) fun s hs hm => ?_) fun m1 ⟨e1, k1⟩ => ?_
  · have q := congrArg M.g hm
    have x0 : s.gpr .x0 = b := (congrFun q .x0).trans ((show (if Reg.x0 = Reg.x6 then m.w 96 else m.g .x0) = m.g .x0 from ite_eq_right (by decide)).trans h0)
    have x6 : s.gpr .x6 = m.w 96 := (congrFun q .x6).trans (show (if Reg.x6 = Reg.x6 then m.w 96 else m.g .x6) = m.w 96 from ite_eq_left rfl)
    have qw : (look b s).w = m.w := by rw [hm]; rfl
    rw [WP.block_append_iff]
    refine WP.mono (lods_ok hs x0 tl (n := 12) (by decide)) fun s1 ⟨e1, k1⟩ => WP.mono (shl_ok (k := 5) (by decide) (by decide) (by decide) (.inr rfl) ?_) fun s2 ⟨e2, k2⟩ => ⟨?_, (k1.mono (by decide)).trans (k2.mono (by decide))⟩
    · have := rlt 384 s1 tl
      have := (s1.gpr .x6).isLt
      show 2 ^ 5 * ((s1.gpr .x6).toNat + 2 ^ 64 * regsVal s1 tl) < 2 ^ 512
      omega
    · rw [← regsVal_rv, e2]
      have a1 : regsVal s1 tl = wv m.w 72 6 := e1.trans (by rw [qw])
      show 2 ^ 5 * ((s1.gpr .x6).toNat + 2 ^ 64 * regsVal s1 tl) = 32 * (wv m.w 72 6 * 2 ^ 64 + (m.w 96).toNat)
      rw [a1, k1.gpr .x6 (by decide), x6]
      omega
  have x1 : m1.g .x0 = b := (k1.g _ (by decide)).trans h0
  have hl : rv m1.g (.x14 :: d6) < 2 ^ 448 := by
    have := rv_lt m1.g (.x14 :: d6)
    rwa [show (Reg.x14 :: d6).length = 7 from rfl] at this
  have e1' : rv m1.g (.x14 :: d6) + 2 ^ 448 * (m1.g .x24).toNat = 32 * sv m := by
    rw [← e1]
    simp only [rv]
    omega
  have hs := sv_lt m
  refine T.cons (m' := m1.put 96 (m1.g .x14)) (by simp only [ex, LO_ix x1, Option.map_some]) (T.app (T.mono (sto_ok (m := m1.put 96 (m1.g .x14)) x1 d6 (n := 12) (by decide)) fun m2 ⟨e2, k2⟩ => ?_))
  have hx : (m1.g .x24).toNat = sv m / 2 ^ 443 := by have := (m1.g .x24).isLt; omega
  have he : m2.g .x24 = BitVec.ofNat 64 (sv m / 2 ^ 443) := by
    rw [k2.g _ (by decide)]
    refine BitVec.eq_of_toNat_eq ?_
    show (m1.g .x24).toNat = _
    rw [BitVec.toNat_ofNat, hx]
    omega
  have hw : sv m / 2 ^ 443 < 32 := by omega
  have k1' : Kp dgR5 nW m m1 := ((VG.Proof.Fe58.AArch64.kp_set m .x6 (m.w 96)).mono (by decide) fun _ h => h).trans k1 (fun _ h => h) fun _ h => h.elim
  refine T.run rfl ⟨?_, ?_, ?_, ?_⟩
  · show (m2.g .x24 >>> 4 - 1#64) >>> 63 = _
    rw [he]; exact sgn_bv _ hw
  · show ofVDwords ((m2.g .x24 ^^^ (m2.g .x24 >>> 4 - 1#64)) &&& 15#64) ((m2.g .x24 ^^^ (m2.g .x24 >>> 4 - 1#64)) &&& 15#64) = _
    rw [he, ixd_bv _ hw]
  · show wv m2.w 72 6 * 2 ^ 64 + (m2.w 96).toNat + _ = _
    have e2 : wv m2.w 72 6 = rv m1.g d6 := e2
    have w96 : m2.w 96 = m1.g .x14 := (k2.w 96 (by omega)).trans (show (if (96 : Nat) = 96 then m1.g .x14 else m1.w 96) = m1.g .x14 from ite_eq_left rfl)
    rw [e2, w96]
    have : rv m1.g (.x14 :: d6) = (m1.g .x14).toNat + 2 ^ 64 * rv m1.g d6 := rfl
    omega
  · have kp : Kp [] (fun i => i = 96) m1 (m1.put 96 (m1.g .x14)) := ⟨fun _ _ => rfl, rfl, fun i hi => ite_eq_right hi⟩
    refine (((k1'.mono (rs' := dgR5) (W' := dW) (fun _ h => h) fun _ h => h.elim).trans kp (by simp) (fun _ h => .inr h)).trans k2 (by decide) (fun _ h => .inl h)).kv [.v24] |>.trans
      (rs' := [.x1, .x2, .x3]) (vs' := [.v24]) (W' := nW) ⟨fun r hr => ?_, fun r hr => ?_, fun _ _ => rfl⟩ (by decide) (fun _ h => h) fun _ h => absurd h id
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [M.setV, M.set, hr.1, hr.2.1, hr.2.2, ite_false]
    · exact ite_eq_right fun e => hr (List.mem_singleton.mpr e)

/-! ## The entry -/

open VG.Proof.Fe58.AArch64 (ln_set run T.each T.eachI cmeq_dup2 bit_mask M.vs M.vn kv_setV kp_set)

abbrev selV : List VReg := [.v17, .v18, .v19, .v20] ++ (List.range 6).map Q

theorem Q_ne : ∀ i < 6, ∀ j < 6, i ≠ j → Q i ≠ Q j := by decide
theorem Q_mem {i : Nat} (hi : i < 6) : Q i ∈ selV := List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr hi))
theorem Q_nq : ∀ i < 6, Q i ∉ [.v17, .v18, .v19, .v20, .v24, .v30] := by decide

/-- Pair `i` of words of the two slots from slot `n`. -/
def pr (m : M) (n i : Nat) : BitVec 128 := ofVDwords (m.w (6 * n + 2 * i)) (m.w (6 * n + 2 * i + 1))

theorem pr_congr {m m' : M} (h : ∀ i, m'.w i = m.w i) (n i : Nat) : pr m' n i = pr m n i := by unfold pr; rw [h, h]

/-- What a selection has after `j` entries. -/
structure SInv (b : Addr) (x : Nat) (m₀ : M) (j : Nat) (m : M) : Prop where
  t0 : m.g Reg.x16 = b + BitVec.ofNat 64 (8 * (6 * (32 + 2 * j)))
  a : m.v .v24 = dup2 (BitVec.ofNat 64 x)
  c : m.v .v19 = dup2 (BitVec.ofNat 64 j)
  o : m.v .v20 = dup2 1
  q : ∀ i < 6, m.v (Q i) = if x < j then pr m₀ (32 + 2 * x) i else 0
  fr : Kv [Reg.x16, Reg.x17] selV nW m₀ m

theorem sel1_ok {x j : Nat} {m₀ m : M} (hx : x < 16) (hj : j < 16) (I : SInv b x m₀ j m) :
    T b (.block (([.vop (.cmeq .d2 .v18 .v19 .v24), .vop (.add .d2 .v19 .v19 .v20)] : List Instr) ++
      ((List.range 6).flatMap fun i => [.ldrq .v17 Reg.x16 (16 * i), .vop (.bsel .bit (Q i) .v17 .v18)]) ++ ([.addImm .x Reg.x16 Reg.x16 96] : List Instr))) m (SInv b x m₀ (j + 1)) := by
  have e18 : VArr.d2.map2 (fun w x y => if x = y then BitVec.allOnes w else 0) (m.v .v19) (m.v .v24) = if j = x then BitVec.allOnes 128 else 0 := by
    rw [I.c, I.a, cmeq_dup2]
    exact ite_congr (propext ((by decide : ∀ j < 16, ∀ x < 16, BitVec.ofNat 64 j = BitVec.ofNat 64 x ↔ j = x) j hj x hx)) (fun _ => rfl) fun _ => rfl
  have e19 : VArr.d2.map2 (fun _ x y => x + y) (m.v .v19) (m.v .v20) = dup2 (BitVec.ofNat 64 (j + 1)) := by
    rw [I.c, I.o]
    simp only [VArr.map2, vdword_ofVDwords_0, vdword_ofVDwords_1, BitVec.ofNat_add]
    rfl
  let m1 := (m.setV .v18 (if j = x then BitVec.allOnes 128 else 0)).setV .v19 (dup2 (BitVec.ofNat 64 (j + 1)))
  rw [List.append_assoc]
  refine T.app (T.run (m' := m1) ?_ ?_)
  · simp only [run, ex, VOp.eval, M.st, Option.map_some, Option.bind_some, e18]
    rw [show (m.setV .v18 (if j = x then BitVec.allOnes 128 else 0)).v .v19 = m.v .v19 from rfl, show (m.setV .v18 (if j = x then BitVec.allOnes 128 else 0)).v .v20 = m.v .v20 from rfl, e19]
  have k1 : Kv [Reg.x16, Reg.x17] selV nW m m1 := ⟨fun _ _ => rfl, fun r hr => (ite_eq_right fun e => hr (by rw [e]; decide)).trans (ite_eq_right fun e => hr (by rw [e]; decide)), fun _ _ => rfl⟩
  refine T.app (T.mono (T.each (fun i m' => (∀ n < 6, m'.v (Q n) = if x < j + (if n < i then 1 else 0) then pr m₀ (32 + 2 * x) n else 0) ∧ m'.v .v18 = m1.v .v18 ∧
    m'.v .v19 = m1.v .v19 ∧ m'.v .v20 = m1.v .v20 ∧ m'.v .v24 = m1.v .v24 ∧ m'.g = m.g ∧ Kv [Reg.x16, Reg.x17] selV nW m₀ m') (fun i hi m2 ⟨q2, a2, c2, o2, d2, g2, k2⟩ => ?_)
    ⟨fun n hn => ?_, rfl, rfl, rfl, rfl, rfl, I.fr.trans k1 (fun _ h => h) (fun _ h => h) fun _ h => h⟩) fun m2 ⟨q2, a2, c2, o2, d2, g2, k2⟩ => ?_)
  · have t0 : m2.g Reg.x16 = b + BitVec.ofNat 64 (8 * (6 * (32 + 2 * j))) := by rw [g2]; exact I.t0
    have hq := Q_nq i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    refine T.cons (m' := m2.setV .v17 (pr m2 (32 + 2 * j) i)) ?_ (T.cons (m' := (m2.setV .v17 (pr m2 (32 + 2 * j) i)).setV (Q i) (if j = x then pr m2 (32 + 2 * j) i else m2.v (Q i))) ?_ (T.nil ⟨fun n hn => ?_, ?_, ?_, ?_, ?_, g2, ?_⟩))
    · simp only [ex, show 16 * i % 16 = 0 by omega, ite_true, ix_at (o := 16 * i) t0 (2 * i) (by omega) (by omega), ix_at (o := 16 * i + 8) t0 (2 * i + 1) (by omega) (by omega)]
      rfl
    · simp only [ex, VOp.eval, M.st, Option.map_some, M.setV, ite_true, hq.1, ite_false]
      rw [show (if VReg.v18 = VReg.v17 then pr m2 (32 + 2 * j) i else m2.v .v18) = if j = x then BitVec.allOnes 128 else 0 from a2, bit_mask]
    · have en : ∀ r, r ≠ Q i → r ≠ .v17 → ((m2.setV .v17 (pr m2 (32 + 2 * j) i)).setV (Q i) (if j = x then pr m2 (32 + 2 * j) i else m2.v (Q i))).v r = m2.v r := fun r h1 h2 => (ite_eq_right h1).trans (ite_eq_right h2)
      by_cases e : n = i
      · subst e
        refine (ite_eq_left rfl).trans ?_
        rw [q2 n hi, ite_eq_right (Nat.lt_irrefl n), ite_eq_left (Nat.lt_succ_self n)]
        by_cases hx' : j = x
        · rw [ite_eq_left hx', ite_eq_left (by omega), ← hx']
          exact pr_congr (fun i => k2.w i id) _ _
        · rw [ite_eq_right hx']
          exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl
      · have h17 := Q_nq n hn
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h17
        rw [en _ (Q_ne n hn i hi e) h17.1, q2 n hn]
        exact ite_congr (propext (by split <;> split <;> omega)) (fun _ => rfl) fun _ => rfl
    · exact ((M.vn _ _ (Ne.symm hq.2.1)).trans (M.vn _ _ (by decide))).trans a2
    · exact ((M.vn _ _ (Ne.symm hq.2.2.1)).trans (M.vn _ _ (by decide))).trans c2
    · exact ((M.vn _ _ (Ne.symm hq.2.2.2.1)).trans (M.vn _ _ (by decide))).trans o2
    · exact ((M.vn _ _ (Ne.symm hq.2.2.2.2.1)).trans (M.vn _ _ (by decide))).trans d2
    · refine ⟨k2.g, fun r hr => ((M.vn _ _ fun e => hr (by rw [e]; exact Q_mem hi)).trans (M.vn _ _ fun e => hr (by rw [e]; decide))).trans (k2.v r hr), k2.w⟩
  · have hq := Q_nq n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    exact ((ite_eq_right hq.2.2.1).trans (ite_eq_right hq.2.1)).trans ((I.q n hn).trans (ite_congr rfl (fun _ => rfl) fun _ => rfl))
  · refine T.run rfl ⟨?_, d2.trans ?_, c2.trans ?_, o2.trans ?_, fun i hi => ?_, ?_⟩
    · show m2.g Reg.x16 + 96#64 = _
      rw [show m2.g Reg.x16 = m.g Reg.x16 by rw [g2], I.t0, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (b + BitVec.ofNat 64 ·) (by omega)
    · exact ((M.vn _ _ (by decide)).trans (M.vn _ _ (by decide))).trans I.a
    · exact M.vs _ _ _
    · exact ((M.vn _ _ (by decide)).trans (M.vn _ _ (by decide))).trans I.o
    · refine (q2 i hi).trans (ite_congr ?_ (fun _ => rfl) fun _ => rfl)
      rw [ite_eq_left hi]
    · exact ⟨fun r hr => (ite_eq_right fun e => hr (by rw [e]; decide)).trans (k2.g r hr), k2.v, k2.w⟩

abbrev entW : Nat → Prop := fun j => 60 ≤ j ∧ j < 72

/-- The selection: the entry whose number is in both lanes of `v24`. -/
theorem select_ok {m : M} (h0 : m.g .x0 = b) {x : Nat} (hx : x < 16) (ha : m.v .v24 = dup2 (BitVec.ofNat 64 x)) :
    T b (.block select) m fun m' => (∀ n < 12, m'.w (60 + n) = m.w (6 * (32 + 2 * x) + n)) ∧ Kv [Reg.x16, Reg.x17] selV entW m m' := by
  unfold select
  simp only [List.append_assoc]
  obtain ⟨m1, hm⟩ : ∃ m1 : M, (((m.set Reg.x16 (m.g .x0 + 1536#64)).set Reg.x17 1).setV .v20 (dup2 1)).setV .v19 0 = m1 := ⟨_, rfl⟩
  refine T.app (T.run (m' := m1) (by rw [← hm]; rfl) ?_)
  have t1 : m1.g Reg.x16 = b + BitVec.ofNat 64 (8 * (6 * (32 + 2 * 0))) := by rw [← hm, ← h0]; rfl
  have a1 : m1.v .v24 = dup2 (BitVec.ofNat 64 x) := by rw [← hm]; exact ha
  have c1 : m1.v .v19 = dup2 (BitVec.ofNat 64 0) := by rw [← hm]; exact (M.vs _ _ _).trans (by decide : (0 : BitVec 128) = dup2 (BitVec.ofNat 64 0))
  have o1 : m1.v .v20 = dup2 1 := by rw [← hm]; exact (M.vn _ _ (by decide)).trans (M.vs _ _ _)
  have k1 : Kv [Reg.x16, Reg.x17] selV nW m m1 := by
    rw [← hm]
    exact ⟨fun r hr => (ite_eq_right fun e => hr (by rw [e]; decide)).trans (ite_eq_right fun e => hr (by rw [e]; decide)),
      fun r hr => (M.vn _ _ fun e => hr (by rw [e]; decide)).trans (M.vn _ _ fun e => hr (by rw [e]; decide)), fun _ _ => rfl⟩
  clear hm
  refine T.app (T.mono (T.eachI (fun i m' => m'.g = m1.g ∧ (∀ r, (∀ n < 6, r ≠ Q n) → m'.v r = m1.v r) ∧ (∀ n < i, m'.v (Q n) = 0) ∧ m'.w = m1.w ∧ i ≤ 6)
    (fun i hi m' ⟨g, v, q, w, _⟩ => ⟨m'.setV (Q i) 0, rfl, g, fun r hr => (M.vn _ _ (hr i hi)).trans (v r hr), fun n hn => ?_, w, hi⟩) ⟨rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), rfl, by decide⟩) fun m2 ⟨g2, v2, q2, w2, _⟩ => ?_)
  · by_cases e : n = i
    · subst e; exact M.vs _ _ _
    · exact (M.vn _ _ (Q_ne n (by omega) i hi e)).trans (q n (by omega))
  have I0 : SInv b x m 0 m2 := ⟨by rw [g2]; exact t1, (v2 _ (by decide)).trans a1, (v2 _ (by decide)).trans c1, (v2 _ (by decide)).trans o1, q2,
    k1.trans (rs' := []) (vs' := selV) (W' := nW) ⟨fun _ _ => by rw [g2], fun r hr => v2 r fun n hn e => hr (by rw [e]; exact Q_mem hn), fun _ _ => by rw [w2]⟩ (by simp) (fun _ h => h) fun _ h => h⟩
  refine T.app (T.mono (T.each (SInv b x m) (fun j hj m' I => sel1_ok hx hj I) I0) fun m3 I => ?_)
  have x3 : m3.g .x0 = b := (I.fr.g _ (by decide)).trans h0
  obtain ⟨m4, hm⟩ : ∃ m4 : M, m3.set Reg.x16 (m3.g .x0 + 480#64) = m4 := ⟨_, rfl⟩
  refine T.app (T.run (m' := m4) (by rw [← hm]; rfl) ?_)
  have t4 : m4.g Reg.x16 = b + BitVec.ofNat 64 (8 * 60) := by rw [← hm, ← x3]; rfl
  have v4 : m4.v = m3.v := by rw [← hm]; rfl
  have w4 : m4.w = m3.w := by rw [← hm]; rfl
  have g4 : ∀ r, r ≠ Reg.x16 → m4.g r = m3.g r := fun r hr => by rw [← hm]; exact ite_eq_right hr
  clear hm
  refine T.mono (T.eachI (fun i m' => m'.g = m4.g ∧ m'.v = m3.v ∧ (∀ j, ¬ (60 ≤ j ∧ j < 72) → m'.w j = m.w j) ∧ (∀ n < 2 * i, m'.w (60 + n) = m.w (6 * (32 + 2 * x) + n)))
    (fun i hi m' ⟨g, v, w, q⟩ => ⟨(m'.put (60 + 2 * i) (vdword (m'.v (Q i)) 0)).put (60 + (2 * i + 1)) (vdword (m'.v (Q i)) 1), ?_, g, v, fun j hj => ?_, fun n hn => ?_⟩)
    ⟨rfl, v4, fun j _ => by rw [w4]; exact I.fr.w _ id, fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun m5 ⟨g5, v5, w5, q5⟩ => ?_
  · have t := (congrFun g Reg.x16).trans t4
    simp only [ex, show 16 * i % 16 = 0 by omega, ite_true, ix_at (o := 16 * i) t (2 * i) (by omega) (by omega), ix_at (o := 16 * i + 8) t (2 * i + 1) (by omega) (by omega)]
  · exact (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (w j hj))
  · have e : m'.v (Q i) = pr m (32 + 2 * x) i := by rw [v]; exact (I.q i hi).trans (ite_eq_left hx)
    by_cases h1 : n = 2 * i + 1
    · subst h1
      refine (ite_eq_left rfl).trans ?_
      rw [e]; exact vdword_ofVDwords_1 _ _
    · refine (ite_eq_right (by omega)).trans ?_
      by_cases h2 : n = 2 * i
      · subst h2
        refine (ite_eq_left rfl).trans ?_
        rw [e]; exact vdword_ofVDwords_0 _ _
      · exact (ite_eq_right (by omega)).trans (q n (by omega))
  · refine ⟨q5, fun r hr => ?_, fun r hr => by rw [v5]; exact I.fr.v r hr, fun j hj => w5 j hj⟩
    rw [g5, g4 r fun e => hr (by rw [e]; decide)]; exact I.fr.g r hr

/-- The entry's `y`, or its negative. -/
theorem negY_ok {m : M} (h0 : m.g .x0 = b) (hy : wv m.w 66 6 ≤ p) :
    T b (.block negY) m fun m' => wv m'.w 66 6 = (if 1 ≤ (m.g .x3).toNat then p - wv m.w 66 6 else wv m.w 66 6) ∧ Kp dgR (fun i => 66 ≤ i ∧ i < 72) m m' := by
  rw [negY]
  refine T.app (T.mono (T.keep (W := dgR) (P := fun g => rv g tl = (if 1 ≤ (m.g .x3).toNat then p - wv m.w 66 6 else wv m.w 66 6)) (by decide +kernel) fun s hs hm => ?_) fun m1 ⟨e1, k1⟩ =>
    T.mono (sto_ok ((k1.g _ (by decide)).trans h0) tl (n := 11) (by decide)) fun m2 ⟨e2, k2⟩ => ⟨e2.trans e1, (k1.mono (by decide) fun _ h => h.elim).trans k2 (by decide) fun _ h => h⟩)
  subst hm
  have x0 : s.gpr .x0 = b := h0
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (lods_ok hs x0 tl (n := 11) (by decide)) fun s1 ⟨e1, k1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (m1_ok s1) fun s2 ⟨e2, k2⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (prime_ok (b := true) e2) fun s3 ⟨e3, k3⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (sbn 384 d6 ps tl) fun s4 ⟨e4, k4⟩ => ?_
  refine WP.mono (pick_ok .x3 tl d6) fun s5 ⟨e5, k5⟩ => ⟨?_, ?_⟩
  · have a1 : regsVal s1 tl = wv (look b s).w 66 6 := e1
    have a3 : regsVal s3 tl = wv (look b s).w 66 6 := by rw [regsVal_keep k3 (by decide), regsVal_keep k2 (by decide), a1]
    have c4 : (s4.gpr .x3) = s.gpr .x3 := by rw [k4.gpr _ (by decide), k3.gpr _ (by decide), k2.gpr _ (by decide), k1.gpr _ (by decide)]
    have l4 := rlt 384 s4 d6
    have hp : p < 2 ^ 384 := by decide +kernel
    rw [e3, a3] at e4
    rw [← regsVal_rv, e5, c4, regsVal_keep k4 (rs := tl) (by decide), a3]
    refine ite_congr rfl (fun _ => ?_) fun _ => rfl
    have e4 : regsVal s4 d6 + wv (look b s).w 66 6 = p + 2 ^ 384 * (!s4.c).toNat := e4
    generalize (!s4.c).toNat = c at e4
    omega_using [e4, l4, hp, hy]
  · exact ((((k1.mono (by decide)).trans (k2.mono (by decide))).trans (k3.mono (by decide))).trans (k4.mono (by decide))).trans (k5.mono (by decide))

/-! ## No addition is exceptional -/

/-- The even one of `k` and `n - k`. -/
def evK (n k : Nat) : Nat := if k % 2 = 1 then n - k else k

theorem evK_ok {n k : Nat} (hn : n % 2 = 1) (h1 : 1 ≤ k) (h2 : k < n) : evK n k % 2 = 0 ∧ 1 ≤ evK n k ∧ evK n k < n := by
  unfold evK; split <;> omega

theorem mul_evK (hC : Law C) {P : Point C} (hP : onCurve C P = true) (hK : mul C.n P = .infinity) {d : Nat} (hd : d < C.n) :
    mul (C.n + evK C.n d) P = if d % 2 = 1 then negPt (mul d P) else mul d P := by
  rw [← hC.add_mul_mul hP, hK, infinity_add']
  unfold evK
  split
  · have e := hC.add_zmul hP (C.n : Int) (-(d : Int))
    rw [zmul_natCast, hK, infinity_add', show (C.n : Int) + -(d : Int) = ((C.n - d : Nat) : Int) by omega, zmul_natCast] at e
    rw [← e, zmul, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    congr 2; omega
  · rfl

theorem pos_mul {n x : Nat} (h : n ∣ x) (h0 : 0 < x) (h3 : x < 3 * n) : x = n ∨ x = 2 * n := by
  obtain ⟨q, rfl⟩ := h
  have : q < 3 := Nat.lt_of_mul_lt_mul_left (a := n) (by rwa [Nat.mul_comm n 3])
  have : q ≠ 0 := fun e => by simp [e] at h0
  rcases (by omega : q = 1 ∨ q = 2) with rfl | rfl
  · exact .inl (Nat.mul_one n)
  · exact .inr (Nat.mul_comm n 2)

theorem noexc (hC : Law C) (hO : PrimeOrder C) {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity) (hn : C.n % 64 = 51) (hnb : 128 ≤ C.n)
    {J e j : Nat} (he2 : e % 2 = 0) (he1 : 1 ≤ e) (he : e < C.n) (hj : j + 1 < J) :
    mul (32 * OddWin.oS J (C.n + e) (j + 1)) P ≠ .infinity ∧ mul (32 * OddWin.oS J (C.n + e) (j + 1)) P ≠ OddWin.oddPt C P J (C.n + e) j := by
  have hk : (C.n + e) % 2 = 1 := by omega
  have hs := OddWin.oS_step (J := J) (j := j) hk (by omega)
  have h1 := OddWin.oS_pos (J := J) (j := j + 1) hk hj
  have hv := OddWin.oe_lt J (C.n + e) j
  have hl := OddWin.oS_le_32 hk (J := J) (j := j + 1) (by omega) (by omega)
  have hS : 1 ≤ j → 32 * OddWin.oS J (C.n + e) (j + 1) + 31 < C.n := fun h => by
    have := OddWin.oS_le (J := J) (j := j + 1) hk (by omega) (by omega)
    have : (C.n + e) / 32 ^ (j + 1) ≤ (C.n + e) / 1024 := Nat.div_le_div_left (Nat.pow_le_pow_right (n := 32) (i := 2) (by decide) (by omega)) (by decide)
    omega
  generalize hs1 : OddWin.oS J (C.n + e) (j + 1) = s1 at *
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := pos_mul (hO P hP hP0 _ h) (by omega) (by omega)
    omega
  · rw [OddWin.oddPt_zmul, ← zmul_natCast] at h
    have hd := Window5.zmul_dvd hC hO hP hP0 h
    generalize hD : 32 * s1 + 31 - 2 * OddWin.oe J (C.n + e) j = D at *
    have dD : C.n ∣ D := by
      refine Int.natCast_dvd_natCast.mp ?_
      rwa [show ((D : Nat) : Int) = ((32 * s1 : Nat) : Int) - (2 * (OddWin.oe J (C.n + e) j : Int) - 31) by omega]
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rw [OddWin.oS_zero (J := J) hk (by omega)] at hs
      have := pos_mul dD (by omega) (by omega)
      have h2 := OddWin.two_oq (J := J) hk (by omega)
      have hp : 32 ^ J = 64 * (32 ^ (J - 2) * 16) := by
        rw [show J = J - 2 + 2 by omega, Nat.pow_add, Nat.add_sub_cancel]; omega
      have : OddWin.oe J (C.n + e) 0 = OddWin.oq J (C.n + e) % 32 := by simp [OddWin.oe]
      omega
    · have := hS hj1
      have := Nat.le_of_dvd (by omega) dD
      omega

/-! ## The table's code -/

section
variable (H : Crv C)
include H

/-- A product or a square. -/
theorem one_step {s : Step} {V : List Nat} {m : M} (h0 : m.g .x0 = b) (hB : Bd V m) (hs : (V.all okN && okSs V [s]) = true) (hk : s.k = .mul ∨ s.k = .sqr) :
    T b (Impl.P384.AArch64.step s) m fun m' => sl m' s.o < p ∧ ev C.p m' s.o = evS (hf C) (ev C.p m) s ∧ Kp stepR (wrS s.o) m m' := by
  simp only [okSs, Bool.and_eq_true] at hs
  obtain ⟨h1, ⟨h2, h3⟩, -⟩ := hs
  refine T.mono (step_ok H.p (half_ok H) (E := ev C.p m) h0 ⟨fun n hn => .inr (List.all_eq_true.mp h1 n hn), hB, fun _ _ => rfl⟩ h2 fun n hn => by simpa using List.all_eq_true.mp h3 n hn) fun m' ⟨q, k, l⟩ => ⟨l hk, ?_, k⟩
  exact (q.el _ List.mem_cons_self).trans (upd_eq ..)

omit H in
theorem sl6 (m : M) {n : Nat} (h : n ≠ 8) : sl m n = wv m.w (6 * n) 6 := by rw [sl, ite_eq_right h]

omit H in
theorem sl_w {m m' : M} {n : Nat} (h8 : n ≠ 8) (h : ∀ i, 6 * n ≤ i → i < 6 * n + 6 → m'.w i = m.w i) : sl m' n = sl m n := by
  rw [sl6 _ h8, sl6 _ h8]; exact wv_congr h

omit H in
theorem ev_w {q : Nat} [NeZero q] {m m' : M} {n k : Nat} (h : sl m' n = sl m k) : ev q m' n = ev q m k := congrArg (Fin.ofNat q) h

omit H in
/-- Slot `n` copied to slot `o`. -/
theorem cp_ok {m : M} (h0 : m.g .x0 = b) {n o : Nat} (hn : n < 85) (ho : o < 85) (h8 : n ≠ 8 ∧ o ≠ 8 := by decide) :
    T b (.block (lod tl n ++ sto tl o)) m fun m' => sl m' o = sl m n ∧ Kp stepR (fun i => 6 * o ≤ i ∧ i < 6 * o + 6) m m' := by
  refine T.app (T.mono (T.keep (W := PA :: tl) (P := fun g => rv g tl = wv m.w (6 * n) 6) ?_ fun s hs hm => ?_) fun m1 ⟨e1, k1⟩ =>
    T.mono (sto_ok ((k1.g _ (by decide)).trans h0) tl ho) fun m2 ⟨e2, k2⟩ => ⟨?_, (k1.mono (by decide) fun _ h => h.elim).trans k2 (by decide) fun _ h => h⟩)
  · simp only [lod, ld2, at_, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · subst hm
    exact WP.mono (lods_ok hs h0 tl hn) fun t ⟨e, k⟩ => ⟨(regsVal_rv t tl).symm.trans e, k⟩
  · rw [sl6 _ h8.1, sl6 _ h8.2]; exact e2.trans e1

omit H in
theorem Bd.w {V : List Nat} {m m' : M} (h : Bd V m) (k : ∀ n ∈ V, n ≠ 8 → sl m' n = sl m n) : Bd V m' := fun n hn h8 => k n hn h8 ▸ h n hn h8

/-- The point in Montgomery's form, for the number `r` of slot 13. -/
structure Pt (P : Point C) (m : M) : Prop where
  bd : Bd [13, 14, 15] m
  nz : ev C.p m 13 ≠ 0
  e : ∃ x y, P = .affine x y ∧ ev C.p m 14 = x * ev C.p m 13 ∧ ev C.p m 15 = y * ev C.p m 13

theorem start_ok {P : Point C} {m : M} (h0 : m.g .x0 = b) (t : Pt P m) :
    T b start m fun m' => Bd [0, 1, 2, 13, 14] m' ∧ InvJ C (ev C.p m' 0) (ev C.p m' 1) (ev C.p m' 2) P ∧ ev C.p m' 2 = ev C.p m 13 ∧
      ev C.p m' 0 = ev C.p m 14 * ev C.p m 13 ∧ Kp stepR (blw 18) m m' := by
  refine T.seq (T.mono (cp_ok h0 (n := 13) (o := 2) (by decide) (by decide)) fun m1 ⟨e1, k1⟩ => ?_)
  have s1 (n : Nat) (h : 13 ≤ n) : sl m1 n = sl m n := sl_w (by omega) fun i h1 h2 => k1.w i (by omega)
  have B1 : Bd [2, 13, 14, 15] m1 := fun n hn h8 => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | hn
    · rw [e1]; exact t.bd 13 (by simp) (by decide)
    · rw [s1 n (by omega)]; exact t.bd n (by simpa using hn) h8
  refine T.mono (steps_fe H [⟨.mul, 0, 14, 13⟩, ⟨.mul, 1, 15, 13⟩, ⟨.mul, 1, 1, 13⟩] ((k1.g _ (by decide)).trans h0) B1 (by decide)) fun m2 ⟨b2, e2, k2⟩ => ?_
  have d2 : ev C.p m1 2 = ev C.p m 13 := ev_w e1
  have q0 := e2 0 (by decide)
  have q1 := e2 1 (by decide)
  have q2 := e2 2 (by decide)
  simp only [evs, evS, upd, Nat.reduceEqDiff, ite_true, ite_false, ev_w (s1 13 (by decide)), ev_w (s1 14 (by decide)), ev_w (s1 15 (by decide)), d2] at q0 q1 q2
  obtain ⟨x, y, hP, hx, hy⟩ := t.e
  refine ⟨fun n hn => b2 n ((by decide : ∀ n ∈ [0, 1, 2, 13, 14], n ∈ outV [2, 13, 14, 15] [⟨.mul, 0, 14, 13⟩, ⟨.mul, 1, 15, 13⟩, ⟨.mul, 1, 1, 13⟩]) n hn), ?_, q2, q0, k1.mono (fun _ h => h) (fun i h => by show i < 18; omega) |>.trans k2 (fun _ h => h) fun i h => Nat.lt_of_lt_of_le (wrSs_blw (n := 2) (by decide) i h) (by decide)⟩
  rw [q0, q1, q2, hx, hy, hP]
  exact (InvJ.affine H.law x y).rescale H.law (l := ev C.p m 13) (m := 1) t.nz H.law.one_ne_zero (by grind) (by grind) (by grind)

omit H in
theorem evs_congr {q : Nat} [NeZero q] {h : Fin q} : ∀ {ss : List Step} {V : List Nat} {E E' : Nat → Fin q}, okSs V ss = true → (∀ n ∈ V, E' n = E n) → ∀ n ∈ outV V ss, evs h E' ss n = evs h E ss n
  | [], _, _, _, _, hE => hE
  | s :: ss, V, E, E', hs, hE => by
    simp only [okSs, Bool.and_eq_true] at hs
    obtain ⟨⟨-, h3⟩, h4⟩ := hs
    have hr : ∀ n ∈ rdS s, E' n = E n := fun n hn => hE n (by simpa using List.all_eq_true.mp h3 n hn)
    have e : evS h E' s = evS h E s := by
      have ha := hr s.a List.mem_cons_self
      have hb : s.k.two = true → E' s.b = E s.b := fun t => hr _ (by simp [rdS, t])
      have h8 : s.k = .mulw → E' 8 = E 8 := fun t => hr _ (by simp [rdS, t])
      unfold evS
      cases k : s.k <;> rw [k] at hb h8 <;> first | simp only [ha, hb rfl, h8 rfl] | simp only [ha, hb rfl] | simp only [ha]
    intro n hn
    show evs h (upd E' s.o (evS h E' s)) ss n = evs h (upd E s.o (evS h E s)) ss n
    rw [e]
    refine evs_congr h4 (fun n hn => ?_) n hn
    unfold upd
    split
    · rfl
    · rename_i c
      exact hE n ((List.mem_cons.mp hn).resolve_left c)

omit H in
theorem evs_keep {q : Nat} [NeZero q] {h : Fin q} {n : Nat} : ∀ {ss : List Step} {E : Nat → Fin q}, ss.all (fun s => s.o != n) = true → evs h E ss n = E n
  | [], _, _ => rfl
  | s :: ss, E, hs => by
    rw [List.all_cons, Bool.and_eq_true] at hs
    exact (evs_keep hs.2).trans (upd_ne _ _ fun e => by simp [e] at hs)

/-- The words that the table's code writes, for entries 0 to `w`. -/
abbrev tfWW (w : Nat) : Nat → Prop := fun i => i < 60 ∨ 72 ≤ i ∧ i < 78 ∨ 102 ≤ i ∧ i < 204 + 12 * w
/-- Those of the table of eight entries. -/
abbrev tfW : Nat → Prop := fun i => i < 60 ∨ 72 ≤ i ∧ i < 78 ∨ 102 ≤ i ∧ i < 288

omit H in
theorem wrSs_tf {w : Nat} {ss : List Step} (h : ss.all (fun s => s.o < 9 || s.o == 12 || (decide (17 ≤ s.o) && decide (s.o < 34 + 2 * w))) = true) :
    ∀ i, wrSs ss i → tfWW w i := fun i ⟨s, hs, h1, h2⟩ => by
  have := List.all_eq_true.mp h s hs
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  show _ ∨ _ ∨ _
  split at h2 <;> omega

/-- The slots of the table of entries 0 to `w`, and of the differences. -/
def tVW (w : Nat) : List Nat := (List.range w).map (17 + ·) ++ (List.range (2 * w + 2)).map (32 + ·)
/-- Those of the table of eight entries. -/
abbrev tV : List Nat := tVW 7

omit H in
theorem mem_tVW {w n : Nat} : n ∈ tVW w ↔ 17 ≤ n ∧ n < 17 + w ∨ 32 ≤ n ∧ n < 34 + 2 * w := by
  simp only [tVW, List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) <;> omega
  · rintro (h | h)
    · exact .inl ⟨n - 17, by omega, by omega⟩
    · exact .inr ⟨n - 32, by omega, by omega⟩

omit H in
theorem tV_mem : ∀ n < 48, 17 ≤ n → (n < 24 ∨ 32 ≤ n) → n ∈ tV := fun _ h1 h2 h3 => mem_tVW.mpr (by omega)

/-- After the table's sums, of entries 0 to `w`, the last one's `Z` being `f`. -/
structure FwdW (w : Nat) (P : Point C) (f : Fe C) (m : M) : Prop where
  bd : Bd (tVW w) m
  nz : f ≠ 0
  ch : Chain P (ev C.p m) w f

/-- The table, of entries 0 to `w`. -/
structure TbW (w : Nat) (P : Point C) (m : M) : Prop where
  bd : Bd (tVW w) m
  e : ∀ i < w + 1, InvJ C (ev C.p m (32 + 2 * i)) (ev C.p m (33 + 2 * i)) 1 (mul (2 * i + 1) P)

/-- Those of eight entries. -/
abbrev Fwd (P : Point C) (f : Fe C) (m : M) : Prop := FwdW 7 P f m
abbrev Tb (P : Point C) (m : M) : Prop := TbW 7 P m

/-- The table's steps, forward and back. -/
abbrev fwdS (w : Nat) : List Step := dbluS ++ (List.range w).flatMap zadduS ++ ([⟨.mul, 12, 2, 13⟩] : List Step)
abbrev bckS (w : Nat) : List Step := (List.range w).flatMap (fun i => affS (w - i) ++ ([⟨.mul, 12, 12, 16 + w - i⟩] : List Step)) ++ affS 0

/-- What the kernel checks of the table's steps, for entries 0 to `w`. -/
structure TOk (w : Nat) : Prop where
  le : w ≤ 15
  fok : ([0, 1, 2, 4, 13, 32].all okN && okSs [0, 1, 2, 4, 13, 32] (fwdS w)) = true
  k13 : (dblS ++ dbluS ++ (List.range w).flatMap zadduS).all (fun s => s.o != 13) = true
  fout : ∀ n ∈ 12 :: 13 :: tVW w, n ∈ outV [0, 1, 2, 4, 13, 32] (fwdS w)
  fwr : (fwdS w).all (fun s => s.o < 9 || s.o == 12 || (decide (17 ≤ s.o) && decide (s.o < 34 + 2 * w))) = true
  bok : ((12 :: tVW w).all okN && okSs (12 :: tVW w) (bckS w)) = true
  bout : ∀ n ∈ tVW w, n ∈ outV (12 :: tVW w) (bckS w)
  bwr : (bckS w).all (fun s => s.o < 9 || s.o == 12 || (decide (17 ≤ s.o) && decide (s.o < 34 + 2 * w))) = true

omit H in
theorem tOk7 : TOk 7 := ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
omit H in
theorem tOk15 : TOk 15 := ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem tfwdW_ok {w : Nat} (hT : TOk w) {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity) {m : M} (h0 : m.g .x0 = b) (t : Pt P m) :
    T b (tfwdW w) m fun m' => ∃ f, FwdW w P f m' ∧ sl m' 12 < p ∧ ev C.p m' 12 = f * ev C.p m 13 * ev C.p m 13 ∧ Kv stepR [.v31] (tfWW w) m m' := by
  have fo (n : Nat) (h : n = 12 ∨ n = 13 ∨ n ∈ tVW w) : n ∈ outV [0, 1, 2, 4, 13, 32] (fwdS w) := by
    refine hT.fout n ?_
    rcases h with rfl | rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  refine T.seq (T.mono (start_ok H h0 t) fun m1 ⟨b1, j1, z1, x1, k1⟩ => ?_)
  refine T.seq (T.mono (one_step H (s := ⟨.mul, 32, 14, 13⟩) (V := [13, 14]) ((k1.g _ (by decide)).trans h0) (fun n hn => b1 n ((by decide : ∀ n ∈ [13, 14], n ∈ [0, 1, 2, 13, 14]) n hn)) (by decide) (.inl rfl)) fun m2 ⟨l2, e2, k2⟩ => ?_)
  have k2 : Kp stepR (fun i => 192 ≤ i ∧ i < 198) m1 m2 := k2
  have s1 (n : Nat) (h : 3 ≤ n) (h8 : n ≠ 8) : sl m1 n = sl m n := sl_w h8 fun i h1 h2 => k1.w i (by simp only [blw]; omega)
  have s2 (n : Nat) (h : n ≠ 8) (h' : n < 32) : sl m2 n = sl m1 n := sl_w h fun i h1 h2 => k2.w i (by omega)
  have B2 : Bd [0, 1, 2, 13, 32] m2 := fun n hn h8 => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    by_cases e : n = 32
    · subst e; exact Nat.le_of_lt l2
    · rw [s2 n h8 (by omega)]; exact b1 n (by simp only [List.mem_cons]; omega) h8
  refine T.seq (T.mono (dbl1_ok H.p (half_ok H) ((k2.g _ (by decide)).trans ((k1.g _ (by decide)).trans h0)) B2 (by decide)) fun m3 ⟨b3, e3, k3⟩ => ?_)
  refine T.seq (T.mono (steps_fe H (fwdS w) (V := [0, 1, 2, 4, 13, 32]) ((k3.g _ (by decide)).trans ((k2.g _ (by decide)).trans ((k1.g _ (by decide)).trans h0)))
    (fun n hn => b3 n ((by decide : ∀ n ∈ [0, 1, 2, 4, 13, 32], n ∈ dblV [0, 1, 2, 13, 32]) n hn)) hT.fok) fun m4 ⟨b4, e4, k4⟩ => ?_)
  have E0 : ∀ n ∈ outV [0, 1, 2, 4, 13, 32] (fwdS w), ev C.p m4 n = evs (hf C) (evs (hf C) (ev C.p m2) dblS) (fwdS w) n := fun n hn => by
    rw [e4 n hn]
    exact evs_congr (V := [0, 1, 2, 4, 13, 32]) ((Bool.and_eq_true _ _).mp hT.fok).2 (fun n hn => e3 n ((by decide : ∀ n ∈ [0, 1, 2, 4, 13, 32], n ∈ dblV [0, 1, 2, 13, 32]) n hn)) n hn
  have g2 (n : Nat) (h : n ≠ 8) (h' : n < 32) : ev C.p m2 n = ev C.p m1 n := ev_w (s2 n h h')
  have q1 : evs (hf C) (ev C.p m2) (dblS ++ dbluS ++ (List.range w).flatMap zadduS) 13 = ev C.p m 13 :=
    (evs_keep hT.k13).trans ((g2 13 (by decide) (by decide)).trans (ev_w (s1 13 (by decide) (by decide))))
  rw [evs_app, evs_app] at q1
  have c := (CoZ.first H hP hP0 (half_ok H) (E := ev C.p m2) (by rw [g2 0 (by decide) (by decide), g2 1 (by decide) (by decide), g2 2 (by decide) (by decide)]; exact j1)
    (by rw [g2 2 (by decide) (by decide), z1]; exact t.nz) (by rw [g2 0 (by decide) (by decide), x1]; exact e2.trans (by
      show ev C.p m1 14 * ev C.p m1 13 = _
      rw [ev_w (s1 14 (by decide) (by decide)), ev_w (s1 13 (by decide) (by decide))]))).iter H hP hP0 (h := hf C) (i := w) hT.le
  rw [fwdS] at E0
  simp only [evs_app] at E0
  generalize hE : evs (hf C) (evs (hf C) (evs (hf C) (ev C.p m2) dblS) dbluS) ((List.range w).flatMap zadduS) = E at *
  refine T.mono (one_step H (s := ⟨.mul, 12, 12, 13⟩) (V := [12, 13]) ((k4.g _ (by decide)).trans ((k3.g _ (by decide)).trans ((k2.g _ (by decide)).trans ((k1.g _ (by decide)).trans h0))))
    (fun n hn => b4 n (fo n (by rcases List.mem_cons.mp hn with rfl | hn; exact .inl rfl; exact .inr (.inl (List.mem_singleton.mp hn))))) (by decide) (.inl rfl)) fun m5 ⟨l5, e5, k5⟩ => ?_
  have k5 : Kp stepR (fun i => 72 ≤ i ∧ i < 78) m4 m5 := k5
  refine ⟨E 2, ⟨fun n hn h8 => ?_, c.nz, c.ch.congr fun n h1 h2 => ?_⟩, l5, e5.trans ?_, ?_⟩
  · have : n ≠ 12 := fun e => by subst e; have := mem_tVW.mp hn; omega
    rw [sl_w h8 fun i h1 h2 => k5.w i (by omega)]
    exact b4 n (fo n (.inr (.inr hn))) h8
  · have hn : n ∈ tVW w := mem_tVW.mpr (by omega)
    rw [ev_w (sl_w (by omega) fun i h1 h2 => k5.w i (by omega)), E0 n (fo n (.inr (.inr hn)))]
    exact upd_ne E _ (by omega : n ≠ 12)
  · show ev C.p m4 12 * ev C.p m4 13 = _
    rw [E0 12 (fo 12 (.inl rfl)), E0 13 (fo 13 (.inr (.inl rfl))), ← q1]
    simp only [evs, evS, upd, Nat.reduceEqDiff, ite_true, ite_false]
  · have f2 := ((k1.mono (W' := tfWW w) (fun _ h => h) fun i h => by simp only [blw] at h; omega).trans k2 (fun _ h => h) fun i h => by omega).kv [.v31]
    exact ((f2.trans k3 (fun _ h => h) (fun _ h => h) fun i h => by have := wrSs_tf (w := 0) (by decide) i h; omega).trans (k4.kv []) (fun _ h => h) (by simp) (wrSs_tf hT.fwr)).trans
      (k5.kv []) (fun _ h => h) (by simp) fun i h => .inr (.inl h)

theorem tbackW_ok {w : Nat} (hT : TOk w) {P : Point C} {f : Fe C} {m : M} (h0 : m.g .x0 = b) (t : FwdW w P f m) (h12 : sl m 12 ≤ p) (hf : ev C.p m 12 * f = 1) :
    T b (tbackW w) m fun m' => TbW w P m' ∧ Kp stepR (tfWW w) m m' := by
  refine T.mono (steps_fe H (bckS w) (V := 12 :: tVW w) h0 (fun n hn h8 => ?_) hT.bok) fun m1 ⟨b1, e1, k1⟩ =>
    ⟨⟨fun n hn => b1 n (hT.bout n hn), fun i hi => ?_⟩, k1.mono (fun _ h => h) (wrSs_tf hT.bwr)⟩
  · rcases List.mem_cons.mp hn with rfl | hn
    · exact h12
    · exact t.bd n hn h8
  · have a := Aff.iter H.law hT.le (h := VG.Proof.P384.AArch64.hf C) (P := P) (E := ev C.p m) ⟨⟨f, hf, t.ch⟩, fun i h1 h2 => absurd h1 (by omega)⟩ (i := w) (Nat.le_refl w)
    rw [Nat.sub_self] at a
    have m1' (n : Nat) (h1 : 32 ≤ n) (h2 : n < 34 + 2 * w) := e1 n (hT.bout n (mem_tVW.mpr (.inr ⟨h1, h2⟩)))
    rw [m1' _ (by omega) (by omega), m1' _ (by omega) (by omega), bckS, evs_app]
    generalize evs (VG.Proof.P384.AArch64.hf C) (ev C.p m) ((List.range w).flatMap (fun i => affS (w - i) ++ ([⟨.mul, 12, 12, 16 + w - i⟩] : List Step))) = E at a
    by_cases h : i = 0
    · subst h
      obtain ⟨f', hf', c⟩ := a.f
      exact aff_e H.law (by decide) hf' c
    · obtain ⟨-, -, en⟩ := affS_ev (h := VG.Proof.P384.AArch64.hf C) E (i := 0) (by decide)
      rw [en _ (by omega) (by omega) (by omega), en _ (by omega) (by omega) (by omega)]
      exact a.e i (by omega) (by omega)

/-- The table of eight entries, back in affine coordinates. -/
theorem tback_ok {P : Point C} {f : Fe C} {m : M} (h0 : m.g .x0 = b) (t : Fwd P f m) (h12 : sl m 12 ≤ p) (hf : ev C.p m 12 * f = 1) :
    T b tback m fun m' => Tb P m' ∧ Kp stepR tfW m m' :=
  tbackW_ok H tOk7 h0 t h12 hf

/-! ## The loop -/

abbrev lpV : List VReg := selV ++ [.v24, .v30, .v31]
abbrev pkW : Nat → Prop := fun i => 60 ≤ i ∧ i < 78 ∨ i = 96
/-- What the loop writes: the slots below 13, and the digits' low word. -/
abbrev lpW : Nat → Prop := fun i => i < 78 ∨ i = 96

omit H in
theorem wv_at {w w' : Nat → BitVec 64} : ∀ {k u u' : Nat}, (∀ i < k, w' (u' + i) = w (u + i)) → wv w' u' k = wv w u k
  | 0, _, _, _ => rfl
  | k + 1, u, u', h => by
    rw [wv, wv, show w' u' = w u from h 0 (by omega), wv_at (w := w) (u := u + 1) fun i hi => by rw [show u' + 1 + i = u' + (i + 1) by omega, show u + 1 + i = u + (i + 1) by omega]; exact h _ (by omega)]

theorem neg_ev {y : Nat} (hy : y ≤ p) : Fin.ofNat C.p (p - y) = - Fin.ofNat C.p y := by
  have e : Fin.ofNat C.p (p - y) + Fin.ofNat C.p y = 0 := by
    rw [← fa, Nat.sub_add_cancel hy]
    refine Fin.ext ?_
    show p % C.p = 0 % C.p
    rw [H.p, Nat.mod_self, Nat.zero_mod]
  grind

/-- The next digit's entry in slots 10 and 11. -/
structure Pick (b : Addr) (C : Curve) (m m' : M) : Prop where
  ln0 : m'.ln 0 = m.ln 0
  ln1 : m'.ln 1 = m.ln 1
  bd : Bd [10, 11] m'
  x : ev C.p m' 10 = ev C.p m (32 + 2 * OddWin.ix (sv m / 2 ^ 443))
  y : ev C.p m' 11 = if 16 ≤ sv m / 2 ^ 443 then ev C.p m (33 + 2 * OddWin.ix (sv m / 2 ^ 443)) else - ev C.p m (33 + 2 * OddWin.ix (sv m / 2 ^ 443))
  k : sv m' + sv m / 2 ^ 443 * 2 ^ 448 = sv m * 32
  fr : Kv stepR lpV pkW m m'

theorem entry_ok {m : M} (h0 : m.g .x0 = b) (hB : Bd (tVW 15) m) :
    T b (.block (([.umov .x .x4 .v30 0, .umov .x .x5 .v30 1] : List Instr) ++ digit ++ select ++ negY ++ ([.vop (.ins .d2 .v30 0 .x4), .vop (.ins .d2 .v30 1 .x5)] : List Instr))) m (Pick b C m) := by
  have he : sv m / 2 ^ 443 < 32 := by
    have := sv_lt m
    omega
  have hi : OddWin.ix (sv m / 2 ^ 443) < 16 := by unfold OddWin.ix; split <;> omega
  simp only [List.append_assoc]
  obtain ⟨m1, hm⟩ : ∃ m1 : M, (m.set .x4 (m.ln 0)).set .x5 (m.ln 1) = m1 := ⟨_, rfl⟩
  refine T.app (T.run (m' := m1) (by rw [← hm]; rfl) ?_)
  have k1 : Kv stepR lpV pkW m m1 := by
    rw [← hm]
    exact ⟨fun r hr => (ite_eq_right fun e => hr (by rw [e]; decide)).trans (ite_eq_right fun e => hr (by rw [e]; decide)), fun _ _ => rfl, fun _ _ => rfl⟩
  have w1 : m1.w = m.w := by rw [← hm]; rfl
  have g14 : m1.g .x4 = m.ln 0 := by rw [← hm]; rfl
  have g15 : m1.g .x5 = m.ln 1 := by rw [← hm]; rfl
  clear hm
  have sv1 : sv m1 = sv m := by unfold sv; rw [w1]
  refine T.app (T.mono (digit_ok ((k1.g _ (by decide)).trans h0)) fun m2 ⟨b2, d2, q2, k2⟩ => ?_)
  rw [sv1] at b2 d2 q2
  generalize hE : sv m / 2 ^ 443 = e at he hi b2 d2
  have x2 : m2.g .x0 = b := by rw [k2.g _ (by decide), k1.g _ (by decide), h0]
  refine T.app (T.mono (select_ok x2 hi d2) fun m3 ⟨a3, k3⟩ => ?_)
  have w2 (i : Nat) (h : 78 ≤ i) (h' : i ≠ 96) : m2.w i = m.w i := by rw [k2.w i (by omega), w1]
  have s10 : wv m3.w 60 6 = sl m (32 + 2 * OddWin.ix e) :=
    (wv_at (u' := 60) (u := 6 * (32 + 2 * OddWin.ix e)) fun i h => (a3 i (by omega)).trans (w2 _ (by omega) (by omega))).trans (sl6 _ (by omega)).symm
  have s11 : wv m3.w 66 6 = sl m (33 + 2 * OddWin.ix e) := (wv_at (u' := 66) (u := 6 * (33 + 2 * OddWin.ix e)) fun i h => by
    rw [show 66 + i = 60 + (6 + i) by omega, a3 _ (by omega), w2 _ (by omega) (by omega)]; congr 1; omega).trans (sl6 _ (by omega)).symm
  have l11 : sl m (33 + 2 * OddWin.ix e) ≤ p := hB _ (mem_tVW.mpr (by omega)) (by omega)
  refine T.app (T.mono (negY_ok ((k3.g _ (by decide)).trans x2) (s11 ▸ l11)) fun m4 ⟨a4, k4⟩ => ?_)
  rw [s11, k3.g _ (by decide), b2] at a4
  have h14 : m4.g .x4 = m.ln 0 := by rw [k4.g _ (by decide), k3.g _ (by decide), k2.g _ (by decide), g14]
  have h15 : m4.g .x5 = m.ln 1 := by rw [k4.g _ (by decide), k3.g _ (by decide), k2.g _ (by decide), g15]
  have k5 := kv_setV m4 .v30 (setLane (m4.v .v30) 64 0 (m4.g .x4))
  refine T.cons (VG.Proof.Fe58.AArch64.ins_ex (by decide)) (T.cons (VG.Proof.Fe58.AArch64.ins_ex (by decide)) (T.nil ?_))
  have l0 : (m4.setV .v30 (setLane (m4.v .v30) 64 0 (m4.g .x4))).ln 0 = m.ln 0 := (ln_set _ (by decide) (by decide) _).trans h14
  generalize m4.setV .v30 (setLane (m4.v .v30) 64 0 (m4.g .x4)) = m5 at *
  have k6 := kv_setV m5 .v30 (setLane (m5.v .v30) 64 1 (m5.g .x5))
  have l1 : (m5.setV .v30 (setLane (m5.v .v30) 64 1 (m5.g .x5))).ln 0 = m.ln 0 ∧ (m5.setV .v30 (setLane (m5.v .v30) 64 1 (m5.g .x5))).ln 1 = m.ln 1 :=
    ⟨(ln_set _ (by decide) (by decide) _).trans l0, (ln_set _ (by decide) (by decide) _).trans ((k5.g _ (by decide)).trans h15)⟩
  generalize m5.setV .v30 (setLane (m5.v .v30) 64 1 (m5.g .x5)) = m6 at *
  have w6 (i : Nat) : m6.w i = m4.w i := (k6.w i id).trans (k5.w i id)
  have fr : Kv stepR lpV pkW m m6 := by
    have f1 := (k1.trans k2 (by decide) (by decide) fun j hj => hj.imp (fun h => ⟨by omega, h.2⟩) id).trans k3 (by decide) (by decide) fun j hj => .inl ⟨hj.1, by omega⟩
    exact ((f1.trans (k4.kv []) (by decide) (by simp) fun j hj => .inl ⟨by omega, by omega⟩).trans k5 (by simp) (by decide) fun _ h => absurd h id).trans k6 (by simp) (by decide) fun _ h => absurd h id
  have t10 : sl m6 10 = sl m (32 + 2 * OddWin.ix e) := (sl6 _ (by decide)).trans ((wv_congr fun i h1 h2 => (w6 i).trans (k4.w i (by omega))).trans s10)
  have t11 : sl m6 11 = if 16 ≤ e then sl m (33 + 2 * OddWin.ix e) else p - sl m (33 + 2 * OddWin.ix e) := by
    rw [sl6 _ (by decide), wv_congr fun i _ _ => w6 i, a4]
    by_cases h : 16 ≤ e
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (by decide)]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_left (by decide)]
  have w36 (i : Nat) (h : 72 ≤ i ∧ i < 78 ∨ i = 96) : m6.w i = m2.w i := (w6 i).trans ((k4.w i (by omega)).trans (k3.w i (by omega)))
  refine ⟨l1.1, l1.2, fun n hn h8 => ?_, by rw [hE]; exact ev_w t10, ?_, ?_, fr⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · rw [t10]; exact hB _ (mem_tVW.mpr (by omega)) (by omega)
    · rw [t11]; split <;> omega
  · rw [hE]
    show Fin.ofNat C.p (sl m6 11) = _
    rw [t11]
    split
    · rfl
    · exact neg_ev H l11
  · rw [← q2]
    refine congrArg (· + _) ?_
    unfold sv
    rw [wv_congr fun i h1 h2 => w36 i (.inl ⟨h1, h2⟩), w36 96 (.inr rfl)]

omit H in
/-- A digit's window, on top of the scalar's bits that are left. -/
theorem win_bits {x j : Nat} (hj : 1 ≤ j) (hj' : j ≤ 77) :
    x * 2 ^ 62 * 32 ^ (77 - j) % 2 ^ 448 / 2 ^ 443 = x / 2 / 32 ^ (j - 1) % 32 ∧
      x * 2 ^ 62 * 32 ^ (77 - j) % 2 ^ 448 * 32 % 2 ^ 448 = x * 2 ^ 62 * 32 ^ (77 - (j - 1)) % 2 ^ 448 := by
  have p32 (n : Nat) : (32 : Nat) ^ n = 2 ^ (5 * n) := (Nat.pow_mul 2 5 n).symm
  constructor
  · have hA : 0 < 2 ^ 62 * 32 ^ (77 - j) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    have e1 : 2 ^ 443 = 2 ^ 62 * 32 ^ (77 - j) * (2 * 32 ^ (j - 1)) := by
      rw [p32, p32, ← Nat.pow_succ', ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have e : 2 ^ 448 = 2 ^ 62 * 32 ^ (77 - j) * (2 * 32 ^ (j - 1) * 32) :=
      (by decide : (2 : Nat) ^ 448 = 2 ^ 443 * 32).trans (by rw [e1, Nat.mul_assoc (2 ^ 62 * 32 ^ (77 - j)) (2 * 32 ^ (j - 1)) 32])
    rw [e, e1, Nat.mul_assoc x, Nat.mul_comm x, Nat.mul_mod_mul_left, Nat.mul_div_mul_left _ _ hA, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul]
  · rw [Nat.mod_mul_mod, Nat.mul_assoc _ (32 ^ _), ← Nat.pow_succ]; congr 3; omega

/-- With `j` digits left of `K = n + e`. -/
structure LInv (b : Addr) (P : Point C) (K : Nat) (V : Prop) (m₀ : M) (j : Nat) (m : M) : Prop where
  x0 : m.g .x0 = b
  t : TbW 15 P m
  ln0 : m.ln 0 = BitVec.ofNat 64 j
  ln1 : m.ln 1 = m₀.ln 1
  bd : Bd [0, 1, 2] m
  le : j ≤ 77
  a : V → InvJ C (ev C.p m 0) (ev C.p m 1) (ev C.p m 2) (mul (OddWin.oS 78 K j) P)
  d : V → sv m = K * 2 ^ 62 * 32 ^ (77 - j) % 2 ^ 448
  fr : Kv stepR lpV lpW m₀ m

omit H in
theorem TbW.w {w : Nat} {P : Point C} {m m' : M} (t : TbW w P m) (h : ∀ i, 102 ≤ i → m'.w i = m.w i) : TbW w P m' := by
  have e (n : Nat) (h1 : 17 ≤ n) : sl m' n = sl m n := sl_w (by omega) fun i h2 h3 => h i (by omega)
  refine ⟨t.bd.w fun n hn _ => e n (by have := mem_tVW.mp hn; omega), fun i hi => ?_⟩
  rw [ev_w (e _ (by omega)), ev_w (e _ (by omega))]; exact t.e i hi

omit H in
theorem Tb.w {P : Point C} {m m' : M} (t : Tb P m) (h : ∀ i, 78 ≤ i → m'.w i = m.w i) : Tb P m' := TbW.w t fun i hi => h i (by omega)

theorem dblP {P : Point C} (hP : onCurve C P = true) {m : M} (h0 : m.g .x0 = b) (hB : Bd [0, 1, 2] m) {V : Prop} {k : Nat}
    (h : V → InvJ C (ev C.p m 0) (ev C.p m 1) (ev C.p m 2) (mul k P)) :
    T b dbl1 m fun m' => Bd [0, 1, 2] m' ∧ (V → InvJ C (ev C.p m' 0) (ev C.p m' 1) (ev C.p m' 2) (mul (2 * k) P)) ∧ Kv stepR [.v31] (blw 60) m m' :=
  T.mono (dbl1_ok H.p (half_ok H) h0 hB (by decide)) fun m' ⟨b1, e1, k1⟩ => ⟨fun n hn => b1 n ((by decide : ∀ n ∈ [0, 1, 2], n ∈ dblV [0, 1, 2]) n hn), fun hv => by
    rw [e1 0 (by decide), e1 1 (by decide), e1 2 (by decide)]
    have := dblS_pt H.law H.am3 (half_ok H) (H.law.onCurve_mul hP _) (h hv)
    rwa [H.law.add_mul_mul hP, ← Nat.two_mul] at this, (Kv.refl stepR [.v31] (blw 60) m).trans k1 (fun _ h => h) (fun _ h => h) (wrSs_blw (n := 10) (by decide))⟩

theorem lbody_ok {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity) {e : Nat} {V : Prop} (he : V → e % 2 = 0 ∧ 1 ≤ e ∧ e < C.n) {m₀ m : M} {j : Nat}
    (I : LInv b P (C.n + e) V m₀ (j + 1) m) : T b body m fun m' => LInv b P (C.n + e) V m₀ j m' ∧ (m'.g .x16 = 0 ↔ j = 0) := by
  have hj := I.le
  refine T.seq (T.mono (entry_ok H I.x0 I.t.bd) fun m1 q => ?_)
  have s1 (n : Nat) (h : n < 8) : sl m1 n = sl m n := sl_w (by omega) fun i h1 h2 => q.fr.w i (by omega)
  have x1 := (q.fr.g .x0 (by decide)).trans I.x0
  have b1 : Bd [0, 1, 2] m1 := I.bd.w fun n hn _ => s1 n ((by decide : ∀ n ∈ [0, 1, 2], n < 8) n hn)
  have a1 : V → InvJ C (ev C.p m1 0) (ev C.p m1 1) (ev C.p m1 2) (mul (OddWin.oS 78 (C.n + e) (j + 1)) P) := fun hv => by
    rw [ev_w (s1 0 (by decide)), ev_w (s1 1 (by decide)), ev_w (s1 2 (by decide))]; exact I.a hv
  refine T.seq (T.mono (dblP H hP x1 b1 a1) fun m2 ⟨b2, a2, k2⟩ => ?_)
  refine T.seq (T.mono (dblP H hP ((k2.g _ (by decide)).trans x1) b2 a2) fun m3 ⟨b3, a3, k3⟩ => ?_)
  have k3 := k2.trans k3 (fun _ h => h) (fun _ h => h) fun _ h => h
  refine T.seq (T.mono (dblP H hP ((k3.g _ (by decide)).trans x1) b3 a3) fun m4 ⟨b4, a4, k4⟩ => ?_)
  have k4 := k3.trans k4 (fun _ h => h) (fun _ h => h) fun _ h => h
  refine T.seq (T.mono (dblP H hP ((k4.g _ (by decide)).trans x1) b4 a4) fun m4' ⟨b4', a4', k4'⟩ => ?_)
  have k4 := k4.trans k4' (fun _ h => h) (fun _ h => h) fun _ h => h
  refine T.seq (T.mono (dblP H hP ((k4.g _ (by decide)).trans x1) b4' a4') fun m5 ⟨b5, a5, k5⟩ => ?_)
  have kd := k4.trans k5 (fun _ h => h) (fun _ h => h) fun _ h => h
  have s5 (n : Nat) (h : 10 ≤ n) : sl m5 n = sl m1 n := sl_w (by omega) fun i h1 h2 => kd.w i (by simp only [blw]; omega)
  have B5 : Bd [0, 1, 2, 10, 11] m5 := fun n hn h8 => by
    by_cases h : n < 10
    · exact b5 n (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hn ⊢; omega) h8
    · rw [s5 n (by omega)]; exact q.bd n (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hn ⊢; omega) h8
  refine T.seq (T.mono (steps_fe H (maddS 10 11) ((kd.g _ (by decide)).trans x1) B5 (by decide)) fun m6 ⟨b6, e6, k6⟩ => ?_)
  have k6 : Kp stepR (blw 60) m5 m6 := k6.mono (fun _ h => h) (wrSs_blw (n := 10) (by decide))
  have l5 : m6.v .v30 = m1.v .v30 := by rw [k6.v]; exact kd.v _ (by decide)
  refine T.mono (VG.Proof.Fe58.AArch64.next_ok m6 (k := j) ?_ (by omega)) fun m7 ⟨n0, n1, n2, k7⟩ => ⟨?_, n2⟩
  · exact (congrArg (BitVec.extractLsb' (64 * 0) 64) l5).trans (q.ln0.trans I.ln0)
  have w7 (i : Nat) (h : 60 ≤ i) : m7.w i = m1.w i := by rw [k7.w i id, k6.w i (by simp only [blw]; omega), kd.w i (by simp only [blw]; omega)]
  have e7 (n : Nat) (h : n ∈ [0, 1, 2]) : ev C.p m7 n = evs (hf C) (ev C.p m5) (maddS 10 11) n :=
    (ev_w (sl_w ((by decide : ∀ n ∈ [0, 1, 2], n ≠ 8) n h) fun i _ _ => k7.w i id)).trans (e6 n ((by decide : ∀ n ∈ [0, 1, 2], n ∈ outV [0, 1, 2, 10, 11] (maddS 10 11)) n h))
  have fr : Kv stepR lpV lpW m m7 := by
    have f1 := ((Kv.refl stepR lpV lpW m).trans q.fr (fun _ h => h) (fun _ h => h) fun _ h => h.imp And.right id).trans kd (fun _ h => h) (by decide)
      fun j hj => .inl (Nat.lt_trans hj (by decide))
    exact (f1.trans (k6.kv []) (fun _ h => h) (by simp) fun j hj => .inl (Nat.lt_trans hj (by decide))).trans k7 (by decide) (by decide) fun _ h => absurd h id
  have hq : sv m1 = sv m * 32 % 2 ^ 448 := by
    have := sv_lt m1
    have := q.k
    omega
  have sv7 : sv m7 = sv m1 := by
    unfold sv
    rw [wv_congr fun i h1 h2 => w7 i (by omega), w7 96 (by omega)]
  refine ⟨(fr.g _ (by decide)).trans I.x0, I.t.w fun i hi => fr.w i (by simp only [lpW]; omega), n0,
    n1.trans ((congrArg (BitVec.extractLsb' (64 * 1) 64) l5).trans (q.ln1.trans I.ln1)), fun n hn h8 => ?_, by omega, fun hv => ?_, fun hv => ?_, I.fr.trans fr (fun _ h => h) (fun _ h => h) fun _ h => h⟩
  · rw [sl_w h8 fun i _ _ => k7.w i id]; exact b6 n ((by decide : ∀ n ∈ [0, 1, 2], n ∈ outV [0, 1, 2, 10, 11] (maddS 10 11)) n hn) h8
  · obtain ⟨he0, he1, he2⟩ := he hv
    have hn2 := H.n2
    have hk : (C.n + e) % 2 = 1 := by omega
    have w := win_bits (x := C.n + e) (j := j + 1) (by omega) hj
    have hoe : sv m / 2 ^ 443 = OddWin.oe 78 (C.n + e) j := by rw [I.d hv, w.1, OddWin.oe_bits hk (by omega)]; rfl
    have px := q.x
    have py := q.y
    rw [hoe] at px py
    have hix : OddWin.ix (OddWin.oe 78 (C.n + e) j) < 16 := by have := OddWin.oe_lt 78 (C.n + e) j; unfold OddWin.ix; split <;> omega
    have hE := I.t.e _ hix
    rw [← px] at hE
    have hE := OddWin.ent_pt py hE
    rw [← ev_w (s5 10 (by decide)), ← ev_w (s5 11 (by decide))] at hE
    obtain ⟨q0, q1⟩ := noexc H.law H.ord hP hP0 H.n3 H.n1 he0 he1 he2 (J := 78) (j := j) (by omega)
    have a5 := a5 hv
    rw [show 2 * (2 * (2 * (2 * (2 * OddWin.oS 78 (C.n + e) (j + 1))))) = 32 * OddWin.oS 78 (C.n + e) (j + 1) by omega] at a5
    have := a5.maddE H.law H.am3 (H.law.onCurve_mul hP _) (OddWin.onCurve_oddPt H.law hP 78 _ j) q0 q1 hE
    rw [← maddS_ev (h := hf C), OddWin.win_add H.law hP hk (by omega)] at this
    rw [e7 0 (by decide), e7 1 (by decide), e7 2 (by decide)]
    exact this
  · rw [sv7, hq, I.d hv]
    exact (win_bits (j := j + 1) (by omega) hj).2

/-- What the multiplication leaves: the result's `X`, and its `Z²`. -/
structure Mul (P : Point C) (K : Nat) (m m' : M) : Prop where
  ln1 : m'.ln 1 = m.ln 1
  r : ∃ X Y Z, ev C.p m' 0 = X ∧ ev C.p m' 1 = Z * Z ∧ sl m' 0 ≤ p ∧ sl m' 1 < p ∧ (1 ≤ K → K < C.n → InvJ C X Y Z (mul (C.n + evK C.n K) P))
  fr : Kv stepR lpV lpW m m'

theorem mult_ok {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity) {m : M} (h0 : m.g .x0 = b) (t : TbW 15 P m) (pt : Pt P m) (hn : sl m 11 = C.n) :
    T b mult m (Mul P (sl m 10) m) := by
  refine T.seq (T.mono (digits_ok h0) fun m1 ⟨q1, k1⟩ => ?_)
  rw [← sl6 m (n := 11) (by decide), ← sl6 m (n := 10) (by decide), hn] at q1
  generalize sl m 10 = K at *
  have x1 := (k1.g .x0 (by decide)).trans h0
  have s1 (n : Nat) (h : 13 ≤ n) (h' : n < 16) : sl m1 n = sl m n := sl_w (by omega) fun i h1 h2 => k1.w i (by omega)
  have pt1 : Pt P m1 := ⟨pt.bd.w fun n hn _ => s1 n ((by decide : ∀ n ∈ [13, 14, 15], 13 ≤ n) n hn) ((by decide : ∀ n ∈ [13, 14, 15], n < 16) n hn),
    by rw [ev_w (s1 13 (by decide) (by decide))]; exact pt.nz, by
    rw [ev_w (s1 13 (by decide) (by decide)), ev_w (s1 14 (by decide) (by decide)), ev_w (s1 15 (by decide) (by decide))]; exact pt.e⟩
  refine T.seq (T.mono (start_ok H x1 pt1) fun m2 ⟨b2, j2, _, _, k2⟩ => ?_)
  refine T.seq (T.mono (VG.Proof.Fe58.AArch64.cnt_ok m2 (n := 77) (by decide)) fun m3 ⟨n0, n1, k3⟩ => ?_)
  have f3 : Kv stepR lpV lpW m m3 := by
    have f1 := ((Kv.refl stepR lpV lpW m).trans (k1.kv []) (by decide) (by simp) fun j hj => hj.imp And.right id).trans (k2.kv []) (fun _ h => h) (by simp)
      fun j hj => .inl (Nat.lt_trans hj (by decide))
    exact f1.trans k3 (by decide) (by decide) fun _ h => absurd h id
  have s3 (n : Nat) (h : n ≠ 8) : sl m3 n = sl m2 n := sl_w h fun i _ _ => k3.w i id
  have sv3 : sv m3 = sv m1 := by
    unfold sv
    rw [wv_congr fun i h1 h2 => (k3.w i id).trans (k2.w i (by simp only [blw]; omega)), (k3.w 96 id).trans (k2.w 96 (by simp only [blw]; omega))]
  have I0 : LInv b P (C.n + evK C.n K) (1 ≤ K ∧ K < C.n) m (76 + 1) m3 := by
    refine ⟨(f3.g _ (by decide)).trans h0, t.w fun i hi => f3.w i (by simp only [lpW]; omega), n0, n1.trans ?_, fun n hn h8 => ?_, by decide, fun hv => ?_, fun hv => ?_, f3⟩
    · exact congrArg (BitVec.extractLsb' (64 * 1) 64) ((congrFun k2.v _).trans (congrFun k1.v _))
    · rw [s3 n h8]; exact b2 n ((by decide : ∀ n ∈ [0, 1, 2], n ∈ [0, 1, 2, 13, 14]) n hn) h8
    · obtain ⟨e0, e1, e2⟩ := evK_ok H.n2 hv.1 hv.2
      have hn2 := H.n2
      have hn4 := H.n4
      rw [show (76 + 1 : Nat) = 78 - 1 from rfl, (OddWin.oe_top (J := 78) (by omega) (by decide) (by rw [show (32 : Nat) ^ (78 - 1) = 2 ^ 385 by decide]; omega)).2, mul_one_pt,
        ev_w (s3 0 (by decide)), ev_w (s3 1 (by decide)), ev_w (s3 2 (by decide))]
      exact j2
    · rw [sv3, q1 (Nat.le_of_lt hv.2)]
      have := (evK_ok H.n2 hv.1 hv.2).2.2
      have hn4 := H.n4
      show 2 ^ 62 * (C.n + evK C.n K) = (C.n + evK C.n K) * 2 ^ 62 * 32 ^ (77 - (76 + 1)) % 2 ^ 448
      rw [show 77 - (76 + 1) = 0 from rfl, Nat.pow_zero, Nat.mul_one]
      exact ((Nat.mod_eq_of_lt (by omega)).trans (Nat.mul_comm _ _)).symm
  refine T.seq (T.mono (T.loop (LInv b P (C.n + evK C.n K) (1 ≤ K ∧ K < C.n) m) (fun i m' I => lbody_ok H hP hP0 (fun hv => evK_ok H.n2 hv.1 hv.2) I) (fun _ h => h) I0) fun m6 I => ?_)
  refine T.mono (one_step H (s := ⟨.sqr, 1, 2, 0⟩) (V := [0, 1, 2]) I.x0 I.bd (by decide) (.inr rfl)) fun m7 ⟨l7, e7, k7⟩ => ?_
  have k7 : Kp stepR (fun i => 6 ≤ i ∧ i < 12) m6 m7 := k7
  have s7 : sl m7 0 = sl m6 0 := sl_w (by decide) fun i h1 h2 => k7.w i (by omega)
  refine ⟨(congrArg (BitVec.extractLsb' (64 * 1) 64) (congrFun k7.v _)).trans I.ln1, ⟨_, ev C.p m6 1, ev C.p m6 2, ev_w s7, e7, by rw [s7]; exact I.bd 0 (by simp) (by decide), l7, fun h1 h2 => ?_⟩,
    I.fr.trans (k7.kv []) (fun _ h => h) (by simp) fun j hj => .inl (by omega)⟩
  have r := I.a ⟨h1, h2⟩
  have hn2 := H.n2
  have := (evK_ok H.n2 h1 h2).1
  rwa [OddWin.oS_zero (by omega) (by decide)] at r

end

end VG.Proof.P384.AArch64
