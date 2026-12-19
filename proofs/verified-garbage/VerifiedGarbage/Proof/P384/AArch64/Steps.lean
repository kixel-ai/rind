module

public import VerifiedGarbage.Impl.P384.AArch64.Field
public import VerifiedGarbage.Proof.Mont.AArch64.P384Field.Product
public import VerifiedGarbage.Proof.Mont.AArch64.P384Field.Reduce
public import VerifiedGarbage.Proof.Fe58.AArch64.Model
public import VerifiedGarbage.Impl.Scrub.AArch64.Writes
import VerifiedGarbage.Proof.Mont.AArch64.Csub
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved

/-!
# P-384's field on AArch64, not in Montgomery's form, and steps of its operations
-/

-- separate module: the field code's proofs, which a change to the multiplication's does not rebuild

@[expose] public section

set_option exponentiation.threshold 1024

namespace VG.Proof.P384.AArch64

open VG VG.AArch64 VG.Impl.P384.AArch64 VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Mont.AArch64.P384Field
open VG.Impl.Mont.AArch64.P384Field (adds subs shl rows square bs tl th)
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono read_x)

/-! ## Reduction -/

/-- The registers that the field's code changes. -/
abbrev fR : List Reg := [.x1, .x2, .x3, .x4, .x5, .x6, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x20, .x21, .x22, .x23, .x24, .x25]

theorem kt {W : List Reg} {s t u : State} (h : Keeps fR s t) (k : Keeps W t u) (hW : ∀ r ∈ W, r ∈ fR := by decide) : Keeps fR s u :=
  h.trans (k.mono hW)

theorem th_lt (s : State) : regsVal s th < 2 ^ 384 := regsVal_lt s th
theorem tl_lt (s : State) : regsVal s tl < 2 ^ 384 := regsVal_lt s tl

theorem rlt (k : Nat) (s : State) (rs : List Reg) (h : 64 * rs.length = k := by decide) : regsVal s rs < 2 ^ k := h ▸ regsVal_lt s rs

/-- A sum of numbers in registers. -/
theorem adn (k : Nat) (ds ns ms : List Reg) {s : State} (h : ds ≠ [] ∧ ns.length = ds.length ∧ ms.length = ds.length ∧ ChainOk ds ns ms ∧ 64 * ds.length = k := by decide) :
    WP isa (.block (adds true ds ns ms)) s fun t => regsVal t ds + 2 ^ k * t.c.toNat = regsVal s ns + regsVal s ms ∧ Keeps ds s t := by
  obtain ⟨h1, h2, h3, h4, rfl⟩ := h
  exact adds_ok true ds ns ms (.inr h1) h2 h3 h4

/-- A difference. -/
theorem sbn (k : Nat) (ds ns ms : List Reg) {s : State} (h : ds ≠ [] ∧ ns.length = ds.length ∧ ms.length = ds.length ∧ ChainOk ds ns ms ∧ 64 * ds.length = k := by decide) :
    WP isa (.block (subs true ds ns ms)) s fun t => regsVal t ds + regsVal s ms = regsVal s ns + 2 ^ k * (!t.c).toNat ∧ Keeps ds s t := by
  obtain ⟨h1, h2, h3, h4, rfl⟩ := h
  exact subs_ok true ds ns ms (.inr h1) h2 h3 h4

theorem adcz_ok {s : State} (z : s.gpr .x7 = 0) {d u : Reg} (hu : (s.gpr u).toNat ≤ 1) :
    WP isa (.block [.adc .x d u .x7]) s fun t => (t.gpr d).toNat = (s.gpr u).toNat + s.c.toNat ∧ Keeps [d] s t := by
  refine WP.mono (adc_ok s d u .x7) fun t ⟨e, k, _⟩ => ⟨?_, k⟩
  have hc := Bool.toNat_le s.c
  rw [z] at e
  simp only [show (0 : BitVec 64).toNat = 0 from rfl] at e
  omega_using [e, hc, hu]

theorem fold_arith {D₀ D₁ L H u q M c₂ a R b c₄ d N c₆ V e : Nat} (hH : H < 2 ^ 384) (hL : L < 2 ^ 384) (hu : u ≤ 1)
    (h1 : D₀ + 2 ^ 64 * D₁ = 2 ^ 32 * (H + 2 ^ 384 * u)) (h2 : q + 2 ^ 64 * M + 2 ^ 384 * c₂ = L + H) (h3 : a = u + c₂)
    (h4 : R + 2 ^ 320 * b + 2 ^ 384 * c₄ = D₁ + H) (h5 : d = u + c₄)
    (h6 : N + 2 ^ 512 * c₆ = M + 2 ^ 320 * a + 2 ^ 384 * b + 2 ^ 448 * d + (D₀ + 2 ^ 64 * R))
    (h7 : V + (D₀ + 2 ^ 64 * D₁) = q + 2 ^ 64 * N + 2 ^ 576 * e) (hV : V < 2 ^ 576) (hq : q < 2 ^ 64) :
    V + 2 ^ 32 * (H + 2 ^ 384 * u) = L + (1 + 2 ^ 96 + 2 ^ 128) * (H + 2 ^ 384 * u) := by
  omega

theorem fold_ok {s : State} (z : s.gpr .x7 = 0) {u : Reg} (hu : u = .x7 ∨ u = .x20) (hl : (s.gpr u).toNat ≤ 1) :
    WP isa (.block (fold u)) s fun t =>
      regsVal t vs + 2 ^ 32 * regsVal s (th ++ [u]) = regsVal s tl + (1 + 2 ^ 96 + 2 ^ 128) * regsVal s (th ++ [u]) ∧ Keeps fR s t := by
  have hH := th_lt s
  have hL := tl_lt s
  have eH : regsVal s (th ++ [u]) = regsVal s th + 2 ^ 384 * (s.gpr u).toNat := by rw [regsVal_append, regsVal_single]; rfl
  simp only [fold, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (shl_ok (k := 32) (d := .x1) (ds := [.x2, .x8, .x9, .x10, .x16, .x24]) (r := .x14) (ss := [.x15, .x21, .x4, .x5, .x6, u]) (s := s)
    (by decide) (by decide) (by rcases hu with rfl | rfl <;> decide) (.inl rfl) ?_) fun s1 ⟨e1, k1⟩ => ?_
  · rw [show ([.x14, .x15, .x21, .x4, .x5, .x6, u] : List Reg) = th ++ [u] from rfl, eH]
    show _ < 2 ^ 448
    omega_using [hH, hl]
  have e1 : regsVal s1 ds = 2 ^ 32 * regsVal s (th ++ [u]) := e1
  rw [eH] at e1
  have u1 : s1.gpr u = s.gpr u := k1.gpr u (by rcases hu with rfl | rfl <;> decide)
  rw [WP.block_append_iff]
  refine WP.mono (adn 384 tl tl th) fun s2 ⟨e2, k2⟩ => ?_
  have u2 : s2.gpr u = s.gpr u := (k2.gpr u (by rcases hu with rfl | rfl <;> decide)).trans u1
  have K1 : Keeps fR s s1 := k1.mono (by decide)
  have K2 := kt K1 k2
  rw [WP.block_append_iff]
  refine WP.mono (adcz_ok ((K2.gpr _ (by decide)).trans z) (by rw [u2]; exact hl)) fun s3 ⟨e3, k3⟩ => ?_
  have K3 := kt K2 k3
  have u3 : s3.gpr u = s.gpr u := (k3.gpr u (by rcases hu with rfl | rfl <;> decide)).trans u2
  rw [WP.block_append_iff]
  refine WP.mono (adn 384 th [.x2, .x8, .x9, .x10, .x16, .x24] th) fun s4 ⟨e4, k4⟩ => ?_
  have K4 := kt K3 k4
  have u4 : s4.gpr u = s.gpr u := (k4.gpr u (by rcases hu with rfl | rfl <;> decide)).trans u3
  rw [WP.block_append_iff]
  refine WP.mono (adcz_ok ((K4.gpr _ (by decide)).trans z) (by rw [u4]; exact hl)) fun s5 ⟨e5, k5⟩ => ?_
  have K5 := kt K4 k5
  rw [WP.block_append_iff]
  refine WP.mono (adn 512 [.x22, .x23, .x11, .x12, .x13, .x25, .x6, .x3] _ [.x1, .x14, .x15, .x21, .x4, .x5, .x7, .x7]) fun s6 ⟨e6, k6⟩ => ?_
  have K6 := kt K5 k6
  refine WP.mono (sbn 576 vs vs (ds ++ [.x7, .x7])) fun t ⟨e7, k7⟩ => ?_
  refine ⟨?_, kt K6 k7⟩
  have z5 := (K5.gpr .x7 (by decide)).trans z
  have z6 := (K6.gpr .x7 (by decide)).trans z
  have z0 : (0 : BitVec 64).toNat = 0 := rfl
  rw [regsVal_keep k1 (by decide), regsVal_keep k1 (by decide)] at e2
  have a1 : regsVal s3 th = regsVal s th := by rw [regsVal_keep k3 (by decide), regsVal_keep k2 (by decide), regsVal_keep k1 (by decide)]
  have a2 : regsVal s3 [.x2, .x8, .x9, .x10, .x16, .x24] = regsVal s1 [.x2, .x8, .x9, .x10, .x16, .x24] := by
    rw [regsVal_keep k3 (by decide), regsVal_keep k2 (by decide)]
  rw [a1, a2] at e4
  have b1 : s5.gpr .x1 = s1.gpr .x1 := (k5.gpr _ (by decide)).trans ((k4.gpr _ (by decide)).trans ((k3.gpr _ (by decide)).trans (k2.gpr _ (by decide))))
  have b2 : regsVal s5 [.x22, .x23, .x11, .x12, .x13] = regsVal s2 [.x22, .x23, .x11, .x12, .x13] := by
    rw [regsVal_keep k5 (by decide), regsVal_keep k4 (by decide), regsVal_keep k3 (by decide)]
  have b3 : s5.gpr .x25 = s3.gpr .x25 := (k5.gpr _ (by decide)).trans (k4.gpr _ (by decide))
  have b4 : regsVal s5 th = regsVal s4 th := regsVal_keep k5 (by decide)
  have b5 : s6.gpr .x17 = s2.gpr .x17 := (k6.gpr _ (by decide)).trans ((k5.gpr _ (by decide)).trans ((k4.gpr _ (by decide)).trans (k3.gpr _ (by decide))))
  have b6 : regsVal s6 ds = regsVal s1 ds := by
    rw [regsVal_keep k6 (by decide), regsVal_keep k5 (by decide), regsVal_keep k4 (by decide), regsVal_keep k3 (by decide), regsVal_keep k2 (by decide)]
  have b8 : regsVal s6 (ds ++ [.x7, .x7]) = regsVal s1 ds := by
    rw [regsVal_append, b6]; simp only [regsVal, z6, z0]; rfl
  rw [b8] at e7
  have d1 : regsVal s1 ds = (s1.gpr .x1).toNat + 2 ^ 64 * regsVal s1 [.x2, .x8, .x9, .x10, .x16, .x24] := rfl
  have d2 : regsVal s2 tl = (s2.gpr .x17).toNat + 2 ^ 64 * regsVal s2 [.x22, .x23, .x11, .x12, .x13] := rfl
  have d4 : regsVal s4 th = regsVal s4 [.x14, .x15, .x21, .x4, .x5] + 2 ^ 320 * (s4.gpr .x6).toNat := by simp only [regsVal]; omega_using []
  have d5 : regsVal s5 [.x22, .x23, .x11, .x12, .x13, .x25, .x6, .x3] =
      regsVal s2 [.x22, .x23, .x11, .x12, .x13] + 2 ^ 320 * (s3.gpr .x25).toNat + 2 ^ 384 * (s4.gpr .x6).toNat + 2 ^ 448 * (s5.gpr .x3).toNat := by
    rw [← b2, ← b3, ← k5.gpr .x6 (by decide)]; simp only [regsVal]; omega_using []
  have d5' : regsVal s5 [.x1, .x14, .x15, .x21, .x4, .x5, .x7, .x7] = (s1.gpr .x1).toNat + 2 ^ 64 * regsVal s4 [.x14, .x15, .x21, .x4, .x5] := by
    rw [← b1, ← regsVal_keep k5 (by decide)]; simp only [regsVal, z5, z0]
  have d6 : regsVal s6 vs = (s2.gpr .x17).toNat + 2 ^ 64 * regsVal s6 [.x22, .x23, .x11, .x12, .x13, .x25, .x6, .x3] := by rw [← b5]; rfl
  rw [d5, d5'] at e6
  rw [d6, d1] at e7
  rw [d1] at e1
  rw [d2] at e2
  rw [d4] at e4
  rw [u2] at e3
  rw [u4] at e5
  rw [eH]
  exact fold_arith hH hL hl e1 e2 e3 e4 e5 e6 e7 (rlt 576 t vs) (s2.gpr .x17).isLt

/-- The words that the first reduction leaves above the low six. -/
abbrev top3 : List Reg := [.x25, .x6, .x3]

theorem fold3_arith {T₀ T₁ T₂ A₀ A₁ A₂ r c e W b L V d : Nat} (h0 : A₀ + 2 ^ 64 * (A₁ + 2 ^ 64 * A₂) = 2 ^ 32 * (T₀ + 2 ^ 64 * (T₁ + 2 ^ 64 * T₂)))
    (h1 : r + 2 ^ 256 * c = (T₁ + 2 ^ 64 * (T₀ + 2 ^ 64 * (T₁ + 2 ^ 64 * T₂))) + (A₀ + 2 ^ 64 * (A₁ + 2 ^ 64 * A₂)))
    (h2 : e = (2 ^ 64 + A₂ - T₂) % 2 ^ 64) (h3 : W + (A₀ + 2 ^ 64 * (A₁ + 2 ^ 64 * e)) = T₀ + 2 ^ 64 * r + 2 ^ 320 * b)
    (h4 : V + 2 ^ 384 * d = L + W) (t0 : T₀ < 2 ^ 64) (t1 : T₁ < 2 ^ 64) (t2 : T₂ < 2 ^ 16) (a0 : A₀ < 2 ^ 64) (a1 : A₁ < 2 ^ 64) (a2 : A₂ < 2 ^ 64) (hW : W < 2 ^ 320) :
    V + 2 ^ 384 * d + 2 ^ 32 * (T₀ + 2 ^ 64 * (T₁ + 2 ^ 64 * T₂)) = L + (1 + 2 ^ 96 + 2 ^ 128) * (T₀ + 2 ^ 64 * (T₁ + 2 ^ 64 * T₂)) := by
  obtain h5 : e + T₂ = A₂ := by omega
  omega

theorem fold3_ok {s : State} (z : s.gpr .x7 = 0) (hT : (s.gpr .x3).toNat < 2 ^ 16) :
    WP isa (.block fold3) s fun t =>
      regsVal t tl + 2 ^ 384 * (t.gpr .x6).toNat + 2 ^ 32 * regsVal s top3 = regsVal s tl + (1 + 2 ^ 96 + 2 ^ 128) * regsVal s top3 ∧ Keeps fR s t := by
  have z0 : (0 : BitVec 64).toNat = 0 := rfl
  have t3 (s : State) (a b c : Reg) : regsVal s [a, b, c] = (s.gpr a).toNat + 2 ^ 64 * ((s.gpr b).toNat + 2 ^ 64 * (s.gpr c).toNat) := rfl
  simp only [fold3, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (shl_ok (k := 32) (d := .x1) (ds := [.x2, .x8]) (r := .x25) (ss := [.x6, .x3]) (s := s) (by decide) (by decide) (by decide) (.inl rfl) ?_) fun s1 ⟨e1, k1⟩ => ?_
  · have h1 := (s.gpr .x25).isLt
    have h2 := (s.gpr .x6).isLt
    rw [t3]
    show _ < 2 ^ 192
    omega_using [h1, h2, hT]
  have K1 : Keeps fR s s1 := k1.mono (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (adn 256 [.x9, .x10, .x16, .x24] [.x6, .x25, .x6, .x3] [.x1, .x2, .x8, .x7]) fun s2 ⟨e2, k2⟩ => ?_
  have K2 := kt K1 k2
  rw [WP.block_append_iff]
  refine WP.mono (subz_ok s2 .x8 .x8 .x3) fun s3 ⟨e3, k3⟩ => ?_
  have K3 := kt K2 k3
  rw [WP.block_append_iff]
  refine WP.mono (sbn 320 [.x25, .x9, .x10, .x16, .x24] _ [.x1, .x2, .x8, .x7, .x7]) fun s4 ⟨e4, k4⟩ => ?_
  have K4 := kt K3 k4
  rw [WP.block_append_iff]
  refine WP.mono (adn 384 tl tl [.x25, .x9, .x10, .x16, .x24, .x7]) fun s5 ⟨e5, k5⟩ => ?_
  have K5 := kt K4 k5
  have z5 := (K5.gpr .x7 (by decide)).trans z
  refine WP.mono (adcz_ok z5 (by rw [z5]; decide)) fun t ⟨e6, k6⟩ => ?_
  refine ⟨?_, kt K5 k6⟩
  have z1 := (K1.gpr .x7 (by decide)).trans z
  have z3 := (K3.gpr .x7 (by decide)).trans z
  have z4 := (K4.gpr .x7 (by decide)).trans z
  rw [z5, z0, Nat.zero_add] at e6
  rw [t3, t3] at e1
  have a1 : regsVal s1 [.x1, .x2, .x8, .x7] = (s1.gpr .x1).toNat + 2 ^ 64 * ((s1.gpr .x2).toNat + 2 ^ 64 * (s1.gpr .x8).toNat) := by simp only [regsVal, z1, z0, Nat.mul_zero, Nat.add_zero]
  have a2 : regsVal s1 [.x6, .x25, .x6, .x3] = (s.gpr .x6).toNat + 2 ^ 64 * ((s.gpr .x25).toNat + 2 ^ 64 * ((s.gpr .x6).toNat + 2 ^ 64 * (s.gpr .x3).toNat)) := by
    rw [regsVal_keep k1 (by decide)]; rfl
  rw [a1, a2] at e2
  rw [k2.gpr .x8 (by decide), k2.gpr .x3 (by decide), k1.gpr .x3 (by decide)] at e3
  have a3 : regsVal s3 [.x1, .x2, .x8, .x7, .x7] = (s1.gpr .x1).toNat + 2 ^ 64 * ((s1.gpr .x2).toNat + 2 ^ 64 * (s3.gpr .x8).toNat) := by
    rw [← k2.gpr .x1 (by decide), ← k2.gpr .x2 (by decide), ← k3.gpr .x1 (by decide), ← k3.gpr .x2 (by decide)]; simp only [regsVal, z3, z0, Nat.mul_zero, Nat.add_zero]
  have a4 : regsVal s3 [.x25, .x9, .x10, .x16, .x24] = (s.gpr .x25).toNat + 2 ^ 64 * regsVal s2 [.x9, .x10, .x16, .x24] := by
    rw [← k1.gpr .x25 (by decide), ← k2.gpr .x25 (by decide), ← k3.gpr .x25 (by decide), ← regsVal_keep k3 (by decide)]; rfl
  rw [a3, a4] at e4
  have a5 : regsVal s4 tl = regsVal s tl := by
    rw [regsVal_keep k4 (by decide), regsVal_keep k3 (by decide), regsVal_keep k2 (by decide), regsVal_keep k1 (by decide)]
  have a6 : regsVal s4 [.x25, .x9, .x10, .x16, .x24, .x7] = regsVal s4 [.x25, .x9, .x10, .x16, .x24] := by simp only [regsVal, z4, z0]
  rw [a5, a6] at e5
  rw [e6, regsVal_keep k6 (by decide), t3]
  exact fold3_arith e1 e2 e3 e4 e5 (s.gpr .x25).isLt (s.gpr .x6).isLt hT (s1.gpr .x1).isLt (s1.gpr .x2).isLt (s1.gpr .x8).isLt (rlt 320 s4 _)

theorem fold1_arith {T f e w₀ w₁ b L V d : Nat} (ht : T < 2 ^ 16) (hf : f = T * 2 ^ 32 % 2 ^ 64) (he : e = (2 ^ 64 + f - T) % 2 ^ 64)
    (h0 : w₀ + e = 2 ^ 64 * b) (hw : w₀ < 2 ^ 64) (h1 : w₁ = (2 ^ 64 + f - b) % 2 ^ 64) (hs : V + 2 ^ 384 * d = L + (w₀ + 2 ^ 64 * (w₁ + 2 ^ 64 * T))) :
    V + 2 ^ 384 * d + 2 ^ 32 * T = L + (1 + 2 ^ 96 + 2 ^ 128) * T := by
  obtain rfl : f = T * 2 ^ 32 := by omega
  obtain h2 : e + T = T * 2 ^ 32 := by omega
  obtain h3 : w₁ + b = T * 2 ^ 32 := by omega
  clear hf he h1
  omega

/-- A small top word reduced. -/
theorem fold1_ok {s : State} (z : s.gpr .x7 = 0) (hT : (s.gpr .x6).toNat < 2 ^ 16) :
    WP isa (.block fold1) s fun t =>
      regsVal t tl + 2 ^ 384 * (t.gpr .x6).toNat + 2 ^ 32 * (s.gpr .x6).toNat = regsVal s tl + (1 + 2 ^ 96 + 2 ^ 128) * (s.gpr .x6).toNat ∧ Keeps fR s t := by
  have z0 : (0 : BitVec 64).toNat = 0 := rfl
  simp only [fold1, List.cons_append, List.nil_append]
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (lslk_ok s .x1 .x6 (by decide)) fun s1 ⟨e1, k1⟩ => ?_
  have K1 : Keeps fR s s1 := k1.mono (by decide)
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (subz_ok s1 .x2 .x1 .x6) fun s2 ⟨e2, k2⟩ => ?_
  have K2 := kt K1 k2
  rw [show ∀ is : List Instr, Instr.subs .x .x8 .x7 .x2 :: is = subs true [.x8] [.x7] [.x2] ++ is from fun _ => rfl, WP.block_append_iff]
  refine WP.mono (sbn 64 [.x8] [.x7] [.x2]) fun s3 ⟨e3, k3⟩ => ?_
  have K3 := kt K2 k3
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (sbc_ok s3 .x9 .x1 .x7) fun s4 ⟨e4, k4, _⟩ => ?_
  have K4 := kt K3 k4
  rw [WP.block_append_iff]
  refine WP.mono (adn 384 tl tl [.x8, .x9, .x6, .x7, .x7, .x7]) fun s5 ⟨e5, k5⟩ => ?_
  have K5 := kt K4 k5
  have z5 := (K5.gpr .x7 (by decide)).trans z
  refine WP.mono (adcz_ok z5 (by rw [z5]; decide)) fun t ⟨e6, k6⟩ => ?_
  refine ⟨?_, kt K5 k6⟩
  have z2 := (K2.gpr .x7 (by decide)).trans z
  have z3 := (K3.gpr .x7 (by decide)).trans z
  have z4 := (K4.gpr .x7 (by decide)).trans z
  rw [k1.gpr .x6 (by decide)] at e2
  rw [regsVal_single, regsVal_single, regsVal_single, z2, z0, Nat.zero_add] at e3
  rw [z3, z0, Nat.sub_zero, k3.gpr .x1 (by decide), k2.gpr .x1 (by decide)] at e4
  have a5 : regsVal s4 tl = regsVal s tl := by
    rw [regsVal_keep k4 (by decide), regsVal_keep k3 (by decide), regsVal_keep k2 (by decide), regsVal_keep k1 (by decide)]
  have a6 : regsVal s4 [.x8, .x9, .x6, .x7, .x7, .x7] = (s3.gpr .x8).toNat + 2 ^ 64 * ((s4.gpr .x9).toNat + 2 ^ 64 * (s.gpr .x6).toNat) := by
    rw [← k1.gpr .x6 (by decide), ← k2.gpr .x6 (by decide), ← k3.gpr .x6 (by decide), ← k4.gpr .x6 (by decide), ← k4.gpr .x8 (by decide)]
    simp only [regsVal, z4, z0, Nat.mul_zero, Nat.add_zero]
  rw [a5, a6] at e5
  rw [z5, z0, Nat.zero_add] at e6
  rw [e6, regsVal_keep k6 (by decide)]
  exact fold1_arith hT e1 e2 e3 (s3.gpr .x8).isLt e4 e5

/-! ## The prime -/

/-- `p` where `x24` is `-1`, and zero where it is zero. -/
theorem prime_ok {s : State} {b : Bool} (h : s.gpr .x24 = if b then -1 else 0) :
    WP isa (.block prime) s fun t => regsVal t ps = (if b then p else 0) ∧ Keeps [.x14, .x15, .x21] s t := by
  apply WP.of_runBlock
  simp only [prime, runBlock_cons, runStep_some, runBlock_nil, exec, read_x, Size.bits, Nat.reduceLT, ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
  · simp only [regsVal, RegUpd.gpr_write, reduceCtorEq, ite_true, ite_false, BitVec.setWidth_eq, h]
    cases b <;> decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr, ite_false]

theorem m1_ok (s : State) : WP isa (.block [.movn .x .x24 0 0]) s fun t => t.gpr .x24 = -1 ∧ Keeps [.x24] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, show 16 * 0 < Size.x.bits from by decide, ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ⟨fun r hr => RegUpd.gpr_write_of_ne _ _ _ (by simpa using hr), rfl, rfl, rfl, rfl⟩⟩
  rw [RegUpd.gpr_write_self]; decide

theorem csel_ok (s : State) (d n m : Reg) : WP isa (.block [.csel .x d n m]) s fun t =>
    t.gpr d = (if s.c then s.gpr n else s.gpr m) ∧ Keeps [d] s t ∧ t.c = s.c := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ⟨fun r hr => RegUpd.gpr_write_of_ne _ _ _ (by simpa using hr), rfl, rfl, rfl, rfl⟩, rfl⟩
  rw [RegUpd.gpr_write_self]; simp only [BitVec.setWidth_eq]

theorem sel_ok : ∀ (ts ds : List Reg) {s : State}, ds.length = ts.length → ChainOk ts ds ts →
    WP isa (.block (List.zipWith (fun t d => Instr.csel .x t d t) ts ds)) s fun t =>
      regsVal t ts = (if s.c then regsVal s ds else regsVal s ts) ∧ Keeps ts s t
  | [], [], s, _, _ => WP.block_nil ⟨by simp [regsVal], Keeps.refl s⟩
  | [], _ :: _, _, h, _ => absurd h (by simp)
  | _ :: _, [], _, h, _ => absurd h (by simp)
  | r :: ts, d :: ds, s, hl, h => by
    obtain ⟨o1, o2, o3, o4⟩ := h
    rw [List.zipWith_cons_cons, ← List.singleton_append, WP.block_append_iff]
    refine WP.mono (csel_ok s r d r) fun u ⟨e1, k1, c1⟩ => ?_
    refine WP.mono (sel_ok ts ds (by simpa using hl) o4) fun t ⟨e2, k2⟩ => ⟨?_, (k1.mono (by simp)).trans (k2.mono fun q h => List.mem_cons_of_mem _ h)⟩
    rw [regsVal, regsVal, regsVal, e2, c1, k2.gpr r o1, e1, regsVal_keep k1 (by intro q hq h; exact o2 (List.mem_singleton.mp h ▸ hq)),
      regsVal_keep k1 (by intro q hq h; exact o1 (List.mem_singleton.mp h ▸ hq))]
    cases s.c <;> rfl

/-! ## The last reduction -/

/-- The number in `tl` and `x6`. -/
abbrev val7 (s : State) : Nat := regsVal s tl + 2 ^ 384 * (s.gpr .x6).toNat

theorem csub_arith {D L T x P : Nat} {b c : Bool} (hP : P = 2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1) (h1 : D + P = L + 2 ^ 384 * b.toNat) (h2 : x + 0 + b.toNat = T + 2 ^ 64 * (!c).toNat)
    (hV : L + 2 ^ 384 * T ≤ 2 * P) (hL : L < 2 ^ 384) (hD : D < 2 ^ 384) (hx : x < 2 ^ 64) :
    (if c then D else L) = if P ≤ L + 2 ^ 384 * T then L + 2 ^ 384 * T - P else L + 2 ^ 384 * T := by
  have hb := Bool.toNat_le b
  cases c
  · simp only [Bool.not_false, Bool.toNat_true] at h2
    rw [ite_eq_right (by decide), ite_eq_right (by omega)]; omega
  · simp only [Bool.not_true, Bool.toNat_false] at h2
    rw [ite_eq_left rfl, ite_eq_left (by omega)]; omega

theorem csub_ok {s : State} (z : s.gpr .x7 = 0) (hV : val7 s ≤ 2 * p) :
    WP isa (.block csub) s fun t => regsVal t tl = (if p ≤ val7 s then val7 s - p else val7 s) ∧ Keeps fR s t := by
  have z0 : (0 : BitVec 64).toNat = 0 := rfl
  simp only [csub, List.append_assoc, List.cons_append]
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (m1_ok s) fun s1 ⟨e1, k1⟩ => ?_
  have K1 : Keeps fR s s1 := k1.mono (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (prime_ok (b := true) e1) fun s2 ⟨e2, k2⟩ => ?_
  have K2 := kt K1 k2
  rw [WP.block_append_iff]
  refine WP.mono (sbn 384 d6 tl ps) fun s3 ⟨e3, k3⟩ => ?_
  have K3 := kt K2 k3
  rw [show ∀ is : List Instr, Instr.sbcs .x .x6 .x6 .x7 :: is = subs false [.x6] [.x6] [.x7] ++ is from fun _ => rfl, WP.block_append_iff]
  refine WP.mono (subs_ok false [.x6] [.x6] [.x7] (.inl rfl) rfl rfl (by decide)) fun s4 ⟨e4, k4⟩ => ?_
  have K4 := kt K3 k4
  refine WP.mono (sel_ok tl d6 rfl (by decide)) fun t ⟨e5, k5⟩ => ⟨?_, kt K4 k5⟩
  have z3 := (K3.gpr .x7 (by decide)).trans z
  have a2 : regsVal s2 tl = regsVal s tl := by rw [regsVal_keep k2 (by decide), regsVal_keep k1 (by decide)]
  have a4 : regsVal s4 tl = regsVal s tl := by rw [regsVal_keep k4 (by decide), regsVal_keep k3 (by decide), a2]
  rw [e2, a2] at e3
  rw [regsVal_single, regsVal_single, regsVal_single, z3, z0, k3.gpr .x6 (by decide), k2.gpr .x6 (by decide), k1.gpr .x6 (by decide)] at e4
  rw [a4, regsVal_keep k4 (by decide)] at e5
  rw [e5]
  exact csub_arith rfl e3 e4 hV (tl_lt s) (rlt 384 s3 d6) (s4.gpr .x6).isLt

theorem mask_eq {x : BitVec 64} {b : Bool} (h : x.toNat = if b then 2 ^ 64 - 1 else 0) : x = if b then -1 else 0 := by
  refine BitVec.eq_of_toNat_eq (h.trans ?_)
  cases b <;> decide

theorem neg_arith {D L T x P : Nat} {b : Bool} (hP : P = 2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1) (h1 : D + L = P + 2 ^ 384 * b.toNat) (h2 : x = (2 ^ 64 + 0 - T - b.toNat) % 2 ^ 64)
    (hV : L + 2 ^ 384 * T ≤ 2 * P) (hL : L < 2 ^ 384) (hD : D < 2 ^ 384) :
    x = (if decide (P < L + 2 ^ 384 * T) then 2 ^ 64 - 1 else 0) ∧ D + (L + 2 ^ 384 * T) = P + 2 ^ 384 * (decide (P < L + 2 ^ 384 * T)).toNat := by
  have hb := Bool.toNat_le b
  by_cases h : P < L + 2 ^ 384 * T
  · rw [decide_eq_true h]; simp only [ite_true, Bool.toNat_true]; omega
  · rw [decide_eq_false h]; simp only [Bool.false_eq_true, ite_false, Bool.toNat_false]; omega

theorem neg_end {D V P R c : Nat} (hP : P = 2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1) (h1 : D + V = P + 2 ^ 384 * (decide (P < V)).toNat)
    (h2 : R + 2 ^ 384 * c = D + if decide (P < V) then P else 0) (hV : V ≤ 2 * P) (hR : R < 2 ^ 384) (hc : c ≤ 1) : R = if P < V then 2 * P - V else P - V := by
  by_cases h : P < V
  · rw [decide_eq_true h] at h1 h2; simp only [ite_true, Bool.toNat_true] at h1 h2; rw [ite_eq_left h]; omega
  · rw [decide_eq_false h] at h1 h2; simp only [Bool.false_eq_true, ite_false, Bool.toNat_false] at h1 h2; rw [ite_eq_right h]; omega

theorem neg_ok {s : State} (z : s.gpr .x7 = 0) (hV : val7 s ≤ 2 * p) :
    WP isa (.block neg) s fun t => regsVal t tl = (if p < val7 s then 2 * p - val7 s else p - val7 s) ∧ Keeps fR s t := by
  have z0 : (0 : BitVec 64).toNat = 0 := rfl
  simp only [neg, List.append_assoc, List.cons_append]
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (m1_ok s) fun s1 ⟨e1, k1⟩ => ?_
  have K1 : Keeps fR s s1 := k1.mono (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (prime_ok (b := true) e1) fun s2 ⟨e2, k2⟩ => ?_
  have K2 := kt K1 k2
  rw [WP.block_append_iff]
  refine WP.mono (sbn 384 tl ps tl) fun s3 ⟨e3, k3⟩ => ?_
  have K3 := kt K2 k3
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (sbc_ok s3 .x24 .x7 .x6) fun s4 ⟨e4, k4, _⟩ => ?_
  have K4 := kt K3 k4
  have z3 := (K3.gpr .x7 (by decide)).trans z
  have a2 : regsVal s2 tl = regsVal s tl := by rw [regsVal_keep k2 (by decide), regsVal_keep k1 (by decide)]
  rw [e2, a2] at e3
  rw [z3, z0, k3.gpr .x6 (by decide), k2.gpr .x6 (by decide), k1.gpr .x6 (by decide)] at e4
  obtain ⟨h1, h2⟩ := neg_arith rfl e3 e4 hV (tl_lt s) (tl_lt s3)
  rw [List.nil_append, WP.block_append_iff]
  refine WP.mono (prime_ok (mask_eq h1)) fun s5 ⟨e5, k5⟩ => ?_
  have K5 := kt K4 k5
  refine WP.mono (adn 384 tl tl ps) fun t ⟨e6, k6⟩ => ⟨?_, kt K5 k6⟩
  rw [e5, regsVal_keep k5 (by decide), regsVal_keep k4 (by decide)] at e6
  exact neg_end rfl h2 e6 hV (tl_lt t) (Bool.toNat_le _)

/-! ## Three halves -/

theorem shr1_ok : ∀ (d : Reg) (ds : List Reg) (x : Reg) {s : State}, (d :: ds).Nodup → x ∉ d :: ds →
    WP isa (.block (List.zipWith (fun d e => Instr.extr .x d e d 1) (d :: ds) (ds ++ [x]))) s fun t =>
      2 * regsVal t (d :: ds) + (s.gpr d).toNat % 2 = regsVal s (d :: ds) + 2 ^ (64 * (ds.length + 1)) * ((s.gpr x).toNat % 2) ∧ Keeps (d :: ds) s t
  | d, [], x, s, _, hx => by
    refine WP.mono (extrk_ok s d x d (k := 63) (by decide)) fun t ⟨e, k⟩ => ⟨?_, k⟩
    have := (s.gpr d).isLt
    rw [regsVal_single, regsVal_single, e]
    show _ = _ + 2 ^ 64 * _
    omega
  | d, d' :: ds, x, s, hd, hx => by
    rw [List.cons_append, List.zipWith_cons_cons, ← List.singleton_append, WP.block_append_iff]
    refine WP.mono (extrk_ok s d d' d (k := 63) (by decide)) fun u ⟨e, k⟩ => ?_
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hd
    refine WP.mono (shr1_ok d' ds x h2 fun h => hx (List.mem_cons_of_mem _ h)) fun t ⟨e', k'⟩ => ⟨?_, (k.mono (by simp)).trans (k'.mono fun q h => List.mem_cons_of_mem _ h)⟩
    have hb := (s.gpr d).isLt
    rw [regsVal_keep k (by intro q hq h; exact h1 (List.mem_singleton.mp h ▸ hq)), k.gpr x (by intro h; exact hx (List.mem_singleton.mp h ▸ List.mem_cons_self ..)),
      k.gpr d' (by intro h; exact h1 (List.mem_singleton.mp h ▸ List.mem_cons_self ..))] at e'
    rw [show regsVal t (d :: d' :: ds) = (t.gpr d).toNat + 2 ^ 64 * regsVal t (d' :: ds) from rfl,
      show regsVal s (d :: d' :: ds) = (s.gpr d).toNat + 2 ^ 64 * regsVal s (d' :: ds) from rfl, k'.gpr d h1, e, List.length_cons, pow64_succ (ds.length + 1), Nat.mul_assoc]
    generalize regsVal t (d' :: ds) = V at *
    generalize regsVal s (d' :: ds) = U at *
    generalize 2 ^ (64 * (ds.length + 1)) * ((s.gpr x).toNat % 2) = Y at *
    omega

theorem bit_ok (s : State) : WP isa (.block [.movz .x .x5 1 0, .logic .and .x .x24 .x17 .x5]) s fun t =>
    (t.gpr .x24).toNat = (s.gpr .x17).toNat % 2 ∧ Keeps [.x5, .x24] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, show 16 * 0 < Size.x.bits from by decide, ite_true, Option.some.injEq, exists_eq_left', read_x]
  refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
  · simp only [RegUpd.gpr_write, reduceCtorEq, ite_true, ite_false, BitVec.setWidth_eq, BitVec.toNat_and, Nat.mul_zero, BitVec.shiftLeft_zero]
    exact Nat.and_one_is_mod _
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr, ite_false]

theorem lsr1_ok (s : State) (d : Reg) : WP isa (.block [.lsr .x d d 1]) s fun t => (t.gpr d).toNat = (s.gpr d).toNat / 2 ∧ Keeps [d] s t :=
  lsrk_ok s d d (k := 63) (by decide)

theorem odd_mask {x y : Nat} (h : y = (2 ^ 64 + 0 - x % 2) % 2 ^ 64) : y = if decide (x % 2 = 1) then 2 ^ 64 - 1 else 0 := by
  by_cases hx : x % 2 = 1
  · rw [decide_eq_true hx, ite_eq_left rfl]; omega
  · rw [decide_eq_false hx, ite_eq_right (by decide)]; omega

theorem half3_arith {D L T x l P Q y E W U d : Nat} {b : Bool} (hP : P = 2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1)
    (h1 : D + 2 ^ 384 * b.toNat = L + if decide (l % 2 = 1) then P else 0) (hl : L % 2 = l % 2) (h2 : x = T + b.toNat) (hT : T ≤ 1)
    (h3 : 2 * E + Q % 2 = D + 2 ^ 384 * (x % 2)) (hQ : Q % 2 = D % 2) (h4 : y = x / 2) (h5 : W + 2 ^ 384 * d = L + E) (hd : d ≤ 1) (h6 : U = (T + y + d) % 2 ^ 64) :
    U ≤ 4 ∧ 2 * (W + 2 ^ 384 * U) = 3 * (L + 2 ^ 384 * T) + (L + 2 ^ 384 * T) % 2 * P := by
  have hb := Bool.toNat_le b
  obtain h7 : U = T + y + d := by omega
  have h8 : (L + 2 ^ 384 * T) % 2 = l % 2 := by omega
  rw [h8]
  by_cases hx : l % 2 = 1
  · rw [decide_eq_true hx, ite_eq_left rfl] at h1; rw [hx]; omega
  · rw [decide_eq_false hx, ite_eq_right (by decide)] at h1; rw [show l % 2 = 0 by omega]; omega

theorem low_mod (s : State) (r : Reg) (rs : List Reg) : regsVal s (r :: rs) % 2 = (s.gpr r).toNat % 2 := by rw [regsVal]; omega

theorem half3_ok {s : State} (z : s.gpr .x7 = 0) (hT : (s.gpr .x6).toNat ≤ 1) :
    WP isa (.block half3) s fun t => (∃ W T, W < 2 ^ 384 ∧ T ≤ 4 ∧ 2 * (W + 2 ^ 384 * T) = 3 * val7 s + val7 s % 2 * p ∧
      val7 t + 2 ^ 32 * T = W + (1 + 2 ^ 96 + 2 ^ 128) * T) ∧ Keeps fR s t := by
  have z0 : (0 : BitVec 64).toNat = 0 := rfl
  simp only [half3, List.append_assoc]
  rw [show ∀ is : List Instr, ([.movz .x .x5 1 0, .logic .and .x .x24 .x17 .x5, .sub .x .x24 .x7 .x24] : List Instr) ++ is =
    ([.movz .x .x5 1 0, .logic .and .x .x24 .x17 .x5] : List Instr) ++ (([.sub .x .x24 .x7 .x24] : List Instr) ++ is) from fun _ => rfl, WP.block_append_iff]
  refine WP.mono (bit_ok s) fun s1 ⟨e1, k1⟩ => ?_
  have K1 : Keeps fR s s1 := k1.mono (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (subz_ok s1 .x24 .x7 .x24) fun s2 ⟨e2, k2⟩ => ?_
  have K2 := kt K1 k2
  have z1 := (K1.gpr .x7 (by decide)).trans z
  rw [z1, z0, e1] at e2
  rw [WP.block_append_iff]
  refine WP.mono (prime_ok (b := decide ((s.gpr .x17).toNat % 2 = 1)) (mask_eq (odd_mask e2))) fun s3 ⟨e3, k3⟩ => ?_
  have K3 := kt K2 k3
  rw [WP.block_append_iff]
  refine WP.mono (adn 384 d6 tl ps) fun s4 ⟨e4, k4⟩ => ?_
  have K4 := kt K3 k4
  have z4 := (K4.gpr .x7 (by decide)).trans z
  have t6 : s4.gpr .x6 = s.gpr .x6 := by rw [k4.gpr _ (by decide), k3.gpr _ (by decide), k2.gpr _ (by decide), k1.gpr _ (by decide)]
  rw [WP.block_append_iff]
  refine WP.mono (adcz_ok z4 (by rw [t6]; exact hT)) fun s5 ⟨e5, k5⟩ => ?_
  have K5 := kt K4 k5
  rw [WP.block_append_iff]
  refine WP.mono (shr1_ok .x1 [.x2, .x8, .x9, .x10, .x16] .x3 (by decide) (by decide)) fun s6 ⟨e6, k6⟩ => ?_
  have K6 := kt K5 k6
  rw [WP.block_append_iff]
  refine WP.mono (lsr1_ok s6 .x3) fun s7 ⟨e7, k7⟩ => ?_
  have K7 := kt K6 k7
  rw [WP.block_append_iff]
  refine WP.mono (adn 384 tl tl d6) fun s8 ⟨e8, k8⟩ => ?_
  have K8 := kt K7 k8
  rw [WP.block_append_iff]
  refine WP.mono (adc_ok s8 .x6 .x6 .x3) fun s9 ⟨e9, k9, _⟩ => ?_
  have K9 := kt K8 k9
  have a3 : regsVal s3 tl = regsVal s tl := by rw [regsVal_keep k3 (by decide), regsVal_keep k2 (by decide), regsVal_keep k1 (by decide)]
  have a7 : regsVal s7 tl = regsVal s tl := by rw [regsVal_keep k7 (by decide), regsVal_keep k6 (by decide), regsVal_keep k5 (by decide), regsVal_keep k4 (by decide), a3]
  rw [a3, e3] at e4
  rw [t6] at e5
  rw [← low_mod s5 .x1 [.x2, .x8, .x9, .x10, .x16], regsVal_keep k5 (by decide)] at e6
  rw [k6.gpr .x3 (by decide)] at e7
  rw [a7, regsVal_keep k7 (by decide)] at e8
  have u6 : s8.gpr .x6 = s.gpr .x6 := by rw [k8.gpr _ (by decide), k7.gpr _ (by decide), k6.gpr _ (by decide), k5.gpr _ (by decide), t6]
  rw [u6, k8.gpr .x3 (by decide)] at e9
  obtain ⟨h1, h2⟩ := half3_arith rfl e4 (low_mod s .x17 _) e5 hT e6 rfl e7 e8 (Bool.toNat_le _) e9
  refine WP.mono (fold1_ok ((K9.gpr .x7 (by decide)).trans z) (Nat.lt_of_le_of_lt h1 (by decide))) fun t ⟨e10, k10⟩ => ⟨⟨_, _, tl_lt s8, h1, h2, ?_⟩, kt K9 k10⟩
  rw [regsVal_keep k9 (by decide)] at e10
  exact e10

/-! ## Whole reductions -/

theorem top_arith {V P N L H : Nat} (hP : P = 2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1) (h : V + 2 ^ 32 * H = L + (1 + 2 ^ 96 + 2 ^ 128) * H) (hN : N = L + 2 ^ 384 * H) :
    N = V + P * H := by
  subst hP
  omega

theorem th1 (s : State) (u : Reg) : regsVal s (th ++ [u]) = regsVal s th + 2 ^ 384 * (s.gpr u).toNat := by rw [regsVal_append, regsVal_single]; rfl
theorem tlh (s : State) : regsVal s (tl ++ th) = regsVal s tl + 2 ^ 384 * regsVal s th := by rw [regsVal_append]; rfl
theorem tl3 (s : State) : regsVal s vs = regsVal s tl + 2 ^ 384 * regsVal s top3 := by rw [vs, regsVal_append]; rfl

/-- The twelve words reduced to nine. -/
theorem red12_ok {s : State} (z : s.gpr .x7 = 0) {u : Reg} (hu : u = .x7 ∨ u = .x20) (hl : (s.gpr u).toNat ≤ 1) :
    WP isa (.block (fold u)) s fun t => (∃ K, regsVal s (tl ++ th) + 2 ^ 768 * (s.gpr u).toNat = regsVal t vs + p * K) ∧ regsVal t vs < 2 ^ 515 ∧ Keeps fR s t := by
  have h1 := tl_lt s
  have h2 := th_lt s
  refine WP.mono (fold_ok z hu hl) fun t ⟨e, k⟩ => ⟨⟨_, top_arith rfl e ?_⟩, ?_, k⟩
  · rw [tlh, th1]; omega_using []
  · rw [th1] at e; omega_using [e, h1, h2, hl]

/-- The nine words reduced to less than `2 p`. -/
theorem red9_ok {s : State} (z : s.gpr .x7 = 0) (hV : regsVal s vs < 2 ^ 520) :
    WP isa (.block fold3) s fun t => (∃ K, regsVal s vs = val7 t + p * K) ∧ val7 t < 2 * p ∧ Keeps fR s t := by
  have h1 := tl_lt s
  have h2 : regsVal s top3 = (s.gpr .x25).toNat + 2 ^ 64 * ((s.gpr .x6).toNat + 2 ^ 64 * (s.gpr .x3).toNat) := rfl
  rw [tl3] at hV
  refine WP.mono (fold3_ok z (by omega_using [hV, h2])) fun t ⟨e, k⟩ => ⟨⟨_, top_arith rfl e (tl3 s)⟩, ?_, k⟩
  show regsVal t tl + 2 ^ 384 * (t.gpr .x6).toNat < 2 * (2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1)
  omega_using [e, h1, hV]

/-! ## Memory -/

theorem ldp_ok {s : State} {r : Reg} {base : Addr} {size : Nat} (hp : Ptr s r base size) {d : Nat} (hd : d + 16 ≤ size) (ha : d % 8 = 0) (hd' : d ≤ 504) {t t' : Reg} (ht : t ≠ t') :
    WP isa (.block [.ldp t t' r d]) s fun s' => s'.gpr t = word s.mem base d ∧ s'.gpr t' = word s.mem base (d + 8) ∧ Keeps [t, t'] s s' ∧ s'.c = s.c := by
  have h1 := hp.ld d (by omega)
  have h2 := hp.ld (d + 8) (by omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h2
  apply WP.of_runBlock
  simp only [runBlock_cons, VG.Proof.Fe58.AArch64.exec_ldp ht ⟨ha, hd'⟩ (by rw [hp.reg]; exact h1) (by rw [hp.reg]; exact h2), hp.reg, runStep_some, runBlock_nil, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ?_, ⟨fun q hq => ?_, rfl, rfl, rfl, rfl⟩, rfl⟩
  · rw [RegUpd.gpr_write_of_ne _ _ _ ht, RegUpd.gpr_write_self, BitVec.setWidth_eq]
  · rw [RegUpd.gpr_write_self, BitVec.setWidth_eq, show word s.mem base (d + 8) = s.mem.readW (base + BitVec.ofNat 64 (d + 8)) 64 from rfl, BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [RegUpd.gpr_write_of_ne _ _ _ hq.2, RegUpd.gpr_write_of_ne _ _ _ hq.1]

theorem ld2c_ok {size : Nat} {rn : Reg} : ∀ (ts : List Reg) {s : State} {base : Addr} {a : Nat}, ts.length % 2 = 0 →
    Ptr s rn base size → a + 8 * ts.length ≤ size → a % 8 = 0 → a + 8 * ts.length ≤ 512 → ts.Nodup → rn ∉ ts →
    WP isa (.block (ld2 rn ts a)) s fun s' => regsVal s' ts = wordsVal s.mem base a ts.length ∧ Keeps ts s s' ∧ s'.c = s.c
  | [], s, _, _, _, _, _, _, _, _, _ => WP.block_nil ⟨rfl, Keeps.refl s, rfl⟩
  | [_], _, _, _, h, _, _, _, _, _, _ => absurd h (by simp)
  | t :: t' :: ts, s, base, a, hl, hs, ha, ha8, ha5, hf, hr => by
    simp only [List.length_cons] at ha ha5 hl
    obtain ⟨f1, f2⟩ := List.nodup_cons.mp hf
    obtain ⟨f3, f4⟩ := List.nodup_cons.mp f2
    simp only [List.mem_cons, not_or] at hr f1
    rw [ld2, ← List.singleton_append, WP.block_append_iff]
    refine WP.mono (ldp_ok hs (d := a) (by omega) ha8 (by omega) f1.1) fun s₁ ⟨e₁, e₁', k₁, c₁⟩ => ?_
    have hs₁ := hs.of_keeps k₁ (by simp [hr.1, hr.2.1])
    refine WP.mono (ld2c_ok ts (a := a + 16) (by omega) hs₁ (by omega) (by omega) (by omega) f4 hr.2.2) fun s₂ ⟨e₂, k₂, c₂⟩ => ?_
    refine ⟨?_, (k₁.mono (by simp)).trans (k₂.mono fun q h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)), c₂.trans c₁⟩
    rw [List.length_cons, List.length_cons, regsVal, regsVal, wordsVal, wordsVal, k₂.gpr t f1.2, k₂.gpr t' f3, e₁, e₁', e₂, k₁.mem]

theorem ld2_ok {size : Nat} {rn : Reg} (ts : List Reg) {s : State} {base : Addr} {a : Nat} (hl : ts.length % 2 = 0)
    (hp : Ptr s rn base size) (ha : a + 8 * ts.length ≤ size) (h8 : a % 8 = 0) (h5 : a + 8 * ts.length ≤ 512) (hn : ts.Nodup) (hr : rn ∉ ts) :
    WP isa (.block (ld2 rn ts a)) s fun s' => regsVal s' ts = wordsVal s.mem base a ts.length ∧ Keeps ts s s' :=
  WP.mono (ld2c_ok ts hl hp ha h8 h5 hn hr) fun _ ⟨e, k, _⟩ => ⟨e, k⟩

/-! ## The functions -/

/-- The registers that the functions change. -/
abbrev oR : List Reg := .x7 :: fR

theorem kz {W : List Reg} {s t u : State} (h : Keeps oR s t) (k : Keeps W t u) (hW : ∀ r ∈ W, r ∈ oR := by decide) : Keeps oR s u :=
  h.trans (k.mono hW)

theorem cg {x y J K : Nat} (h : x + p * J = y + p * K) : x % p = y % p := by
  rw [← Nat.add_mul_mod_self_left x p J, h, Nat.add_mul_mod_self_left]

/-- The number that a pointer is at. -/
abbrev num (s : State) (a : Addr) : Nat := wordsVal s.mem a 0 6

theorem z7_ok (s : State) : WP isa (.block zero7) s fun t => t.gpr .x7 = 0 ∧ Keeps [.x7] s t := by
  apply WP.of_runBlock
  simp only [zero7, runBlock_cons, runStep_some, runBlock_nil, exec, show 16 * 0 < Size.x.bits from by decide, ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ⟨fun r hr => RegUpd.gpr_write_of_ne _ _ _ (by simpa using hr), rfl, rfl, rfl, rfl⟩⟩
  rw [RegUpd.gpr_write_self]; decide

theorem prodC_ok {s : State} {a b : Addr} (hA : Ptr s PA a 48) (hB : Ptr s PB b 48) :
    WP isa (.block prodC) s fun t => regsVal t (tl ++ th) = num s a * num s b ∧ t.gpr .x7 = 0 ∧ Keeps oR s t := by
  simp only [prodC, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (z7_ok s) fun s1 ⟨z1, k1⟩ => ?_
  have K1 : Keeps oR s s1 := k1.mono (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (ld2_ok bs rfl (hB.of_keeps k1 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)) fun s2 ⟨e2, k2⟩ => ?_
  have K2 := kz K1 k2
  have z2 := (k2.gpr .x7 (by decide)).trans z1
  refine WP.mono (rows_ok (hA.of_keeps K2 (by decide)) (by decide) (by decide) (by decide) z2) fun t ⟨e, k⟩ => ⟨?_, (k.gpr .x7 (by decide)).trans z2, kz K2 k⟩
  rw [e, e2, K2.mem, k1.mem]; rfl

theorem sqrC_ok {s : State} {a : Addr} (hA : Ptr s PA a 48) :
    WP isa (.block sqrC) s fun t => regsVal t (tl ++ th) = num s a * num s a ∧ t.gpr .x7 = 0 ∧ Keeps oR s t := by
  simp only [sqrC, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (z7_ok s) fun s1 ⟨z1, k1⟩ => ?_
  have K1 : Keeps oR s s1 := k1.mono (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (ld2_ok bs rfl (hA.of_keeps k1 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)) fun s2 ⟨e2, k2⟩ => ?_
  have K2 := kz K1 k2
  have z2 := (k2.gpr .x7 (by decide)).trans z1
  refine WP.mono (square_ok z2) fun t ⟨e, k⟩ => ⟨?_, (k.gpr .x7 (by decide)).trans z2, kz K2 k⟩
  rw [e, e2, k1.mem]; rfl

/-- The number at `WIDE`. -/
abbrev wide (s : State) (w : Addr) : Nat := wordsVal s.mem w WIDE 12

/-- What a function leaves in `tl`, from `a`, `b` and the number at `WIDE`. -/
def Op.Rel (a b w r : Nat) : Op → Prop
  | .mul => r < p ∧ r % p = a * b % p
  | .muln => (r + a * b) % p = 0
  | .mul32 => 2 * r % p = 3 * (a * b) % p
  | .mulw => r % p = (a * b + w) % p
  | .sqr => r < p ∧ r % p = a * a % p
  | .sqr2 => r % p = (a * a + 2 * b) % p
  | .add => r % p = (a + b) % p
  | .sub => (r + b) % p = a % p
  | .wmul | .wsqr => False

theorem csub_end {s : State} (z : s.gpr .x7 = 0) (hV : val7 s ≤ 2 * p) :
    WP isa (.block csub) s fun t => regsVal t tl ≤ p ∧ (∃ J, val7 s = regsVal t tl + p * J) ∧ Keeps fR s t := by
  refine WP.mono (csub_ok z hV) fun t ⟨e, k⟩ => ?_
  rw [e]
  split
  · exact ⟨by omega, ⟨1, by omega⟩, k⟩
  · exact ⟨by omega, ⟨0, by omega⟩, k⟩

theorem csub_lt {s : State} (z : s.gpr .x7 = 0) (hV : val7 s < 2 * p) :
    WP isa (.block csub) s fun t => regsVal t tl < p ∧ (∃ J, val7 s = regsVal t tl + p * J) ∧ Keeps fR s t := by
  refine WP.mono (csub_ok z (Nat.le_of_lt hV)) fun t ⟨e, k⟩ => ?_
  rw [e]
  split
  · exact ⟨by omega, ⟨1, by omega⟩, k⟩
  · exact ⟨by omega, ⟨0, by omega⟩, k⟩

/-- The twelve words modulo `p`. -/
theorem red_ok {s : State} (z : s.gpr .x7 = 0) {u : Reg} (hu : u = .x7 ∨ u = .x20) (hl : (s.gpr u).toNat ≤ 1) :
    WP isa (.block (fold u ++ fold3)) s fun t => (∃ K, regsVal s (tl ++ th) + 2 ^ 768 * (s.gpr u).toNat = val7 t + p * K) ∧ val7 t < 2 * p ∧ t.gpr .x7 = 0 ∧ Keeps fR s t := by
  rw [WP.block_append_iff]
  refine WP.mono (red12_ok z hu hl) fun s1 ⟨⟨K, e1⟩, h1, k1⟩ => ?_
  have z1 := (k1.gpr .x7 (by decide)).trans z
  refine WP.mono (red9_ok z1 (Nat.lt_of_lt_of_le h1 (by decide))) fun t ⟨⟨J, e2⟩, h2, k2⟩ => ⟨⟨J + K, ?_⟩, h2, (k2.gpr .x7 (by decide)).trans z1, k1.trans k2⟩
  rw [e1, e2, Nat.mul_add, Nat.add_assoc]

theorem redc_ok {s : State} (z : s.gpr .x7 = 0) {u : Reg} (hu : u = .x7 ∨ u = .x20) (hl : (s.gpr u).toNat ≤ 1) :
    WP isa (.block (fold u ++ (fold3 ++ csub))) s fun t => regsVal t tl < p ∧ regsVal t tl % p = (regsVal s (tl ++ th) + 2 ^ 768 * (s.gpr u).toNat) % p ∧ Keeps fR s t := by
  rw [← List.append_assoc, WP.block_append_iff]
  refine WP.mono (red_ok z hu hl) fun s1 ⟨⟨K, e1⟩, h1, z1, k1⟩ => ?_
  refine WP.mono (csub_lt z1 h1) fun t ⟨h, ⟨J, e2⟩, k2⟩ => ⟨h, ?_, k1.trans k2⟩
  rw [e1, e2]
  exact cg (J := J + K) (K := 0) (by rw [Nat.mul_add]; omega)

theorem x7_le {s : State} (z : s.gpr .x7 = 0) : (s.gpr .x7).toNat ≤ 1 := by rw [z]; decide

theorem mul_ok {s : State} {a b : Addr} (w : Nat) (hA : Ptr s PA a 48) (hB : Ptr s PB b 48) :
    WP isa (.block (Op.body .mul)) s fun t => regsVal t tl ≤ p ∧ Op.Rel (num s a) (num s b) w (regsVal t tl) .mul ∧ Keeps oR s t := by
  simp only [Op.body, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (prodC_ok hA hB) fun s1 ⟨e1, z1, k1⟩ => ?_
  refine WP.mono (redc_ok z1 (.inl rfl) (x7_le z1)) fun t ⟨h, e2, k2⟩ => ⟨Nat.le_of_lt h, ⟨h, ?_⟩, kz k1 k2⟩
  rw [z1, e1] at e2
  exact e2

theorem sqrB_ok {s : State} {a b : Addr} (w : Nat) (hA : Ptr s PA a 48) :
    WP isa (.block (Op.body .sqr)) s fun t => regsVal t tl ≤ p ∧ Op.Rel (num s a) (num s b) w (regsVal t tl) .sqr ∧ Keeps oR s t := by
  simp only [Op.body, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (sqrC_ok hA) fun s1 ⟨e1, z1, k1⟩ => ?_
  refine WP.mono (redc_ok z1 (.inl rfl) (x7_le z1)) fun t ⟨h, e2, k2⟩ => ⟨Nat.le_of_lt h, ⟨h, ?_⟩, kz k1 k2⟩
  rw [z1, e1] at e2
  exact e2

theorem muln_ok {s : State} {a b : Addr} (w : Nat) (hA : Ptr s PA a 48) (hB : Ptr s PB b 48) :
    WP isa (.block (Op.body .muln)) s fun t => regsVal t tl ≤ p ∧ Op.Rel (num s a) (num s b) w (regsVal t tl) .muln ∧ Keeps oR s t := by
  simp only [Op.body, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (prodC_ok hA hB) fun s1 ⟨e1, z1, k1⟩ => ?_
  rw [← List.append_assoc, WP.block_append_iff]
  refine WP.mono (red_ok z1 (.inl rfl) (x7_le z1)) fun s2 ⟨⟨K, e2⟩, h2, z2, k2⟩ => ?_
  rw [z1, e1] at e2
  refine WP.mono (neg_ok z2 (Nat.le_of_lt h2)) fun t ⟨e3, k3⟩ => ?_
  have e2 : num s a * num s b = val7 s2 + p * K := e2
  rw [e3]
  simp only [Op.Rel, e2]
  generalize val7 s2 = v at *
  split
  · exact ⟨by omega, (cg (J := 0) (K := K + 2) (y := 0) (by rw [Nat.mul_add]; omega)).trans rfl, kz (kz k1 k2) k3⟩
  · exact ⟨by omega, (cg (J := 0) (K := K + 1) (y := 0) (by rw [Nat.mul_add]; omega)).trans rfl, kz (kz k1 k2) k3⟩

theorem three_arith {r J T K v : Nat} (h : 2 * (r + p * J + p * T) = 3 * v + v % 2 * p) : 2 * r + p * (2 * J + 2 * T + 3 * K) = 3 * (v + p * K) + p * (v % 2) := by
  rw [Nat.mul_comm (v % 2)] at h
  simp only [Nat.mul_add, Nat.mul_left_comm p] at h ⊢
  omega

theorem mul32_ok {s : State} {a b : Addr} (w : Nat) (hA : Ptr s PA a 48) (hB : Ptr s PB b 48) :
    WP isa (.block (Op.body .mul32)) s fun t => regsVal t tl ≤ p ∧ Op.Rel (num s a) (num s b) w (regsVal t tl) .mul32 ∧ Keeps oR s t := by
  simp only [Op.body, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (prodC_ok hA hB) fun s1 ⟨e1, z1, k1⟩ => ?_
  rw [← List.append_assoc, WP.block_append_iff]
  refine WP.mono (red_ok z1 (.inl rfl) (x7_le z1)) fun s2 ⟨⟨K, e2⟩, h2, z2, k2⟩ => ?_
  rw [z1, e1] at e2
  have e2 : num s a * num s b = val7 s2 + p * K := e2
  rw [WP.block_append_iff]
  refine WP.mono (half3_ok z2 ?_) fun s3 ⟨⟨W, T, h3, h4, e3, e4⟩, k3⟩ => ?_
  · have h2 : regsVal s2 tl + 2 ^ 384 * (s2.gpr .x6).toNat ≤ 2 * (2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1) := Nat.le_of_lt h2
    omega_using [h2]
  have e5 : W + 2 ^ 384 * T = val7 s3 + p * T := top_arith rfl e4 rfl
  refine WP.mono (csub_end ((k3.gpr .x7 (by decide)).trans z2) ?_) fun t ⟨h, ⟨J, e6⟩, k4⟩ => ⟨h, ?_, kz (kz (kz k1 k2) k3) k4⟩
  · show _ ≤ 2 * (2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1)
    generalize val7 s3 = v at *
    omega_using [e4, h3, h4]
  · simp only [Op.Rel, e2]
    rw [e5, e6] at e3
    exact cg (J := 2 * J + 2 * T + 3 * K) (K := val7 s2 % 2) (three_arith e3)

/-! Sums -/

theorem keep2 {W : List Reg} {s t : State} (k : Keeps W s t) (a : Addr) : num t a = num s a := by rw [num, k.mem]

theorem add_x7 {s : State} (z : s.gpr .x7 = 0) {d : Reg} : WP isa (.block [.adc .x d .x7 .x7]) s fun t => (t.gpr d).toNat = s.c.toNat ∧ Keeps [d] s t := by
  refine WP.mono (adcz_ok z (x7_le z)) fun t ⟨e, k⟩ => ⟨?_, k⟩
  rw [e, z]; exact Nat.zero_add _

theorem addB_ok {s : State} {a b : Addr} (w : Nat) (hA : Ptr s PA a 48) (hB : Ptr s PB b 48) (ha : num s a ≤ p) (hb : num s b ≤ p) :
    WP isa (.block (Op.body .add)) s fun t => regsVal t tl ≤ p ∧ Op.Rel (num s a) (num s b) w (regsVal t tl) .add ∧ Keeps oR s t := by
  simp only [Op.body, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (z7_ok s) fun s1 ⟨z1, k1⟩ => ?_
  have K1 : Keeps oR s s1 := k1.mono (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (ld2_ok tl rfl (hA.of_keeps K1 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)) fun s2 ⟨e2, k2⟩ => ?_
  have K2 := kz K1 k2
  rw [WP.block_append_iff]
  refine WP.mono (ld2_ok d6 rfl (hB.of_keeps K2 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)) fun s3 ⟨e3, k3⟩ => ?_
  have K3 := kz K2 k3
  have z3 : s3.gpr .x7 = 0 := by rw [k3.gpr _ (by decide), k2.gpr _ (by decide), z1]
  rw [WP.block_append_iff]
  refine WP.mono (adn 384 tl tl d6) fun s4 ⟨e4, k4⟩ => ?_
  have K4 := kz K3 k4
  have z4 := (k4.gpr .x7 (by decide)).trans z3
  rw [WP.block_append_iff]
  refine WP.mono (add_x7 z4) fun s5 ⟨e5, k5⟩ => ?_
  have K5 := kz K4 k5
  have e2 : regsVal s2 tl = num s1 a := e2
  have e3 : regsVal s3 d6 = num s2 b := e3
  rw [regsVal_keep k3 (by decide), e2, e3, keep2 K2, keep2 K1] at e4
  have e6 : val7 s5 = num s a + num s b := by rw [val7, e5, regsVal_keep k5 (by decide), e4]
  refine WP.mono (csub_end ((k5.gpr .x7 (by decide)).trans z4) (by omega)) fun t ⟨h, ⟨J, e7⟩, k6⟩ => ⟨h, ?_, kz K5 k6⟩
  exact cg (J := J) (K := 0) (by omega)

theorem sub_arith {x : Nat} {b : Bool} (h2 : x = (2 ^ 64 + 0 - 0 - b.toNat) % 2 ^ 64) : x = if b then 2 ^ 64 - 1 else 0 := by
  subst h2; cases b <;> rfl

theorem sub_end {D A B P R : Nat} {b c : Bool} (hA : A ≤ P) (hP : P = 2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1) (hB : B ≤ P) (h1 : D + B = A + 2 ^ 384 * b.toNat) (hD : D < 2 ^ 384)
    (h3 : R + 2 ^ 384 * c.toNat = D + if b then P else 0) (hR : R < 2 ^ 384) : R ≤ P ∧ R + B = A + P * b.toNat := by
  have hc := Bool.toNat_le c
  cases b
  · simp only [Bool.toNat_false] at h1 ⊢; rw [ite_eq_right (by decide)] at h3; omega
  · simp only [Bool.toNat_true] at h1 ⊢; rw [ite_eq_left rfl] at h3; omega

theorem subB_ok {s : State} {a b : Addr} (w : Nat) (hA : Ptr s PA a 48) (hB : Ptr s PB b 48) (ha : num s a ≤ p) (hb : num s b ≤ p) :
    WP isa (.block (Op.body .sub)) s fun t => regsVal t tl ≤ p ∧ Op.Rel (num s a) (num s b) w (regsVal t tl) .sub ∧ Keeps oR s t := by
  simp only [Op.body, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (z7_ok s) fun s1 ⟨z1, k1⟩ => ?_
  have K1 : Keeps oR s s1 := k1.mono (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (ld2_ok tl rfl (hA.of_keeps K1 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)) fun s2 ⟨e2, k2⟩ => ?_
  have K2 := kz K1 k2
  rw [WP.block_append_iff]
  refine WP.mono (ld2_ok d6 rfl (hB.of_keeps K2 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)) fun s3 ⟨e3, k3⟩ => ?_
  have K3 := kz K2 k3
  have z3 : s3.gpr .x7 = 0 := by rw [k3.gpr _ (by decide), k2.gpr _ (by decide), z1]
  rw [WP.block_append_iff]
  refine WP.mono (sbn 384 tl tl d6) fun s4 ⟨e4, k4⟩ => ?_
  have K4 := kz K3 k4
  have z4 := (k4.gpr .x7 (by decide)).trans z3
  rw [WP.block_append_iff]
  refine WP.mono (sbc_ok s4 .x24 .x7 .x7) fun s5 ⟨e5, k5, _⟩ => ?_
  have K5 := kz K4 k5
  have e2 : regsVal s2 tl = num s1 a := e2
  have e3 : regsVal s3 d6 = num s2 b := e3
  rw [e3, regsVal_keep k3 (by decide), e2, keep2 K2, keep2 K1] at e4
  rw [z4] at e5
  rw [WP.block_append_iff]
  refine WP.mono (prime_ok (mask_eq (sub_arith e5))) fun s6 ⟨e6, k6⟩ => ?_
  have K6 := kz K5 k6
  refine WP.mono (adn 384 tl tl ps) fun t ⟨e7, k7⟩ => ?_
  rw [e6, regsVal_keep k6 (by decide), regsVal_keep k5 (by decide)] at e7
  obtain ⟨h1, h2⟩ := sub_end ha rfl hb e4 (tl_lt s4) e7 (tl_lt t)
  exact ⟨h1, cg (J := 0) (by rw [h2]; rfl), kz K6 k7⟩

/-! Sums of products -/

theorem more2_ok {s : State} (z : s.gpr .x7 = 0) {b : Addr} (hB : Ptr s PB b 48) (hV : regsVal s vs < 2 ^ 515) :
    WP isa (.block more2) s fun t => regsVal t vs = regsVal s vs + 2 * num s b ∧ regsVal t vs < 2 ^ 520 ∧ t.gpr .x7 = 0 ∧ Keeps fR s t := by
  simp only [more2, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (ld2_ok d6 rfl hB (by decide) (by decide) (by decide) (by decide) (by decide)) fun s1 ⟨e1, k1⟩ => ?_
  have K1 : Keeps fR s s1 := k1.mono (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (adn 384 d6 d6 d6) fun s2 ⟨e2, k2⟩ => ?_
  have K2 := kt K1 k2
  have z2 := (K2.gpr .x7 (by decide)).trans z
  rw [WP.block_append_iff]
  refine WP.mono (add_x7 z2) fun s3 ⟨e3, k3⟩ => ?_
  have K3 := kt K2 k3
  have z3 := (K3.gpr .x7 (by decide)).trans z
  refine WP.mono (adn 576 vs vs (ds ++ [.x7, .x7])) fun t ⟨e4, k4⟩ => ?_
  have K4 := kt K3 k4
  have e1 : regsVal s1 d6 = num s b := e1
  have hb := rlt 384 s1 d6
  have a3 : regsVal s3 vs = regsVal s vs := by rw [regsVal_keep k3 (by decide), regsVal_keep k2 (by decide), regsVal_keep k1 (by decide)]
  have b3 : regsVal s3 (ds ++ [.x7, .x7]) = 2 * num s b := by
    have : regsVal s3 (ds ++ [.x7, .x7]) = regsVal s3 d6 + 2 ^ 384 * (s3.gpr .x24).toNat := by
      rw [show (ds ++ [.x7, .x7] : List Reg) = d6 ++ [.x24, .x7, .x7] from rfl, regsVal_append]
      simp only [regsVal, z3, show (0 : BitVec 64).toNat = 0 from rfl]; rfl
    rw [this, e3, regsVal_keep k3 (by decide), e2, e1]; omega
  rw [a3, b3] at e4
  rw [e1] at hb
  have hc := Bool.toNat_le t.c
  refine ⟨?_, ?_, (K4.gpr .x7 (by decide)).trans z, K4⟩ <;> omega_using [e4, hb, hc, hV]

theorem sqr2_ok {s : State} {a b : Addr} (w : Nat) (hA : Ptr s PA a 48) (hB : Ptr s PB b 48) :
    WP isa (.block (Op.body .sqr2)) s fun t => regsVal t tl ≤ p ∧ Op.Rel (num s a) (num s b) w (regsVal t tl) .sqr2 ∧ Keeps oR s t := by
  simp only [Op.body, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (sqrC_ok hA) fun s1 ⟨e1, z1, k1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (red12_ok z1 (.inl rfl) (x7_le z1)) fun s2 ⟨⟨K, e2⟩, h2, k2⟩ => ?_
  have K2 := kz k1 k2
  rw [z1, e1] at e2
  have e2 : num s a * num s a = regsVal s2 vs + p * K := e2
  rw [WP.block_append_iff]
  refine WP.mono (more2_ok ((k2.gpr .x7 (by decide)).trans z1) (hB.of_keeps K2 (by decide)) h2) fun s3 ⟨e3, h3, z3, k3⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (red9_ok z3 h3) fun s4 ⟨⟨J, e4⟩, h4, k4⟩ => ?_
  refine WP.mono (csub_end ((k4.gpr .x7 (by decide)).trans z3) (Nat.le_of_lt h4)) fun t ⟨h, ⟨I, e5⟩, k5⟩ => ⟨h, ?_, kz (kz (kz K2 k3) k4) k5⟩
  rw [keep2 K2] at e3
  exact cg (J := I + J + K) (K := 0) (by rw [e2, Nat.mul_add, Nat.mul_add]; omega)

theorem moreW_ok {s : State} (z : s.gpr .x7 = 0) {b : Addr} (hB : Ptr s .x0 b 480) :
    WP isa (.block moreW) s fun t => regsVal t (tl ++ th) + 2 ^ 768 * (t.gpr .x20).toNat = regsVal s (tl ++ th) + wide s b ∧ (t.gpr .x20).toNat ≤ 1 ∧ t.gpr .x7 = 0 ∧ Keeps fR s t := by
  simp only [moreW, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (ld2_ok d6 rfl hB (by decide) (by decide) (by decide) (by decide) (by decide)) fun s1 ⟨e1, k1⟩ => ?_
  have K1 : Keeps fR s s1 := k1.mono (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (adn 384 tl tl d6) fun s2 ⟨e2, k2⟩ => ?_
  have K2 := kt K1 k2
  rw [WP.block_append_iff]
  refine WP.mono (ld2c_ok d6 rfl (hB.of_keeps K2 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)) fun s3 ⟨e3, k3, c3⟩ => ?_
  have K3 := kt K2 k3
  rw [WP.block_append_iff]
  refine WP.mono (adds_ok false th th d6 (.inl rfl) rfl rfl (by decide)) fun s4 ⟨e4, k4⟩ => ?_
  have K4 := kt K3 k4
  refine WP.mono (add_x7 ((K4.gpr .x7 (by decide)).trans z)) fun t ⟨e5, k5⟩ => ?_
  have K5 := kt K4 k5
  have hc := Bool.toNat_le s4.c
  refine ⟨?_, by rw [e5]; exact hc, (K5.gpr .x7 (by decide)).trans z, K5⟩
  have e4 : regsVal s4 th + 2 ^ 384 * s4.c.toNat = regsVal s3 th + regsVal s3 d6 + s3.c.toNat := e4
  have hw : wide s b = wordsVal s.mem b WIDE 6 + 2 ^ 384 * wordsVal s.mem b (WIDE + 48) 6 := by
    simp only [wide, wordsVal, Nat.add_assoc, Nat.reduceAdd]; omega_using []
  rw [c3] at e4
  rw [e1, regsVal_keep k1 (by decide)] at e2
  rw [e3, regsVal_keep k3 (by decide), regsVal_keep k2 (by decide), regsVal_keep k1 (by decide), K2.mem] at e4
  rw [tlh, tlh, hw, e5, regsVal_keep k5 (by decide), regsVal_keep k5 (by decide), regsVal_keep k4 (by decide), regsVal_keep k3 (by decide)]
  have e2 : regsVal s2 tl + 2 ^ 384 * s2.c.toNat = regsVal s tl + wordsVal s.mem b WIDE 6 := e2
  have e4 : regsVal s4 th + 2 ^ 384 * s4.c.toNat = regsVal s th + wordsVal s.mem b (WIDE + 48) 6 + s2.c.toNat := e4
  omega_using [e2, e4]

theorem mulw_ok {s : State} {a b w : Addr} (hA : Ptr s PA a 48) (hB : Ptr s PB b 48) (hW : Ptr s .x0 w 480) :
    WP isa (.block (Op.body .mulw)) s fun t => regsVal t tl ≤ p ∧ Op.Rel (num s a) (num s b) (wide s w) (regsVal t tl) .mulw ∧ Keeps oR s t := by
  simp only [Op.body, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (prodC_ok hA hB) fun s1 ⟨e1, z1, k1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (moreW_ok z1 (hW.of_keeps k1 (by decide))) fun s2 ⟨e2, h2, z2, k2⟩ => ?_
  refine WP.mono (redc_ok z2 (.inr rfl) h2) fun t ⟨h, e3, k3⟩ => ⟨Nat.le_of_lt h, ?_, kz (kz k1 k2) k3⟩
  rw [e2, e1, wide, k1.mem] at e3
  exact e3

/-! ## Steps -/

/-! ## The area -/

open VG.Proof.Fe58.AArch64 (T M Ar Fr look Kp ex ix_at nW)

/-- A number in registers. -/
def rv (g : Reg → BitVec 64) : List Reg → Nat
  | [] => 0
  | r :: rs => (g r).toNat + 2 ^ 64 * rv g rs

theorem regsVal_rv (s : State) : ∀ rs, regsVal s rs = rv s.gpr rs
  | [] => rfl
  | _ :: rs => congrArg (_ + 2 ^ 64 * ·) (regsVal_rv s rs)

/-- A number in the area's words. -/
def wv (w : Nat → BitVec 64) (u : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (w u).toNat + 2 ^ 64 * wv w (u + 1) k

theorem wv_congr {w w' : Nat → BitVec 64} : ∀ {k u : Nat}, (∀ i, u ≤ i → i < u + k → w' i = w i) → wv w' u k = wv w u k
  | 0, _, _ => rfl
  | k + 1, u, h => by
    rw [wv, wv, h u (Nat.le_refl _) (by omega), wv_congr fun i h1 h2 => h i (by omega) (by omega)]

theorem words_wv {b : Addr} {s : State} {q : Addr} {u : Nat} (hq : q = b + BitVec.ofNat 64 (8 * u)) (k d : Nat) (hd : d % 8 = 0) (hk : u + d / 8 + k ≤ 512) :
    wordsVal s.mem q d k = wv (look b s).w (u + d / 8) k := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    have e : word s.mem q d = word s.mem b (8 * (u + d / 8)) := by
      show s.mem.readW (q + BitVec.ofNat 64 d) 64 = s.mem.readW (b + BitVec.ofNat 64 (8 * (u + d / 8))) 64
      rw [hq, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * u + d = 8 * (u + d / 8) by omega]
    rw [wordsVal, wv, ih (d + 8) (by omega) (by omega), VG.Proof.Fe58.AArch64.look_w (by omega), show u + (d + 8) / 8 = u + d / 8 + 1 by omega, e]

/-- Code on registers that only reads the memory. -/
theorem keep_kp {b : Addr} {l : List Instr} {s : State} {W : List Reg} {P : (Reg → BitVec 64) → Prop} (hv : ∀ i ∈ l, (vdstOf i).isNone = true)
    (h : WP isa (.block l) s fun t => P t.gpr ∧ Keeps W s t) : WP isa (.block l) s fun t => (P (look b t).g ∧ Kp W (fun _ => False) (look b s) (look b t)) ∧ Fr b s t := by
  obtain ⟨tr, t, et, q, k⟩ := h
  refine ⟨tr, t, et, ⟨q, k.gpr, funext fun r => Exec.vec (c := .block l) (r := r) (fun i hi => vclobbers_of_isNone (hv i hi) r) et, fun i _ => ?_⟩, k.rd, k.wr, k.sp, k.mem ▸ VG.Proof.Weierstrass.Unch.refl _ _ _⟩
  show (if i < 512 then word t.mem b (8 * i) else 0) = if i < 512 then word s.mem b (8 * i) else 0
  rw [k.mem]

theorem T.keep {b : Addr} {l : List Instr} {m : M} {W : List Reg} {P : (Reg → BitVec 64) → Prop} (hv : ∀ i ∈ l, (vdstOf i).isNone = true)
    (h : ∀ s, Ar b s → look b s = m → WP isa (.block l) s fun t => P t.gpr ∧ Keeps W s t) : T b (.block l) m fun m' => P m'.g ∧ Kp W (fun _ => False) m m' :=
  fun s hs hm => hm ▸ keep_kp hv (h s hs hm)

theorem ptr_at {b : Addr} {s : State} (h : Ar b s) {r : Reg} {u n : Nat} (hr : s.gpr r = b + BitVec.ofNat 64 (8 * u)) (hn : 8 * u + n ≤ 4096) :
    Ptr s r (b + BitVec.ofNat 64 (8 * u)) n := by
  refine ⟨hr, fun d hd => ?_, by omega⟩
  obtain ⟨R, hR, hc⟩ := h.wr (8 * u + d) 8 (by omega) (by decide)
  refine ⟨R, List.mem_append_right _ hR, ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hc

theorem body_vec : ∀ k : Op, ∀ i ∈ k.body, (vdstOf i).isNone = true := by
  intro k; cases k <;> decide +kernel

section
variable {b : Addr}

/-- Whether a function has two operands. -/
def _root_.VG.Impl.P384.AArch64.Op.two : Op → Bool
  | .sqr | .wsqr => false
  | _ => true

/-- A function's registers: where its operands and its result are. -/
structure Args (b : Addr) (m : M) (u v : Nat) : Prop where
  pa : m.g PA = b + BitVec.ofNat 64 (8 * u)
  pb : m.g PB = b + BitVec.ofNat 64 (8 * v)
  x0 : m.g .x0 = b
  hu : u + 6 ≤ 512
  hv : v + 6 ≤ 512

theorem body_ok {k : Op} (hk : k.wide = false) {m : M} {u v : Nat} (h : Args b m u v) (ha : wv m.w u 6 ≤ p) (hb : k.two = true → wv m.w v 6 ≤ p) :
    T b (.block k.body) m fun m' => (rv m'.g tl ≤ p ∧ Op.Rel (wv m.w u 6) (wv m.w v 6) (wv m.w 48 12) (rv m'.g tl) k) ∧ Kp oR (fun _ => False) m m' := by
  refine T.keep (P := fun g => rv g tl ≤ p ∧ Op.Rel (wv m.w u 6) (wv m.w v 6) (wv m.w 48 12) (rv g tl) k) (body_vec k) fun s hs hm => ?_
  subst hm
  have pA := ptr_at hs h.pa (n := 48) (by have := h.hu; omega)
  have pB := ptr_at hs h.pb (n := 48) (by have := h.hv; omega)
  have p0 := ptr_at hs (u := 0) (n := 480) (h.x0.trans (BitVec.add_zero b).symm) (by decide)
  have eA : num s _ = _ := words_wv (b := b) (s := s) (u := u) rfl 6 0 rfl (by have := h.hu; omega)
  have eB : num s _ = _ := words_wv (b := b) (s := s) (u := v) rfl 6 0 rfl (by have := h.hv; omega)
  have eW : wide s _ = _ := words_wv (b := b) (s := s) (u := 0) rfl 12 384 rfl (by decide)
  rw [show u + 0 / 8 = u from rfl] at eA
  rw [show v + 0 / 8 = v from rfl] at eB
  rw [← eA] at ha ⊢
  rw [← eB] at hb ⊢
  rw [show 48 = 0 + 384 / 8 from rfl, ← eW]
  generalize b + BitVec.ofNat 64 (8 * u) = qA at *
  generalize b + BitVec.ofNat 64 (8 * v) = qB at *
  generalize b + BitVec.ofNat 64 (8 * 0) = qW at *
  have h : WP isa (.block k.body) s fun t => regsVal t tl ≤ p ∧ Op.Rel (num s qA) (num s qB) (wide s qW) (regsVal t tl) k ∧ Keeps oR s t := by
    cases k
    case mul => exact mul_ok _ pA pB
    case muln => exact muln_ok _ pA pB
    case mul32 => exact mul32_ok _ pA pB
    case mulw => exact mulw_ok pA pB p0
    case sqr => exact sqrB_ok _ pA
    case sqr2 => exact sqr2_ok _ pA pB
    case add => exact addB_ok _ pA pB ha (hb rfl)
    case sub => exact subB_ok _ pA pB ha (hb rfl)
    case wmul => cases hk
    case wsqr => cases hk
  refine WP.mono h fun t ⟨h1, h2, h3⟩ => ?_
  rw [regsVal_rv] at h1 h2
  exact ⟨⟨h1, h2⟩, h3⟩

theorem wbody_ok {k : Op} (hk : k.wide = true) {m : M} {u v : Nat} (h : Args b m u v) :
    T b (.block k.body) m fun m' => rv m'.g (tl ++ th) = wv m.w u 6 * wv m.w (if k = .wmul then v else u) 6 ∧ Kp oR (fun _ => False) m m' := by
  refine T.keep (P := fun g => rv g (tl ++ th) = wv m.w u 6 * wv m.w (if k = .wmul then v else u) 6) (body_vec k) fun s hs hm => ?_
  subst hm
  have pA := ptr_at hs h.pa (n := 48) (by have := h.hu; omega)
  have pB := ptr_at hs h.pb (n := 48) (by have := h.hv; omega)
  have eA : num s _ = _ := words_wv (b := b) (s := s) (u := u) rfl 6 0 rfl (by have := h.hu; omega)
  have eB : num s _ = _ := words_wv (b := b) (s := s) (u := v) rfl 6 0 rfl (by have := h.hv; omega)
  rw [show u + 0 / 8 = u from rfl] at eA
  rw [show v + 0 / 8 = v from rfl] at eB
  cases k
  case wmul =>
    rw [ite_eq_left rfl, ← eA, ← eB]
    exact WP.mono (prodC_ok pA pB) fun t ⟨h1, _, h3⟩ => ⟨(regsVal_rv t _).symm.trans h1, h3⟩
  case wsqr =>
    rw [ite_eq_right (by decide), ← eA]
    exact WP.mono (sqrC_ok pA) fun t ⟨h1, _, h3⟩ => ⟨(regsVal_rv t _).symm.trans h1, h3⟩
  all_goals cases hk

theorem st2_ok {n : Reg} {u : Nat} : ∀ (rs : List Reg) {o k : Nat} {m : M}, rs.length % 2 = 0 → m.g n = b + BitVec.ofNat 64 (8 * u) → o = 8 * k → u + k + rs.length ≤ 512 → k + rs.length ≤ 64 →
    T b (.block (st2 n rs o)) m fun m' => wv m'.w (u + k) rs.length = rv m.g rs ∧ Kp [] (fun i => u + k ≤ i ∧ i < u + k + rs.length) m m'
  | [], _, _, m, _, _, _, _, _ => T.nil ⟨rfl, Kp.refl _ _ _⟩
  | [_], _, _, _, h, _, _, _, _ => absurd h (by simp)
  | t :: t' :: rs, o, k, m, hl, hn, ho, h1, h2 => by
    simp only [List.length_cons] at hl h1 h2 ⊢
    refine T.cons (m' := (m.put (u + k) (m.g t)).put (u + (k + 1)) (m.g t')) ?_ (T.mono (st2_ok rs (o := o + 16) (k := k + 2) (by omega) hn (by omega) (by omega) (by omega)) fun m' ⟨e, kp⟩ => ⟨?_, fun r hr => kp.g r hr, kp.v, fun i hi => ?_⟩)
    · simp only [ex, ite_eq_left_of_eq_true _ _ (eq_true (show o ≤ 504 by omega)), ix_at hn k ho (by omega), ix_at hn (k + 1) (show o + 8 = 8 * (k + 1) by omega) (by omega)]
    · rw [wv, wv, rv, rv, show u + k + 1 + 1 = u + (k + 2) by omega, e, kp.w _ (by omega), kp.w _ (by omega)]
      simp only [M.put, show ¬ u + k = u + (k + 1) by omega, show u + k + 1 = u + (k + 1) by omega, ite_true, ite_false]
    · rw [kp.w i (by omega)]
      simp only [M.put, show ¬ i = u + (k + 1) by omega, show ¬ i = u + k by omega, ite_false]

/-! ## Steps -/

variable {q : Nat} [NeZero q]

/-- The number in slot `n`. -/
def sl (m : M) (n : Nat) : Nat := wv m.w (6 * n) (if n = 8 then 12 else 6)

theorem fa (x y : Nat) : Fin.ofNat q (x + y) = Fin.ofNat q x + Fin.ofNat q y := Fin.ext (Nat.add_mod x y q)
theorem fm (x y : Nat) : Fin.ofNat q (x * y) = Fin.ofNat q x * Fin.ofNat q y := Fin.ext (Nat.mul_mod x y q)

/-- A step's result, for the slots' elements; `h` is a half. -/
def evS (h : Fin q) (E : Nat → Fin q) (s : Step) : Fin q :=
  match s.k with
  | .mul | .wmul => E s.a * E s.b
  | .muln => - (E s.a * E s.b)
  | .mul32 => 3 * h * (E s.a * E s.b)
  | .mulw => E s.a * E s.b + E 8
  | .sqr | .wsqr => E s.a * E s.a
  | .sqr2 => E s.a * E s.a + 2 * E s.b
  | .add => E s.a + E s.b
  | .sub => E s.a - E s.b

/-- The slots a step reads. -/
def rdS (s : Step) : List Nat := s.a :: (if s.k.two then [s.b] else []) ++ if s.k = .mulw then [8] else []

def okN (n : Nat) : Bool := n < 85 && n != 8 && n != 9
def okS (s : Step) : Bool := (if s.k.wide then s.o == 8 else okN s.o) && okN s.a && okN s.b

def upd (E : Nat → Fin q) (o : Nat) (x : Fin q) : Nat → Fin q := fun n => if n = o then x else E n

/-- The slots' elements. -/
structure Sv (E : Nat → Fin q) (V : List Nat) (m : M) : Prop where
  ok : ∀ n ∈ V, n = 8 ∨ okN n = true
  le : ∀ n ∈ V, n ≠ 8 → sl m n ≤ p
  el : ∀ n ∈ V, Fin.ofNat q (sl m n) = E n

/-- The words a step writes. -/
def wrS (o : Nat) : Nat → Prop := fun i => 6 * o ≤ i ∧ i < 6 * o + if o = 8 then 12 else 6

/-- The registers steps change. -/
def stepR : List Reg := [PO, PA, PB, .x30, .x16, .x17] ++ oR

theorem Sv.out {E : Nat → Fin q} {V : List Nat} {m m' : M} (h : Sv E V m) {o : Nat} {x : Fin q} (ho : o = 8 ∨ okN o = true) (k : ∀ i, ¬ wrS o i → m'.w i = m.w i)
    (hl : o ≠ 8 → sl m' o ≤ p) (hx : Fin.ofNat q (sl m' o) = x) : Sv (upd E o x) (o :: V) m' := by
  have e : ∀ n ∈ o :: V, n ≠ o → n ∈ V ∧ sl m' n = sl m n := fun n hn hne => by
    have hn := (List.mem_cons.mp hn).resolve_left hne
    refine ⟨hn, wv_congr fun i h1 h2 => k i ?_⟩
    have := h.ok n hn
    simp only [okN, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at this ho
    simp only [wrS]
    split at h2 <;> split <;> omega
  refine ⟨fun n hn => ?_, fun n hn h8 => ?_, fun n hn => ?_⟩
  · rcases List.mem_cons.mp hn with rfl | hn
    · exact ho
    · exact h.ok n hn
  · by_cases c : n = o
    · subst c; exact hl h8
    · rw [(e n hn c).2]; exact h.le n (e n hn c).1 h8
  · by_cases c : n = o
    · subst c; simp only [upd, ite_true]; exact hx
    · simp only [upd, c, ite_false]; rw [(e n hn c).2]; exact h.el n (e n hn c).1

/-- What a function leaves, in the field. -/
theorem rel_ev (hq : q = p) {h : Fin q} (hh : 2 * h = 1) {E : Nat → Fin q} {s : Step} {a b w r : Nat} (ha : Fin.ofNat q a = E s.a) (hb : s.k.two = true → Fin.ofNat q b = E s.b)
    (hw : s.k = .mulw → Fin.ofNat q w = E 8) (hr : Op.Rel a b w r s.k) : Fin.ofNat q r = evS h E s := by
  obtain ⟨k, o, x, y⟩ := s
  have f : ∀ {u v : Nat}, u % p = v % p → Fin.ofNat q u = Fin.ofNat q v := fun {u v} c => Fin.ext (show u % q = v % q by rw [hq]; exact c)
  have o2 : Fin.ofNat q 2 = 2 := rfl
  have o3 : Fin.ofNat q 3 = 3 := rfl
  cases k <;> simp only [Op.Rel, evS] at hr ⊢
  case mul => rw [f hr.2, fm, ha, hb rfl]
  case muln =>
    have e : Fin.ofNat q (r + a * b) = 0 := f (v := 0) hr
    rw [fa, fm, ha, hb rfl] at e
    grind
  case mul32 =>
    have e := f hr
    rw [fm, fm, fm, ha, hb rfl, o2, o3] at e
    grind
  case mulw => rw [f hr, fa, fm, ha, hb rfl, hw rfl]
  case sqr => rw [f hr.2, fm, ha]
  case sqr2 => rw [f hr, fa, fm, fm, ha, hb rfl, o2]
  case add => rw [f hr, fa, ha, hb rfl]
  case sub =>
    have e := f hr
    rw [fa, ha, hb rfl] at e
    grind

theorem kp_st {R : List Reg} {X Y : Nat → Prop} {m n m1 m2 : M} (kn : Kp [PO, PA, PB, .x30, .x16, .x17] nW m n) (k1 : Kp oR nW n m1) (k2 : Kp [] X m1 m2)
    (hR : ∀ r ∈ [PO, PA, PB, .x30, .x16, .x17] ++ oR, r ∈ R) (hX : ∀ i, X i → Y i) : Kp R Y m m2 :=
  ((kn.mono (fun r h => hR r (List.mem_append_left _ h)) fun _ h => absurd h id).trans k1 (fun r h => hR r (List.mem_append_right _ h)) fun _ h => absurd h id).trans k2
    (fun _ h => absurd h List.not_mem_nil) hX

theorem okS_lt {s : Step} (hs : okS s = true) : s.o < 85 ∧ s.a < 85 ∧ s.b < 85 := by
  simp only [okS, Bool.and_eq_true] at hs
  obtain ⟨⟨ho, ha⟩, hb⟩ := hs
  have nN : ∀ {n}, okN n = true → n < 85 := fun {n} h => by
    simp only [okN, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h; omega
  refine ⟨?_, nN ha, nN hb⟩
  split at ho
  · have := eq_of_beq ho; omega
  · exact nN ho

/-- A step's operation, from where its pointers point: in a function (returning with `x30` as it was) or inline. -/
theorem stepCore (hq : q = p) {h : Fin q} (hh : 2 * h = 1) {E : Nat → Fin q} {V : List Nat} {m n : M}
    (hV : Sv E V m) {s : Step} (hs : okS s = true) (hr : ∀ n ∈ rdS s, n ∈ V)
    (kn : Kp [PO, PA, PB, .x30, .x16, .x17] nW m n) (gO : n.g PO = b + BitVec.ofNat 64 (8 * (6 * s.o)))
    (gA : Args b n (6 * s.a) (6 * s.b)) (wn : n.w = m.w) :
    T b (.block s.k.code) n fun m' => m'.g .x30 = n.g .x30 ∧
      (Sv (upd E s.o (evS h E s)) (s.o :: V) m' ∧ Kp stepR (wrS s.o) m m' ∧ (s.k = .mul ∨ s.k = .sqr → sl m' s.o < p)) := by
  simp only [okS, Bool.and_eq_true] at hs
  obtain ⟨⟨ho, ha⟩, hb⟩ := hs
  have nN : ∀ {n}, okN n = true → n < 85 ∧ n ≠ 8 ∧ n ≠ 9 := fun {n} h => by
    simp only [okN, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h; omega
  have hA := nN ha
  have hB := nN hb
  have hO : s.o < 85 := by
    split at ho
    · have := eq_of_beq ho; omega
    · exact (nN ho).1
  have s6 : ∀ {n}, n ≠ 8 → ∀ m : M, sl m n = wv m.w (6 * n) 6 := fun {n} h m => by rw [sl, ite_eq_right h]
  have ma : s.a ∈ V := hr _ (by simp [rdS])
  have mb : s.k.two = true → s.b ∈ V := fun h => hr _ (by simp [rdS, h])
  have mw : s.k = .mulw → 8 ∈ V := fun h => hr _ (by simp [rdS, h])
  refine T.app ?_
  cases hk : s.k.wide
  case false =>
    rw [hk] at ho
    have h8 := nN ho
    refine T.mono (body_ok hk gA (by rw [wn, ← s6 hA.2.1]; exact hV.le _ ma hA.2.1) fun h => by rw [wn, ← s6 hB.2.1]; exact hV.le _ (mb h) hB.2.1) fun m1 ⟨⟨l1, r1⟩, k1⟩ => ?_
    rw [ite_eq_right Bool.false_ne_true]
    refine T.mono (st2_ok (u := 6 * s.o) tl (k := 0) rfl ((k1.g _ (by decide)).trans gO) rfl (by have : tl.length = 6 := rfl; omega) (by decide)) fun m2 ⟨e2, k2⟩ => ⟨?_, ?_⟩
    · rw [k2.g _ (by decide), k1.g _ (by decide)]
    have e2 : sl m2 s.o = rv m1.g tl := (s6 h8.2.1 m2).trans e2
    have K : Kp stepR (wrS s.o) m m2 := kp_st kn k1 k2 (by decide) fun i hi => by
      have : tl.length = 6 := rfl
      simp only [wrS, h8.2.1, ite_false]
      omega
    refine ⟨hV.out (.inr ho) K.w (fun _ => e2 ▸ l1) ?_, K, ?_⟩ <;> rw [e2]
    · rw [wn] at r1
      exact rel_ev hq hh ((s6 hA.2.1 m) ▸ hV.el _ ma) (fun h => (s6 hB.2.1 m) ▸ hV.el _ (mb h)) (fun h => hV.el _ (mw h)) r1
    · rintro (e | e) <;> rw [e] at r1 <;> exact r1.1
  case true =>
    rw [hk] at ho
    have ho : s.o = 8 := eq_of_beq ho
    refine T.mono (wbody_ok hk gA) fun m1 ⟨r1, k1⟩ => ?_
    rw [ite_eq_left rfl]
    refine T.mono (st2_ok (u := 0) (tl ++ th) (k := 48) rfl ((k1.g _ (by decide)).trans (gA.x0.trans (BitVec.add_zero b).symm)) rfl (by decide) (by decide)) fun m2 ⟨e2, k2⟩ => ⟨?_, ?_⟩
    · rw [k2.g _ (by decide), k1.g _ (by decide)]
    have e2 : sl m2 s.o = rv m1.g (tl ++ th) := by rw [ho]; exact e2
    have K : Kp stepR (wrS s.o) m m2 := kp_st kn k1 k2 (by decide) fun i hi => by
      have : (tl ++ th).length = 12 := rfl
      simp only [wrS, ho, ite_true]
      omega
    refine ⟨hV.out (.inl ho) K.w (fun h => absurd ho h) ?_, K, fun e => by rcases e with e | e <;> rw [e] at hk <;> cases hk⟩
    rw [e2, r1, wn, fm, ← s6 hA.2.1, hV.el _ ma]
    cases k : s.k <;> rw [k] at hk mb <;> first | cases hk | skip
    · rw [ite_eq_left rfl, ← s6 hB.2.1, hV.el _ (mb rfl), evS, k]
    · rw [ite_eq_right (by decide), ← s6 hA.2.1, hV.el _ ma, evS, k]

theorem step_ok (hq : q = p) {h : Fin q} (hh : 2 * h = 1) {E : Nat → Fin q} {V : List Nat} {m : M} (h0 : m.g .x0 = b)
    (hV : Sv E V m) {s : Step} (hs : okS s = true) (hr : ∀ n ∈ rdS s, n ∈ V) :
    T b (Impl.P384.AArch64.step s) m fun m' => Sv (upd E s.o (evS h E s)) (s.o :: V) m' ∧ Kp stepR (wrS s.o) m m' ∧ (s.k = .mul ∨ s.k = .sqr → sl m' s.o < p) := by
  obtain ⟨hO, hA, hB⟩ := okS_lt hs
  have e48 : ∀ n, b + BitVec.ofNat 64 (48 * n) = b + BitVec.ofNat 64 (8 * (6 * n)) := fun n => by rw [show 48 * n = 8 * (6 * n) by omega]
  refine T.seq (T.cons (by simp only [ex, show 48 * s.o < 4096 by omega, ite_true]; rfl) <| T.cons (by simp only [ex, show 48 * s.a < 4096 by omega, ite_true]; rfl) <|
    T.cons (by simp only [ex, show 48 * s.b < 4096 by omega, ite_true]; rfl) <| T.nil <| T.call fun n g2 v2 w2 => ?_)
  have kn : Kp [PO, PA, PB, .x30, .x16, .x17] nW m n := ⟨fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [g2 r hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2]
    simp only [M.set, hr.1, hr.2.1, hr.2.2.1, ite_false], v2, fun i _ => congrFun w2 i⟩
  have gp : n.g PO = b + BitVec.ofNat 64 (8 * (6 * s.o)) ∧ Args b n (6 * s.a) (6 * s.b) := by
    refine ⟨?_, ?_, ?_, (kn.g _ (by decide)).trans h0, by omega, by omega⟩
    · rw [g2 _ (by decide) (by decide) (by decide), ← e48, ← h0]; rfl
    · rw [g2 _ (by decide) (by decide) (by decide), ← e48, ← h0]; rfl
    · rw [g2 _ (by decide) (by decide) (by decide), ← e48, ← h0]; rfl
  have wn : n.w = m.w := w2
  clear g2 v2 w2
  obtain ⟨gO, gA⟩ := gp
  exact stepCore hq hh hV hs hr kn gO gA wn

/-- A step inline: its pointers, then its operation. -/
theorem stepI_ok (hq : q = p) {h : Fin q} (hh : 2 * h = 1) {E : Nat → Fin q} {V : List Nat} {m : M} (h0 : m.g .x0 = b)
    (hV : Sv E V m) {s : Step} (hs : okS s = true) (hr : ∀ n ∈ rdS s, n ∈ V) :
    T b (.block (s.ptrs ++ s.k.code)) m fun m' => Sv (upd E s.o (evS h E s)) (s.o :: V) m' ∧ Kp stepR (wrS s.o) m m' ∧ (s.k = .mul ∨ s.k = .sqr → sl m' s.o < p) := by
  obtain ⟨hO, hA, hB⟩ := okS_lt hs
  have e48 : ∀ n, b + BitVec.ofNat 64 (48 * n) = b + BitVec.ofNat 64 (8 * (6 * n)) := fun n => by rw [show 48 * n = 8 * (6 * n) by omega]
  refine T.cons (by simp only [ex, show 48 * s.o < 4096 by omega, ite_true]; rfl) <| T.cons (by simp only [ex, show 48 * s.a < 4096 by omega, ite_true]; rfl) <|
    T.cons (by simp only [ex, show 48 * s.b < 4096 by omega, ite_true]; rfl) ?_
  refine T.mono (stepCore hq hh hV hs hr ⟨fun r hr => ?_, rfl, fun _ _ => rfl⟩ ?_ ⟨?_, ?_, by rw [← h0]; rfl, by omega, by omega⟩ rfl) fun _ q => q.2
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [M.set, hr.1, hr.2.1, hr.2.2.1, ite_false]
  all_goals first
    | (rw [← e48, ← h0]; rfl)

/-! ## Lists of steps -/

/-- The elements after steps. -/
def evs (h : Fin q) (E : Nat → Fin q) : List Step → Nat → Fin q
  | [] => E
  | s :: ss => evs h (upd E s.o (evS h E s)) ss

/-- The steps read only slots with an element, those of `V` and their own. -/
def okSs (V : List Nat) : List Step → Bool
  | [] => true
  | s :: ss => okS s && (rdS s).all V.contains && okSs (s.o :: V) ss

/-- The slots with an element after steps. -/
def outV (V : List Nat) : List Step → List Nat
  | [] => V
  | s :: ss => outV (s.o :: V) ss

/-- The words that steps write. -/
def wrSs (ss : List Step) : Nat → Prop := fun i => ∃ s ∈ ss, wrS s.o i

/-- The slots whose numbers are below `p`: those last written by a product or a square. -/
def ltV (L : List Nat) : List Step → List Nat
  | [] => L
  | s :: ss => ltV (if s.k = .mul ∨ s.k = .sqr then s.o :: L else L.filter (· ≠ s.o)) ss

def Lt (L : List Nat) (m : M) : Prop := ∀ n ∈ L, okN n = true ∧ sl m n < p

theorem Lt.step {L : List Nat} {m m' : M} {s : Step} (h : Lt L m) (hs : okS s = true) (k : ∀ i, ¬ wrS s.o i → m'.w i = m.w i) (hl : s.k = .mul ∨ s.k = .sqr → sl m' s.o < p) :
    Lt (if s.k = .mul ∨ s.k = .sqr then s.o :: L else L.filter (· ≠ s.o)) m' := by
  have old (n : Nat) (hn : n ∈ L) (ho : n ≠ s.o) : okN n = true ∧ sl m' n < p := by
    obtain ⟨o, l⟩ := h n hn
    have o' := o
    simp only [okN, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at o'
    refine ⟨o, ?_⟩
    rw [sl, ite_eq_right o'.1.2] at l ⊢
    rwa [wv_congr fun i h1 h2 => k i fun ⟨w1, w2⟩ => by split at w2 <;> omega]
  split
  · rename_i hk
    intro n hn
    by_cases e : n = s.o
    · subst e
      refine ⟨?_, hl hk⟩
      simp only [okS, Bool.and_eq_true] at hs
      have := hs.1.1
      rcases hk with hk | hk <;> rw [hk] at this <;> exact this
    · exact old n ((List.mem_cons.mp hn).resolve_left e) e
  · intro n hn
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hn
    exact old n h1 (of_decide_eq_true h2)

theorem steps_ok (hq : q = p) {h : Fin q} (hh : 2 * h = 1) : ∀ (ss : List Step) {E : Nat → Fin q} {V L : List Nat} {m : M}, m.g .x0 = b → Sv E V m → Lt L m → okSs V ss = true →
    T b (steps ss) m fun m' => Sv (evs h E ss) (outV V ss) m' ∧ Lt (ltV L ss) m' ∧ Kp stepR (wrSs ss) m m'
  | [], _, _, _, _, _, hV, hL, _ => T.nil ⟨hV, hL, Kp.refl _ _ _⟩
  | s :: ss, E, V, L, m, h0, hV, hL, hs => by
    simp only [okSs, Bool.and_eq_true] at hs
    obtain ⟨⟨h1, h3⟩, h4⟩ := hs
    have one : T b (Impl.P384.AArch64.step s) m fun m' => Sv (upd E s.o (evS h E s)) (s.o :: V) m' ∧ Lt (if s.k = .mul ∨ s.k = .sqr then s.o :: L else L.filter (· ≠ s.o)) m' ∧ Kp stepR (wrSs (s :: ss)) m m' :=
      T.mono (step_ok hq hh h0 hV h1 fun n hn => by simpa using List.all_eq_true.mp h3 n hn) fun m' ⟨q, k, l⟩ =>
        ⟨q, hL.step h1 k.w l, k.mono (fun _ h => h) fun j hj => ⟨s, List.mem_cons_self, hj⟩⟩
    match ss, h4 with
    | [], _ => exact one
    | s' :: ss, h4 =>
      refine T.seq (T.mono one fun m₁ ⟨q, l, k⟩ => T.mono (steps_ok hq hh (s' :: ss) ((k.g _ (by decide)).trans h0) q l h4) fun m₂ ⟨q', l', k'⟩ =>
        ⟨q', l', k.trans k' (fun _ h => h) fun j ⟨x, hx, hj⟩ => ⟨x, List.mem_cons_of_mem _ hx, hj⟩⟩)

/-- Steps inline, one after the other. -/
def stepsI (ss : List Step) : List Instr := ss.flatMap fun s => s.ptrs ++ s.k.code

theorem stepsI_ok (hq : q = p) {h : Fin q} (hh : 2 * h = 1) : ∀ (ss : List Step) {E : Nat → Fin q} {V L : List Nat} {m : M}, m.g .x0 = b → Sv E V m → Lt L m → okSs V ss = true →
    T b (.block (stepsI ss)) m fun m' => Sv (evs h E ss) (outV V ss) m' ∧ Lt (ltV L ss) m' ∧ Kp stepR (wrSs ss) m m'
  | [], _, _, _, _, _, hV, hL, _ => T.nil ⟨hV, hL, Kp.refl _ _ _⟩
  | s :: ss, E, V, L, m, h0, hV, hL, hs => by
    simp only [okSs, Bool.and_eq_true] at hs
    obtain ⟨⟨h1, h3⟩, h4⟩ := hs
    show T b (.block ((s.ptrs ++ s.k.code) ++ stepsI ss)) m _
    exact T.app (T.mono (stepI_ok hq hh h0 hV h1 fun n hn => by simpa using List.all_eq_true.mp h3 n hn) fun m₁ ⟨q, k, l⟩ =>
      T.mono (stepsI_ok hq hh ss ((k.g _ (by decide)).trans h0) q (hL.step h1 k.w l) h4) fun m₂ ⟨q', l', k'⟩ =>
        ⟨q', l', (k.mono (fun _ h => h) fun j hj => ⟨s, List.mem_cons_self, hj⟩).trans k' (fun _ h => h) fun j ⟨x, hx, hj⟩ => ⟨x, List.mem_cons_of_mem _ hx, hj⟩⟩)

/-- The element in slot `n`. -/
abbrev ev (q : Nat) [NeZero q] (m : M) (n : Nat) : Fin q := Fin.ofNat q (sl m n)

/-- The slots' numbers are in their bounds. -/
def Bd (V : List Nat) (m : M) : Prop := ∀ n ∈ V, n ≠ 8 → sl m n ≤ p

theorem steps_lt (hq : q = p) {h : Fin q} (hh : 2 * h = 1) (ss : List Step) {V : List Nat} {m : M} (h0 : m.g .x0 = b) (hB : Bd V m)
    (hs : (V.all okN && okSs V ss) = true) :
    T b (steps ss) m fun m' => Bd (outV V ss) m' ∧ (∀ n ∈ outV V ss, ev q m' n = evs h (ev q m) ss n) ∧ (∀ n ∈ ltV [] ss, sl m' n < p) ∧ Kp stepR (wrSs ss) m m' := by
  rw [Bool.and_eq_true] at hs
  exact T.mono (steps_ok hq hh ss h0 ⟨fun n hn => .inr (List.all_eq_true.mp hs.1 n hn), hB, fun _ _ => rfl⟩ (fun _ h => absurd h (by simp)) hs.2)
    fun m' ⟨q, l, k⟩ => ⟨q.le, q.el, fun n hn => (l n hn).2, k⟩

theorem steps_ev (hq : q = p) {h : Fin q} (hh : 2 * h = 1) (ss : List Step) {V : List Nat} {m : M} (h0 : m.g .x0 = b) (hB : Bd V m)
    (hs : (V.all okN && okSs V ss) = true) :
    T b (steps ss) m fun m' => Bd (outV V ss) m' ∧ (∀ n ∈ outV V ss, ev q m' n = evs h (ev q m) ss n) ∧ Kp stepR (wrSs ss) m m' :=
  T.mono (steps_lt hq hh ss h0 hB hs) fun _ ⟨q, e, _, k⟩ => ⟨q, e, k⟩

theorem stepsI_ev (hq : q = p) {h : Fin q} (hh : 2 * h = 1) (ss : List Step) {V : List Nat} {m : M} (h0 : m.g .x0 = b) (hB : Bd V m)
    (hs : (V.all okN && okSs V ss) = true) :
    T b (.block (stepsI ss)) m fun m' => Bd (outV V ss) m' ∧ (∀ n ∈ outV V ss, ev q m' n = evs h (ev q m) ss n) ∧ Kp stepR (wrSs ss) m m' := by
  rw [Bool.and_eq_true] at hs
  exact T.mono (stepsI_ok hq hh ss (L := []) h0 ⟨fun n hn => .inr (List.all_eq_true.mp hs.1 n hn), hB, fun _ _ => rfl⟩ (fun _ h => absurd h (by simp)) hs.2)
    fun m' ⟨q, _, k⟩ => ⟨q.le, q.el, k⟩

end

end VG.Proof.P384.AArch64
