module

public import VerifiedGarbage.Proof.Fe48.X86_64.Joint
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointMain
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointInput
import VerifiedGarbage.Proof.Ecdsa.X86_64.CombLays
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# ECDSA verification on x86-64 with AVX512_IFMA: from the verifier's state to the points' and back

Both curves' verifiers compute `[u]G + [v]Q` in vectors (`jwindow`), from what `JSt` and `JPt` state, and leave `JFin`.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86_64

open VG VG.X86_64 VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64 VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont VG.Proof.Mont.X86_64 VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Ecdsa.X86_64 VG.Proof.Ecdh.X86_64 Spec.Weierstrass
open VG.Impl.Ecdh.X86_64 (PX PY BP)
open VG.Impl.Ecdsa.Verify.X86_64 (U V)
open VG.Proof.Fe48.X86_64 (JSt JPt JFin GTab)

/-- `ModOkW` of one modulus is that of another with the same words and tests. -/
theorem modOkW_of {M M' : Mod} {size m : Nat} {mem : Mem} {base : Addr} (hn : M'.n = M.n) (ho : M'.mo = M.mo) (ht : M'.tmp = M.tmp)
    (hi : M'.minv = M.minv) (hr : ∀ m, M.ok m = true → M'.ok m = true) (h : ModOkW M size m mem base) : ModOkW M' size m mem base := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hr m h7⟩ <;> simp only [hn, ho, ht, hi] <;> with_reducible assumption

theorem toM_mont_one {c : Cfg} {j : Joint.Cfg} (hc : BaseCfgOk c) (hK : j.K = c.winCfg PX PY BP) :
    toM c.C.p (2 ^ (64 * j.K.M.n)) j.K.one = 1 := by
  rw [hK]
  show toM c.C.p (2 ^ (64 * c.n)) (c.mont 1) = 1
  simp only [Cfg.mont, Cfg.R, Nat.one_mul]
  exact toM_one (unitMod_pow_two hc.p_odd _)

theorem n_ltJ {c : Cfg} {j : Joint.Cfg} (hc : BaseCfgOk c) (hK : j.K = c.winCfg PX PY BP)
    (hs : j.skip = 0) : c.C.n < 2 ^ Joint.sbits j := by
  rw [Joint.sbits, hs, hK]; exact hc.n_lt

/-- `Q`, from the verifier's state. -/
theorem mid_pt {c : Cfg} {j : Joint.Cfg} (hc : BaseCfgOk c) (hC : Law c.C) (hK : j.K = c.winCfg PX PY BP) {s₀ s : State} {base : Addr}
    {g : Reg → BitVec 64} (h : Mid c s₀ base g s) {Q : Point c.C} (hq : Rep c.C (tmv c.C c.n base s (c.sl PX))
      (tmv c.C c.n base s (c.sl PY)) (tmv c.C c.n base s (c.sl ONEP)) Q) : JPt j (tmv c.C j.K.M.n base s) Q :=
  ⟨by rw [hK]; exact hq, jointMid_point hc hC hK h hq, jointMid_affine hc hK h, jointMid_zero hK h⟩

/-- What `jwindow` leaves is what the rest of the verifier needs. -/
theorem jfin_post {c : Cfg} {j : Joint.Cfg} (hc : BaseCfgOk c) (hK : j.K = c.winCfg PX PY BP) {W : List (Nat × Nat)} (hF : FrameLayout c W)
    {s₀ s t : State} {g : Reg → BitVec 64} {Q : Point c.C} (h : Mid c s₀ (s₀.gpr .rcx) g s)
    (ht : JFin j (s₀.gpr .rcx) size (add (mul (sv c (s₀.gpr .rcx) s U) (G c.C)) (mul (sv c (s₀.gpr .rcx) s V) Q)) t)
    (hu : Unch (s₀.gpr .rcx) W s.mem t.mem) : JointPointsPost c s₀ s g Q t := by
  obtain ⟨st, rx, rz, pt⟩ := ht
  rw [hK] at rx rz pt
  refine ⟨⟨st, h.fixed.unch hc.n10 h.scr.nowrap hF.fixed hu,
    (sv_unch hu hc.n10 h.scr.nowrap (by decide) hF.k).trans h.k, ?_, rx, rz⟩, pt⟩
  refine (hu.word hF.flag ?_).trans h.flag
  have := sl_le c hc.n10 (i := FLAG) (by decide)
  have := hc.n0
  have := h.scr.nowrap
  omega_arith

/-- The generator's table, from what the calling convention gives of it, past
the `S ≥ size` bytes of a writable region at `scratch`. -/
theorem gtab_ofS {c : Cfg} {j : Joint.Cfg} {sym : String} {ws : List (BitVec 64)} (hm : (sym, ws) ∈ c.combConsts)
    (hl : 16 * j.K.M.n * ((jointGTop j + 1) / 2) ≤ 8 * ws.length) {s₀ s : State} {g : Reg → BitVec 64} (hp : VPre c s₀)
    (h : Mid c s₀ (s₀.gpr .rcx) g s) {S : Nat} (hW : (⟨s₀.gpr .rcx, S⟩ : Region) ∈ s₀.wr) :
    GTab j (s₀.gpr .rcx) (s₀.syms sym) S s := by
  have table := tbl_of_held_mem hm hp.tbls hp.wr (s := s)
    (fun r hr => by rw [h.rd, hp.rd]; simp [hr]) h.unch
  have hout := tbl_outside hm hp.tbls hW
  obtain ⟨⟨hrd, -⟩, -⟩ := table
  obtain ⟨r, hr, hc⟩ := hrd
  unfold GTab
  generalize 16 * j.K.M.n * ((jointGTop j + 1) / 2) = N at hl ⊢
  refine ⟨⟨r, hr, ?_⟩, fun d hd => ?_⟩
  · have := Region.contains_off hc (d := 0) (n := N) (by omega_using [hl])
    rw [show s₀.syms sym + BitVec.ofNat 64 0 = s₀.syms sym from BitVec.add_zero _] at this
    exact this
  · have := hout (d / 8) (by omega_using [hd, hl]) (d % 8) (by omega_using [])
    rw [Offset.add_add, show 8 * (d / 8) + d % 8 = d by omega_using []] at this
    exact this

/-- The generator's table, from what the calling convention gives of it. -/
theorem gtab_of {c : Cfg} {j : Joint.Cfg} {sym : String} {ws : List (BitVec 64)} (hm : (sym, ws) ∈ c.combConsts)
    (hl : 16 * j.K.M.n * ((jointGTop j + 1) / 2) ≤ 8 * ws.length) {s₀ s : State} {g : Reg → BitVec 64} (hp : VPre c s₀)
    (h : Mid c s₀ (s₀.gpr .rcx) g s) : GTab j (s₀.gpr .rcx) (s₀.syms sym) size s :=
  gtab_ofS hm hl hp h hp.wr

/-- `jfin_post` from the result over `S` bytes of working space, in a state
with the regions of the one before. -/
theorem jfin_postS {c : Cfg} {j : Joint.Cfg} (hc : BaseCfgOk c) (hK : j.K = c.winCfg PX PY BP) {W : List (Nat × Nat)}
    (hF : FrameLayout c W) {s₀ s t : State} {g : Reg → BitVec 64} {Q : Point c.C} {S : Nat}
    (h : Mid c s₀ (s₀.gpr .rcx) g s)
    (ht : JFin j (s₀.gpr .rcx) S (add (mul (sv c (s₀.gpr .rcx) s U) (G c.C)) (mul (sv c (s₀.gpr .rcx) s V) Q)) t)
    (hw : t.wr = s.wr) (hu : Unch (s₀.gpr .rcx) W s.mem t.mem) : JointPointsPost c s₀ s g Q t :=
  jfin_post hc hK hF h ⟨⟨ht.scr.rdi, by rw [hw]; exact h.scr.wr, h.scr.nowrap⟩, ht.x, ht.z, ht.point⟩ hu

end VG.Proof.Ecdsa.Verify.X86_64
