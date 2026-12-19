module

public import VerifiedGarbage.Proof.Ecdsa.X86_64.Fixed
import VerifiedGarbage.Proof.Framework.X86_64.Syms

/-!
# ECDSA on x86-64: the setup and the table of bits

The first stage of `Cfg.sign` (`stage₁`), which ECDH and the public key run
too: the setup and the table of the bits of `k`, and what the later stages share. None of it needs the group law, which only the
proofs of the results (`Main.lean`) import.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.X25519.X86_64 (Keeps)

variable {c : Cfg}

/-- The arguments' numbers. -/
abbrev kv (c : Cfg) (s₀ : State) : Nat := ofBytes (Spec.Ecdsa.bytesAt s₀.mem (s₀.gpr .rcx) c.C.len)
abbrev dv (c : Cfg) (s₀ : State) : Nat := ofBytes (Spec.Ecdsa.bytesAt s₀.mem (s₀.gpr .rsi) c.C.len)
abbrev ev (c : Cfg) (s₀ : State) : Nat := ofBytes (Spec.Ecdsa.bytesAt s₀.mem (s₀.gpr .rdx) c.C.len) >>> c.sh

/-- What the stages keep: the working space, `out` in `rsi`, the regions,
the constants and the saved registers. -/
structure Keep (c : Cfg) (s₀ : State) (base : Addr) (s : State) : Prop where
  scr : Scr s base size
  rsi : s.gpr .rsi = s₀.gpr .rdi
  wr : s.wr = s₀.wr
  fixed : Fixed c base s₀.gpr s.mem

/-- After the setup and the table of `k`'s bits (unless `skip`). -/
structure St₁ (c : Cfg) (hs : Option Nat) (s₀ : State) (base : Addr) (s : State) (skip : Bool := false) : Prop
    extends Keep c s₀ base s where
  k : sv c base s K = kv c s₀
  d : sv c base s D = dv c s₀ >>> shAt c hs D
  e : sv c base s E = ofBytes (Spec.Ecdsa.bytesAt s₀.mem (s₀.gpr .rdx) c.C.len) >>> shAt c hs E
  rx : sv c base s RX = 0
  ry : sv c base s RY = c.mont 1
  rz : sv c base s RZ = 0
  flag : word s.mem base (c.sl FLAG) = BitVec.allOnes 64
  t₀ : skip = false → ∀ t < 64 * c.n, s.mem (off base (bitsAt c.n 0 + t)) = if (kv c s₀).testBit t then 1 else 0
  gpr : ∀ r, r ∉ [.rax, .rdi, .r14, .rsi, .rdx, .rbx] → s.gpr r = s₀.gpr r
  unch : Unch base [(0, size)] s₀.mem s.mem
  rd : s.rd = s₀.rd
  syms : s.syms = s₀.syms

/-- The table of `k`'s bits (`bits_ok`), or nothing if `skip`. -/
theorem kBitsIf_ok (c : Cfg) (skip : Bool) {s : State} {base : Addr} (hs : Scr s base size)
    (hn0 : 0 < c.n) (hn : c.n < 2 ^ 28) (hsrc : c.sl K + 8 * c.n ≤ size) (hdst : bitsAt c.n 0 + 64 * c.n ≤ size)
    (hsep : c.sl K + 8 * c.n ≤ bitsAt c.n 0 ∨ bitsAt c.n 0 + 64 * c.n ≤ c.sl K) :
    WP isa (c.kBitsIf skip) s fun s' =>
      (skip = false → ∀ t < 64 * c.n, s'.mem (off base (bitsAt c.n 0 + t)) =
        if (wordsVal s.mem base (c.sl K) c.n).testBit t then 1 else 0) ∧
      KeepRegs [.rax, .rdx, .rbx] s s' ∧ Outside base (bitsAt c.n 0) (64 * c.n) s.mem s'.mem := by
  cases skip
  · exact WP.mono (bits_ok hs hn0 hn hsrc hdst hsep) fun s' ⟨b, k, o⟩ => ⟨fun _ => b, k, o⟩
  · exact WP.block_nil ⟨fun h => absurd h (by decide), ⟨fun _ _ => rfl, rfl, rfl⟩, Outside.refl _ _ _ _⟩

/-- The setup, then the table of `k`'s bits (unless `skip`). -/
theorem stage₁ (hc : BaseCfgOk c) {hs : Option Nat} (hhs : ShiftOk hs) {s₀ : State} (hp : SetupPre c s₀)
    {rest : Prog isa} {Q : State → Prop} {skip : Bool}
    (h : ∀ s, St₁ c hs s₀ (s₀.gpr .r8) s skip → WP isa rest s Q) :
    WP isa (.seq (.block (c.setupWith hs)) (.seq (c.kBitsIf skip) rest)) s₀ Q := by
  have h0 := hc.n0
  have h7 := hc.n10
  refine WP.seq (WP.mono_syms (setup_ok hc hhs hp) fun s₁ P sy₁ => ?_)
  have hn := P.scr.nowrap
  have hc' : ∀ ix ∈ c.consts, sv c (s₀.gpr .r8) s₁ ix.1 = ix.2 := P.consts
  obtain fx : Fixed c (s₀.gpr .r8) s₀.gpr s₁.mem :=
    ⟨hc' (MP, c.C.p) (by simp [Cfg.consts]), hc' (MN, c.C.n) (by simp [Cfg.consts]),
      hc' (ZERO, 0) (by simp [Cfg.consts]), hc' (ONE, 1) (by simp [Cfg.consts]),
      (hc' (ONEP, c.mont 1) (by simp [Cfg.consts])).trans (by simp only [Cfg.mont, Cfg.R, Nat.one_mul]),
      hc' (AP, c.mont c.C.a) (by simp [Cfg.consts]), hc' (B3P, c.mont (3 * c.C.b)) (by simp [Cfg.consts]),
      hc' (GX, c.mont c.C.gx) (by simp [Cfg.consts]), hc' (GY, c.mont c.C.gy) (by simp [Cfg.consts]),
      hc' (R2N, c.R * c.R % c.C.n) (by simp [Cfg.consts]), hc' (ONEN, c.R % c.C.n) (by simp [Cfg.consts]),
      P.saved⟩
  refine WP.seq (WP.mono_syms (kBitsIf_ok c skip P.scr h0 (by omega_arith) (sl_le c h7 (i := K) (by decide))
    (bitsAt_le c h7 (j := 0) (by decide)) (Or.inl (by have := sl_below_bits c (i := K) (by decide) 0 0 (.inl (by decide)); omega_arith)))
    fun s₂ ⟨b₂, k₂, O₂⟩ sy₂ => h s₂ ?_)
  have u₂ := O₂.unch
  obtain v₂ : ∀ {i}, i < 45 → i ≠ TMP → sv c (s₀.gpr .r8) s₂ i = sv c (s₀.gpr .r8) s₁ i := fun hi hit =>
    sv_unch u₂ h7 hn hi (apart_tbl hi 0 (.inl hit))
  have hk : (kv c s₀) = sv c (s₀.gpr .r8) s₁ K := P.k.symm
  refine ⟨⟨P.scr.of_keepRegs k₂ (by decide), ?_, by rw [k₂.wr, P.keep.wr], fx.unch h7 hn (fixedOk_tbl 0) u₂⟩,
    by rw [v₂ (by decide) (by decide), P.k], by rw [v₂ (by decide) (by decide), P.d], by rw [v₂ (by decide) (by decide), P.e],
    by rw [v₂ (by decide) (by decide)]; exact hc' (RX, 0) (by simp [Cfg.consts]),
    by rw [v₂ (by decide) (by decide)]; exact hc' (RY, c.mont 1) (by simp [Cfg.consts]),
    by rw [v₂ (by decide) (by decide)]; exact hc' (RZ, 0) (by simp [Cfg.consts]), ?_, ?_, ?_, ?_,
    by rw [k₂.rd, P.keep.rd], by rw [sy₂, sy₁]⟩
  · rw [k₂.gpr _ (by decide), P.rsi]
  · have hF := sl_le c h7 (i := FLAG) (by decide)
    obtain ap : ∀ w ∈ [(bitsAt c.n 0, 64 * c.n)], c.sl FLAG + 8 ≤ w.1 ∨ w.1 + w.2 ≤ c.sl FLAG :=
      fun w hw => by
        rw [List.mem_singleton.mp hw]
        have := sl_below_bits c (i := FLAG) (by decide) 0 0
        exact Or.inl (by dsimp only; omega_arith)
    rw [u₂.word ap (by omega_arith), P.flag]
  · intro hsk t ht
    rw [b₂ hsk t ht, hk]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [k₂.gpr r (by simp [hr.1, hr.2.2.2.2.1, hr.2.2.2.2.2]),
      P.keep.gpr r (by simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1])]
  · intro x hx
    obtain hx' : size ≤ ofs (s₀.gpr .r8) x := by have := hx _ (List.mem_singleton_self _); omega_arith
    rw [O₂ x (Or.inr (by have := bitsAt_le c h7 (j := 0) (by decide); omega_arith)),
      P.unch x fun w hw => by rw [List.mem_singleton.mp hw]; exact Or.inr (by omega_arith)]

theorem toM_cmont (hc : BaseCfgOk c) (x : Nat) : toM c.C.p (2 ^ (64 * c.n)) (c.mont x) = Fin.ofNat c.C.p x :=
  toM_mont (unitMod_pow_two hc.p_odd _)

theorem mul_zero_pt (P : Point c.C) : Spec.Weierstrass.mul 0 P = .infinity := by
  rw [Spec.Weierstrass.mul]; simp

theorem rdi_not_powClob (n : Nat) : Reg.rdi ∉ powClob n :=
  not_powClob (by decide) (by decide) (rdi_not_clob n)

theorem ladW_eq (c : Cfg) : ladW c.ladderCfg = slW c [RX, RY, RZ, T0, T1, T2, T3, T4, T5, DX, DY, DZ,
    T0, T1, T2, T3, T4, T5, TX, TY, TZ, TMP] := rfl

/-- The flag word apart from numbered slots. -/
theorem flag_unch {base : Addr} {l : List Nat} {m m' : Mem} (hu : Unch base (slW c l) m m')
    (h7 : c.n < 10) (h0 : 0 < c.n) (hn : base.toNat + size ≤ 2 ^ 64) (hl : FLAG ∉ l) :
    word m' base (c.sl FLAG) = word m base (c.sl FLAG) := by
  obtain hF := sl_le c h7 (i := FLAG) (by decide)
  refine hu.word (fun w hw => ?_) (by omega_arith)
  rcases apart_slW (c := c) hl w hw with h | h
  · exact Or.inl (by omega_arith)
  · exact Or.inr h

/-- A hash of `len` bytes is its number shifted right by the bits that are
not `e`'s. -/
theorem hashToInt_eq (c : Cfg) (m : Mem) (q : Addr) :
    Spec.Ecdsa.hashToInt c.C (Spec.Ecdsa.bytesAt m q c.C.len) =
      ofBytes (Spec.Ecdsa.bytesAt m q c.C.len) >>> c.sh := by
  simp only [Spec.Ecdsa.hashToInt, length_bytesAt, Cfg.sh]
  split
  · rw [show 8 * c.C.len - Spec.Ecdsa.nBits c.C = 0 by omega_arith, Nat.shiftRight_zero]
  · rfl

end VG.Proof.Ecdsa.X86_64
