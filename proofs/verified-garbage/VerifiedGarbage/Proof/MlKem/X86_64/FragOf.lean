module

public import VerifiedGarbage.Proof.MlKem.X86_64.Lay
public import VerifiedGarbage.Proof.MlKem.X86_64.FragPrim
import VerifiedGarbage.Proof.MlKem.X86_64.Zero
import VerifiedGarbage.Proof.Sha3.X86_64.Stream.Pad
import VerifiedGarbage.Proof.MlKem.X86_64.Rel
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
import VerifiedGarbage.Proof.MlKem.X86_64.Bytes
import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.MlKem.X86_64.FragPrim
meta import VerifiedGarbage.Proof.MlKem.X86_64.Zero
meta import VerifiedGarbage.Proof.Sha3.X86_64.Stream.Pad
meta import VerifiedGarbage.Proof.MlKem.X86_64.Rel
meta import VerifiedGarbage.Proof.Framework.X86_64.RelCT
meta import VerifiedGarbage.Proof.MlKem.X86_64.Bytes
meta import VerifiedGarbage.Proof.Framework.Offset

/-! ### `MlKem.X86_64.FragK`, which only this module used -/

section

/-!
# ML-KEM-768 on x86-64: the calls of the SHA-3 sponge

Zeroing the Keccak state at `scratch` (`kzero_ok`), and the calls of
`vg_keccak_absorb`, `vg_keccak_pad` and `vg_keccak_squeeze` on it, with the
working space at `scratch + 200` (`kabs_ok`, `kpad_ok`, `ksqz_ok`), and their
traces.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt stateAt rates absorb pad squeezeFrom)

/-! ## Zeroing -/

theorem kzero_ok (s : State) (hw : Covers [⟨pa s (sc 0), 200⟩] s.wr) :
    WP isa (.block kzero) s fun s' =>
      stateAt s'.mem (pa s (sc 0)) = Spec.Sha3.zero ∧ Frame [⟨pa s (sc 0), 200⟩] s.mem s'.mem ∧
        Keep [.rax] s s' := by
  rw [kzero, ← List.singleton_append, WP.block_append_iff]
  refine WP.mono (WP.keep [.rax] (Q := fun s1 => s1.mem = s.mem ∧ s1.gpr .rax = 0) (by xrun) (by decide))
    fun s1 ⟨⟨hm, hax⟩, k1⟩ => ?_
  have hbx : s1.gpr .rbx = s.gpr .rbx := k1.gpr (by decide)
  refine WP.mono (zeroSt_ok .rbx 0 s1 hax fun i hi => ?_) fun s2 ⟨hz, hf, k2⟩ => ?_
  · rw [k1.2.2, hbx]
    exact hw _ _ ⟨_, List.mem_singleton_self _, contains_offset' (by omega_arith) (by omega_arith)⟩
  · rw [hbx] at hz hf
    exact ⟨hz, by rw [← hm]; exact hf, (k1.trans k2).mono (by decide)⟩

theorem kzero_tr {P : State → State → Prop} (h : ∀ x y, P x y → x.gpr .rbx = y.gpr .rbx) :
    RelCT isa P (.block kzero) fun _ _ => True :=
  taintRel [.rbx] (fun x y hp r hr => by simp only [List.mem_singleton] at hr; subst hr; exact h x y hp)
    (by taint_decide)

/-! ## Absorbing -/

/-- What a call of `vg_keccak_absorb` of the `len` bytes at `src` needs. -/
structure KAbsH (src : Ptr) (len rate pos : Nat) (s : State) : Prop where
  hoff : src.2 < 2 ^ 31
  hlen : len < 2 ^ 31
  hrate : rate ∈ rates
  hpos : pos < rate
  st_scr : Region.Disjoint ⟨pa s (sc 0), 200⟩ ⟨pa s (sc 200), 640⟩
  d_st : Region.Disjoint ⟨pa s src, len⟩ ⟨pa s (sc 0), 200⟩
  d_scr : Region.Disjoint ⟨pa s src, len⟩ ⟨pa s (sc 200), 640⟩
  k_st : (below (s.gpr .rsp) 32).Disjoint ⟨pa s (sc 0), 200⟩
  k_d : (below (s.gpr .rsp) 32).Disjoint ⟨pa s src, len⟩
  k_scr : (below (s.gpr .rsp) 32).Disjoint ⟨pa s (sc 200), 640⟩
  c : Covers ([⟨pa s src, len⟩] ++ [⟨pa s (sc 0), 200⟩, ⟨pa s (sc 200), 640⟩]) (s.rd ++ s.wr)
  w : Covers [⟨pa s (sc 0), 200⟩, ⟨pa s (sc 200), 640⟩] s.wr

theorem pa_sc0 (s : State) : pa s (sc 0) = s.gpr .rbx := BitVec.add_zero _

theorem rate_small {rate : Nat} (h : rate ∈ rates) : rate < 2 ^ 31 := by
  simp only [rates, List.mem_cons, List.not_mem_nil, or_false] at h; omega_arith

theorem kabsGlue_ok (src : Ptr) (len rate pos : Nat) (ho : src.2 < 2 ^ 31) (hl : len < 2 ^ 31) (hr : rate < 2 ^ 31)
    (hp : pos < 2 ^ 31) (hs : NA src) (s : State) :
    WP isa (.block (lea .rdi (sc 0) ++ ([.mov32 .rsi (.imm (BitVec.ofNat 32 rate)),
      loadImm .rdx (BitVec.ofNat 32 pos)] : List Instr) ++ lea .rcx src ++
      ([.mov32 .r8 (.imm (BitVec.ofNat 32 len))] : List Instr) ++ lea .r9 (sc 200))) s fun s1 =>
      ((s1.gpr .rdi = pa s (sc 0) ∧ s1.gpr .rsi = BitVec.ofNat 64 rate ∧ s1.gpr .rdx = BitVec.ofNat 64 pos ∧
        s1.gpr .rcx = pa s src ∧ s1.gpr .r8 = BitVec.ofNat 64 len ∧ s1.gpr .r9 = pa s (sc 200)) ∧ s1.mem = s.mem) ∧
        Keep argRegs s s1 := by
  have o1 : src.1 ≠ .rsi := fun e => hs (by rw [e]; decide)
  have o2 : src.1 ≠ .rdi := fun e => hs (by rw [e]; decide)
  have o3 : src.1 ≠ .rdx := fun e => hs (by rw [e]; decide)
  unfold lea
  rw [← sw_ofNat (show pos < 2 ^ 32 by omega_arith)]
  rcases loadImm_cases .rdx (BitVec.ofNat 32 pos) with h | ⟨z, h⟩ <;> rw [h] <;> refine WP.keep _ ?_ (by rfl)
  · xrun [sx_ofNat ho, sx_ofNat (show (0 : Nat) < 2 ^ 31 by decide), sx_ofNat (show (200 : Nat) < 2 ^ 31 by decide),
      o1, o2, o3, sw_ofNat (show rate < 2 ^ 32 by omega_arith),
      sw_ofNat (show len < 2 ^ 32 by omega_arith), List.cons_append, List.nil_append, pa_sc0]
  · rw [z]
    xrun [sx_ofNat ho, sx_ofNat (show (0 : Nat) < 2 ^ 31 by decide), sx_ofNat (show (200 : Nat) < 2 ^ 31 by decide),
      o1, o2, o3, sw_ofNat (show rate < 2 ^ 32 by omega_arith), BitVec.xor_self,
      sw_ofNat (show len < 2 ^ 32 by omega_arith), List.cons_append, List.nil_append, pa_sc0]

theorem kabsArgs {src : Ptr} {len rate pos : Nat} {s s1 : State} (h : KAbsH src len rate pos s)
    (hv : s1.gpr .rdi = pa s (sc 0) ∧ s1.gpr .rsi = BitVec.ofNat 64 rate ∧ s1.gpr .rdx = BitVec.ofNat 64 pos ∧
      s1.gpr .rcx = pa s src ∧ s1.gpr .r8 = BitVec.ofNat 64 len ∧ s1.gpr .r9 = pa s (sc 200))
    (k : Keep argRegs s s1) : AbsorbArgs s1 (pa s (sc 0)) (pa s src) (pa s (sc 200)) rate pos len := by
  have hsp : s1.gpr .rsp = s.gpr .rsp := k.gpr (by decide)
  exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2, h.hrate, h.hpos, by have := h.hlen; omega_arith,
    h.st_scr, h.d_st, h.d_scr, k16 s1 (by rw [hsp]; exact h.k_st), k16 s1 (by rw [hsp]; exact h.k_d),
    k16 s1 (by rw [hsp]; exact h.k_scr)⟩

/-- The name of a sponge function with `vg_keccak_f1600` (`Stream.Callee.scalar`). -/
theorem suffix_scalar (n : String) : n ++ Impl.Sha3.X86_64.Stream.Callee.scalar.suffix = n := String.append_empty

theorem kabsWith_ok (P : Proof.Sha3.X86_64.Permutation) {src : Ptr} {len rate pos : Nat} (hs : NA src) {s : State} (h : KAbsH src len rate pos s) :
    WP isa (kabsWith P.callee src len rate pos) s fun s' => Post s s' [⟨pa s (sc 0), 200⟩, ⟨pa s (sc 200), 640⟩] ∧
      ∀ msg, Spec.Sha3.Repr s.mem (pa s (sc 0)) rate msg → pos = msg.length % rate →
        Spec.Sha3.Repr s'.mem (pa s (sc 0)) rate (msg ++ bytesAt s.mem (pa s src) len) := by
  have hr := rate_small h.hrate
  have := h.hpos
  refine WP.seq (WP.mono (kabsGlue_ok src len rate pos h.hoff h.hlen hr (by omega_arith) hs s) fun s1 ⟨⟨hv, hm⟩, k⟩ => ?_)
  have hsp : s1.gpr .rsp = s.gpr .rsp := k.gpr (by decide)
  refine absorbWith_call P (kabsArgs h hv k) (by rw [k.2.1, k.2.2]; exact h.c) (by rw [k.2.2]; exact h.w)
    fun s' hrd hwr hcs hf hR _ => ⟨⟨hrd.trans k.2.1, hwr.trans k.2.2,
      fun r hr => by rw [hcs r hr, k.gpr (argRegs_cs r hr)], ?_⟩, ?_⟩
  · rw [← hm, ← hsp]; exact Frame.below_mono hf (by omega_arith) (by omega_arith)
  · intro msg hmsg hpos
    rw [← hm] at hmsg ⊢
    exact hR msg hmsg hpos


theorem kabsWith_scalar (src : Ptr) (len rate pos : Nat) :
    kabsWith .scalar src len rate pos = kabs src len rate pos := by
  simp only [kabsWith, kabs, Impl.Sha3.X86_64.Stream.absorbCall, suffix_scalar]

theorem kabs_ok {src : Ptr} {len rate pos : Nat} (hs : NA src) {s : State} (h : KAbsH src len rate pos s) :
    WP isa (kabs src len rate pos) s fun s' => Post s s' [⟨pa s (sc 0), 200⟩, ⟨pa s (sc 200), 640⟩] ∧
      ∀ msg, Spec.Sha3.Repr s.mem (pa s (sc 0)) rate msg → pos = msg.length % rate →
        Spec.Sha3.Repr s'.mem (pa s (sc 0)) rate (msg ++ bytesAt s.mem (pa s src) len) := by
  rw [← kabsWith_scalar]; exact kabsWith_ok .scalar hs h

theorem kabsWith_tr (P : Proof.Sha3.X86_64.Permutation) {src : Ptr} {len rate pos : Nat} (hs : NA src) :
    RelCT isa (fun x y => KAbsH src len rate pos x ∧ KAbsH src len rate pos y ∧ x.gpr .rbx = y.gpr .rbx ∧
      x.gpr src.1 = y.gpr src.1 ∧ x.gpr .rsp = y.gpr .rsp) (kabsWith P.callee src len rate pos) fun _ _ => True :=
  RelCT.seq (RelCT.postDep (Q := fun x1 y1 => ∃ x y, (KAbsH src len rate pos x ∧ KAbsH src len rate pos y ∧
      x.gpr .rbx = y.gpr .rbx ∧ x.gpr src.1 = y.gpr src.1 ∧ x.gpr .rsp = y.gpr .rsp) ∧
      (((x1.gpr .rdi = pa x (sc 0) ∧ x1.gpr .rsi = BitVec.ofNat 64 rate ∧ x1.gpr .rdx = BitVec.ofNat 64 pos ∧
        x1.gpr .rcx = pa x src ∧ x1.gpr .r8 = BitVec.ofNat 64 len ∧ x1.gpr .r9 = pa x (sc 200)) ∧ x1.mem = x.mem) ∧
        Keep argRegs x x1) ∧
      (((y1.gpr .rdi = pa y (sc 0) ∧ y1.gpr .rsi = BitVec.ofNat 64 rate ∧ y1.gpr .rdx = BitVec.ofNat 64 pos ∧
        y1.gpr .rcx = pa y src ∧ y1.gpr .r8 = BitVec.ofNat 64 len ∧ y1.gpr .r9 = pa y (sc 200)) ∧ y1.mem = y.mem) ∧
        Keep argRegs y y1))
    (block_nomem_tr (nomem_append (nomem_append (nomem_append (nomem_append (lea_nomem _ _) (fun i hi s => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> first | rfl | exact loadImm_nomem _ _ s)) (lea_nomem _ _))
      (mov32i_nomem _ _)) (lea_nomem _ _)))
    (fun x y ⟨hx, hy, _⟩ => ⟨kabsGlue_ok src len rate pos hx.hoff hx.hlen (rate_small hx.hrate)
      (by have := rate_small hx.hrate; have := hx.hpos; omega_arith) hs x,
      kabsGlue_ok src len rate pos hy.hoff hy.hlen (rate_small hy.hrate)
      (by have := rate_small hy.hrate; have := hy.hpos; omega_arith) hs y⟩)
    fun x y _ _ hp h1 h2 => ⟨x, y, hp, h1, h2⟩)
    (RelCT.callEx (Proof.Sha3.X86_64.Stream.Absorb.absorbWith_correct P) P.absorbCt
      fun x1 y1 ⟨x, y, ⟨hx, hy, e1, e2, e3⟩, ⟨⟨hv1, _⟩, k1⟩, ⟨⟨hv2, _⟩, k2⟩⟩ => by
        have hs1 : x1.gpr .rsp = x.gpr .rsp := k1.gpr (by decide)
        have hs2 : y1.gpr .rsp = y.gpr .rsp := k2.gpr (by decide)
        refine ⟨_, _, _, _, absorb_pre (kabsArgs hx hv1 k1), absorb_pre (kabsArgs hy hv2 k2), ?_,
          by rw [k1.2.1, k1.2.2]; exact hx.c, by rw [k1.2.2]; exact hx.w, by rw [k2.2.1, k2.2.2]; exact hy.c,
          by rw [k2.2.2]; exact hy.w, by rw [hs1, hs2, e3]⟩
        simp only [Proof.Sha3.absorbX86_64, State.withRegions_gpr, State.callEntry_rsp,
          ce_gpr' _ (by decide : Reg.rdi ≠ .rsp), ce_gpr' _ (by decide : Reg.rsi ≠ .rsp),
          ce_gpr' _ (by decide : Reg.rdx ≠ .rsp), ce_gpr' _ (by decide : Reg.rcx ≠ .rsp),
          ce_gpr' _ (by decide : Reg.r8 ≠ .rsp), ce_gpr' _ (by decide : Reg.r9 ≠ .rsp), hv1.1, hv1.2.1, hv1.2.2.1,
          hv1.2.2.2.1, hv1.2.2.2.2.1, hv1.2.2.2.2.2, hv2.1, hv2.2.1, hv2.2.2.1, hv2.2.2.2.1, hv2.2.2.2.2.1,
          hv2.2.2.2.2.2, pa, e1, e2, hs1, hs2, e3, and_self])


theorem kabs_tr {src : Ptr} {len rate pos : Nat} (hs : NA src) :
    RelCT isa (fun x y => KAbsH src len rate pos x ∧ KAbsH src len rate pos y ∧ x.gpr .rbx = y.gpr .rbx ∧
      x.gpr src.1 = y.gpr src.1 ∧ x.gpr .rsp = y.gpr .rsp) (kabs src len rate pos) fun _ _ => True := by
  rw [← kabsWith_scalar]; exact kabsWith_tr .scalar hs

/-! ## Padding -/

/-- What a call of `vg_keccak_pad` at position `pos` needs. -/
structure KPadH (rate pos : Nat) (s : State) : Prop where
  hrate : rate ∈ rates
  hpos : pos < rate
  st_scr : Region.Disjoint ⟨pa s (sc 0), 200⟩ ⟨pa s (sc 200), 640⟩
  k_st : (below (s.gpr .rsp) 32).Disjoint ⟨pa s (sc 0), 200⟩
  k_scr : (below (s.gpr .rsp) 32).Disjoint ⟨pa s (sc 200), 640⟩
  w : Covers [⟨pa s (sc 0), 200⟩, ⟨pa s (sc 200), 640⟩] s.wr

theorem b8_ofNat64 {v : Nat} (_hv : v < 256) : BitVec.setWidth 8 (BitVec.ofNat 64 v) = BitVec.ofNat 8 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega_arith

theorem kpadGlue_ok (rate pos suffix : Nat) (hr : rate < 2 ^ 31) (hp : pos < 2 ^ 31) (hs : suffix < 256) (s : State) :
    WP isa (.block (lea .rdi (sc 0) ++ ([.mov32 .rsi (.imm (BitVec.ofNat 32 rate)),
      .mov32 .rdx (.imm (BitVec.ofNat 32 pos)), .mov32 .rcx (.imm (BitVec.ofNat 32 suffix))] : List Instr) ++
      lea .r8 (sc 200))) s fun s1 =>
      ((s1.gpr .rdi = pa s (sc 0) ∧ s1.gpr .rsi = BitVec.ofNat 64 rate ∧ s1.gpr .rdx = BitVec.ofNat 64 pos ∧
        s1.gpr .rcx = BitVec.ofNat 64 suffix ∧ s1.gpr .r8 = pa s (sc 200)) ∧ s1.mem = s.mem) ∧
        Keep argRegs s s1 := by
  refine WP.keep _ ?_ (by rfl)
  unfold lea
  xrun [sx_ofNat (show (0 : Nat) < 2 ^ 31 by decide), sx_ofNat (show (200 : Nat) < 2 ^ 31 by decide),
    sw_ofNat (show rate < 2 ^ 32 by omega_arith), sw_ofNat (show pos < 2 ^ 32 by omega_arith),
    sw_ofNat (show suffix < 2 ^ 32 by omega_arith), List.cons_append, List.nil_append, pa_sc0]

theorem kpadArgs {rate pos suffix : Nat} {s s1 : State} (h : KPadH rate pos s)
    (hv : s1.gpr .rdi = pa s (sc 0) ∧ s1.gpr .rsi = BitVec.ofNat 64 rate ∧ s1.gpr .rdx = BitVec.ofNat 64 pos ∧
      s1.gpr .rcx = BitVec.ofNat 64 suffix ∧ s1.gpr .r8 = pa s (sc 200))
    (k : Keep argRegs s s1) : PadArgs s1 (pa s (sc 0)) (pa s (sc 200)) rate pos := by
  have hsp : s1.gpr .rsp = s.gpr .rsp := k.gpr (by decide)
  exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.2, h.hrate, h.hpos, h.st_scr, k16 s1 (by rw [hsp]; exact h.k_st),
    k16 s1 (by rw [hsp]; exact h.k_scr)⟩

theorem kpadWith_ok (P : Proof.Sha3.X86_64.Permutation) {rate pos suffix : Nat} (hs : suffix < 256) {s : State} (h : KPadH rate pos s) :
    WP isa (kpadWith P.callee rate pos suffix) s fun s' => Post s s' [⟨pa s (sc 0), 200⟩, ⟨pa s (sc 200), 640⟩] ∧
      ∀ msg, Spec.Sha3.Repr s.mem (pa s (sc 0)) rate msg → pos = msg.length % rate →
        stateAt s'.mem (pa s (sc 0)) = absorb rate (pad rate (BitVec.ofNat 8 suffix) msg) := by
  have hr := rate_small h.hrate
  have := h.hpos
  refine WP.seq (WP.mono (kpadGlue_ok rate pos suffix hr (by omega_arith) hs s) fun s1 ⟨⟨hv, hm⟩, k⟩ => ?_)
  have hsp : s1.gpr .rsp = s.gpr .rsp := k.gpr (by decide)
  refine padWith_call P (kpadArgs h hv k) (covers_nil_wr (by rw [k.2.2]; exact h.w)) (by rw [k.2.2]; exact h.w)
    fun s' hrd hwr hcs hf hR => ⟨⟨hrd.trans k.2.1, hwr.trans k.2.2,
      fun r hr => by rw [hcs r hr, k.gpr (argRegs_cs r hr)], ?_⟩, ?_⟩
  · rw [← hm, ← hsp]; exact Frame.below_mono hf (by omega_arith) (by omega_arith)
  · intro msg hmsg hpos
    rw [← hm] at hmsg
    rw [hR msg hmsg hpos, hv.2.2.2.1, b8_ofNat64 hs]


theorem kpadWith_scalar (rate pos suffix : Nat) : kpadWith .scalar rate pos suffix = kpad rate pos suffix := by
  simp only [kpadWith, kpad, Impl.Sha3.X86_64.Stream.padCall, suffix_scalar]

theorem kpad_ok {rate pos suffix : Nat} (hs : suffix < 256) {s : State} (h : KPadH rate pos s) :
    WP isa (kpad rate pos suffix) s fun s' => Post s s' [⟨pa s (sc 0), 200⟩, ⟨pa s (sc 200), 640⟩] ∧
      ∀ msg, Spec.Sha3.Repr s.mem (pa s (sc 0)) rate msg → pos = msg.length % rate →
        stateAt s'.mem (pa s (sc 0)) = absorb rate (pad rate (BitVec.ofNat 8 suffix) msg) := by
  rw [← kpadWith_scalar]; exact kpadWith_ok .scalar hs h

theorem kpadWith_tr (P : Proof.Sha3.X86_64.Permutation) {rate pos suffix : Nat} (hs : suffix < 256) :
    RelCT isa (fun x y => KPadH rate pos x ∧ KPadH rate pos y ∧ x.gpr .rbx = y.gpr .rbx ∧ x.gpr .rsp = y.gpr .rsp)
      (kpadWith P.callee rate pos suffix) fun _ _ => True :=
  RelCT.seq (RelCT.postDep (Q := fun x1 y1 => ∃ x y, (KPadH rate pos x ∧ KPadH rate pos y ∧
      x.gpr .rbx = y.gpr .rbx ∧ x.gpr .rsp = y.gpr .rsp) ∧
      (((x1.gpr .rdi = pa x (sc 0) ∧ x1.gpr .rsi = BitVec.ofNat 64 rate ∧ x1.gpr .rdx = BitVec.ofNat 64 pos ∧
        x1.gpr .rcx = BitVec.ofNat 64 suffix ∧ x1.gpr .r8 = pa x (sc 200)) ∧ x1.mem = x.mem) ∧ Keep argRegs x x1) ∧
      (((y1.gpr .rdi = pa y (sc 0) ∧ y1.gpr .rsi = BitVec.ofNat 64 rate ∧ y1.gpr .rdx = BitVec.ofNat 64 pos ∧
        y1.gpr .rcx = BitVec.ofNat 64 suffix ∧ y1.gpr .r8 = pa y (sc 200)) ∧ y1.mem = y.mem) ∧ Keep argRegs y y1))
    (block_nomem_tr (nomem_append (nomem_append (lea_nomem _ _) (fun i hi s => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl <;> rfl))
      (lea_nomem _ _)))
    (fun x y ⟨hx, hy, _⟩ => ⟨kpadGlue_ok rate pos suffix (rate_small hx.hrate)
      (by have := rate_small hx.hrate; have := hx.hpos; omega_arith) hs x,
      kpadGlue_ok rate pos suffix (rate_small hy.hrate) (by have := rate_small hy.hrate; have := hy.hpos; omega_arith) hs y⟩)
    fun x y _ _ hp h1 h2 => ⟨x, y, hp, h1, h2⟩)
    (RelCT.callEx (Proof.Sha3.X86_64.Stream.Pad.padWith_correct P) P.padCt
      fun x1 y1 ⟨x, y, ⟨hx, hy, e1, e3⟩, ⟨⟨hv1, _⟩, k1⟩, ⟨⟨hv2, _⟩, k2⟩⟩ => by
        have hs1 : x1.gpr .rsp = x.gpr .rsp := k1.gpr (by decide)
        have hs2 : y1.gpr .rsp = y.gpr .rsp := k2.gpr (by decide)
        refine ⟨_, _, _, _, pad_pre (kpadArgs hx hv1 k1), pad_pre (kpadArgs hy hv2 k2), ?_,
          covers_nil_wr (by rw [k1.2.2]; exact hx.w), by rw [k1.2.2]; exact hx.w,
          covers_nil_wr (by rw [k2.2.2]; exact hy.w), by rw [k2.2.2]; exact hy.w, by rw [hs1, hs2, e3]⟩
        simp only [Proof.Sha3.padX86_64, State.withRegions_gpr, State.callEntry_rsp,
          ce_gpr' _ (by decide : Reg.rdi ≠ .rsp), ce_gpr' _ (by decide : Reg.rsi ≠ .rsp),
          ce_gpr' _ (by decide : Reg.rdx ≠ .rsp), ce_gpr' _ (by decide : Reg.r8 ≠ .rsp), hv1.1, hv1.2.1, hv1.2.2.1,
          hv1.2.2.2.2, hv2.1, hv2.2.1, hv2.2.2.1, hv2.2.2.2.2, pa, e1, hs1, hs2, e3, and_self])


theorem kpad_tr {rate pos suffix : Nat} (hs : suffix < 256) :
    RelCT isa (fun x y => KPadH rate pos x ∧ KPadH rate pos y ∧ x.gpr .rbx = y.gpr .rbx ∧ x.gpr .rsp = y.gpr .rsp)
      (kpad rate pos suffix) fun _ _ => True := by
  rw [← kpadWith_scalar]; exact kpadWith_tr .scalar hs

/-! ## Squeezing -/

/-- What a call of `vg_keccak_squeeze` of `len` bytes to `dst` from position 0 needs. -/
structure KSqzH (dst : Ptr) (len rate : Nat) (s : State) : Prop where
  hoff : dst.2 < 2 ^ 31
  hlen : len < 2 ^ 31
  hrate : rate ∈ rates
  st_out : Region.Disjoint ⟨pa s (sc 0), 200⟩ ⟨pa s dst, len⟩
  st_scr : Region.Disjoint ⟨pa s (sc 0), 200⟩ ⟨pa s (sc 200), 640⟩
  out_scr : Region.Disjoint ⟨pa s dst, len⟩ ⟨pa s (sc 200), 640⟩
  k_st : (below (s.gpr .rsp) 32).Disjoint ⟨pa s (sc 0), 200⟩
  k_out : (below (s.gpr .rsp) 32).Disjoint ⟨pa s dst, len⟩
  k_scr : (below (s.gpr .rsp) 32).Disjoint ⟨pa s (sc 200), 640⟩
  w : Covers [⟨pa s (sc 0), 200⟩, ⟨pa s dst, len⟩, ⟨pa s (sc 200), 640⟩] s.wr

theorem ksqzGlue_ok (dst : Ptr) (len rate : Nat) (ho : dst.2 < 2 ^ 31) (hl : len < 2 ^ 31) (hr : rate < 2 ^ 31)
    (hs : NA dst) (s : State) :
    WP isa (.block (lea .rdi (sc 0) ++ ([.mov32 .rsi (.imm (BitVec.ofNat 32 rate)), .alu32 .xor .rdx (.reg .rdx)] : List Instr) ++
      lea .rcx dst ++ ([.mov32 .r8 (.imm (BitVec.ofNat 32 len))] : List Instr) ++ lea .r9 (sc 200))) s fun s1 =>
      ((s1.gpr .rdi = pa s (sc 0) ∧ s1.gpr .rsi = BitVec.ofNat 64 rate ∧ s1.gpr .rdx = BitVec.ofNat 64 0 ∧
        s1.gpr .rcx = pa s dst ∧ s1.gpr .r8 = BitVec.ofNat 64 len ∧ s1.gpr .r9 = pa s (sc 200)) ∧ s1.mem = s.mem) ∧
        Keep argRegs s s1 := by
  have o1 : dst.1 ≠ .rsi := fun e => hs (by rw [e]; decide)
  have o2 : dst.1 ≠ .rdi := fun e => hs (by rw [e]; decide)
  have o3 : dst.1 ≠ .rdx := fun e => hs (by rw [e]; decide)
  refine WP.keep _ ?_ (by rfl)
  unfold lea
  xrun [sx_ofNat ho, sx_ofNat (show (0 : Nat) < 2 ^ 31 by decide), sx_ofNat (show (200 : Nat) < 2 ^ 31 by decide),
    o1, o2, o3, sw_ofNat (show rate < 2 ^ 32 by omega_arith), sw_ofNat (show (0 : Nat) < 2 ^ 32 by decide),
    sw_ofNat (show len < 2 ^ 32 by omega_arith), List.cons_append, List.nil_append, pa_sc0]

theorem ksqzArgs {dst : Ptr} {len rate : Nat} {s s1 : State} (h : KSqzH dst len rate s)
    (hv : s1.gpr .rdi = pa s (sc 0) ∧ s1.gpr .rsi = BitVec.ofNat 64 rate ∧ s1.gpr .rdx = BitVec.ofNat 64 0 ∧
      s1.gpr .rcx = pa s dst ∧ s1.gpr .r8 = BitVec.ofNat 64 len ∧ s1.gpr .r9 = pa s (sc 200))
    (k : Keep argRegs s s1) : SqueezeArgs s1 (pa s (sc 0)) (pa s dst) (pa s (sc 200)) rate 0 len := by
  have hsp : s1.gpr .rsp = s.gpr .rsp := k.gpr (by decide)
  exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2, h.hrate, Nat.zero_le _,
    by have := h.hlen; omega_arith, h.st_out, h.st_scr, h.out_scr, k16 s1 (by rw [hsp]; exact h.k_st),
    k16 s1 (by rw [hsp]; exact h.k_out), k16 s1 (by rw [hsp]; exact h.k_scr)⟩

theorem ksqzWith_ok (P : Proof.Sha3.X86_64.Permutation) {dst : Ptr} {len rate : Nat} (hs : NA dst) {s : State} (h : KSqzH dst len rate s) :
    WP isa (ksqzWith P.callee rate dst len) s fun s' =>
      Post s s' [⟨pa s (sc 0), 200⟩, ⟨pa s dst, len⟩, ⟨pa s (sc 200), 640⟩] ∧
      bytesAt s'.mem (pa s dst) len = Spec.Sha3.squeezeFrom rate (stateAt s.mem (pa s (sc 0))) 0 len := by
  have hr := rate_small h.hrate
  refine WP.seq (WP.mono (ksqzGlue_ok dst len rate h.hoff h.hlen hr hs s) fun s1 ⟨⟨hv, hm⟩, k⟩ => ?_)
  have hsp : s1.gpr .rsp = s.gpr .rsp := k.gpr (by decide)
  refine squeezeWith_call P (ksqzArgs h hv k) (covers_nil_wr (by rw [k.2.2]; exact h.w)) (by rw [k.2.2]; exact h.w)
    fun s' hrd hwr hcs hf ho => ⟨⟨hrd.trans k.2.1, hwr.trans k.2.2,
      fun r hr => by rw [hcs r hr, k.gpr (argRegs_cs r hr)], ?_⟩, ?_⟩
  · rw [← hm, ← hsp]; exact Frame.below_mono hf (by omega_arith) (by omega_arith)
  · rw [ho, hm]


theorem ksqzWith_scalar (rate : Nat) (dst : Ptr) (len : Nat) : ksqzWith .scalar rate dst len = ksqz rate dst len := by
  simp only [ksqzWith, ksqz, Impl.Sha3.X86_64.Stream.squeezeCall, suffix_scalar]

theorem ksqz_ok {dst : Ptr} {len rate : Nat} (hs : NA dst) {s : State} (h : KSqzH dst len rate s) :
    WP isa (ksqz rate dst len) s fun s' =>
      Post s s' [⟨pa s (sc 0), 200⟩, ⟨pa s dst, len⟩, ⟨pa s (sc 200), 640⟩] ∧
      bytesAt s'.mem (pa s dst) len = Spec.Sha3.squeezeFrom rate (stateAt s.mem (pa s (sc 0))) 0 len := by
  rw [← ksqzWith_scalar]; exact ksqzWith_ok .scalar hs h

theorem ksqzWith_tr (P : Proof.Sha3.X86_64.Permutation) {dst : Ptr} {len rate : Nat} (hs : NA dst) :
    RelCT isa (fun x y => KSqzH dst len rate x ∧ KSqzH dst len rate y ∧ x.gpr .rbx = y.gpr .rbx ∧
      x.gpr dst.1 = y.gpr dst.1 ∧ x.gpr .rsp = y.gpr .rsp) (ksqzWith P.callee rate dst len) fun _ _ => True :=
  RelCT.seq (RelCT.postDep (Q := fun x1 y1 => ∃ x y, (KSqzH dst len rate x ∧ KSqzH dst len rate y ∧
      x.gpr .rbx = y.gpr .rbx ∧ x.gpr dst.1 = y.gpr dst.1 ∧ x.gpr .rsp = y.gpr .rsp) ∧
      (((x1.gpr .rdi = pa x (sc 0) ∧ x1.gpr .rsi = BitVec.ofNat 64 rate ∧ x1.gpr .rdx = BitVec.ofNat 64 0 ∧
        x1.gpr .rcx = pa x dst ∧ x1.gpr .r8 = BitVec.ofNat 64 len ∧ x1.gpr .r9 = pa x (sc 200)) ∧ x1.mem = x.mem) ∧
        Keep argRegs x x1) ∧
      (((y1.gpr .rdi = pa y (sc 0) ∧ y1.gpr .rsi = BitVec.ofNat 64 rate ∧ y1.gpr .rdx = BitVec.ofNat 64 0 ∧
        y1.gpr .rcx = pa y dst ∧ y1.gpr .r8 = BitVec.ofNat 64 len ∧ y1.gpr .r9 = pa y (sc 200)) ∧ y1.mem = y.mem) ∧
        Keep argRegs y y1))
    (block_nomem_tr (nomem_append (nomem_append (nomem_append (nomem_append (lea_nomem _ _) (fun i hi s => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> rfl)) (lea_nomem _ _))
      (mov32i_nomem _ _)) (lea_nomem _ _)))
    (fun x y ⟨hx, hy, _⟩ => ⟨ksqzGlue_ok dst len rate hx.hoff hx.hlen (rate_small hx.hrate) hs x,
      ksqzGlue_ok dst len rate hy.hoff hy.hlen (rate_small hy.hrate) hs y⟩)
    fun x y _ _ hp h1 h2 => ⟨x, y, hp, h1, h2⟩)
    (RelCT.callEx (Proof.Sha3.X86_64.Stream.Squeeze.squeezeWith_correct P) P.squeezeCt
      fun x1 y1 ⟨x, y, ⟨hx, hy, e1, e2, e3⟩, ⟨⟨hv1, _⟩, k1⟩, ⟨⟨hv2, _⟩, k2⟩⟩ => by
        have hs1 : x1.gpr .rsp = x.gpr .rsp := k1.gpr (by decide)
        have hs2 : y1.gpr .rsp = y.gpr .rsp := k2.gpr (by decide)
        refine ⟨_, _, _, _, squeeze_pre (ksqzArgs hx hv1 k1), squeeze_pre (ksqzArgs hy hv2 k2), ?_,
          covers_nil_wr (by rw [k1.2.2]; exact hx.w), by rw [k1.2.2]; exact hx.w,
          covers_nil_wr (by rw [k2.2.2]; exact hy.w), by rw [k2.2.2]; exact hy.w, by rw [hs1, hs2, e3]⟩
        simp only [Proof.Sha3.squeezeX86_64, State.withRegions_gpr, State.callEntry_rsp,
          ce_gpr' _ (by decide : Reg.rdi ≠ .rsp), ce_gpr' _ (by decide : Reg.rsi ≠ .rsp),
          ce_gpr' _ (by decide : Reg.rdx ≠ .rsp), ce_gpr' _ (by decide : Reg.rcx ≠ .rsp),
          ce_gpr' _ (by decide : Reg.r8 ≠ .rsp), ce_gpr' _ (by decide : Reg.r9 ≠ .rsp), hv1.1, hv1.2.1, hv1.2.2.1,
          hv1.2.2.2.1, hv1.2.2.2.2.1, hv1.2.2.2.2.2, hv2.1, hv2.2.1, hv2.2.2.1, hv2.2.2.2.1, hv2.2.2.2.2.1,
          hv2.2.2.2.2.2, pa, e1, e2, hs1, hs2, e3, and_self])

end VG.Proof.MlKem.X86_64

end

end

/-!
# ML-KEM-768 on x86-64: the calls, in a layout

What each call of the top-level functions needs (`TwoH`, …) from a
layout (`Lay`) and a check of its pointers that evaluates to `true`
(`twoChk`, …), and two runs in the same layout (`LRel`), with the same
addresses in its registers, which every call keeps.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt rates)


theorem ksqz_tr {dst : Ptr} {len rate : Nat} (hs : NA dst) :
    RelCT isa (fun x y => KSqzH dst len rate x ∧ KSqzH dst len rate y ∧ x.gpr .rbx = y.gpr .rbx ∧
      x.gpr dst.1 = y.gpr dst.1 ∧ x.gpr .rsp = y.gpr .rsp) (ksqz rate dst len) fun _ _ => True := by
  rw [← ksqzWith_scalar]; exact ksqzWith_tr .scalar hs

/-! ## Checks -/

/-- A pointer an argument is moved from: its offset fits an immediate, and its bytes are readable. -/
def rdOk (bs : List (Reg × Nat)) (p : Ptr) (l : Nat) : Bool := decide (p.2 < 2 ^ 31) && inB bs p l

/-- A pointer to bytes that a call writes. -/
def wrOk (bs wbs : List (Reg × Nat)) (p : Ptr) (l : Nat) : Bool := rdOk bs p l && inB wbs p l

def accChk (bs wbs : List (Reg × Nat)) (f g : Ptr) : Bool :=
  wrOk bs wbs f 1024 && rdOk bs g 1024 && sepB bs f 1024 g 1024

def twoChk (bs wbs : List (Reg × Nat)) (p : Ptr) (n : Nat) (q : Ptr) (m : Nat) : Bool :=
  rdOk bs p n && wrOk bs wbs q m && sepB bs p n q m

def sampChk (bs wbs : List (Reg × Nat)) (a : Ptr) : Bool :=
  rdOk bs (sc oSB) 34 && wrOk bs wbs a 1024 && wrOk bs wbs (sc oSS) 2048 && sepB bs (sc oSB) 34 a 1024 &&
    sepB bs (sc oSB) 34 (sc oSS) 2048 && sepB bs a 1024 (sc oSS) 2048

/-- The Keccak state and the sponge functions' working space. -/
def kChk (bs wbs : List (Reg × Nat)) : Bool :=
  wrOk bs wbs (sc 0) 200 && wrOk bs wbs (sc 200) 640 && sepB bs (sc 0) 200 (sc 200) 640

def kabsChk (bs wbs : List (Reg × Nat)) (src : Ptr) (len : Nat) : Bool :=
  kChk bs wbs && rdOk bs src len && decide (len < 2 ^ 31) && sepB bs src len (sc 0) 200 &&
    sepB bs src len (sc 200) 640

def ksqzChk (bs wbs : List (Reg × Nat)) (dst : Ptr) (len : Nat) : Bool :=
  kChk bs wbs && wrOk bs wbs dst len && decide (len < 2 ^ 31) && sepB bs (sc 0) 200 dst len &&
    sepB bs dst len (sc 200) 640

/-! ## What the calls need -/

section
variable {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay rbs wbs s)
include L

theorem AccH.of {f g : Ptr} (hc : accChk (rbs ++ wbs) wbs f g = true) (redF : Reduced s.mem (pa s f))
    (redG : Reduced s.mem (pa s g)) : AccH f g s := by
  simp only [accChk, wrOk, rdOk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨ho, hr⟩, hw⟩, ho2, hr2⟩, hs⟩ := hc
  exact ⟨⟨ho, ho2⟩, redF, redG, L.disj hs, L.stkD hr, L.stkD hr2,
    covers_append (covers_cons (L.cR hr2) covers_nil) (covers_cons (L.cR hr) covers_nil),
    covers_cons (L.cW hw) covers_nil⟩

theorem TwoH.of {p q : Ptr} {n m : Nat} (hc : twoChk (rbs ++ wbs) wbs p n q m = true) : TwoH p q n m s := by
  simp only [twoChk, wrOk, rdOk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hop, hrp⟩, ⟨hoq, hrq⟩, hwq⟩, hs⟩ := hc
  exact ⟨⟨hop, hoq⟩, L.disj hs, L.stkD hrp, L.stkD hrq,
    covers_append (covers_cons (L.cR hrp) covers_nil) (covers_cons (L.cR hrq) covers_nil),
    covers_cons (L.cW hwq) covers_nil⟩

theorem CEH.of {ws : List Nat} {f out : Ptr} {d : Nat} (hc : twoChk (rbs ++ wbs) wbs f 1024 out (32 * d) = true)
    (hd : d ∈ ws) (red : Reduced s.mem (pa s f)) : CEH ws f out d s :=
  have h := TwoH.of L hc
  ⟨h.off, hd, red, h.d, h.kP, h.kQ, h.c, h.w⟩

theorem DDH.of {ws : List Nat} {b f : Ptr} {d : Nat} (hc : twoChk (rbs ++ wbs) wbs b (32 * d) f 1024 = true)
    (hd : d ∈ ws) : DDH ws b f d s :=
  have h := TwoH.of L hc
  ⟨h.off, hd, h.d, h.kP, h.kQ, h.c, h.w⟩

theorem SampH.of {a : Ptr} (hc : sampChk (rbs ++ wbs) wbs a = true) : SampH a s := by
  simp only [sampChk, wrOk, rdOk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨_, hrs⟩, ⟨hoa, hra⟩, hwa⟩, ⟨_, hrz⟩, hwz⟩, s1⟩, s2⟩, s3⟩ := hc
  exact ⟨hoa, L.disj s1, L.disj s2, L.disj s3, L.stkD hrs, L.stkD hra, L.stkD hrz, L.nwp hrz,
    covers_append (covers_cons (L.cR hrs) covers_nil) (covers_cons (L.cR hra) (covers_cons (L.cR hrz) covers_nil)),
    covers_cons (L.cW hwa) (covers_cons (L.cW hwz) covers_nil)⟩

theorem kChk_spec (hc : kChk (rbs ++ wbs) wbs = true) :
    Region.Disjoint ⟨pa s (sc 0), 200⟩ ⟨pa s (sc 200), 640⟩ ∧
    (below (s.gpr .rsp) 32).Disjoint ⟨pa s (sc 0), 200⟩ ∧ (below (s.gpr .rsp) 32).Disjoint ⟨pa s (sc 200), 640⟩ ∧
    Covers [⟨pa s (sc 0), 200⟩] (s.rd ++ s.wr) ∧ Covers [⟨pa s (sc 200), 640⟩] (s.rd ++ s.wr) ∧
    Covers [⟨pa s (sc 0), 200⟩] s.wr ∧ Covers [⟨pa s (sc 200), 640⟩] s.wr := by
  simp only [kChk, wrOk, rdOk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨_, h1⟩, w1⟩, ⟨_, h2⟩, w2⟩, hs⟩ := hc
  exact ⟨L.disj hs, L.stkD h1, L.stkD h2, L.cR h1, L.cR h2, L.cW w1, L.cW w2⟩

theorem KAbsH.of {src : Ptr} {len rate pos : Nat} (hc : kabsChk (rbs ++ wbs) wbs src len = true)
    (hrate : rate ∈ rates) (hpos : pos < rate) : KAbsH src len rate pos s := by
  simp only [kabsChk, rdOk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hk, ho, hr⟩, hl⟩, s1⟩, s2⟩ := hc
  obtain ⟨d0, k0, k1, c0, c1, w0, w1⟩ := kChk_spec L hk
  exact ⟨ho, hl, hrate, hpos, d0, L.disj s1, L.disj s2, k0, L.stkD hr, k1,
    covers_append (covers_cons (L.cR hr) covers_nil) (covers_cons c0 (covers_cons c1 covers_nil)),
    covers_cons w0 (covers_cons w1 covers_nil)⟩

theorem KPadH.of {rate pos : Nat} (hc : kChk (rbs ++ wbs) wbs = true) (hrate : rate ∈ rates) (hpos : pos < rate) :
    KPadH rate pos s := by
  obtain ⟨d0, k0, k1, _, _, w0, w1⟩ := kChk_spec L hc
  exact ⟨hrate, hpos, d0, k0, k1, covers_cons w0 (covers_cons w1 covers_nil)⟩

theorem KSqzH.of {dst : Ptr} {len rate : Nat} (hc : ksqzChk (rbs ++ wbs) wbs dst len = true) (hrate : rate ∈ rates) :
    KSqzH dst len rate s := by
  simp only [ksqzChk, wrOk, rdOk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hk, ⟨ho, hr⟩, hw⟩, hl⟩, s1⟩, s2⟩ := hc
  obtain ⟨d0, k0, k1, _, _, w0, w1⟩ := kChk_spec L hk
  exact ⟨ho, hl, hrate, L.disj s1, d0, L.disj s2, k0, L.stkD hr, k1,
    covers_cons w0 (covers_cons (L.cW hw) (covers_cons w1 covers_nil))⟩

end

/-! ## Two runs in a layout -/

/-- Two states in the layout, with the same addresses in its registers and the same stack pointer. -/
def LRel (rbs wbs : List (Reg × Nat)) (x y : State) : Prop :=
  Lay rbs wbs x ∧ Lay rbs wbs y ∧ (∀ b ∈ rbs ++ wbs, x.gpr b.1 = y.gpr b.1) ∧ x.gpr .rsp = y.gpr .rsp

theorem LRel.eq {rbs wbs : List (Reg × Nat)} {x y : State} (h : LRel rbs wbs x y) {p : Ptr} {l : Nat}
    (hin : inB (rbs ++ wbs) p l = true) : x.gpr p.1 = y.gpr p.1 := by
  obtain ⟨n, hn, _⟩ := inB_spec hin
  exact h.2.2.1 (p.1, n) hn

theorem LRel.post {rbs wbs : List (Reg × Nat)} {x y x' y' : State} {W₁ W₂ : List Region} (h : LRel rbs wbs x y)
    (hcs : ∀ b ∈ rbs ++ wbs, b.1 ∈ bases) (hx : PostB x x' W₁) (hy : PostB y y' W₂) : LRel rbs wbs x' y' :=
  ⟨h.1.post hx hcs, h.2.1.post hy hcs, fun b hb => by rw [hx.bs _ (hcs b hb), hy.bs _ (hcs b hb)]; exact h.2.2.1 b hb,
    by rw [hx.rsp, hy.rsp]; exact h.2.2.2⟩

end VG.Proof.MlKem.X86_64
