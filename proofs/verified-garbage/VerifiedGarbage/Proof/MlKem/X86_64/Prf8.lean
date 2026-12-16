module

public import VerifiedGarbage.Proof.MlKem.X86_64.Prfs
public import VerifiedGarbage.Proof.MlKem.X86_64.FragCall
import VerifiedGarbage.Proof.MlKem.X86_64.S4Loop
import VerifiedGarbage.Proof.MlKem.X86_64.S4Squeeze
import VerifiedGarbage.Proof.MlKem.X86_64.FragC
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
import VerifiedGarbage.Proof.Sha3.Arith
public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
import VerifiedGarbage.Proof.MlKem.X86_64.ArithOk
meta import VerifiedGarbage.Impl.MlKem.X86_64.Frag
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.X86_64.Taint
meta import VerifiedGarbage.Proof.MlKem.X86_64.FragCall

/-!
# ML-KEM on x86-64: up to eight outputs of `PRF₂` at once

`prf8` (`Impl/MlKem/X86_64/Frag.lean`) meets `prf8K`, and the callers' `prfsAvx512` is
what `Callee4.prfs` has to be (`prfsAvx512_ok`, `prfsAvx512_tr`).
-/

-- separate module: its proofs cost more than their imports, and `Sample4Impl` changes often
@[expose] public section

namespace VG.Proof.MlKem.X86_64.Prf8

open VG VG.X86_64 VG.Impl.MlKem.X86_64 VG.Impl.MlKem.X86_64.Prf8
open VG.Spec.MlKem
open VG.Spec.Sha3 (keccakF RC bytesAt)
open VG.Proof.Sha3 (byteOf byteOf_eq)
open VG.Proof.Sha3.X86_64.X4 (q4 la Lanes4 Pre4 wp_vmovq wp_vbcast wp_vst wp_vxor readW_write256 q4_ymm)
open VG.Proof.MlKem.X86_64.S4 (vz_ok)
open VG.Proof.MlKem.X86_64.SH (PV P0_lane)
open VG.Proof.MlKem.X86_64.Prf4 (P0 bytes_prf)
open VG.Proof.Sha3.X86_64 (wp_movi64 wp_movm wp_store wp_addi wp_nil)

/-- `prf8` for `n` outputs, from index `N`. -/
def prf8K (N n : Nat) : Contract isa where
  pre s :=
    s.rd = [⟨s.gpr .rsi, 32⟩] ∧ s.wr = [⟨s.gpr .rdi, 2368⟩, ⟨s.gpr .r8, 128 * n⟩] ∧
    (s.gpr .rdx = BitVec.ofNat 64 n ∧ s.gpr .r9 = BitVec.ofNat 64 (0x1f00 + N)) ∧
    Region.Disjoint ⟨s.gpr .rdi, 2368⟩ ⟨s.gpr .r8, 128 * n⟩ ∧ Region.Disjoint ⟨s.gpr .rdi, 2368⟩ ⟨s.gpr .rsi, 32⟩ ∧
    (retR s).Disjoint ⟨s.gpr .rdi, 2368⟩ ∧ (retR s).Disjoint ⟨s.gpr .r8, 128 * n⟩
  post s s' := ∀ i < n, bytesAt s'.mem (s.gpr .r8 + BitVec.ofNat 64 (128 * i)) 128 =
    prf 2 (bytesAt s.mem (s.gpr .rsi) 32) (BitVec.ofNat 8 (N + i))
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .rsp = s₂.gpr .rsp

/-- Element `k` of row `r` of the working space before the permutation: of the two groups of states and the table. -/
def G (σ : State) (N r k : Nat) : BitVec 64 :=
  if r < 25 then PV σ.mem (σ.gpr .rsi) (BitVec.ofNat 64 (0x1f00 + (N + 2 * k))) r
  else if r < 50 then PV σ.mem (σ.gpr .rsi) (BitVec.ofNat 64 (0x1f00 + (N + (2 * k + 1)))) (r - 25)
  else RC (r - 50)

/-- While the working space is filled: the elements `D` are written. -/
structure Fl (σ : State) (N : Nat) (v : BitVec 64) (D : Nat → Nat → Prop) (s : State) : Prop where
  keep : Keep [.rax, .r9] σ s
  r9 : s.gpr .r9 = v
  fr : Frame [⟨σ.gpr .rdi, 2368⟩] σ.mem s.mem
  done : ∀ r < 74, ∀ k < 4, D r k → s.mem.readW (la (σ.gpr .rdi) r k) 64 = G σ N r k

section
variable {σ : State} {N n : Nat} {v : BitVec 64} {D D' : Nat → Nat → Prop} {s : State}

theorem Fl.mono (h : Fl σ N v D s) (hD : ∀ r < 74, ∀ k < 4, D' r k → D r k) : Fl σ N v D' s :=
  ⟨h.keep, h.r9, h.fr, fun r hr k hk d => h.done r hr k hk (hD r hr k hk d)⟩

/-- A step that writes no memory. -/
theorem Fl.step' {s' : State} {v' : BitVec 64} (h : Fl σ N v D s) (hm : s'.mem = s.mem) (k : Keep [.rax, .r9] s s') (h9 : s'.gpr .r9 = v') :
    Fl σ N v' D s' :=
  ⟨(h.keep.trans k).mono (by decide), h9, by rw [hm]; exact h.fr, by rw [hm]; exact h.done⟩

theorem Fl.step {s' : State} (h : Fl σ N v D s) (hm : s'.mem = s.mem) (k : Keep [.rax] s s') : Fl σ N v D s' :=
  h.step' hm (k.mono (by decide)) ((k.gpr (by decide)).trans h.r9)

variable (hp : (prf8K N n).pre σ)
include hp

/-- A row written. -/
theorem row_ok {R : Nat} (hR : R < 74) (h : Fl σ N v D s) (hv : ∀ k < 4, q4 s .xmm0 k = G σ N R k) {is : List Instr} {Q : State → Prop}
    (k : ∀ s', Fl σ N v (fun r k => r = R ∨ D r k) s' → (∀ k < 4, q4 s' .xmm0 k = q4 s .xmm0 k) → s'.gpr = s.gpr → WP isa (.block is) s' Q) :
    WP isa (.block (Impl.Sha3.X86_64.X4.st .rdi R .xmm0 :: is)) s Q := by
  obtain ⟨-, hw, -⟩ := hp
  refine wp_vst (a := σ.gpr .rdi + BitVec.ofNat 64 (32 * R)) (by rw [VG.Proof.Sha3.X86_64.ea_at, h.keep.gpr (by decide)])
    (by rw [h.keep.2.2, hw]; exact ⟨_, List.mem_cons_self .., Offset.contains_base _ (by omega_arith) (by omega_arith)⟩)
    fun s' g q m r w => k s' ⟨⟨fun r hr => by rw [g]; exact h.keep.gpr hr, r.trans h.keep.2.1, w.trans h.keep.2.2⟩, (congrFun g _).trans h.r9, ?_, fun r hr j hk d => ?_⟩
      (fun _ _ => q _ _) g
  · rw [m]
    exact h.fr.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_arith) (by omega_arith))
  · rw [m]
    by_cases e : r = R
    · subst e
      rw [la, ← Offset.add_add, readW_write256 _ _ _ hk, q4_ymm _ _ hk, hv j hk]
    · exact (readW_writeW_off s.mem (σ.gpr .rdi) (s.ymm .xmm0) (d := 32 * r + 8 * j)
        (e := 32 * R) (n := 8) (by omega_arith) (by omega_arith) (by omega_arith)).trans (h.done r hr j hk (d.resolve_left e))

omit hp in
/-- `rax`, whose value is `u`, in every element of `xmm0`. -/
theorem spread_ok {u : BitVec 64} (h : Fl σ N v D s) (hv : s.gpr .rax = u) {is : List Instr} {Q : State → Prop}
    (k : ∀ s', Fl σ N v D s' → (∀ k < 4, q4 s' .xmm0 k = u) → s'.gpr = s.gpr → WP isa (.block is) s' Q) :
    WP isa (.block (spread ++ is)) s Q :=
  wp_vmovq fun s₁ u₁ => wp_vbcast fun s₂ u₂ => k s₂
    (h.step (u₂.mem.trans u₁.mem) ⟨fun r _ => by rw [u₂.gpr, u₁.gpr], u₂.rd.trans u₁.rd, u₂.wr.trans u₁.wr⟩)
    (fun k hk => by rw [u₂.val k hk, u₁.val 0 (by decide), ite_eq_left rfl, hv]) (u₂.gpr.trans u₁.gpr)

theorem rc_ok (h : Fl σ N v D s) :
    WP isa (.block (Impl.Sha3.X86_64.X4.rcTable .rdi 50)) s (Fl σ N v fun r _ => 50 ≤ r) := by
  refine WP.mono (wp_range_flatMap (M := isa) (fun i s => Fl σ N v (fun r _ => 50 ≤ r ∧ r < 50 + i) s) (fun i s hi h => ?_) 24 (Nat.le_refl _) s
    (h.mono fun r _ _ _ d => absurd d (by omega_arith))) fun s h => h.mono fun r hr _ _ d => ⟨d, by omega_arith⟩
  refine wp_movi64 fun s₁ u₁ => spread_ok (u := RC i) (h.step u₁.mem ⟨fun r hr => u₁.other r (by rintro rfl; exact hr (by decide)), u₁.rd, u₁.wr⟩) u₁.gpr
    fun s₂ f₂ q₂ _ => row_ok hp (R := 50 + i) (by omega_arith) f₂ (fun k hk => by
      rw [q₂ k hk, G, ite_eq_right (by omega_arith), ite_eq_right (by omega_arith), Nat.add_sub_cancel_left])
    fun s₃ f₃ _ _ => wp_nil (f₃.mono fun r _ _ _ d => by omega_arith)

/-- Lane `j` of every state. -/
theorem lanes_ok {j : Nat} (hj : j < 25) (h : Fl σ N v D s) {u : BitVec 64} (hv : ∀ k < 4, q4 s .xmm0 k = u)
    (hP : ∀ w, PV σ.mem (σ.gpr .rsi) w j = u) {is : List Instr} {Q : State → Prop}
    (k : ∀ s', Fl σ N v (fun r k => r = j ∨ r = 25 + j ∨ D r k) s' → (∀ k < 4, q4 s' .xmm0 k = u) → WP isa (.block is) s' Q) :
    WP isa (.block (lanes j ++ is)) s Q :=
  row_ok hp (R := j) (by omega_arith) h (fun k hk => by rw [hv k hk, G, ite_eq_left hj, hP]) fun s₁ f₁ q₁ _ =>
    row_ok hp (R := 25 + j) (by omega_arith) f₁ (fun k hk => by
      rw [q₁ k hk, hv k hk, G, ite_eq_right (by omega_arith), ite_eq_left (by omega_arith), Nat.add_sub_cancel_left, hP])
      fun s₂ f₂ q₂ _ => k s₂ (f₂.mono fun r _ _ _ d => d.elim (fun h => .inr (.inl h)) fun d => d.elim .inl fun d => .inr (.inr d))
        fun k hk => by rw [q₂ k hk, q₁ k hk, hv k hk]

omit hp in
theorem zlane_lt {i : Nat} (hi : i < 19) : 4 < zlane i ∧ zlane i < 25 ∧ zlane i ≠ 16 := by
  unfold zlane; split <;> omega_arith

theorem zero_ok (h : Fl σ N v D s) {is : List Instr} {Q : State → Prop}
    (k : ∀ s', Fl σ N v (fun r k => (∃ i < 19, r = zlane i ∨ r = 25 + zlane i) ∨ D r k) s' → WP isa (.block is) s' Q) :
    WP isa (.block ((Impl.Sha3.X86_64.X4.vb .vpxor .xmm0 .xmm0 .xmm0 :: ((List.range 19).flatMap fun i => lanes (zlane i))) ++ is)) s Q := by
  rw [WP.block_append_iff]
  refine wp_vxor fun s₁ u₁ => WP.mono (wp_range_flatMap (M := isa) (fun i s => Fl σ N v (fun r k => (∃ i' < i, r = zlane i' ∨ r = 25 + zlane i') ∨ D r k) s ∧
      ∀ k < 4, q4 s .xmm0 k = 0) (fun i s hi ⟨f, q⟩ => ?_) 19 (Nat.le_refl _) s₁
    ⟨(h.step u₁.mem ⟨fun r _ => by rw [u₁.gpr], u₁.rd, u₁.wr⟩).mono fun r _ k _ d => d.resolve_left fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _),
      fun k hk => by rw [u₁.val k hk, BitVec.xor_self]; rfl⟩) fun s h => k s h.1
  have z := zlane_lt hi
  refine List.append_nil (lanes _) ▸ lanes_ok hp z.2.1 f q (fun u => by
    rw [PV, ite_eq_right (by omega_arith), ite_eq_right (by omega_arith), ite_eq_right z.2.2]) fun s₁ f₁ q₁ =>
      wp_nil ⟨f₁.mono fun r _ k _ d => ?_, q₁⟩
  rcases d with ⟨i', hi', e⟩ | d
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h | rfl
    · exact .inr (.inr (.inl ⟨i', h, e⟩))
    · exact e.elim .inl fun e => .inr (.inl e)
  · exact .inr (.inr (.inr d))

theorem sig_ok (h : Fl σ N v D s) :
    WP isa (.block ((List.range 4).flatMap fun j => .mov .rax (.mem (at_ .rsi (8 * j))) :: (spread ++ lanes j))) s
      (Fl σ N v fun r k => (r < 4 ∨ 25 ≤ r ∧ r < 29) ∨ D r k) := by
  refine WP.mono (wp_range_flatMap (M := isa) (fun i s => Fl σ N v (fun r k => (r < i ∨ 25 ≤ r ∧ r < 25 + i) ∨ D r k) s)
    (fun i s hi f => ?_) 4 (Nat.le_refl _) s (h.mono fun r _ k _ d => d.resolve_left (by omega_arith))) fun s h => h
  obtain ⟨hr, hw, -, -, hd, -⟩ := id hp
  refine wp_movm (a := σ.gpr .rsi + BitVec.ofNat 64 (8 * i)) (by rw [ea_at, f.keep.gpr (by decide)])
    ⟨⟨σ.gpr .rsi, 32⟩, List.mem_append_left _ (by rw [f.keep.2.1, hr]; exact List.mem_singleton_self _), Offset.contains_base _ (by omega_arith) (by omega_arith)⟩
    fun s₁ u₁ => ?_
  have e : s₁.gpr .rax = σ.mem.readW (σ.gpr .rsi + BitVec.ofNat 64 (8 * i)) 64 := by
    rw [u₁.gpr, f.fr.readW (r := ⟨σ.gpr .rsi, 32⟩) (Offset.contains_base _ (by omega_arith) (by omega_arith))
      (fun r hr => by rw [List.mem_singleton.mp hr]; exact hd.symm) (by decide)]
  refine spread_ok (f.step u₁.mem ⟨fun r hr => u₁.other r (by rintro rfl; exact hr (by decide)), u₁.rd, u₁.wr⟩) e fun s₂ f₂ q₂ _ => ?_
  exact List.append_nil (lanes _) ▸ lanes_ok hp (by omega_arith) f₂ q₂ (fun u => by rw [PV, ite_eq_left hi]) fun s₃ f₃ _ =>
    wp_nil (f₃.mono fun r _ k _ d => d.elim (fun d => (by omega_arith : r = i ∨ r = 25 + i ∨ r < i ∨ 25 ≤ r ∧ r < 25 + i).elim .inl
      fun e => e.elim (fun e => .inr (.inl e)) fun e => .inr (.inr (.inl e))) fun d => .inr (.inr (.inr d)))

theorem last_ok (h : Fl σ N v D s) : WP isa (.block (.movImm64 .rax 0x8000000000000000#64 :: (spread ++ lanes 16))) s
    (Fl σ N v fun r k => r = 16 ∨ r = 41 ∨ D r k) :=
  wp_movi64 fun s₁ u₁ => spread_ok (h.step u₁.mem ⟨fun r hr => u₁.other r (by rintro rfl; exact hr (by decide)), u₁.rd, u₁.wr⟩) u₁.gpr fun s₂ f₂ q₂ _ =>
    List.append_nil (lanes _) ▸ lanes_ok hp (by decide) f₂ q₂ (fun u => rfl) fun s₃ f₃ _ => wp_nil f₃

/-- Element `k` of row `R` written. -/
theorem el_ok {R K : Nat} (hR : R < 74) (hK : K < 4) (h : Fl σ N v D s) (hv : s.gpr .r9 = G σ N R K) {is : List Instr} {Q : State → Prop}
    (k : ∀ s', Fl σ N v (fun r k => r = R ∧ k = K ∨ D r k) s' → s'.gpr = s.gpr → WP isa (.block is) s' Q) :
    WP isa (.block (.store (at_ .rdi (32 * R + 8 * K)) .r9 :: is)) s Q := by
  obtain ⟨-, hw, -⟩ := hp
  refine wp_store (a := la (σ.gpr .rdi) R K) (by rw [ea_at, h.keep.gpr (by decide), la])
    (by rw [h.keep.2.2, hw]; exact ⟨_, List.mem_cons_self .., Offset.contains_base _ (by omega_arith) (by omega_arith)⟩)
    fun s' g m r w => k s' ⟨⟨fun r hr => by rw [g]; exact h.keep.gpr hr, r.trans h.keep.2.1, w.trans h.keep.2.2⟩, (congrFun g _).trans h.r9, ?_, fun r hr j hk d => ?_⟩ g
  · rw [m]
    exact h.fr.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_arith) (by omega_arith))
  · rw [m]
    by_cases e : r = R ∧ j = K
    · obtain ⟨rfl, rfl⟩ := e
      exact (Mem.readW_writeW_self64 ..).trans hv
    · exact (readW_writeW_off s.mem (σ.gpr .rdi) (s.gpr .r9) (d := 32 * r + 8 * j)
        (e := 32 * R + 8 * K) (n := 8) (by omega_arith) (by omega_arith) (by omega_arith)).trans (h.done r hr j hk (d.resolve_left e))

theorem idx_ok (h : Fl σ N v D s) (h9 : v = BitVec.ofNat 64 (0x1f00 + N)) :
    WP isa (.block ((List.range 4).flatMap fun k => [.store (at_ .rdi (128 + 8 * k)) .r9, .alu .add .r9 (.imm 1),
      .store (at_ .rdi (928 + 8 * k)) .r9, .alu .add .r9 (.imm 1)])) s (fun s => ∃ v, Fl σ N v (fun r k => r = 4 ∨ r = 29 ∨ D r k) s) := by
  refine WP.mono (wp_range_flatMap (M := isa) (fun i s => Fl σ N (BitVec.ofNat 64 (0x1f00 + (N + 2 * i))) (fun r k => (r = 4 ∨ r = 29) ∧ k < i ∨ D r k) s) (fun i s hi f => ?_) 4 (Nat.le_refl _) s
    (h9 ▸ h.mono fun r _ k _ d => d.resolve_left (by omega_arith))) fun s h => ⟨_, h.mono fun r _ k hk d => ?_⟩
  · have add {s s' : State} {v : Nat} (u : VG.Proof.Sha3.X86_64.Upd s s' .r9 (s.gpr .r9 + (1#32).signExtend 64))
        (e : s.gpr .r9 = BitVec.ofNat 64 v) : s'.gpr .r9 = BitVec.ofNat 64 (v + 1) := by
      rw [u.gpr, e, BitVec.ofNat_add]; rfl
    have kp {s s' : State} {v : BitVec 64} (u : VG.Proof.Sha3.X86_64.Upd s s' .r9 v) : Keep [.rax, .r9] s s' :=
      ⟨fun r hr => u.other r (by rintro rfl; exact hr (by decide)), u.rd, u.wr⟩
    refine el_ok hp (R := 4) (K := i) (by decide) hi f (by rw [f.r9]; rfl) fun s₁ f₁ g₁ => wp_addi fun s₂ u₂ => ?_
    have e₂ := add u₂ f₁.r9
    refine el_ok hp (R := 29) (K := i) (by decide) hi (f₁.step' u₂.mem (kp u₂) e₂) (by rw [e₂]; rfl) fun s₃ f₃ g₃ =>
      wp_addi fun s₄ u₄ => wp_nil ((f₃.step' u₄.mem (kp u₄) (add u₄ f₃.r9)).mono fun r _ k _ d => ?_)
    rcases d with ⟨h, hk⟩ | d
    · by_cases e : k = i
      · exact h.elim (fun h => .inr (.inl ⟨h, e⟩)) fun h => .inl ⟨h, e⟩
      · exact .inr (.inr (.inl ⟨h, by omega_arith⟩))
    · exact .inr (.inr (.inr d))
  · rcases d with h | h | d
    exacts [.inl ⟨.inl h, hk⟩, .inl ⟨.inr h, hk⟩, .inr d]

omit hp in
theorem all_rows : ∀ r < 50, (r = 4 ∨ r = 29 ∨ r = 16 ∨ r = 41) ∨ (r < 4 ∨ 25 ≤ r ∧ r < 29) ∨ ∃ i < 19, r = zlane i ∨ r = 25 + zlane i := by
  decide

theorem fill_ok (h9 : σ.gpr .r9 = BitVec.ofNat 64 (0x1f00 + N)) :
    WP isa (.block (Impl.Sha3.X86_64.X4.rcTable .rdi 50 ++ fill)) σ fun s => ∃ v, Fl σ N v (fun _ _ => True) s := by
  rw [WP.block_append_iff]
  refine WP.mono (rc_ok hp (v := σ.gpr .r9) (D := fun _ _ => False) ⟨Keep.refl _ _, rfl, Frame.refl _ _, fun _ _ _ _ h => h.elim⟩) fun s₁ f₁ => ?_
  unfold fill
  rw [List.append_assoc, List.append_assoc]
  refine zero_ok hp f₁ fun s₂ f₂ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (sig_ok hp f₂) fun s₃ f₃ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (last_ok hp f₃) fun s₄ f₄ => ?_
  refine WP.mono (idx_ok hp f₄ h9) fun s₅ ⟨v, f₅⟩ => ⟨v, f₅.mono fun r hr k hk _ => ?_⟩
  by_cases h : r < 50
  · rcases all_rows r h with (e | e | e | e) | e | e
    exacts [.inl e, .inr (.inl e), .inr (.inr (.inl e)), .inr (.inr (.inr (.inl e))), .inr (.inr (.inr (.inr (.inl e)))),
        .inr (.inr (.inr (.inr (.inr (.inl e)))))]
  · exact .inr (.inr (.inr (.inr (.inr (.inr (Nat.le_of_not_lt h))))))

omit hp in
theorem args_ok (h : Fl σ N v (fun _ _ => True) s) : WP isa (.block args) s fun s' =>
    (s'.mem = s.mem ∧ s'.gpr .r10 = σ.gpr .rdx ∧ s'.gpr .rsi = σ.gpr .rdi + BitVec.ofNat 64 800 ∧
      s'.gpr .rdx = σ.gpr .rdi + BitVec.ofNat 64 1600 ∧ s'.gpr .rcx = σ.gpr .rdi + BitVec.ofNat 64 2368) ∧ Keep [.r10, .rsi, .rdx, .rcx] s s' := by
  have e := h.keep.gpr (r := .rdi) (by decide)
  have e' := h.keep.gpr (r := .rdx) (by decide)
  refine WP.keep (rs := [.r10, .rsi, .rdx, .rcx]) (Q := fun s' => s'.mem = s.mem ∧ s'.gpr .r10 = σ.gpr .rdx ∧ s'.gpr .rsi = σ.gpr .rdi + BitVec.ofNat 64 800 ∧
      s'.gpr .rdx = σ.gpr .rdi + BitVec.ofNat 64 1600 ∧ s'.gpr .rcx = σ.gpr .rdi + BitVec.ofNat 64 2368) ?_ (by decide)
  unfold args
  xrun [e, e']
  exact ⟨rfl, rfl, rfl⟩

end

/-- Where output `i` starts in the working space. -/
def ofs (i : Nat) : Nat := 800 * (i % 2) + 8 * (i / 2)

/-- The state of output `i`. -/
def ST (σ : State) (N i : Nat) : Spec.Sha3.State := keccakF (P0 (bytesAt σ.mem (σ.gpr .rsi) 32) (BitVec.ofNat 8 (N + i)))

/-- While outputs are copied: the first `w` words are written. -/
structure Ou (σ : State) (N n i w : Nat) (s : State) : Prop where
  keep : Keep [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10] σ s
  rdi : s.gpr .rdi = σ.gpr .rdi + BitVec.ofNat 64 (ofs i)
  rsi : s.gpr .rsi = σ.gpr .rdi + BitVec.ofNat 64 (ofs (i + 1))
  r8 : s.gpr .r8 = σ.gpr .r8 + BitVec.ofNat 64 (128 * i)
  fr : Frame [⟨σ.gpr .rdi, 2368⟩, ⟨σ.gpr .r8, 128 * n⟩] σ.mem s.mem
  st : ∀ i < 8, ∀ j < 25, s.mem.readW (σ.gpr .rdi + BitVec.ofNat 64 (ofs i + 32 * j)) 64 = (ST σ N i)[j]!
  done : ∀ k < w, s.mem.readW (σ.gpr .r8 + BitVec.ofNat 64 (8 * k)) 64 = (ST σ N (k / 16))[k % 16]!

section
variable {σ : State} {N n : Nat} {v : BitVec 64} {s : State} (hp : (prf8K N n).pre σ)
include hp

theorem perm_ok (hN : N + 8 ≤ 256) (h9 : σ.gpr .r9 = BitVec.ofNat 64 (0x1f00 + N)) :
    WP isa (.seq (.block (Impl.Sha3.X86_64.X4.rcTable .rdi 50 ++ fill ++ args)) Impl.Sha3.X86_64.X4R.permute8R) σ
      fun s => Ou σ N n 0 0 s ∧ s.gpr .r10 = BitVec.ofNat 64 n := by
  obtain ⟨hr, hw, ⟨hdx, -⟩, hd, hS, -⟩ := id hp
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (fill_ok hp h9) fun s₁ ⟨v, f⟩ => WP.mono (args_ok f) fun s₂ ⟨⟨m₂, e10, esi, edx, ecx⟩, k₂⟩ => ?_
  let A (k : Nat) : Spec.Sha3.State := P0 (bytesAt σ.mem (σ.gpr .rsi) 32) (BitVec.ofNat 8 (N + if k < 4 then 2 * k else 2 * (k - 4) + 1))
  have mW : (⟨σ.gpr .rdi, 2368⟩ : Region) ∈ s₂.wr := by rw [k₂.2.2, f.keep.2.2, hw]; exact List.mem_cons_self ..
  have hpre : Pre4 s₂ (σ.gpr .rdi) (σ.gpr .rdi + BitVec.ofNat 64 800) (σ.gpr .rdi + BitVec.ofNat 64 1600) := by
    refine ⟨fun i _ => ⟨_, mW, Offset.contains_base _ (by omega_arith) (by omega_arith)⟩,
      fun i _ => ⟨_, mW, ?_⟩, fun r _ => ⟨_, List.mem_append_right _ mW, ?_⟩,
      Offset.base_disjoint _ (by decide) (by decide), Offset.base_disjoint _ (by decide) (by decide),
      Offset.disjoint _ (by decide) (by decide) (by decide), fun r hr k hk => ?_⟩
    · rw [Offset.add_add]; exact Offset.contains_base _ (by omega_arith) (by omega_arith)
    · rw [Offset.add_add]; exact Offset.contains_base _ (by omega_arith) (by omega_arith)
    · rw [la, Offset.add_add, show 1600 + (32 * r + 8 * k) = 32 * (50 + r) + 8 * k by omega_arith, m₂]
      refine (f.done (50 + r) (by omega_arith) k hk trivial).trans ?_
      rw [G, ite_eq_right (by omega_arith), ite_eq_right (by omega_arith), Nat.add_sub_cancel_left]
  refine WP.mono (VG.Proof.Sha3.X86_64.X4R.permute8R_ok hpre (A := A) (by rw [k₂.gpr (by decide), f.keep.gpr (by decide)]) esi edx
    (by rw [ecx, Offset.add_add]) (fun i hi k hk => ?_) fun i hi k hk => ?_) fun s₃ ⟨la₃, lb₃, f₃, rd₃, wr₃, _, g₃⟩ => ?_
  · rw [m₂, f.done i (by omega_arith) k hk trivial, G, ite_eq_left hi]
    simp only [A, ite_eq_left hk]
    exact (P0_lane (by omega_arith) hi).symm
  · have e := f.done (25 + i) (by omega_arith) k hk trivial
    rw [G, ite_eq_right (by omega_arith), ite_eq_left (by omega_arith), Nat.add_sub_cancel_left] at e
    rw [la, Offset.add_add, m₂, show 800 + (32 * i + 8 * k) = 32 * (25 + i) + 8 * k by omega_arith]
    refine e.trans ?_
    simp only [A, ite_eq_right (show ¬ k + 4 < 4 by omega_arith), Nat.add_sub_cancel]
    exact (P0_lane (by omega_arith) hi).symm
  · have g (r : Reg) (hr : r ∉ [Reg.rax, .rdx]) : s₃.gpr r = s₂.gpr r := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      exact g₃ r hr.1 hr.2
    refine ⟨⟨((f.keep.trans k₂).trans ⟨g, rd₃, wr₃⟩).mono (by decide), ?_, ?_, ?_, ?_, fun i hi j hj => ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩, ?_⟩
    · rw [g _ (by decide), k₂.gpr (by decide), f.keep.gpr (by decide)]; exact (BitVec.add_zero _).symm
    · rw [g _ (by decide), esi]; rfl
    · rw [g _ (by decide), k₂.gpr (by decide), f.keep.gpr (by decide)]; exact (BitVec.add_zero _).symm
    · refine (f.fr.sub fun r hr => ?_).trans ((m₂ ▸ f₃).sub fun r hr => ?_)
      · exact ⟨_, List.mem_cons_self .., by rw [List.mem_singleton.mp hr]; exact fun _ h => h⟩
      · refine ⟨_, List.mem_cons_self .., ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        exacts [Region.sub_prefix (by decide), Offset.sub_base _ (by decide)]
    · rcases Nat.mod_two_eq_zero_or_one i with h | h
      · have e := la₃ j hj (i / 2) (by omega_arith)
        rw [la] at e
        rw [ofs, h, show 800 * 0 + 8 * (i / 2) + 32 * j = 32 * j + 8 * (i / 2) by omega_arith, e, ST]
        simp only [A, ite_eq_left (show i / 2 < 4 by omega_arith), show 2 * (i / 2) = i by omega_arith]
      · have e := lb₃ j hj (i / 2) (by omega_arith)
        rw [la, Offset.add_add] at e
        rw [ofs, h, show 800 * 1 + 8 * (i / 2) + 32 * j = 800 + (32 * j + 8 * (i / 2)) by omega_arith, e, ST]
        simp only [A, ite_eq_right (show ¬ i / 2 + 4 < 4 by omega_arith), Nat.add_sub_cancel, show 2 * (i / 2) + 1 = i by omega_arith]
    · rw [g _ (by decide), e10, hdx]

/-- A word of output `i`. -/
theorem word_ok {i k : Nat} (hi : i < n) (hn : n ≤ 8) (hk : k < 16) (h : Ou σ N n i (16 * i + k) s) :
    WP isa (.block [.mov .rax (.mem (at_ .rdi (32 * k))), .store (at_ .r8 (8 * k)) .rax]) s (Ou σ N n i (16 * i + (k + 1))) := by
  obtain ⟨hr, hw, -, hd, -⟩ := id hp
  have mW : (⟨σ.gpr .rdi, 2368⟩ : Region) ∈ s.wr := by rw [h.keep.2.2, hw]; exact List.mem_cons_self ..
  have mO : (⟨σ.gpr .r8, 128 * n⟩ : Region) ∈ s.wr := by rw [h.keep.2.2, hw]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
  have ho : ofs i ≤ 824 := by unfold ofs; omega_arith
  refine wp_movm (a := σ.gpr .rdi + BitVec.ofNat 64 (ofs i + 32 * k)) (by rw [ea_at, h.rdi, Offset.add_add])
    ⟨_, List.mem_append_right _ mW, Offset.contains_base _ (by omega_arith) (by omega_arith)⟩ fun s₁ u₁ =>
    wp_store (a := σ.gpr .r8 + BitVec.ofNat 64 (8 * (16 * i + k))) (by
      rw [ea_at, u₁.other _ (by decide), h.r8, Offset.add_add, show 128 * i + 8 * k = 8 * (16 * i + k) by omega_arith])
      (by rw [u₁.wr]; exact ⟨_, mO, Offset.contains_base _ (by omega_arith) (by omega_arith)⟩) fun s₂ g₂ m₂ r₂ w₂ => wp_nil ?_
  have g (r : Reg) (hr : r ≠ .rax) : s₂.gpr r = s.gpr r := by rw [g₂, u₁.other r hr]
  have hm : s₂.mem = s.mem.writeW (σ.gpr .r8 + BitVec.ofNat 64 (8 * (16 * i + k))) (ST σ N i)[k]! := by
    rw [m₂, u₁.mem, u₁.gpr, h.st i (by omega_arith) k (by omega_arith)]
  refine ⟨(h.keep.trans (rs' := [.rax]) ⟨fun r hr => g r fun e => hr (e ▸ List.mem_singleton_self _), r₂.trans u₁.rd, w₂.trans u₁.wr⟩).mono (by decide),
    (g _ (by decide)).trans h.rdi, (g _ (by decide)).trans h.rsi, (g _ (by decide)).trans h.r8, ?_, fun i' hi' j hj => ?_, fun w hw => ?_⟩
  · rw [hm]
    exact h.fr.writeW (List.mem_cons_of_mem _ (List.mem_singleton_self _)) _ (Offset.contains_base _ (by omega_arith) (by omega_arith))
  · have : ofs i' ≤ 824 := by unfold ofs; omega_arith
    rw [hm, Mem.readW_writeW_sep (((hd.sub_left (Offset.sub_base (σ.gpr .rdi) (d := ofs i' + 32 * j) (n := 8) (k := 2368) (by omega_arith))).sub_right
      (Offset.sub_base (σ.gpr .r8) (d := 8 * (16 * i + k)) (n := 8) (k := 128 * n) (by omega_arith))).sep (Region.contains_self _ _)
      (Region.contains_self _ _)) (by decide)]
    exact h.st i' hi' j hj
  · rw [hm]
    by_cases e : w = 16 * i + k
    · subst e
      rw [show (16 * i + k) / 16 = i by omega_arith, show (16 * i + k) % 16 = k by omega_arith]
      exact Mem.readW_writeW_self64 ..
    · exact (readW_writeW_off s.mem (σ.gpr .r8) (ST σ N i)[k]! (d := 8 * w) (e := 8 * (16 * i + k)) (n := 8)
        (by omega_arith) (by omega_arith) (by omega_arith)).trans (h.done w (by omega_arith))

theorem loop_ok (hn0 : 0 < n) (hn : n ≤ 8) (h : Ou σ N n 0 0 s) (hc : s.gpr .r10 = BitVec.ofNat 64 n) :
    WP isa (.loop (.block (out ++ next)) .ne) s fun s => ∃ i, Ou σ N n i (16 * n) s := by
  refine wp_countdown (cnt := .r10) (by omega_arith) hn0 (fun i s => Ou σ N n i (16 * i) s) (fun i hi s h _ => ?_) (fun s h => ⟨_, h⟩) h hc
  rw [WP.block_append_iff]
  refine WP.mono (WP.keep (wp_range_flatMap (M := isa) (fun k s => Ou σ N n i (16 * i + k) s) (fun k s hk h => word_ok hp hi hn hk h) 16 (Nat.le_refl _) s h)
    (rs := [.rax]) (by decide)) fun s₁ ⟨h₁, k₁⟩ => ?_
  refine WP.mono (WP.keep (rs := [.rax, .rdi, .rsi, .r8, .r10]) (Q := fun s' : State => s'.mem = s₁.mem ∧ s'.gpr .rdi = s₁.gpr .rsi ∧
      s'.gpr .rsi = s₁.gpr .rdi + 8 ∧ s'.gpr .r8 = s₁.gpr .r8 + 128 ∧ s'.gpr .r10 = s₁.gpr .r10 - 1 ∧ s'.zf = some (s₁.gpr .r10 - 1 == 0))
    (by unfold next; xrun; rfl) (by decide)) fun s₂ ⟨⟨m, e1, e2, e3, e4, z⟩, k₂⟩ => ?_
  have e10 : s₁.gpr .r10 = s.gpr .r10 := k₁.gpr (by decide)
  refine ⟨⟨(h₁.keep.trans k₂).mono (by decide), e1.trans h₁.rsi, ?_, ?_, m ▸ h₁.fr, m ▸ h₁.st, ?_⟩, by rw [e4, e10], by rw [z, e10]⟩
  · rw [e2, h₁.rdi]
    refine (Offset.add_add _ (ofs i) 8).trans (congrArg (fun k => σ.gpr .rdi + BitVec.ofNat 64 k) ?_)
    unfold ofs; omega_arith
  · rw [e3, h₁.r8]
    exact (Offset.add_add _ (128 * i) 128)
  · rw [m, show 16 * (i + 1) = 16 * i + 16 by omega_arith]; exact h₁.done

theorem prf8_ok (hN : N + 8 ≤ 256) (hn0 : 0 < n) (hn : n ≤ 8) : ∃ t s', Exec isa prf8 σ t s' ∧ abiPreserved σ s' ∧ (prf8K N n).post σ s' := by
  obtain ⟨hr, hw, ⟨hdx, h9⟩, hd, hS, hR, hR'⟩ := id hp
  have h : WP isa prf8 σ fun s' => gprPreserved σ s' ∧ (prf8K N n).post σ s' := by
    refine WP.seq ?_
    have P := perm_ok hp hN h9
    rw [WP.seq_iff] at P
    refine WP.mono P fun s₁ P₁ => WP.seq (WP.mono P₁ fun s₂ ⟨h₂, e₂⟩ => WP.seq (WP.mono (loop_ok hp hn0 hn h₂ e₂) fun s₃ ⟨i₃, h₃⟩ =>
      WP.mono (vz_ok s₃) fun s₄ ⟨m, k⟩ => ⟨gprPreserved_of (h₃.keep.trans k) (by decide) (by rw [m]; exact h₃.fr) fun r hr => ?_, fun i hi => ?_⟩))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [hR, hR']
    · rw [m]
      refine bytes_prf (VG.Proof.MlKem.bytesAt_length _ _ _) fun j hj => ?_
      have e := h₃.done (16 * i + j / 8) (by omega_arith)
      rw [show (16 * i + j / 8) / 16 = i by omega_arith, show (16 * i + j / 8) % 16 = j / 8 by omega_arith] at e
      rw [VG.Proof.Sha3.byteOf_eq' _ (by omega_arith), ← VG.Proof.Sha3.getElem!_eq _ (by omega_arith)]
      refine Eq.trans ?_ (congrArg (BitVec.extractLsb' (8 * (j % 8)) 8) e)
      rw [byte_readW _ _ (by omega_arith), Offset.add_add, Offset.add_add, show 8 * (16 * i + j / 8) + j % 8 = 128 * i + j by omega_arith]
  obtain ⟨t, s', he, hq⟩ := h
  exact ⟨t, s', he, abiPreserved_of_exec (by decide +kernel) he hq.1, hq.2⟩

end

theorem prf8_ct (N n : Nat) : ConstantTime isa (prf8K N n).pre (prf8K N n).pub prf8 :=
  VG.Taint.constantTime (A := X86_64.taint) (X86_64.Taint.ofRegs [.rdi, .rsi, .rdx, .r8, .r9]) (fun s₁ s₂ p₁ p₂ hq => X86_64.Taint.agree_ofRegs fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    exacts [hq.1, hq.2.1, p₁.2.2.1.1.trans p₂.2.2.1.1.symm, hq.2.2.1, p₁.2.2.1.2.trans p₂.2.2.1.2.symm]) (by taint_decide)

theorem checks : prf8.allInstrs (hasBits (bMx + bSp + bNs)) = true := by decide +kernel

theorem sp : prf8.all (fun i => !isa.writesSp i) = true := Code.all_of_allInstrs (Code.sp_of_bits rfl checks)

theorem xd : prf8.x86_64Depth ≤ 8 := by decide +kernel

/-! ## The call -/

/-- What `prf8At` needs where it runs. -/
structure At (s : State) (n o wl : Nat) : Prop where
  cW : Covers [⟨pa s (sc (32 * wl)), 2368⟩] s.wr
  cO : Covers [⟨pa s (sc o), 128 * n⟩] s.wr
  cS : Covers [⟨pa s sigP, 32⟩] (s.rd ++ s.wr)
  dO : Region.Disjoint ⟨pa s (sc (32 * wl)), 2368⟩ ⟨pa s (sc o), 128 * n⟩
  dS : Region.Disjoint ⟨pa s (sc (32 * wl)), 2368⟩ ⟨pa s sigP, 32⟩
  kW : (below (s.gpr .rsp) 32).Disjoint ⟨pa s (sc (32 * wl)), 2368⟩
  kO : (below (s.gpr .rsp) 32).Disjoint ⟨pa s (sc o), 128 * n⟩
  kS : (below (s.gpr .rsp) 32).Disjoint ⟨pa s sigP, 32⟩
  hw : 32 * wl < 2 ^ 31
  ho : o < 2 ^ 31

theorem At.covers {s : State} {n o wl : Nat} (h : At s n o wl) :
    Covers ([⟨pa s sigP, 32⟩] ++ [⟨pa s (sc (32 * wl)), 2368⟩, ⟨pa s (sc o), 128 * n⟩]) (s.rd ++ s.wr) :=
  covers_append h.cS fun a k hk => (covers_cons h.cW (covers_cons h.cO covers_nil) a k hk).imp fun _ h => ⟨List.mem_append_right _ h.1, h.2⟩

theorem glue_ok {N n o wl : Nat} (hw : 32 * wl < 2 ^ 31) (ho : o < 2 ^ 31) (hN : 0x1f00 + N < 2 ^ 32) (hn : n < 2 ^ 32) (s : State) :
    WP isa (.block (lea .rdi (sc (32 * wl)) ++ lea .rsi sigP ++ lea .r8 (sc o) ++
      ([.mov32 .rdx (.imm (BitVec.ofNat 32 n)), .mov32 .r9 (.imm (BitVec.ofNat 32 (0x1f00 + N)))] : List Instr))) s fun s1 =>
      ((s1.gpr .rdi = pa s (sc (32 * wl)) ∧ s1.gpr .rsi = pa s sigP ∧ s1.gpr .r8 = pa s (sc o) ∧
        s1.gpr .rdx = BitVec.ofNat 64 n ∧ s1.gpr .r9 = BitVec.ofNat 64 (0x1f00 + N)) ∧ s1.mem = s.mem) ∧ Keep argRegs s s1 := by
  refine WP.keep _ ?_ (by rfl)
  unfold lea
  xrun [sx_ofNat ho, sx_ofNat hw, sw_ofNat hN, sw_ofNat hn, List.cons_append, List.nil_append]
  rfl

theorem At.pre {s s1 : State} {N n o wl : Nat} (h : At s n o wl)
    (hv : s1.gpr .rdi = pa s (sc (32 * wl)) ∧ s1.gpr .rsi = pa s sigP ∧ s1.gpr .r8 = pa s (sc o) ∧
      s1.gpr .rdx = BitVec.ofNat 64 n ∧ s1.gpr .r9 = BitVec.ofNat 64 (0x1f00 + N)) (k : Keep argRegs s s1) :
    (prf8K N n).pre (s1.callEntry.withRegions [⟨pa s sigP, 32⟩] [⟨pa s (sc (32 * wl)), 2368⟩, ⟨pa s (sc o), 128 * n⟩]) := by
  have hsp : s1.gpr .rsp = s.gpr .rsp := k.gpr (by decide)
  simp only [prf8K, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr,
    ce_gpr' s1 (by decide : Reg.rdi ≠ .rsp), ce_gpr' s1 (by decide : Reg.rsi ≠ .rsp), ce_gpr' s1 (by decide : Reg.rdx ≠ .rsp),
    ce_gpr' s1 (by decide : Reg.r8 ≠ .rsp), ce_gpr' s1 (by decide : Reg.r9 ≠ .rsp), hv.1, hv.2.1, hv.2.2.1]
  exact ⟨trivial, trivial, hv.2.2.2, h.dO, h.dS, ret_disj s1 (by rw [hsp]; exact h.kW), ret_disj s1 (by rw [hsp]; exact h.kO)⟩

theorem prf8At_ok {s : State} {N n o wl : Nat} (h : At s n o wl) (hN : N + 8 ≤ 256) (hn0 : 0 < n) (hn : n ≤ 8) :
    WP isa (prf8At N n o wl) s fun s' => PPost s s' [(sc (32 * wl), 2368), (sc o, 128 * n)] ∧
      ∀ i < n, bytesAt s'.mem (pa s (sc (o + 128 * i))) 128 = prf 2 (bytesAt s.mem (pa s sigP) 32) (BitVec.ofNat 8 (N + i)) := by
  refine WP.mono (glueCall_ok (k := prf8K N n) (fun s hp => prf8_ok hp hN hn0 hn) (nosp_of (Code.noRsp_of_bits rfl checks)) (by decide +kernel)
    (glue_ok h.hw h.ho (by omega_arith) (by omega_arith) s) (fun s1 hv _ k => h.pre hv k)
    h.covers
    (covers_cons h.cW (covers_cons h.cO covers_nil))) fun s' ⟨hP, s1, hV, hm, k1, s₂, hm₂, _, hq⟩ => ⟨hP, fun i hi => ?_⟩
  have e := hq i hi
  simp only [State.withRegions_gpr, State.withRegions_mem, ce_gpr' s1 (by decide : Reg.rsi ≠ .rsp), ce_gpr' s1 (by decide : Reg.r8 ≠ .rsp),
    hV.2.1, hV.2.2.1, hm₂, Offset.add_add] at e
  rw [e, ce_bytesAt s1 (by decide) (by rw [k1.gpr (by decide)]; exact h.kS), hm]

theorem prf8At_tr {N n o wl : Nat} {P : State → State → Prop} (hN : N + 8 ≤ 256) (hn0 : 0 < n) (hn : n ≤ 8)
    (h : ∀ x y, P x y → At x n o wl ∧ At y n o wl ∧ x.gpr .rbx = y.gpr .rbx ∧ x.gpr .rsp = y.gpr .rsp) :
    RelCT isa P (prf8At N n o wl) fun _ _ => True := by
  refine glueCall_tr (k := prf8K N n) (fun s hp => prf8_ok hp hN hn0 hn) (prf8_ct N n)
    (block_nomem_tr (nomem_append (nomem_append (nomem_append (lea_nomem _ _) (lea_nomem _ _)) (lea_nomem _ _))
      (nomem_append (a := [_]) (mov32i_nomem _ _) (mov32i_nomem _ _))))
    (fun x y hp => ⟨glue_ok (h x y hp).1.hw (h x y hp).1.ho (by omega_arith) (by omega_arith) x,
      glue_ok (h x y hp).1.hw (h x y hp).1.ho (by omega_arith) (by omega_arith) y⟩) ?_
  rintro x y x1 y1 hp ⟨⟨hv1, hm1⟩, k1⟩ ⟨⟨hv2, hm2⟩, k2⟩
  obtain ⟨hx, hy, e, e'⟩ := h x y hp
  have hs1 : x1.gpr .rsp = x.gpr .rsp := k1.gpr (by decide)
  have hs2 : y1.gpr .rsp = y.gpr .rsp := k2.gpr (by decide)
  refine ⟨_, _, _, _, hx.pre hv1 k1, hy.pre hv2 k2, ?_,
    by rw [k1.2.1, k1.2.2]; exact hx.covers,
    by rw [k1.2.2]; exact covers_cons hx.cW (covers_cons hx.cO covers_nil),
    by rw [k2.2.1, k2.2.2]; exact hy.covers,
    by rw [k2.2.2]; exact covers_cons hy.cW (covers_cons hy.cO covers_nil), by rw [hs1, hs2, e']⟩
  simp only [prf8K, State.withRegions_gpr, State.callEntry_rsp, ce_gpr' _ (by decide : Reg.rdi ≠ .rsp), ce_gpr' _ (by decide : Reg.r8 ≠ .rsp),
    ce_gpr' _ (by decide : Reg.rsi ≠ .rsp), hv1.1, hv1.2.1, hv1.2.2.1, hv2.1, hv2.2.1, hv2.2.2.1, pa, e, hs1, hs2, e', and_self]

end VG.Proof.MlKem.X86_64.Prf8

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)

variable {rbs wbs : List (Reg × Nat)}

theorem outs_sub (s : State) {n o i k : Nat} (h : 128 * i + k ≤ 128 * n) :
    Region.Sub ⟨pa s (sc (o + 128 * i)), k⟩ ⟨pa s (sc o), 128 * n⟩ :=
  show Region.Sub ⟨s.gpr .rbx + BitVec.ofNat 64 (o + 128 * i), k⟩ ⟨s.gpr .rbx + BitVec.ofNat 64 o, 128 * n⟩ from
    Offset.sub _ (by omega_arith) (by omega_arith)

theorem Prf8.At.of {s : State} (L : Lay rbs wbs s) {n o wl : Nat} (hc : prfsChk (rbs ++ wbs) wbs n o wl = true) {r : Nat} (hr : r ≤ n) :
    Prf8.At s (n - r) (o + 128 * r) wl := by
  obtain ⟨-, hw, ho, hsg, dwo, dws, -, hsm, hso⟩ := prfsChk_spec hc
  have hsub : Region.Sub ⟨pa s (sc (o + 128 * r)), 128 * (n - r)⟩ ⟨pa s (sc o), 128 * n⟩ := outs_sub s (by omega_arith)
  refine ⟨L.cW ((Bool.and_eq_true _ _).mp hw).2, ?_, L.cR (rdOk_in hsg), (L.disj dwo).sub_right hsub, L.disj dws,
    L.stkD (wrOk_in hw), (L.stkD (wrOk_in ho)).sub_right hsub, L.stkD (rdOk_in hsg), by omega_arith, by omega_arith⟩
  have := inRegions_sub (cover_in (L.cW ((Bool.and_eq_true _ _).mp ho).2)) (off := 128 * r) (l := 128 * (n - r)) (by omega_arith) (by omega_arith)
  rw [Offset.add_add] at this
  exact covers_one this

theorem prfsAvx512_ok {s : State} (L : Lay rbs wbs s) (hcs : ∀ b ∈ rbs ++ wbs, b.1 ∈ bases) {N₀ n o wl : Nat}
    (hN : N₀ + n + 8 ≤ 256) (hc : prfsChk (rbs ++ wbs) wbs n o wl = true) : WP isa (prfsAvx512 N₀ n o wl) s (PrfsPost s N₀ n o wl) := by
  obtain ⟨hs, -, ho, -, -, -, -, -, hso⟩ := prfsChk_spec hc
  have hr : n - 8 ≤ n := Nat.sub_le ..
  have hm : n - (n - 8) ≤ 8 := by omega_arith
  have hm' : N₀ + (n - 8) + 8 ≤ 256 := by omega_arith
  by_cases h4 : n ≤ 4
  · rw [prfsAvx512, ite_eq_left h4]; exact prfsAvx2_ok L hcs hN hc
  have h0 : 0 < n - (n - 8) := by omega_arith
  rw [prfsAvx512, ite_eq_right h4]
  generalize n - 8 = r at hr hm hm' h0 ⊢
  refine WP.seq (WP.mono (prfsScalar_lead L hcs (by omega_arith) hr fun i hi => hs i (by omega_arith)) fun s₁ h₁ => ?_)
  have L₁ := L.post h₁.post.b hcs
  have e {p : Nat} : pa s₁ (sc p) = pa s (sc p) := h₁.post.pa rbx_cs
  refine WP.mono (Prf8.prf8At_ok (Prf8.At.of L₁ hc hr) hm' h0 hm) fun s' ⟨hP, out⟩ =>
    ⟨PPost.trans h₁.post (hP.weaken fun w hw => ?_) (fun w hw => by
      simp only [prfsW, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> exact rbx_cs) (fun w hw => hw) (fun w hw => hw), fun i hi => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), fun _ h => h⟩
    · exact ⟨(sc o, 128 * n), by simp, outs_sub s₁ (by omega_arith)⟩
  · rcases (by omega_arith : i < r ∨ r ≤ i) with hi' | hi'
    · have hk : Region.Sub ⟨pa s₁ (sc (o + 128 * i)), 128⟩ ⟨pa s₁ (sc o), 128 * n⟩ := outs_sub s₁ (by omega_arith)
      rw [← h₁.outs i hi', ← e]
      refine bytesAt_frame hP.frame ?_ (by decide)
      have A := Prf8.At.of L₁ hc (Nat.zero_le n)
      have d : Region.Disjoint ⟨pa s₁ (sc (o + 128 * i)), 128⟩ ⟨pa s₁ (sc (o + 128 * r)), 128 * (n - r)⟩ :=
        show Region.Disjoint ⟨s₁.gpr .rbx + BitVec.ofNat 64 (o + 128 * i), 128⟩ ⟨s₁.gpr .rbx + BitVec.ofNat 64 (o + 128 * r), 128 * (n - r)⟩ from
          Offset.disjoint _ (by omega_arith) (by omega_arith) (by omega_arith)
      simpa using ⟨(A.dO.sub_right hk).symm, d, ((L₁.stkD (wrOk_in ho)).sub_right hk).symm⟩
    · have := out (i - r) (by omega_arith)
      rw [h₁.sig] at this
      rwa [e, show o + 128 * r + 128 * (i - r) = o + 128 * i by omega_arith,
        show N₀ + r + (i - r) = N₀ + i by omega_arith] at this

theorem prfsAvx512_tr (hcs : ∀ b ∈ rbs ++ wbs, b.1 ∈ bases) {N₀ n o wl : Nat} (hN : N₀ + n + 8 ≤ 256)
    (hc : prfsChk (rbs ++ wbs) wbs n o wl = true) : RelCT isa (LRel rbs wbs) (prfsAvx512 N₀ n o wl) fun _ _ => True := by
  obtain ⟨hs, -, -, hsg, -⟩ := prfsChk_spec hc
  unfold prfsAvx512
  split
  · exact prfsAvx2_tr hcs hN hc
  · exact RelCT.seq (prfsScalar_trL hcs (by omega_arith) fun i hi => (hs i (by omega_arith)).1) <| Prf8.prf8At_tr (by omega_arith) (by omega_arith) (by omega_arith) fun x y h =>
      ⟨.of h.1 hc (Nat.sub_le ..), .of h.2.1 hc (Nat.sub_le ..), h.eq (rdOk_in hsg), h.2.2.2⟩

theorem prfsAvx512_ctl (N₀ n o wl : Nat) : ctlOk (prfsAvx512 N₀ n o wl) = true := by
  unfold prfsAvx512
  split
  · exact prfsAvx2_ctl _ _ _ _
  · exact ctlOk_seq (prfsScalar_ctl _ _ _ _) <| ctlOk_seq rfl (ctlOk_call (ctlOk_of_noLoad (Code.noMx_of_bits rfl Prf8.checks)))

theorem prfsAvx512_sp (N₀ n o wl : Nat) : (prfsAvx512 N₀ n o wl).all (fun i => !isa.writesSp i) = true := by
  unfold prfsAvx512
  split
  · exact prfsAvx2_sp _ _ _ _
  · exact all_seq (prfsScalar_sp _ _ _ _) <| all_seq (by kernel_rfl) (all_call Prf8.sp)

theorem prfsAvx512_xd (N₀ n o wl : Nat) : (prfsAvx512 N₀ n o wl).x86_64Depth ≤ 16 := by
  unfold prfsAvx512
  split
  · exact prfsAvx2_xd _ _ _ _
  · refine xd_seq (prfsScalar_xd _ _ _ _) ?_
    simp only [prf8At, Code.x86_64Depth]
    exact Nat.max_le.2 ⟨Nat.zero_le _, Nat.add_le_add_right Prf8.xd 8⟩

end VG.Proof.MlKem.X86_64
