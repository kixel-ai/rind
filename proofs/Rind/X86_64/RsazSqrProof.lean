module
public import Rind.X86_64.RsazSqrOuter
public import Rind.X86_64.RsazSqrPrefix
@[expose] public section

/-!
# `rsaz_1024_sqr_avx2`: the whole routine

`top_of_prepared` turns the prologue, the optional modulus copy and the
setup into the outer loop's invariant `Top`; `loop_run` runs the count's
squares and `epi_ok` restores the caller's registers. `correct` gives
`Post`: the destination holds the input squared `count` times, each an
almost Montgomery square, below twice the modulus with every limb within
`2^29 + 63`. Its trace, `trace`, depends only on the pointers, the stack
pointer and the count's 32 bits (`constant_time_count`).
-/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.rsaz
open rind.x86_64.rsaz_mul (word320 limbs_congr pushes pushes_other pushes_saved' proTrace epiTrace)
open Rind.X86_64.RsazSqr

namespace rind.x86_64.rsaz_sqr

/-- The modulus's words, as the caller passed them. -/
abbrev modW (s : S) : Nat → BitVec 64 := word320 s.vg.mem (s.vg.gpr .rdx)

set_option maxHeartbeats 4000000 in
/-- After the setup, the outer loop's invariant holds of the caller's input, modulus and destination. -/
theorem top_of_prepared {s u : S} {n : Nat} {rest : List Region} (h : Pre s n rest) (p : Prepared s u n rest) :
    Top u (s.vg.gpr .rsi) (base s) (modPtr (s.vg.gpr .rsp) (s.vg.gpr .rdx)) (s.vg.gpr .rdi)
      (outW u (s.vg.gpr .rsi)) (modW s) ∧ count u = count s ∧ u.vg.gpr .rbp = s.vg.gpr .rsp ∧
      u.vg.gpr .rcx = s.vg.gpr .rcx ∧ limbs (outW u (s.vg.gpr .rsi)) 36 = num s (s.vg.gpr .rsi) ∧
      u.vg.wr = ⟨base s, n + ((s.vg.gpr .rsp).toNat - (base s).toNat)⟩ :: rest ∧
      (∀ y, y.toNat + 3248 ≤ (s.vg.gpr .rsp).toNat ∨
        (s.vg.gpr .rsp).toNat ≤ y.toNat + 48 → u.vg.mem y = pushes s.vg.mem (s.vg.gpr .rsp) s.vg.gpr y) ∧
      u.vg.rd = s.vg.rd ∧ u.lo = s.lo := by
  obtain ⟨a, b, P, q, l⟩ := p.stages
  have fb := frame_bounds h
  have lo := h.lo
  have oA := h.oA; have oR := h.oR; have oM := h.oM
  unfold Off at oA oR oM
  have hA := h.hA; have hR := h.hR; have hM := h.hM
  have sp2 := q.sp2; have sp2' := q.sp2'
  have Fc : (base s).toNat ≤ (afterCopy (s.vg.gpr .rsp) (s.vg.gpr .rdx)).toNat := by
    rw [base, sqrFrame_toNat]; exact Nat.div_mul_le_self _ _
  have spLt := (s.vg.gpr .rsp).isLt
  have gpr (g : Reg) (h1 : g ≠ .rsp) (h2 : g ≠ .rbx) (h3 : g ≠ .r13) : u.vg.gpr g = a.vg.gpr g := by
    rw [l.gpr g h1 h2, q.gpr g h1 h3]
  have rdu : u.vg.rd = s.vg.rd := by rw [l.rd, q.rd, P.rd]
  have inp : limbs (outW u (s.vg.gpr .rsi)) 36 = num s (s.vg.gpr .rsi) := by
    rw [← limbs_outW]; exact limbs_congr 36 fun k hk => p.input k hk
  have bA : ∀ c, c % 8 = 0 → c < 288 → (outW u (s.vg.gpr .rsi) c).toNat ≤ 536870975 := by
    intro c h1 h2
    have := p.input (c / 8) (by omega)
    rw [show 8 * (c / 8) = c by omega] at this
    have hb := h.bA (c / 8) (by omega)
    rw [show 8 * (c / 8) = c by omega, ← this, word320, ite_eq_left (by omega)] at hb
    exact hb
  -- Where the rounds read the modulus: in place or the copy, apart from the frame and the destination.
  have loc : (modPtr (s.vg.gpr .rsp) (s.vg.gpr .rdx)).toNat + 320 ≤ 2 ^ 64 ∧
      ((base s).toNat + 832 ≤ (modPtr (s.vg.gpr .rsp) (s.vg.gpr .rdx)).toNat ∨
        (modPtr (s.vg.gpr .rsp) (s.vg.gpr .rdx)).toNat + 320 ≤ (base s).toNat) ∧
      ((s.vg.gpr .rdi).toNat + 288 ≤ (modPtr (s.vg.gpr .rsp) (s.vg.gpr .rdx)).toNat ∨
        (modPtr (s.vg.gpr .rsp) (s.vg.gpr .rdx)).toNat + 320 ≤ (s.vg.gpr .rdi).toNat) ∧
      InRegions (u.vg.rd ++ u.vg.wr) (modPtr (s.vg.gpr .rsp) (s.vg.gpr .rdx)) 320 := by
    rcases q.nloc with e | ⟨e, hc⟩
    · rw [e]
      have sM := h.sM
      unfold rsaz_mul.Sep at sM
      refine ⟨hM, by omega, by omega, ?_⟩
      rcases List.mem_append.mp h.rM with hr | hr
      · exact inR (List.mem_append_left _ (by rw [rdu]; exact hr)) (by simp)
      · exact inR (List.mem_append_right _ (by rw [p.wr]; exact List.mem_cons_of_mem _ hr)) (by simp)
    · have ec : (afterCopy (s.vg.gpr .rsp) (s.vg.gpr .rdx) + 832#64).toNat =
          (afterCopy (s.vg.gpr .rsp) (s.vg.gpr .rdx)).toNat + 832 := by
        rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by simp; omega)
      rw [e, ec]
      refine ⟨by omega, by omega, by omega, ?_⟩
      refine inR (List.mem_append_right _ (by rw [p.wr]; exact List.mem_cons_self)) ?_
      simp only
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ec]; omega), ec]
      omega
  have rsi : u.vg.gpr .rsi = s.vg.gpr .rsi + 128#64 := by rw [gpr .rsi (by decide) (by decide) (by decide), P.rsi]
  refine ⟨⟨⟨by omega, fb.2.2, hA, by omega, ?_, ?_, bA, rsi⟩, by rw [l.rsp]; rfl, by rw [l.rbx]; rfl, l.data,
    fun _ _ _ => rfl, by rw [l.gpr .r13 (by decide) (by decide), q.r13], ?_, ?_, loc.2.2.2, loc.1, loc.2.1,
    loc.2.2.1, ?_, ?_, h.zM 36 (by decide) (by decide), h.zM 37 (by decide) (by decide),
    h.zM 38 (by decide) (by decide), h.zM 39 (by decide) (by decide), ?_, ?_, hR, by omega, inp ▸ h.small,
    h.modulus⟩, ?_, ?_, by rw [gpr .rcx (by decide) (by decide) (by decide), P.rcx], inp, p.wr, ?_, rdu,
    by rw [l.lo, q.lo, P.lo]⟩
  · rcases List.mem_append.mp h.rA with hr | hr
    · exact inR (List.mem_append_left _ (by rw [rdu]; exact hr)) (by simp)
    · exact inR (List.mem_append_right _ (by rw [p.wr]; exact List.mem_cons_of_mem _ hr)) (by simp)
  · rw [p.wr]
    refine inR List.mem_cons_self ?_
    simp only [BitVec.sub_self, BitVec.toNat_zero]
    omega
  · exact holds_iff.mpr (l.mask.trans rfl)
  · intro c h1 h2
    have := p.modulus (c / 8) (by omega)
    rw [show 8 * (c / 8) = c by omega, word320, ite_eq_left (by omega)] at this
    exact this
  · rw [gpr .rcx (by decide) (by decide) (by decide), P.rcx]; exact h.hk
  · intro c h1 h2
    by_cases hc : c < 288
    · have := h.bM (c / 8) (by omega)
      rwa [show 8 * (c / 8) = c by omega] at this
    · have := h.zM (c / 8) (by omega) (by omega)
      rw [show 8 * (c / 8) = c by omega] at this
      show (word320 s.vg.mem (s.vg.gpr .rdx) c).toNat ≤ 536870911
      rw [this]; decide
  · rw [gpr .rdi (by decide) (by decide) (by decide), P.rdi]
  · rw [p.wr]; exact inR (List.mem_cons_of_mem _ h.rR) (by simp)
  · unfold count; rw [gpr .r8 (by decide) (by decide) (by decide), P.r8]
  · rw [gpr .rbp (by decide) (by decide) (by decide), P.rbp]
  · intro y hy
    rw [l.mem, q.mem y (by omega), P.mem]

/-- What the routine ensures: the destination's 36 limbs, each within `2^29 + 63` and below twice the modulus,
are the input squared `count` times, each square an almost Montgomery square; memory but the destination
and the frame below the stack pointer is as it was; the general registers but `rax`, `rdx`, `rsi`, `rdi`
and `r8`–`r11` are as they were, the stack pointer and the callee-saved ones among them; and the regions
and `lo` are as they were. -/
structure Post (s t : S) : Prop where
  bnd : ∀ k < 36, (word320 t.vg.mem (s.vg.gpr .rdi) (8 * k)).toNat ≤ 536870975
  small : num t (s.vg.gpr .rdi) < 2 * num s (s.vg.gpr .rdx)
  val : num t (s.vg.gpr .rdi) * (2 ^ 1044) ^ (2 ^ count s - 1) ≡
    num s (s.vg.gpr .rsi) ^ (2 ^ count s) [MOD num s (s.vg.gpr .rdx)]
  keeps : ∀ y, 288 ≤ (y - s.vg.gpr .rdi).toNat →
    y.toNat + 3248 ≤ (s.vg.gpr .rsp).toNat ∨ (s.vg.gpr .rsp).toNat ≤ y.toNat → t.vg.mem y = s.vg.mem y
  gpr : ∀ g, g ∉ [.rax, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] → t.vg.gpr g = s.vg.gpr g
  rd : t.vg.rd = s.vg.rd
  wr : t.vg.wr = s.vg.wr
  lo : t.lo = s.lo

/-- The routine's trace, from its pointers, the stack pointer and the count alone. -/
def trace (s : S) : List Leak :=
  proTrace (s.vg.gpr .rsp) ++ (branchLeaks (s.vg.gpr .rsp) (s.vg.gpr .rdx) ++ (setupLeaks (s.vg.gpr .rsi) ++
    (loopSqTr (base s) (modPtr (s.vg.gpr .rsp) (s.vg.gpr .rdx)) (s.vg.gpr .rdi) (s.vg.gpr .rsi) (count s - 1) ++
      epiTrace (s.vg.gpr .rsp))))

set_option maxHeartbeats 4000000 in
/-- The prologue, the copy, the setup, every square and the epilogue. -/
theorem correct (s : S) (n : Nat) (rest : List Region) (h : Pre s n rest) :
    ∃ t, Exec I prog s (trace s) t ∧ Post s t := by
  have fb := frame_bounds h
  have lo := h.lo
  have oR := h.oR
  unfold Off at oR
  have hR := h.hR
  have spLt := (s.vg.gpr .rsp).isLt
  have pos := h.pos
  obtain ⟨a, b, u, ea, eb, eu, p⟩ := prefix_ok h
  obtain ⟨top, cu, rbp, rcx, inp, wru, memu, rdu, lou⟩ := top_of_prepared h p
  obtain ⟨t, ex, top', mem', gpr', rd', wr', lo', x, x0, xn, step⟩ :=
    loop_run (count s - 1) top (by rw [cu]; omega)
  obtain ⟨v, hv, e_sp, _, e15, e14, e13, e12, ebp, ebx, eg, ewr, emem, erd, elo⟩ :=
    epi_ok t (base s) (s.vg.gpr .rsp) (n + ((s.vg.gpr .rsp).toNat - (base s).toNat)) rest top'.rsp
      (by rw [gpr' .rbp (by simp), rbp]) (by rw [wr', wru]) (by omega) (by omega)
  -- The epilogue forgets only the frame, `[base, sp0)`.
  have outside (y : Addr) (hy : y.toNat + 3248 ≤ (s.vg.gpr .rsp).toNat ∨ (s.vg.gpr .rsp).toNat ≤ y.toNat) :
      (s.vg.gpr .rsp).toNat - (base s).toNat ≤ (y - base s).toNat := by
    rw [BitVec.toNat_sub]
    have := y.isLt; have := (base s).isLt
    rcases hy with hy | hy
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show 2 ^ 64 - (base s).toNat + y.toNat = (y.toNat - (base s).toNat) + 2 ^ 64 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  have keepE (y : Addr) (hy : y.toNat + 3248 ≤ (s.vg.gpr .rsp).toNat ∨ (s.vg.gpr .rsp).toNat ≤ y.toNat) :
      v.vg.mem y = t.vg.mem y := by
    rw [emem]; exact rind.x86_64.mul4x.lose_byte _ _ _ _ _ (outside y hy)
  have words : ∀ k, k < 36 →
      word320 v.vg.mem (s.vg.gpr .rdi) (8 * k) = word320 t.vg.mem (s.vg.gpr .rdi) (8 * k) := by
    intro k hk
    have : (BitVec.ofNat 64 (8 * k)).toNat = 8 * k := by rw [BitVec.toNat_ofNat]; omega
    simp only [word320, ite_eq_left (show 8 * k < 320 by omega)]
    apply readW_congr; intro j hj; apply keepE
    have : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat]; omega
    bv_omega
  have numv : num v (s.vg.gpr .rdi) = limbs (outW t (s.vg.gpr .rdi)) 36 := by
    rw [num, limbs_congr 36 (fun k hk => words k hk), limbs_outW]
  -- The callee-saved registers' slots, below `sp0`, survive every stage.
  have saved (y : Addr) (h1 : (s.vg.gpr .rsp).toNat ≤ y.toNat + 48) (h2 : y.toNat + 8 ≤ (s.vg.gpr .rsp).toNat) :
      t.vg.mem.readW y 64 = (pushes s.vg.mem (s.vg.gpr .rsp) s.vg.gpr).readW y 64 := by
    apply readW_congr; intro j hj
    have : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat]; omega
    rw [mem' _ (by bv_omega) (by bv_omega), memu _ (by bv_omega)]
  obtain ⟨v15, v14, v13, v12, vbp, vbx⟩ := pushes_saved' s.vg.mem (s.vg.gpr .rsp) s.vg.gpr (by omega)
  refine ⟨v, Exec.seq (Exec.block ea) (Exec.seq eb (Exec.seq (Exec.block eu) (Exec.seq ex (Exec.block hv)))),
    fun k hk => ?_, numv ▸ top'.ha, ?_, fun y h1 h2 => ?_, fun g hg => ?_, by rw [erd, rd', rdu], ?_,
    by rw [elo, lo', lou]⟩
  · rw [words k hk, word320, ite_eq_left (by omega)]
    exact top'.room.bA (8 * k) (by omega) (by omega)
  · have rep := repeated (limbs (modW s) 36) (count s - 1 + 1) x step
    rw [xn, x0, inp, ← numv, show count s - 1 + 1 = count s by omega] at rep
    exact rep
  · have hy : 832 ≤ (y - base s).toNat := le_trans (by omega) (outside y h2)
    rw [keepE y h2, mem' y hy h1, memu y (by omega)]
    exact pushes_other _ _ _ _ (by omega) (by omega)
  · cases g
    all_goals first
      | (exfalso; exact hg (by decide))
      | exact e_sp
      | (rw [ebx, saved _ (by bv_omega) (by bv_omega), vbx])
      | (rw [ebp, saved _ (by bv_omega) (by bv_omega), vbp])
      | (rw [e12, saved _ (by bv_omega) (by bv_omega), v12])
      | (rw [e13, saved _ (by bv_omega) (by bv_omega), v13])
      | (rw [e14, saved _ (by bv_omega) (by bv_omega), v14])
      | (rw [e15, saved _ (by bv_omega) (by bv_omega), v15])
      | (rw [eg _ (by decide), gpr' _ (by decide), rcx])
  · rw [ewr, h.wr, Nat.add_sub_cancel]

/-- The routine's public inputs: its three pointers, the stack pointer and the count. Unlike `Pub`, which the
taint check needs, `r8`'s high half, which the ABI leaves unspecified, may differ. -/
def PubCount (s₁ s₂ : S) : Prop :=
  s₁.vg.gpr .rdi = s₂.vg.gpr .rdi ∧ s₁.vg.gpr .rsi = s₂.vg.gpr .rsi ∧ s₁.vg.gpr .rdx = s₂.vg.gpr .rdx ∧
    s₁.vg.gpr .rsp = s₂.vg.gpr .rsp ∧ count s₁ = count s₂

/-- Within the entry contract, the routine's trace depends only on its pointers, stack pointer and count. -/
theorem constant_time_count : ConstantTime I PreAny PubCount prog := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨n₁, r₁, h₁⟩ ⟨n₂, r₂, h₂⟩ ⟨edi, esi, edx, esp, ecount⟩ x₁ x₂
  obtain ⟨_, y₁, -⟩ := correct s₁ n₁ r₁ h₁
  obtain ⟨_, y₂, -⟩ := correct s₂ n₂ r₂ h₂
  rw [(exec_det x₁ y₁).1, (exec_det x₂ y₂).1]
  simp only [trace, base, edi, esi, edx, esp, ecount]

/-- `rsaz_1024_sqr_avx2` squares its input `count` times, each an almost Montgomery square; its leakage
depends only on the pointers, the stack pointer and the count; and its entry contract is inhabited. -/
theorem rsaz_1024_sqr_avx2_correct :
    (∀ s, PreAny s → ∃ tr t, Exec I prog s tr t ∧ Post s t) ∧ ConstantTime I PreAny PubCount prog ∧
      ∃ s, PreAny s := by
  refine ⟨?_, constant_time_count, witness, pre_witness⟩
  rintro s ⟨n, rest, h⟩
  obtain ⟨t, hx, p⟩ := correct s n rest h
  exact ⟨_, t, hx, p⟩

end rind.x86_64.rsaz_sqr

/-- info: 'rind.x86_64.rsaz_sqr.rsaz_1024_sqr_avx2_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.rsaz_sqr.rsaz_1024_sqr_avx2_correct
