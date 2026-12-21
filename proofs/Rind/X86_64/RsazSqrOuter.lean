module
public import Rind.X86_64.RsazSqrReduceRun
@[expose] public section

/-!
# The counted loop of squares

`Top` is the outer loop's invariant at each head: the input `A`'s words in
the rows and memory, the stack frame `F`, the modulus `N` and the
destination `R`. `outer_run` runs one iteration (`grande`, the four
passes and the reduction) and reaches `Top` again with `R` as the input;
`loop_run` runs them all, each an almost Montgomery square of the last.
-/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.rsaz
open rind.x86_64.rsaz_mul (word320 limbs_congr)

namespace rind.x86_64.rsaz_sqr

/-- The outer loop's head: the input `A` holds `aw`, the modulus `N` holds `nw`, the destination is `R`. -/
structure Top (s : S) (A F N R : Addr) (aw nw : Nat → BitVec 64) : Prop where
  room : Room s A F aw
  rsp : s.vg.gpr .rsp = F
  rbx : s.vg.gpr .rbx = F + 192#64
  rows : rows s A
  hA : ∀ c, c % 8 = 0 → c + 8 ≤ 288 → s.vg.mem.readW (A + BitVec.ofNat 64 c) 64 = aw c
  r13 : s.vg.gpr .r13 = N + 128#64
  m15 : Holds s .xmm15 (fun _ => 0x1fffffff) 0
  hN : ∀ c, c % 8 = 0 → c + 8 ≤ 320 → s.vg.mem.readW (N + BitVec.ofNat 64 c) 64 = nw c
  rN : InRegions (s.vg.rd ++ s.vg.wr) N 320
  nN : N.toNat + 320 ≤ 2 ^ 64
  sNF : F.toNat + 832 ≤ N.toNat ∨ N.toNat + 320 ≤ F.toNat
  sNR : R.toNat + 288 ≤ N.toNat ∨ N.toNat + 320 ≤ R.toNat
  hk : ((s.vg.gpr .rcx).toNat * (nw 0).toNat + 1) % 2 ^ 29 = 0
  hNl : Limbs nw
  z36 : nw 288 = 0
  z37 : nw 296 = 0
  z38 : nw 304 = 0
  z39 : nw 312 = 0
  rdi : s.vg.gpr .rdi = R + 128#64
  wR : InRegions s.vg.wr R 320
  nR : R.toNat + 320 ≤ 2 ^ 64
  sRF : R.toNat + 320 ≤ F.toNat ∨ F.toNat + 832 ≤ R.toNat
  ha : limbs aw 36 < 2 * limbs nw 36
  hm : limbs nw 36 < 2 ^ 1024

/-- The destination's words, as the next iteration reads them. -/
def outW (s : S) (R : Addr) (c : Nat) : BitVec 64 := s.vg.mem.readW (R + BitVec.ofNat 64 c) 64

theorem limbs_outW (s : S) (R : Addr) : limbs (word320 s.vg.mem R) 36 = limbs (outW s R) 36 :=
  limbs_congr 36 fun k hk => by rw [word320, ite_eq_left (by omega)]; rfl

/-- One outer iteration's trace: `grande`'s, the passes' and the reduction's. -/
def outerTr (A F N R : Addr) : List Leak := grandeTr A F ++ (squaresTr A F ++ reduceTr F N R)

/-- The loop's trace over `n + 1` iterations, the first reading `A` and the rest `R`. -/
def loopSqTr (F N R : Addr) : Addr → Nat → List Leak
  | A, 0 => outerTr A F N R ++ [.branch false]
  | A, n + 1 => outerTr A F N R ++ .branch true :: loopSqTr F N R R n

set_option maxHeartbeats 4000000 in
/-- One outer iteration: `grande`, the four passes and the reduction, back to `Top` with `R` as the input. -/
theorem outer_run {s : S} {A F N R : Addr} {aw nw : Nat → BitVec 64} (h : Top s A F N R aw nw)
    (hc : 0 < count s) :
    ∃ t, Exec I Rind.X86_64.RsazSqr.outer s (outerTr A F N R) t ∧ Top t R F N R (outW t R) nw ∧
      Reduced (limbs nw 36) 36 (limbs aw 36 ^ 2) (limbs (outW t R) 36) ∧
      count t = count s - 1 ∧ I.eval (.vg .ne) t = some (decide (1 < count s)) ∧
      (∀ y, 832 ≤ (y - F).toNat → 288 ≤ (y - R).toNat → t.vg.mem y = s.vg.mem y) ∧
      (∀ g, g ∉ [.rax, .rbx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r14, .r15] → t.vg.gpr g = s.vg.gpr g) ∧
      t.vg.rd = s.vg.rd ∧ t.vg.wr = s.vg.wr ∧ t.lo = s.lo := by
  have hF := h.room.hF
  have nN := h.nN
  have nR := h.nR
  have sNF := h.sNF
  have sNR := h.sNR
  obtain ⟨s1, s4, hx1, hx2, r⟩ := squares h.room h.rsp h.rbx h.rows h.hA
  have hN4 : ∀ c, c % 8 = 0 → c + 8 ≤ 320 → s4.vg.mem.readW (N + BitVec.ofNat 64 c) 64 = nw c := by
    intro c h1 h2
    rw [readW_congr s.vg.mem s4.vg.mem _ _ fun k hk => r.keep _ ?_]
    · exact h.hN c h1 h2
    · have e1 : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat]; omega
      have e2 : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
      bv_omega
  have c4 : count s4 = count s := by unfold count; rw [r.gpr .r8 (by decide)]
  obtain ⟨t, ex, words, small, redsq, rowsT, maskT, memT, gprT, rsiT, rbxT, countT, brT, rdT, wrT, loT⟩ :=
    reduce_run h.room r h.rsp ((r.gpr .r13 (by decide)).trans h.r13) ⟨r.x15.trans h.m15.1, r.h15.trans h.m15.2⟩
      hN4 (fun c hc => by rw [r.rd, r.wr]; exact inRegions_sub h.rN (by omega))
      (fun c hc => by rw [r.rd, r.wr]; exact inRegions_sub h.rN (by omega))
      (apart32_of F N 576 320 (by omega) nN (by omega)) (by rw [r.gpr .rcx (by decide)]; exact h.hk)
      h.hNl h.z36 h.z37 h.z38 h.z39 ((r.gpr .rdi (by decide)).trans h.rdi)
      (fun c hc => by rw [r.wr]; exact inRegions_sub h.wR (by omega))
      (by rw [r.wr, ← BitVec.add_zero R]; exact inRegions_sub (o := 0) h.wR (by omega)) h.ha h.hm (c4 ▸ hc)
  have hNt : ∀ c, c % 8 = 0 → c + 8 ≤ 320 → t.vg.mem.readW (N + BitVec.ofNat 64 c) 64 = nw c := by
    intro c h1 h2
    rw [readW_congr s4.vg.mem t.vg.mem _ _ fun k hk => memT _ ?_ ?_]
    · exact hN4 c h1 h2
    all_goals
      have e1 : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat]; omega
      have e2 : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
      bv_omega
  have numt : num t R = limbs (outW t R) 36 := limbs_outW t R
  have gpr (g : Reg) (hg : g ∉ [.rax, .rbx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r14, .r15]) :
      t.vg.gpr g = s.vg.gpr g := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hg
    rw [gprT g (by simp [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]), r.gpr g (by simp [a2, a6, a9, a10, a11])]
  refine ⟨t, Exec.seq (Exec.block hx1) (Exec.seq hx2 ex), ⟨⟨hF, h.room.aF, nR, h.sRF, ?_, ?_, ?_, rsiT⟩,
    (gpr .rsp (by simp)).trans h.rsp, rbxT, rowsT, fun _ _ _ => rfl, (gpr .r13 (by simp)).trans h.r13, maskT.2,
    hNt, by rw [rdT, wrT, r.rd, r.wr]; exact h.rN, nN, sNF, sNR, by rw [gpr .rcx (by simp)]; exact h.hk, h.hNl,
    h.z36, h.z37, h.z38, h.z39, (gpr .rdi (by simp)).trans h.rdi, by rw [wrT, r.wr]; exact h.wR, nR, h.sRF,
    numt ▸ small, h.hm⟩, numt ▸ redsq, by rw [countT, c4], by rw [brT, c4], ?_, gpr, rdT.trans r.rd,
    wrT.trans r.wr, loT.trans r.lo⟩
  · obtain ⟨g, hg, hc⟩ := h.wR
    rw [rdT, wrT, r.rd, r.wr]
    exact ⟨g, List.mem_append_right _ hg, hc⟩
  · rw [wrT, r.wr]; exact h.room.wF
  · intro c h1 h2
    have := words (c / 8) (by omega)
    rw [word320, ite_eq_left (by omega), show 8 * (c / 8) = c by omega] at this
    exact this
  · intro y h1 h2
    rw [memT y h2 (by omega), r.keep y h1]

/-- The loop's results after its last iteration: the destination's limbs, each a square of the last. -/
theorem loop_run {F N R : Addr} {nw : Nat → BitVec 64} :
    ∀ n {s : S} {A : Addr} {aw : Nat → BitVec 64}, Top s A F N R aw nw → count s = n + 1 →
      ∃ t, Exec I (.loop Rind.X86_64.RsazSqr.outer (.vg .ne)) s (loopSqTr F N R A n) t ∧
        Top t R F N R (outW t R) nw ∧
        (∀ y, 832 ≤ (y - F).toNat → 288 ≤ (y - R).toNat → t.vg.mem y = s.vg.mem y) ∧
        (∀ g, g ∉ [.rax, .rbx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r14, .r15] → t.vg.gpr g = s.vg.gpr g) ∧
        t.vg.rd = s.vg.rd ∧ t.vg.wr = s.vg.wr ∧ t.lo = s.lo ∧
        ∃ x : Nat → Nat, x 0 = limbs aw 36 ∧ x (n + 1) = limbs (outW t R) 36 ∧
          ∀ i < n + 1, Reduced (limbs nw 36) 36 (x i ^ 2) (x (i + 1))
  | 0, s, A, aw, h, hc => by
    obtain ⟨t, ex, top, red, -, br, mem, gpr, rd, wr, lo⟩ := outer_run h (by omega)
    refine ⟨t, Exec.loopExit ex (by rw [br, hc]; rfl), top, mem, gpr, rd, wr, lo,
      fun i => if i = 0 then limbs aw 36 else limbs (outW t R) 36, rfl, rfl, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    exact red
  | n + 1, s, A, aw, h, hc => by
    obtain ⟨t, ex, top, red, ct, br, mem, gpr, rd, wr, lo⟩ := outer_run h (by omega)
    obtain ⟨u, ex', top', mem', gpr', rd', wr', lo', x, x0, xn, step⟩ := loop_run n top (by omega)
    refine ⟨u, Exec.loopNext ex (by rw [br, hc]; simp) ex', top', fun y h1 h2 => (mem' y h1 h2).trans (mem y h1 h2),
      fun g hg => (gpr' g hg).trans (gpr g hg), rd'.trans rd, wr'.trans wr, lo'.trans lo,
      fun i => if i = 0 then limbs aw 36 else x (i - 1), rfl, xn, fun i hi => ?_⟩
    rcases i with _ | i
    · simp only [↓reduceIte, Nat.zero_add, show (1 : Nat) ≠ 0 by decide, Nat.sub_self]
      rw [x0]; exact red
    · simp only [show i + 1 ≠ 0 by omega, show i + 1 + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel]
      exact step i (by omega)

end rind.x86_64.rsaz_sqr

/-- info: 'rind.x86_64.rsaz_sqr.loop_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.rsaz_sqr.loop_run
