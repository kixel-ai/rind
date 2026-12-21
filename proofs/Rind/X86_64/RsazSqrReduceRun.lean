module
public import Rind.X86_64.RsazSqrTailRun
@[expose] public section

/-!
# One reduction on the machine

`reduce_run` runs `reducePasses` from the four square passes' `Ready`
state: `reduceHead`, the nine `reduceBody` iterations, the high half's
adds, the two carry passes' stores and the count's decrement. It leaves
the destination holding the almost Montgomery square, normalized
(`iteration`), and the next outer iteration's input rows.
-/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.rsaz
open rind.x86_64.rsaz_mul (word320 mrow)

namespace rind.x86_64.rsaz_sqr

/-- `reducePasses`'s trace: the stack, modulus and destination addresses, and the loop's branches. -/
def reduceTr (F N R : Addr) : List Leak :=
  headTr F N ++ (loopTr F N 8 ++ (tailTr F ++ (tailLeaks R ++ [])))

/-- The first digit `q₀ = a₀² k mod 2^29` makes column 0's `a₀² + q₀ n₀` a multiple of `2^29`. -/
theorem digit_mod (x k n : Nat) (hk : (k * n + 1) % 2 ^ 29 = 0) : (x + x * k % 2 ^ 29 * n) % 2 ^ 29 = 0 := by
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod,
    show x + x * k * n = x * (k * n + 1) by ring, Nat.mul_mod, hk, Nat.mul_zero, Nat.zero_mod]

set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 1044 in
/-- `reducePasses` from the squares' columns: the destination's limbs are the almost Montgomery square,
below twice the modulus, and hold the next iteration's rows. -/
theorem reduce_run {s0 s : S} {A F N R : Addr} {aw nw : Nat → BitVec 64} (room : Room s0 A F aw)
    (r : Ready s0 s A F aw 4 (colBound 4)) (hrsp : s0.vg.gpr .rsp = F)
    (hr13 : s.vg.gpr .r13 = N + 128#64) (m15 : Holds s .xmm15 (fun _ => 0x1fffffff) 0)
    (hN : ∀ c, c % 8 = 0 → c + 8 ≤ 320 → s.vg.mem.readW (N + BitVec.ofNat 64 c) 64 = nw c)
    (rN : ∀ c, c + 32 ≤ 320 → InRegions (s.vg.rd ++ s.vg.wr) (N + BitVec.ofNat 64 c) 32)
    (rN8 : ∀ c, c + 8 ≤ 320 → InRegions (s.vg.rd ++ s.vg.wr) (N + BitVec.ofNat 64 c) 8)
    (sFN : Apart32 F N 576 320) (hk : ((s.vg.gpr .rcx).toNat * (nw 0).toNat + 1) % 2 ^ 29 = 0)
    (hNl : Limbs nw) (z36 : nw 288 = 0) (z37 : nw 296 = 0) (z38 : nw 304 = 0) (z39 : nw 312 = 0)
    (hrdi : s.vg.gpr .rdi = R + 128#64)
    (wR : ∀ c, c + 32 ≤ 288 → InRegions s.vg.wr (R + BitVec.ofNat 64 c) 32) (wR0 : InRegions s.vg.wr R 32)
    (ha : limbs aw 36 < 2 * limbs nw 36) (hm : limbs nw 36 < 2 ^ 1024) (hc : 0 < count s) :
    ∃ t, Exec I Rind.X86_64.RsazSqr.reducePasses s (reduceTr F N R) t ∧
      (∀ i < 36, (word320 t.vg.mem R (8 * i)).toNat ≤ 536870975) ∧
      num t R < 2 * limbs nw 36 ∧ Reduced (limbs nw 36) 36 (limbs aw 36 ^ 2) (num t R) ∧
      rows t R ∧ Masked t ∧
      (∀ y, 288 ≤ (y - R).toNat → 576 ≤ (y - F).toNat → t.vg.mem y = s.vg.mem y) ∧
      (∀ g, g ∉ [.rax, .rbx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r14] → t.vg.gpr g = s.vg.gpr g) ∧
      t.vg.gpr .rsi = R + 128#64 ∧ t.vg.gpr .rbx = F + 192#64 ∧ count t = count s - 1 ∧
      I.eval (.vg .ne) t = some (decide (1 < count s)) ∧
      t.vg.rd = s.vg.rd ∧ t.vg.wr = s.vg.wr ∧ t.lo = s.lo := by
  have rsp : s.vg.gpr .rsp = F + 0#64 := (r.gpr .rsp (by decide)).trans (hrsp.trans (BitVec.add_zero F).symm)
  have h15 : ∀ i, i < 4 → lanes s.vg .xmm15 i = 0x1fffffff#64 := by
    intro i hi
    rw [lanes, ymm_eq, m15.1, m15.2]
    interval_cases i
    exacts [q256_0 _ _ _ _, q256_1 _ _ _ _, q256_2 _ _ _ _, q256_3 _ _ _ _]
  obtain ⟨u, hu, lu, eu, r14u, z7u, q0u, split, hiu, rbxu, fru, x15u, h15u, rdu, wru, lou, v1, v2, memu⟩ :=
    head_run (fw := fun c => s.vg.mem.readW (F + BitVec.ofNat 64 c) 64) rsp hr13 h15 (fun _ _ _ => rfl)
      (fun c hc => r.bnd c hc) hN (by rw [r.rd, r.wr]; exact fun c h => room.rF c (by omega))
      (by rw [r.rd, r.wr]; exact fun c h => room.rF8 c (by omega))
      (by rw [r.wr]; exact fun c h => room.wF' c (by omega)) rN rN8 sFN hk hNl z36 z37 z38 z39
  have hZ : (s.vg.mem.readW (F + BitVec.ofNat 64 248) 64).toNat ≤
      2 * ((aw 0).toNat * 536870975) + 30 * (536870975 * 536870975) :=
    r.c31.trans (le_of_eq (by norm_num))
  have hmod : ((aw 0).toNat * (aw 0).toNat + (lanes u.vg .xmm12 0).toNat * (nw 0).toNat) % 2 ^ 29 = 0 := by
    rw [q0u, qOf_toNat, r.c0]
    exact digit_mod _ _ _ hk
  obtain ⟨s9, x9e, l9, red, x9z, ub9⟩ :=
    nine lu eu hNl r14u (aw 0).toNat _ (room.bA 0 (by decide) (by decide)) (by rw [z7u]) hZ hmod
  obtain ⟨s', ht, ti, lanesEq, fits, frt, memt, rdt, wrt, lot⟩ :=
    tail_run l9 eu rbxu (by rw [fru .rdi (by simp)]; exact hrdi) (by rw [wru]; exact wR) (by rw [wru]; exact wR0)
      ⟨x15u.trans m15.1, h15u.trans m15.2⟩ x9z ub9 hiu
  obtain ⟨v, hv, st⟩ := tail_ok ti
  have c8 : v.vg.gpr .r8 = s.vg.gpr .r8 := by
    rw [st.gpr, frt .r8 (by simp), l9.gpr .r8 (by simp), fru .r8 (by simp)]
  have cv : count v = count s := by unfold count; rw [c8]
  obtain ⟨t, hta, adv⟩ := advance_ok v (cv ▸ hc)
  obtain ⟨bnd, small, redsq⟩ := iteration (tailW s'.vg) (fun i => tailW s'.vg (16 + i)) aw (limbs nw 36)
    (limbs (fun o => u.vg.mem.readW (F + BitVec.ofNat 64 (288 + o)) 64) 36) _ _
    (fun i hi => (room.bA (8 * i) (by omega) (by omega)).trans (by norm_num)) ha hm (split.trans r.val) red
    lanesEq fits
  have numt : num t R = value (normalized (tailW s'.vg) (fun i => tailW s'.vg (16 + i))) 36 := by
    rw [← st.value_eq, num, num, adv.mem]
  refine ⟨t, Exec.seq (Exec.block hu) (Exec.seq x9e (Exec.block ?_)), ?_, numt ▸ small, numt ▸ redsq, ?_, ?_, ?_,
    ?_, ?_, ?_, by rw [adv.left, cv], by rw [adv.branch, cv], adv.rd.trans (st.rd.trans (rdt.trans (l9.rd.trans rdu))),
    adv.wr.trans (st.wr.trans (wrt.trans (l9.wr.trans wru))), adv.lo.trans (st.lo.trans (lot.trans (l9.lo.trans lou)))⟩
  · rw [tail_split]
    exact execBlock_app ht (execBlock_app hv hta)
  · intro i hi
    rw [adv.mem, st.words i hi]
    exact bnd i hi
  · simpa only [rows, mrow, adv.ymm, adv.mem] using st.rows
  · simpa only [Masked, Holds, adv.xmm, adv.ymmHi] using st.mask
  · intro y h1 h2
    rw [adv.mem, st.keep y h1, memt]
    have hu' : u.vg.mem y = s.vg.mem y := by
      rw [memu, writeW_other _ _ _ _ (by bv_omega), writeW_other _ _ _ _ (by bv_omega)]
    rcases l9.mem with hm | ⟨w, hm⟩
    · rw [hm, hu']
    · rw [hm, writeW_other _ _ _ _ (by bv_omega), hu']
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hg
    rw [adv.gpr g a4 a5, st.gpr, frt g (by simp [a9]), l9.gpr g (by simp [a1, a3, a6, a7, a8, a9, a10]),
      fru g (by simp [a1, a2, a3, a6, a7, a8, a9, a10])]
  · rw [adv.input, st.gpr, frt .rdi (by simp), l9.gpr .rdi (by simp), fru .rdi (by simp), hrdi]
  · rw [adv.gpr .rbx (by decide) (by decide), st.gpr, frt .rbx (by simp), l9.gpr .rbx (by simp), rbxu]

end rind.x86_64.rsaz_sqr

/-- info: 'rind.x86_64.rsaz_sqr.reduce_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.rsaz_sqr.reduce_run
