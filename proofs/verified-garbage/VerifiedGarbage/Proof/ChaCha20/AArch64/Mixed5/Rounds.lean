module

import VerifiedGarbage.Proof.ChaCha20.AArch64.Mixed5.Schedule
public import VerifiedGarbage.Impl.ChaCha20.AArch64.Mixed5
public import VerifiedGarbage.Proof.ChaCha20.AArch64.Neon4.Rounds
public import VerifiedGarbage.Proof.ChaCha20.AArch64.Block
public import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit

@[expose] public section

namespace VG.Proof.ChaCha20.AArch64.Mixed5
open VG VG.AArch64
open VG.Impl.ChaCha20.AArch64.Mixed5
open VG.Spec.ChaCha20 (innerBlock)
open VG.Proof.ChaCha20.AArch64 (Words not_words_x1)

theorem parallelRound_ok {sve : Bool} {vs : Nat → CState} {v : CState} {s : State}
    (hn : VG.Proof.ChaCha20.AArch64.Neon4.Holds vs s) (ht : s.v .v30 = VG.Impl.ChaCha20.AArch64.Neon4.rol8Table)
    (hc : VG.Proof.ChaCha20.AArch64.Holds v s) :
    WP isa (parallelRound sve) s fun u =>
      VG.Proof.ChaCha20.AArch64.Neon4.Holds (fun j => innerBlock (vs j)) u ∧ VG.Proof.ChaCha20.AArch64.Holds (innerBlock v) u ∧
      VG.Proof.ChaCha20.AArch64.RI (innerBlock v) s u ∧ u.sp = s.sp ∧
      u.v .v30 = VG.Impl.ChaCha20.AArch64.Neon4.rol8Table := by
  refine (Scheduled.ops_ok roundOps Scheduled.roundOps_valid hn ht hc).mono fun u ⟨hu,hr,hsp,hut⟩ => ?_
  simp only [roundOps, VG.Proof.ChaCha20.AArch64.Neon4.innerBlock_eq] at hu hr
  exact ⟨hu,hr.holds,hr,hsp,hut⟩

/-- After `i` double rounds; `x1` holds the rounds left. -/
structure RoundsInv (vs : Nat → CState) (v : CState) (s₀ s : State) (i : Nat) : Prop where
  vec : VG.Proof.ChaCha20.AArch64.Neon4.Holds (fun j => Nat.repeat innerBlock i (vs j)) s
  scalar : VG.Proof.ChaCha20.AArch64.Holds (Nat.repeat innerBlock i v) s
  mem : s.mem = s₀.mem
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  keep : ∀ r, ¬ Words r → r ≠ .x1 → s.gpr r = s₀.gpr r
  sp : s.sp = s₀.sp
  table : s.v .v30 = VG.Impl.ChaCha20.AArch64.Neon4.rol8Table

theorem RoundsInv.writeCounter {vs : Nat → CState} {v : CState} {s₀ s : State} {i : Nat}
    (h : RoundsInv vs v s₀ s i) (c : BitVec 64) : RoundsInv vs v s₀ (s.write .x .x1 c) i := by
  refine ⟨h.vec, fun k hk => ?_, h.mem, h.rd, h.wr, fun r hr hn => ?_, h.sp, h.table⟩
  · rw [RegUpd.gpr_write_of_ne s .x c (by intro he; exact not_words_x1 ⟨k, hk, he.symm⟩)]
    exact h.scalar k hk
  · rw [RegUpd.gpr_write_of_ne s .x c hn]
    exact h.keep r hr hn

theorem loop_ok {sve : Bool} {vs : Nat → CState} {v : CState} {s₀ s : State}
    (h : RoundsInv vs v s₀ s 0) (hx : s.gpr .x1 = 10) :
    WP isa (.loop (.seq (parallelRound sve) (.block [.subImm .x .x1 .x1 1])) (.nonzero .x .x1)) s
      (fun u => RoundsInv vs v s₀ u 10) := by
  let Inv : Nat → State → Prop := fun n a =>
    ∃ i, i < 10 ∧ n = 10 - i ∧ RoundsInv vs v s₀ a i ∧ a.gpr .x1 = BitVec.ofNat 64 (10 - i)
  have hstep : ∀ n a, Inv n a → WP isa
      (.seq (parallelRound sve) (.block [.subImm .x .x1 .x1 1])) a (fun u =>
      (eval (.nonzero .x .x1) u = some false ∧ RoundsInv vs v s₀ u 10) ∨
      (eval (.nonzero .x .x1) u = some true ∧ ∃ m < n, Inv m u)) := by
    rintro n a ⟨i, hi, rfl, ha, hcount⟩
    apply WP.seq
    refine (parallelRound_ok ha.vec ha.table ha.scalar).mono fun b ⟨hb, _, hc, hsp, ht⟩ => ?_
    have hnext : RoundsInv vs v s₀ b (i + 1) :=
      ⟨hb, hc.holds, hc.mem.trans ha.mem, hc.rd.trans ha.rd, hc.wr.trans ha.wr,
        fun r hr hn => (hc.keep r hr).trans (ha.keep r hr hn), hsp.trans ha.sp, ht⟩
    have hbc : b.gpr .x1 = BitVec.ofNat 64 (10 - i) := (hc.keep _ not_words_x1).trans hcount
    let u := b.write .x .x1 (b.gpr .x1 - BitVec.ofNat 64 1)
    have hu := hnext.writeCounter (b.gpr .x1 - BitVec.ofNat 64 1)
    have huc : u.gpr .x1 = BitVec.ofNat 64 (10 - (i + 1)) := by
      rw [RegUpd.gpr_write_self, BitVec.setWidth_eq, hbc,
        Offset.ofNat_sub_ofNat (by omega_using [hi] : 1 ≤ 10 - i)]
      simp only [Nat.sub_sub]
    apply WP.block_cons_iff.mpr
    refine ⟨u, ?_, WP.block_nil ?_⟩
    · simpa only [State.read, BitVec.setWidth_eq] using
        exec_subImm_x (s := b) (d := .x1) (n := .x1) (imm := 1) (by decide)
    · have he : eval (.nonzero .x .x1) u = some (BitVec.ofNat 64 (10 - (i + 1)) != 0) := by
        simp only [eval, State.read, Size.bits, BitVec.setWidth_eq, huc]
      by_cases hl : i + 1 = 10
      · exact .inl ⟨by rw [he, hl]; rfl, hl ▸ hu⟩
      · have hn : BitVec.ofNat 64 (10 - (i + 1)) ≠ 0 := by
          intro hz
          have hz' := congrArg BitVec.toNat hz
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [] : 10 - (i + 1) < 2 ^ 64)] at hz'
          change 10 - (i + 1) = 0 at hz'
          omega_using [hi, hl, hz']
        exact .inr ⟨by rw [he]; simpa using hn,
          10 - (i + 1), by omega_using [hi], i + 1, by omega_using [hi, hl], rfl, hu, huc⟩
  exact WP.loop (M := isa) Inv hstep 10 s ⟨0, by decide, rfl, h, hx⟩

theorem rounds_ok {sve : Bool} {vs : Nat → CState} {v : CState} {s : State}
    (hn : VG.Proof.ChaCha20.AArch64.Neon4.Holds vs s) (ht : s.v .v30 = VG.Impl.ChaCha20.AArch64.Neon4.rol8Table)
    (hc : VG.Proof.ChaCha20.AArch64.Holds v s) (hx : s.gpr .x26 = s.gpr .x1) :
    WP isa (rounds sve) s fun u =>
      VG.Proof.ChaCha20.AArch64.Neon4.Holds (fun j => Nat.repeat innerBlock 10 (vs j)) u ∧
      VG.Proof.ChaCha20.AArch64.RI (Nat.repeat innerBlock 10 v) s u ∧ u.sp = s.sp ∧
      u.v .v30 = VG.Impl.ChaCha20.AArch64.Neon4.rol8Table := by
  have h26 : ¬ Words .x26 := VG.Proof.ChaCha20.AArch64.not_words_preserved (by decide)
  have hi : RoundsInv vs v s s 0 := ⟨hn, hc, rfl, rfl, rfl, fun _ _ _ => rfl, rfl, ht⟩
  refine WP.seq (WP.block_cons_iff.mpr ⟨s.write .x .x1 10, rfl, WP.block_nil ?_⟩)
  refine WP.seq ((loop_ok (hi.writeCounter 10) (by rw [RegUpd.gpr_write_self, BitVec.setWidth_eq])).mono
    fun a ha => WP.block_cons_iff.mpr ⟨a.write .x .x1 (a.gpr .x26), ?_, WP.block_nil ?_⟩)
  · simpa only [State.read, BitVec.setWidth_eq, BitVec.add_zero] using
      exec_addImm_x (s := a) (d := .x1) (n := .x26) (imm := 0) (by decide)
  · have hu := ha.writeCounter (a.gpr .x26)
    refine ⟨hu.vec, ⟨hu.scalar, hu.mem, hu.rd, hu.wr, fun r hr => ?_⟩, hu.sp, hu.table⟩
    by_cases h1 : r = .x1
    · subst r
      rw [RegUpd.gpr_write_self, BitVec.setWidth_eq, ha.keep .x26 h26 (by decide), hx]
    · exact hu.keep r hr h1

end VG.Proof.ChaCha20.AArch64.Mixed5
