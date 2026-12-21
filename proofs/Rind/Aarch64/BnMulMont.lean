module
public import Rind.Aarch64.BnMontLoops
public import Rind.Aarch64.BnMontResult
public import Rind.Aarch64.BnMontAbi
public import Rind.Aarch64.BnMontReturn
@[expose] public section

/-! # Generic AArch64 bn_mul_mont

The graph includes all three paths. For widths not divisible by four,
both dispatch branches fall through. The trace includes the two tests,
the register saves, the pipelined multiplication, subtraction, conditional
copy and the restores. VG keeps instruction bytes separate from data.
The Linux and Apple checks bind the graph to the assembled routine. -/

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
namespace rind.aarch64.bn

/-- Just X0 through X5 and SP. -/
def Pub (s s' : S) : Prop := args s = args s'

def Post (s u : S) : Prop :=
  let p := args s
  Returned p s u ∧
  (∀ x, ¬p.frame.Contains x 1 → ¬p.dst.Contains x 1 → u.vg.mem x = s.vg.mem x) ∧
  (val (p.a s) p.k * val (p.b s) p.k ≤ 2^(64*p.k) * val (p.n s) p.k →
    val (words u.vg.mem p.z) p.k = spec.holInverseMod (val (p.n s) p.k) (2^(64*p.k)) *
      (val (p.a s) p.k * val (p.b s) p.k) % val (p.n s) p.k)

def trace (p : Args) : List Leak :=
  let j := p.k-1
  [.branch false, .branch false] ++ saveTrace p ++
    (mulTrace p ++ ([.addr p.tp, .addr p.m] ++ (traces (subTrace p) 0 j ++
      ([.addr (ptr p.z j), .addr p.tp, .addr p.z] ++ (traces (copyTrace p) 0 j ++
        ([.addr (ptr p.tp j), .addr (ptr p.z j)] ++ restoreTrace p))))))

theorem correct (s : S) (v : Pre s) : ∃ u, Run (some .start) s (trace (args s)) u ∧ Post s u := by
  let p := args s
  have hk : 2 ≤ p.k := v.small
  have last : p.k-1+1 = p.k := by omega
  obtain ⟨a, ha, pa⟩ := prepare v
  obtain ⟨b, hb, _, t, outer, res⟩ := mul_run v pa
  obtain ⟨c, hc, pc⟩ := sub_head v outer
  obtain ⟨d, hd, pd⟩ := walk_loop .subLoop .subEnd (SubInv p s t) (subTrace p)
    (p.k-1) (fun _ _ hj h => sub_step v hj h) 0 (Nat.zero_le _) pc
  rw [show atLoop .subLoop .subEnd 0 (p.k-1) = .subLoop from ite_eq_left (by omega)] at hd
  obtain ⟨e, he, pe⟩ := sub_end v last pd
  obtain ⟨f, hf, pf⟩ := walk_loop .copyLoop .done (CopyInv p s t) (copyTrace p)
    (p.k-1) (fun _ _ hj h => copy_step v hj h) 0 (Nat.zero_le _) pe
  rw [show atLoop .copyLoop .done 0 (p.k-1) = .copyLoop from ite_eq_left (by omega)] at hf
  obtain ⟨u, hu, ret, safe, out⟩ := finish v last pf
  exact ⟨u, ha (hb (hc (hd (he (hf hu))))), ret, safe.keep v, output v.inverse res out⟩

theorem constant_time : GraphCT Pre Pub := by
  intro s s' t t' u u' v v' pub run run'
  obtain ⟨_, h, _⟩ := correct s v
  obtain ⟨_, h', _⟩ := correct s' v'
  exact (run_det run h).1.trans ((congrArg trace pub).trans (run_det h' run').1)

/-- Two limbs, read-only operands aliased, modulus 2^64 - 1, inverse word 1. -/
def witness : S where
  vg := { gpr := fun r => if r = .x0 then 0 else if r = .x4 then 256 else if r = .x5 then 2 else 128
          sp := 4096
          mem := fun x => if x = 256 then 1 else if 128 ≤ x ∧ x < 136 then 255 else 0
          rd := [⟨128,16⟩, ⟨256,8⟩]
          wr := [⟨0,16⟩, ⟨4008,88⟩] }
  x29 := 0

theorem pre_witness : Pre witness := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, by decide +kernel⟩
  all_goals try constructor
  all_goals
    intro x hx hy
    simp [Region.Contains, Args.frame, Args.dst, arr, args, witness] at hx hy
    bv_omega

/-- BN_MUL_MONT_GENERIC_SUBROUTINE_CORRECT, including termination and constant time. -/
theorem bn_mul_mont_generic_correct :
    (∀ s, Pre s → ∃ t u, Run (some .start) s t u ∧ Post s u) ∧ GraphCT Pre Pub ∧ ∃ s, Pre s :=
  ⟨fun s h => let ⟨u, e, p⟩ := correct s h; ⟨_, u, e, p⟩, constant_time, _, pre_witness⟩

end rind.aarch64.bn

/-- info: 'rind.aarch64.bn.bn_mul_mont_generic_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.bn.bn_mul_mont_generic_correct
