module
public import Rind.Aarch64.BnSqr8xFinish
public import Rind.Aarch64.BnSqr8xTaint
@[expose] public section

/-! # AArch64 __bn_sqr8x_mont

One trace, including both dispatch branches, for all inputs with the same
arguments. Given square dispatch, width, stack alignment and memory
permissions, the routine restores SP and returns 1 even for a bad inverse
or overlapping buffers. -/

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm
namespace rind.aarch64.bn.sqr

structure TracePre (s : S) : Prop where
  width : Width (args s)
  same : (args s).x = (args s).y
  frame : InRegions s.vg.wr (stack (args s)).base (stack (args s)).len
  output : InRegions s.vg.wr (args s).z (8*(args s).k)
  input : InRegions (s.vg.rd ++ s.vg.wr) (args s).x (8*(args s).k)
  modulus : InRegions (s.vg.rd ++ s.vg.wr) (args s).m (8*(args s).k)
  inverse : InRegions (s.vg.rd ++ s.vg.wr) (args s).inv 8

theorem TracePre.entry {s : S} (v : TracePre s) : Entry (args s) s := by
  have st := v.frame
  rw [stack_eq] at st
  have w (i : Nat) (hi : i < 2*(args s).k+16) :
      InRegions s.vg.wr (ptr (low (args s)) i) 8 := rd_slot st hi
  have z (i : Nat) (hi : i < (args s).k) : InRegions s.vg.wr (ptr (args s).z i) 8 := rd_slot v.output hi
  exact ⟨rfl, w, z, fun i hi => readable (w i hi) _, fun i hi => readable (z i hi) _,
    fun _ hi => rd_slot v.input hi, fun _ hi => rd_slot v.modulus hi, v.inverse⟩

theorem trace {p : Args} (v : Width p) (same : p.x = p.y) :
    ∃ t, ∀ s, Entry p s → ∃ u, Run (some .start) s t u ∧ u.vg.sp = p.sp ∧ u.vg.gpr .x0 = 1 := by
  obtain ⟨t, body⟩ := (prepare v same).trans ((square v).trans (finish v))
  obtain ⟨rest, ret⟩ := done v
  refine ⟨t ++ rest, fun s hs => ?_⟩
  obtain ⟨w, hw, base⟩ := body s hs
  obtain ⟨u, hu, result⟩ := ret w base
  exact ⟨u, hw hu, result⟩

/-- Every terminating run has the public trace constructed above. -/
theorem constant_time : GraphCT TracePre Pub := by
  intro s s' t t' u u' v v' pub run run'
  obtain ⟨_, exec⟩ := trace v.width v.same
  obtain ⟨_, h, _⟩ := exec s v.entry
  obtain ⟨_, h', _⟩ := exec s' (by rw [show args s = args s' from pub]; exact v'.entry)
  exact (run_det run h).1.trans (run_det h' run').1

/-- Witnesses reach the short exit, the first tail and a repeated tail. -/
theorem witnesses : ∀ k ∈ [8, 16, 24], ∃ s, TracePre s ∧ (args s).k = k := by
  intro k hk
  let s : S := {
    vg := { gpr := fun r => if r = .x0 then 0 else if r = .x4 then 512 else
              if r = .x5 then BitVec.ofNat 64 k else 256
            sp := 4096
            mem := fun _ => 0
            rd := [⟨256,192⟩, ⟨512,8⟩]
            wr := [⟨0,192⟩, ⟨3584,512⟩] }
    x29 := 0 }
  refine ⟨s, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  all_goals rcases hk with rfl | rfl | rfl <;> decide +revert

end rind.aarch64.bn.sqr

/-- info: 'rind.aarch64.bn.sqr.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.bn.sqr.constant_time
