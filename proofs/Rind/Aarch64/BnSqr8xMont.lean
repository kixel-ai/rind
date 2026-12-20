module
public import Rind.Aarch64.BnSqr8xFinish
public import Rind.Aarch64.BnSqr8xTaint
@[expose] public section

/-! # AArch64 __bn_sqr8x_mont

One trace, including both dispatch branches, for all inputs with the same
arguments. Given square dispatch, width, stack alignment and memory
permissions, the routine restores SP and returns 1 even for a bad inverse
or overlapping buffers. With the required separation and a valid inverse it restores
the caller's registers, confines writes to the output and stack, and returns
the Montgomery square under the product bound. -/

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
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

/-- With a separate stack, the scratch value is the full square even if
the inverse word is invalid. The reduction uses the saved inverse. -/
theorem trace {p : Args} (v : Width p) (same : p.x = p.y) :
    ∃ t ts, ∀ s, Entry p s → ∃ u w, Walk .start s .sqrRed u t ∧ Run (some .sqrRed) u ts w ∧
      w.vg.sp = p.sp ∧ w.vg.gpr .x0 = 1 ∧
      (Layout p → inverse p u = p.w s ∧ limbsAt u (low p) 0 (2*p.k) = (val (p.a s) p.k)^2 ∧
        ((val (p.n s) p.k * (p.w s).toNat + 1) % 2^64 = 0 → SquarePost p s u w)) := by
  obtain ⟨t, prologue⟩ := prepare v same
  obtain ⟨t', rows⟩ := square v
  obtain ⟨ts, start⟩ := red_head v
  obtain ⟨rest, ret⟩ := reduce_return v
  refine ⟨t ++ t' ++ ts, rest, fun s hs => ?_⟩
  obtain ⟨x, hx, init, saved⟩ := prologue s hs
  obtain ⟨a, ha, shift, stores⟩ := rows x init
  obtain ⟨u, hu, red, head⟩ := start a shift
  obtain ⟨w, hw, sp, ok, result⟩ := ret u red
  refine ⟨u, w, Walk.trans (hx.trans ha) hu, hw, sp, ok, fun layout => ?_⟩
  have ready := stores ⟨s,layout⟩ (saved layout)
  obtain ⟨vec,oth,keep,key⟩ := ready.1.1
  have := v.small
  have := v.eight
  exact ⟨(head.writes.slot _ (by omega) (by omega)).trans key,
    ready.finish (by omega) head.writes (head.out _ ready.2.1),
    fun inv => result s a ⟨layout, head.vec.trans vec, head.oth.trans oth,
      keep.advance head.writes le_rfl, head, key, inv⟩⟩

/-- Every terminating run has the public trace constructed above. -/
theorem constant_time : GraphCT TracePre Pub := by
  intro s s' t t' u u' v v' pub run run'
  obtain ⟨_, _, exec⟩ := trace v.width v.same
  obtain ⟨_, _, h, g, _⟩ := exec s v.entry
  obtain ⟨_, _, h', g', _⟩ := exec s' (by rw [show args s = args s' from pub]; exact v'.entry)
  exact (run_det run (h g)).1.trans (run_det (h' g') run').1

set_option exponentiation.threshold 1536 in
/-- Modulus one with the input aliased to it witnesses the entry conditions
for the short exit, the first tail and a repeated tail. These witnesses
establish reachability only. They do not test the product bound. -/
theorem witnesses : ∀ k ∈ [8, 16, 24], ∃ s, TracePre s ∧ (args s).k = k ∧
    Layout (args s) ∧ (val ((args s).n s) k * ((args s).w s).toNat + 1) % 2^64 = 0 := by
  intro k hk
  let s : S := {
    vg := { gpr := fun r => if r = .x0 then 0 else if r = .x4 then 512 else
              if r = .x5 then BitVec.ofNat 64 k else 256
            sp := 4096
            mem := fun x => if x = 256 then 1 else if 512 ≤ x then 255 else 0
            rd := [⟨256,192⟩, ⟨512,8⟩]
            wr := [⟨0,192⟩, ⟨3584,512⟩] }
    x29 := 0 }
  refine ⟨s, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_,?_,?_,?_,?_⟩, ?_⟩
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  all_goals rcases hk with rfl | rfl | rfl <;> try decide +revert
  all_goals
    intro x hx hy
    simp [Region.Contains, Args.dst, arr, low, args, s] at hx hy
    bv_omega

structure Pre8 (s : S) : Prop extends TracePre s where
  layout : Layout (args s)
  valid : (val ((args s).n s) (args s).k * ((args s).w s).toNat + 1) % 2^64 = 0

def Post8 (s u : S) : Prop :=
  let p := args s
  Returned p s u ∧
  (∀ x, ¬(stack p).Contains x 1 → ¬p.dst.Contains x 1 → u.vg.mem x = s.vg.mem x) ∧
  ((val (p.a s) p.k)^2 ≤ 2^(64*p.k) * val (p.n s) p.k →
    val (words u.vg.mem p.z) p.k = spec.holInverseMod (val (p.n s) p.k) (2^(64*p.k)) *
      (val (p.a s) p.k)^2 % val (p.n s) p.k)

/-- Dispatch through return, including the short and pipelined exits.
The trace requires only the public entry conditions. -/
theorem bn_sqr8x_mont_correct :
    (∀ s, Pre8 s → ∃ t u, Run (some .start) s t u ∧ Post8 s u) ∧ GraphCT TracePre Pub ∧ ∃ s, Pre8 s := by
  refine ⟨?_, constant_time, ?_⟩
  · intro s h
    obtain ⟨_, _, run⟩ := trace h.width h.same
    obtain ⟨_, w, walk, ret, _, _, result⟩ := run s h.entry
    obtain ⟨_, eq, post⟩ := result h.layout
    have out := post h.valid
    unfold SquarePost at out
    rw [eq] at out
    exact ⟨_, w, walk ret, out⟩
  · obtain ⟨s,h,k,l,v⟩ := witnesses 8 (by simp)
    exact ⟨s,h,l,by rw [k]; exact v⟩

end rind.aarch64.bn.sqr

/-- info: 'rind.aarch64.bn.sqr.bn_sqr8x_mont_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.bn.sqr.bn_sqr8x_mont_correct
