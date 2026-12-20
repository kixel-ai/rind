module
public import Rind.Aarch64.BnMont4xTail
public import Rind.Aarch64.BnMulMont
@[expose] public section

/-! # AArch64 __bn_mul4x_mont

The same program as `BnMulMont.lean`, entered at `bn_mul_mont` with a width
divisible by four. Width divisible by eight with equal operand pointers
goes to the squaring path and is excluded. The trace covers the dispatch,
the saves, every row, the subtraction, the masked copy and the restores. -/

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
namespace rind.aarch64.bn
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {p : Args} {s u : S} {t : Digits}

def Pre4 (s : S) := Valid4 (args s) s

/-! ## Dispatch -/

/-- What dispatch leaves: only the flags may differ from entry. -/
structure Entered (s u : S) : Prop where
  gpr : u.vg.gpr = s.vg.gpr
  v : u.vg.v = s.vg.v
  mem : u.vg.mem = s.vg.mem
  sp : u.vg.sp = s.vg.sp
  oth : others u.vg = others s.vg
  x29 : u.x29 = s.x29

def masked (s : S) (n : Nat) : S :=
  let x := s.vg.gpr .x5 &&& Rind.AArch64.bitMask n 0
  {s with vg := {s.vg with nf := x.msb, zf := decide (x = 0), c := false, vf := false}}

private theorem masked_entered (s : S) (n : Nat) : Entered s (masked s n) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem masked_zf (s : S) (n : Nat) (hn : 2^n < 2^64) :
    (masked s n).vg.zf = decide ((s.vg.gpr .x5).toNat % 2^n = 0) := by
  apply decide_eq_decide.mpr
  have he : (s.vg.gpr .x5 &&& Rind.AArch64.bitMask n 0).toNat = (s.vg.gpr .x5).toNat % 2^n := by
    rw [BitVec.toNat_and, Rind.AArch64.bitMask, BitVec.toNat_rotateRight_eq_add, Nat.zero_mod, Nat.pow_zero,
      Nat.div_one, Nat.sub_zero, Nat.add_mul_mod_self_right, BitVec.toNat_ofNat, Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod]
  rw [← he]
  exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩

/-- The common dispatch edge for multiples of eight, before comparing pointers. -/
theorem start8 (h : (s.vg.gpr .x5).toNat % 8 = 0) :
    Walk .start s .sqrTest (masked s 3) [.branch true] := by
  apply Walk.one (t := []) (b := [.branch true]) rfl
  exact eq_exit (u := masked s 3) (l := .sqrTest) (r := .test4)
    ((masked_zf s 3 (by decide)).trans (decide_eq_true h))

def dispatchTrace (p : Args) : List Leak :=
  if p.k % 8 = 0 then [.branch true, .branch true] else [.branch false, .branch true]

theorem dispatch4 (v : Pre4 s) :
    ∃ u, Walk .start s .mulHead u (dispatchTrace (args s)) ∧ Entered s u := by
  let p := args s
  have h4 : (s.vg.gpr .x5).toNat % 4 = 0 := v.four
  have z3 := masked_zf s 3 (by decide)
  have z2 := masked_zf s 2 (by decide)
  by_cases h8 : (s.vg.gpr .x5).toNat % 8 = 0
  · have ne : s.vg.gpr .x1 ≠ s.vg.gpr .x2 := fun e => v.mul ⟨h8, e⟩
    let a := masked s 3
    let b : S := {a with vg := a.vg.flagsAdd (a.vg.gpr .x1) (~~~(a.vg.gpr .x2)) true}
    have zb : b.vg.zf = false := by
      apply decide_eq_false
      intro h
      apply ne
      change s.vg.gpr .x1 + ~~~(s.vg.gpr .x2) + 1#64 = 0 at h
      bv_omega
    refine ⟨b, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [dispatchTrace, ite_eq_left (show (args s).k % 8 = 0 from h8)]
    refine Walk.trans (r := .sqrTest) (t := [.branch true]) (u := a) ?_ ?_
    · exact start8 h8
    · apply Walk.one (t := []) (b := [.branch true]) rfl
      change (some (!b.vg.zf)).map (fun x => ([Leak.branch x], some (if x then Label.mulHead else .sqrHead))) = _
      rw [zb]; rfl
  · refine ⟨masked s 2, ?_, masked_entered s 2⟩
    rw [dispatchTrace, ite_eq_right (show ¬(args s).k % 8 = 0 from h8)]
    refine Walk.trans (r := .test4) (t := [.branch false]) (u := masked s 3) ?_ ?_
    · apply Walk.one (t := []) (b := [.branch false]) rfl
      exact eq_exit (l := .sqrTest) (r := .test4) (z3.trans (decide_eq_false h8))
    · apply Walk.one (t := []) (b := [.branch true]) rfl
      exact eq_exit (u := masked s 2) (l := .mulHead) (r := .save) (z2.trans (decide_eq_true h4))

/-! ## Prologue -/

def headTrace4 (p : Args) : List Leak :=
  pair p.low (p.k+4) ++ limbs p.low (p.k+6) ++ limbs p.low (p.k+10) ++ pair p.low (p.k+14) ++
    [.addr p.inv] ++ pair p.low (p.k+16) ++ [.addr (ptr p.y 0)] ++ limbs p.x 0 ++ limbs p.m 0

theorem mul_head (v : Pre4 s) (h : Entered s u) :
    ∃ u', Walk .mulHead u .mulFirst u' (headTrace4 (args s)) ∧
      RedInv (args s) s true 0 (fun _ => 0) 0 u' := by
  obtain ⟨p, hp⟩ : ∃ p, args s = p := ⟨_, rfl⟩
  unfold Pre4 at v
  rw [hp] at v ⊢
  have small := v.small
  have acc : Access p u.vg := v.access h.oth
  have x0 : u.vg.gpr .x0 = p.z := by rw [h.gpr, ← hp]; rfl
  have x1 : u.vg.gpr .x1 = ptr p.x 0 := by rw [h.gpr, ptr_zero, ← hp]; rfl
  have x2 : u.vg.gpr .x2 = ptr p.y 0 := by rw [h.gpr, ptr_zero, ← hp]; rfl
  have x3 : u.vg.gpr .x3 = ptr p.m 0 := by rw [h.gpr, ptr_zero, ← hp]; rfl
  have x4 : u.vg.gpr .x4 = p.inv := by rw [h.gpr, ← hp]; rfl
  have x5 : u.vg.gpr .x5 <<< 3 = bytes p.k := by
    rw [h.gpr, ← sh_width, ← hp]
    change _ = BitVec.ofNat 64 (s.vg.gpr .x5).toNat <<< 3
    simp
  have sp : u.vg.sp = p.sp := by rw [h.sp, ← hp]; rfl
  have al : p.sp.toNat % 16 = 0 := v.align
  have fp : p.sp - 128#64 = ptr p.low (p.k+4) := v.fp_eq
  have af := v.align_fp
  have base : ptr p.low (p.k+4) - bytes p.k - 32#64 = ptr p.low 0 := by
    have e : ptr p.low (p.k+4) = ptr p.low 0 + 32#64 + bytes p.k := by
      rw [ptr32, ptr_bytes, Nat.zero_add, Nat.add_comm]
    rw [e, BitVec.add_sub_cancel, BitVec.add_sub_cancel]
  obtain ⟨cm, am⟩ := ptr_wrap v.mw
  have x29 := h.x29
  have r30 := congrFun h.gpr .x30
  have r19 := congrFun h.gpr .x19
  have r20 := congrFun h.gpr .x20
  have r21 := congrFun h.gpr .x21
  have r22 := congrFun h.gpr .x22
  have r23 := congrFun h.gpr .x23
  have r24 := congrFun h.gpr .x24
  have r25 := congrFun h.gpr .x25
  have r26 := congrFun h.gpr .x26
  have r27 := congrFun h.gpr .x27
  have r28 := congrFun h.gpr .x28
  have H0 : Held p s u.vg.mem (words u.vg.mem p.low) (out0 p s) :=
    ⟨fun _ _ => rfl, fun _ _ => by rw [h.mem]; rfl, fun _ _ _ => by rw [h.mem]⟩
  have H1 := ((((((((((((H0.put v (i := p.k+4) (by omega) s.x29).put v (i := p.k+5) (by omega)
    (s.vg.gpr .x30)).put v (i := p.k+6) (by omega) (s.vg.gpr .x19)).put v (i := p.k+7) (by omega)
    (s.vg.gpr .x20)).put v (i := p.k+8) (by omega) (s.vg.gpr .x21)).put v (i := p.k+9) (by omega)
    (s.vg.gpr .x22)).put v (i := p.k+10) (by omega) (s.vg.gpr .x23)).put v (i := p.k+11) (by omega)
    (s.vg.gpr .x24)).put v (i := p.k+12) (by omega) (s.vg.gpr .x25)).put v (i := p.k+13) (by omega)
    (s.vg.gpr .x26)).put v (i := p.k+14) (by omega) (s.vg.gpr .x27)).put v (i := p.k+15) (by omega)
    (s.vg.gpr .x28))
  have H2 := (H1.put v (i := p.k+16) (by omega) p.z).put v (i := p.k+17) (by omega) (ptr p.y p.k)
  have sv : Saved p s _ := fun i hi => by
    show (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (words u.vg.mem p.low)
      (p.k+4) s.x29) (p.k+5) (s.vg.gpr .x30)) (p.k+6) (s.vg.gpr .x19)) (p.k+7) (s.vg.gpr .x20))
      (p.k+8) (s.vg.gpr .x21)) (p.k+9) (s.vg.gpr .x22)) (p.k+10) (s.vg.gpr .x23)) (p.k+11) (s.vg.gpr .x24))
      (p.k+12) (s.vg.gpr .x25)) (p.k+13) (s.vg.gpr .x26)) (p.k+14) (s.vg.gpr .x27)) (p.k+15) (s.vg.gpr .x28))
      (p.k+16) p.z) (p.k+17) (ptr p.y p.k)) (p.k+4+i) = savedWord p s i
    interval_cases i <;> simp [upd, savedWord]
  have wi := H1.readW v
  have b0 := H2.readB v (i := 0) (by omega)
  have fA := H2.fourA v (e := 0) (by omega)
  have fN := H2.fourN v (e := 0) (by omega)
  simp only [Nat.zero_add, high_zero] at fA fN
  have run : ∃ u', execBlock I mulHead u = some (u', headTrace4 p) ∧
      RedInv p s true 0 (fun _ => 0) 0 u' := by
    apply ex_of_eq
    · four_run [mulHead, x0, x1, x2, x3, x4, x5, sp, al, fp, af, base, x29, r30, r19, r20, r21, r22, r23, r24,
        r25, r26, r27, r28, show (3 : Fin 5).val = 3 from rfl, show (3 : Fin 64).val = 3 from rfl,
        show (8 : Fin 33).val = 8 from rfl]
    · rfl
    · refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, by intro h; contradiction, fun _ => rfl⟩, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, by intro _ h; omega, ?_⟩
      · four_out [x1]; exact h.v
      · four_out [x1]; exact h.oth
      · four_out [sp, fp]
      · four_out [base]
      · four_out [x4]; exact wi
      · four_out [x5]
      · four_out [x1, x5]
      · four_out [x2]
      · four_out [x1]
      · four_out [x3, am]
      · four_out [x1]; exact fA
      · four_out [x3]; exact fN
      · four_out [x2]; exact b0
      · four_out [x1]; rfl
      · four_out [base]
      · four_out [x1]; decide
      · four_out [x1]
        refine ⟨_, H2, sv, fun h => absurd h (by decide), RedEq.init ?_⟩
        refine Eq.trans ?_ (val_zero 4).symm
        four_out [win, x3, cm]
        rfl
  obtain ⟨u', hx, hu⟩ := run
  exact ⟨u', Walk.go (l := .mulHead) hx rfl, hu⟩

/-! ## Correctness and constant time -/

def Post4 (s u : S) : Prop :=
  let p := args s
  Returned p s u ∧
  (∀ x, ¬p.region4.Contains x 1 → ¬p.dst.Contains x 1 → u.vg.mem x = s.vg.mem x) ∧
  (val (p.a s) p.k * val (p.b s) p.k ≤ 2^(64*p.k) * val (p.n s) p.k →
    val (words u.vg.mem p.z) p.k = spec.holInverseMod (val (p.n s) p.k) (2^(64*p.k)) *
      (val (p.a s) p.k * val (p.b s) p.k) % val (p.n s) p.k)

def trace4 (p : Args) : List Leak :=
  dispatchTrace p ++ (headTrace4 p ++
    ((if p.k = 4 then traces (redTrace p 0) 0 4 ++ shortTrace p else productTrace p ++ finishTrace p) ++
      restore4Trace p))

theorem correct4 (s : S) (v : Pre4 s) : ∃ u, Run (some .start) s (trace4 (args s)) u ∧ Post4 s u := by
  obtain ⟨a, ha, ea⟩ := dispatch4 v
  obtain ⟨b, hb, ib⟩ := mul_head v ea
  have v' : Valid4 (args s) s := v
  have four := v'.four
  have small := v'.small
  have body : ∃ d t, Walk .mulFirst b .mulDone d (if (args s).k = 4 then
      traces (redTrace (args s) 0) 0 4 ++ shortTrace (args s) else
      productTrace (args s) ++ finishTrace (args s)) ∧ Copied (args s) s t d ∧
      Result ((args s).a s) ((args s).b s) ((args s).n s) t (args s).k (args s).k := by
    by_cases hk : (args s).k = 4
    · rw [ite_eq_left hk]
      obtain ⟨c, hc, ic⟩ := red_four v' (by omega) ib
      obtain ⟨d, t, hd, cp, res⟩ := short v' hk ic
      exact ⟨d, t, Walk.trans hc hd, cp, res⟩
    · rw [ite_eq_right hk]
      obtain ⟨c, t, hc, ic, res⟩ := product v' (by omega) ib
      obtain ⟨d, hd, cp⟩ := finish4 v' (by omega) ic
      exact ⟨d, t, Walk.trans hc hd, cp, res⟩
  obtain ⟨d, t, hd, cp, res⟩ := body
  obtain ⟨u, hu, ret, ext, out⟩ := restore4 v' cp
  exact ⟨u, ha (hb (hd hu)), ret, ext, output v'.inverse res out⟩

theorem constant_time4 : GraphCT Pre4 Pub := by
  intro s s' t t' u u' v v' pub run run'
  obtain ⟨_, h, _⟩ := correct4 s v
  obtain ⟨_, h', _⟩ := correct4 s' v'
  exact (run_det run h).1.trans ((congrArg trace4 pub).trans (run_det h' run').1)

/-- Four limbs, read-only operands aliased, modulus 2^64 - 1, inverse word 1. -/
def witness4 : S where
  vg := { gpr := fun r => if r = .x0 then 0 else if r = .x4 then 256 else if r = .x5 then 4 else 128
          sp := 4096
          mem := fun x => if x = 256 then 1 else if 128 ≤ x ∧ x < 136 then 255 else 0
          rd := [⟨128,32⟩, ⟨256,8⟩]
          wr := [⟨0,32⟩, ⟨3904,192⟩] }
  x29 := 0

theorem pre_witness4 : Pre4 witness4 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, by decide +kernel⟩
  all_goals try constructor
  all_goals
    intro x hx hy
    simp [Region.Contains, Args.region4, Args.low, Args.dst, arr, args, witness4] at hx hy
    bv_omega

/-- `__bn_mul4x_mont` terminates, returns the Montgomery product and has a
trace fixed by its public arguments. -/
theorem bn_mul4x_mont_correct :
    (∀ s, Pre4 s → ∃ t u, Run (some .start) s t u ∧ Post4 s u) ∧ GraphCT Pre4 Pub ∧ ∃ s, Pre4 s :=
  ⟨fun s h => let ⟨u, e, p⟩ := correct4 s h; ⟨_, u, e, p⟩, constant_time4, _, pre_witness4⟩

end rind.aarch64.bn

/-- info: 'rind.aarch64.bn.bn_mul4x_mont_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.bn.bn_mul4x_mont_correct
