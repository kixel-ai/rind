module
public import Rind.Aarch64.MixStep
@[expose] public section

/-! P-384 saves four register pairs above the six temporary field elements.
The core changes only those six elements and the output. -/

open VG VG.AArch64 Rind.AArch64.MixAdd rind.aarch64.asm
namespace rind.aarch64.mix

def pair (s : S) (x y : Reg) : Pair := (s.vg.gpr x, s.vg.gpr y)
def savedAt (p : Addr) (j : Nat) := p - BitVec.ofNat 64 (16 * j)

def saveMem (s : S) : Mem :=
  let at_ := savedAt s.vg.sp
  let m := put s.vg.mem (at_ 1) (pair s .x19 .x20)
  let m := put m (at_ 2) (pair s .x21 .x22)
  let m := put m (at_ 3) (pair s .x23 .x24)
  put m (at_ 4) (pair s .x25 .x26)

def staged (c : Curve) (s : S) : S :=
  { s with vg := { s.vg with sp := (args c s).stack, mem := match c with
    | .p256 => s.vg.mem
    | .p384 => saveMem s } }

def start (c : Curve) (s : S) : S :=
  let g := (staged c s).vg
  { s with vg := ((g.write .x c.dst (g.gpr .x0)).write .x c.jac (g.gpr .x1)).write .x c.aff (g.gpr .x2) }

def savedEvents (p : Addr) (j : Nat) : List Leak :=
  [.addr (savedAt p j), .addr (savedAt p j + 8)]

def enterEvents (c : Curve) (p : Addr) : List Leak :=
  match c with
  | .p256 => []
  | .p384 => [1,2,3,4].flatMap (savedEvents p)

def exitEvents (c : Curve) (p : Addr) : List Leak :=
  match c with
  | .p256 => []
  | .p384 => [4,3,2,1].flatMap (savedEvents p)

variable {s u : S} {c : Curve}

theorem ready (h : Pre c s) : Ready c (args c s) (start c s) := by
  have al := h.aligned
  refine ⟨⟨h.rd, h.wr, h.sep⟩, rfl, ?_, ?_⟩
  · change (s.vg.sp - BitVec.ofNat 64 (size c)).toNat % 16 = 0
    cases c <;> simp [size, BitVec.toNat_sub] <;> omega
  · intro k hk
    cases c <;> cases k <;> first | contradiction | rfl

theorem saved_in {p x : Addr} {j : Nat} (hj : 1 ≤ j) (hj' : j ≤ 4)
    (h : (cell (savedAt p j)).Contains x 1) :
    288 ≤ (x - (p - 352)).toNat ∧ (x - (p - 352)).toNat < 352 := by
  simp only [cell, Region.Contains, savedAt] at h
  bv_omega

theorem saved_disjoint (p : Addr) {i j : Nat} (hi : i < j) (hj : j ≤ 4) :
    (cell (savedAt p i)).Disjoint (cell (savedAt p j)) := by
  intro b h h'
  simp only [cell, Region.Contains, savedAt] at h h'
  bv_omega

theorem start_mem (c : Curve) (s : S) (x : Addr) (h : ¬ (region c (args c s) .tmp).Contains x 1) :
    (start c s).vg.mem x = s.vg.mem x := by
  cases c
  · rfl
  · change saveMem s x = _
    have away (j : Nat) (hj : 1 ≤ j) (hj' : j ≤ 4) : ¬ (cell (savedAt s.vg.sp j)).Contains x 1 := by
      intro hx
      apply h
      exact (saved_in hj hj' hx).2
    unfold saveMem
    rw [put_other _ _ _ _ (away 4 (by decide) (by decide)), put_other _ _ _ _ (away 3 (by decide) (by decide)),
      put_other _ _ _ _ (away 2 (by decide) (by decide)), put_other _ _ _ _ (away 1 (by decide) (by decide))]

theorem saved_after (h : Pre .p384 s)
    (hm : Changed .p384 (args .p384 s) (start .p384 s).vg.mem u.vg.mem)
    (j : Nat) (hj : 1 ≤ j) (hj' : j ≤ 4) :
    get u.vg.mem (savedAt s.vg.sp j) = get (saveMem s) (savedAt s.vg.sp j) := by
  apply get_eq
  intro b hb
  have hh := saved_in hj hj' hb
  apply hm
  · exact fun ho => h.sep .out (by decide) b ho hh.2
  · change ¬ ((b - (s.vg.sp - 352)).toNat + 1 ≤ 288)
    omega

theorem saved_values (h : Pre .p384 s)
    (hm : Changed .p384 (args .p384 s) (start .p384 s).vg.mem u.vg.mem) :
    get u.vg.mem (savedAt s.vg.sp 1) = pair s .x19 .x20 ∧
    get u.vg.mem (savedAt s.vg.sp 2) = pair s .x21 .x22 ∧
    get u.vg.mem (savedAt s.vg.sp 3) = pair s .x23 .x24 ∧
    get u.vg.mem (savedAt s.vg.sp 4) = pair s .x25 .x26 := by
  rw [saved_after h hm 1 (by decide) (by decide), saved_after h hm 2 (by decide) (by decide),
    saved_after h hm 3 (by decide) (by decide), saved_after h hm 4 (by decide) (by decide)]
  unfold saveMem
  simp only [get_put, get_other _ _ _ _ (saved_disjoint s.vg.sp (i := 1) (j := 2) (by decide) (by decide)),
    get_other _ _ _ _ (saved_disjoint s.vg.sp (i := 1) (j := 3) (by decide) (by decide)),
    get_other _ _ _ _ (saved_disjoint s.vg.sp (i := 1) (j := 4) (by decide) (by decide)),
    get_other _ _ _ _ (saved_disjoint s.vg.sp (i := 2) (j := 3) (by decide) (by decide)),
    get_other _ _ _ _ (saved_disjoint s.vg.sp (i := 2) (j := 4) (by decide) (by decide)),
    get_other _ _ _ _ (saved_disjoint s.vg.sp (i := 3) (j := 4) (by decide) (by decide)), and_self]

theorem saved_perm {p : Addr} {rs : List Region} (hr : (⟨p - 352, 352⟩ : Region) ∈ rs)
    (j : Nat) (hj : 1 ≤ j) (hj' : j ≤ 4) :
    InRegions rs (savedAt p j) 8 ∧ InRegions rs (savedAt p j + 8) 8 := by
  constructor <;> refine ⟨_, hr, ?_⟩ <;> simp only [Region.Contains, savedAt] <;> bv_omega

theorem saved_align {p : Addr} (hp : p.toNat % 16 = 0) (j : Nat) : (savedAt p j).toNat % 16 = 0 := by
  simp only [savedAt, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

def pushed (s : S) (x y : Reg) (p : Addr) : S :=
  { s with vg := { s.vg with sp := p, mem := put s.vg.mem p (pair s x y) } }

theorem push {p : Addr} (hp : p.toNat % 16 = 0) (x y : Reg) (j : Nat) (hj : j < 4)
    (h : s.vg.sp = savedAt p j) (hr : (⟨p - 352, 352⟩ : Region) ∈ s.vg.wr)
    {is : List Ins} {tr : List Leak}
    (tail : execBlock I is (pushed s x y (savedAt p (j+1))) = some (u, tr)) :
    execBlock I (.savePair x y :: is) s = some (u, savedEvents p (j+1) ++ tr) := by
  obtain ⟨hx, hy⟩ := saved_perm hr (j+1) (by omega) hj
  have he : s.vg.sp - 16 = savedAt p (j+1) := by rw [h]; unfold savedAt; bv_omega
  have ha : s.vg.sp.toNat % 16 = 0 := h ▸ saved_align hp j
  have run : Rind.AArch64.exec (.savePair x y) s = some (pushed s x y (savedAt p (j+1))) := by
    simp only [Rind.AArch64.exec, ha, ↓reduceIte, he, State.store, hx, hy, Option.bind_some,
      Option.map_some, pushed, put, pair]
  simp only [execBlock, I, run, tail, Option.map_some, Rind.AArch64.addrs, he, savedEvents, List.map_cons,
    List.map_nil]

theorem pop {p : Addr} (hp : p.toNat % 16 = 0) (x y : Reg) (hne : x ≠ y) (j : Nat) (hj : j < 4)
    (h : s.vg.sp = savedAt p (j+1)) (hr : (⟨p - 352, 352⟩ : Region) ∈ s.vg.wr)
    {v : Pair} (hv : get s.vg.mem (savedAt p (j+1)) = v)
    {is : List Ins} {tr : List Leak}
    (tail : execBlock I is (atSp (loadPair s x y v) (savedAt p j)) = some (u, tr)) :
    execBlock I (.restorePair x y :: is) s = some (u, savedEvents p (j+1) ++ tr) := by
  obtain ⟨hx, hy⟩ := saved_perm (List.mem_append_right s.vg.rd hr) (j+1) (by omega) hj
  have he : savedAt p (j+1) + 16 = savedAt p j := by unfold savedAt; bv_omega
  have ha := saved_align hp (j+1)
  have run : Rind.AArch64.exec (.restorePair x y) s = some (atSp (loadPair s x y v) (savedAt p j)) := by
    rw [← hv]
    simp only [Rind.AArch64.exec, h, ha, Ne, show ¬ x = y from hne, not_false_eq_true, and_self,
      ↓reduceIte, State.load, hx, hy, Option.bind_some, Option.map_some, he, atSp, loadPair, get]
  simp only [execBlock, I, run, tail, Option.map_some, Rind.AArch64.addrs, h, savedEvents, List.map_cons,
    List.map_nil]

theorem enter (h : Pre c s) :
    execBlock I (save c ++ pointers c) s = some (start c s, enterEvents c s.vg.sp) := by
  rw [← List.append_nil (enterEvents c s.vg.sp)]
  apply execBlock_append_of (s₁ := staged c s) (t₂ := [])
  · cases c
    · rfl
    · have hr : (⟨s.vg.sp - 352, 352⟩ : Region) ∈ s.vg.wr := by
        rw [h.wr]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
      apply push h.aligned .x19 .x20 0 (by decide) (by simp [savedAt]) hr
      refine push h.aligned .x21 .x22 1 (by decide) ?_ ?_ ?_
      · rfl
      · exact hr
      refine push h.aligned .x23 .x24 2 (by decide) ?_ ?_ ?_
      · rfl
      · exact hr
      refine push h.aligned .x25 .x26 3 (by decide) ?_ ?_ ?_
      · rfl
      · exact hr
      have e : savedAt s.vg.sp 4 - 288 = s.vg.sp - 352 := by unfold savedAt; bv_omega
      simp only [execBlock, I, Rind.AArch64.exec, Rind.AArch64.addrs, pushed, staged, args, size,
        saveMem, pair, Option.map_some, List.map_nil, List.nil_append]
      rw [show savedAt s.vg.sp (3+1) - BitVec.ofNat 64 (288 : Fin 4096).val = s.vg.sp - BitVec.ofNat 64 352 from e]
      rfl
  · cases c <;> rfl

def restored (s u : S) : S :=
  let v := loadPair u .x25 .x26 (pair s .x25 .x26)
  let v := loadPair v .x23 .x24 (pair s .x23 .x24)
  let v := loadPair v .x21 .x22 (pair s .x21 .x22)
  atSp (loadPair v .x19 .x20 (pair s .x19 .x20)) s.vg.sp

def finish (c : Curve) (s u : S) : S :=
  match c with | .p256 => atSp u s.vg.sp | .p384 => restored s u

theorem leave (h : Pre c s) (f : Frame (start c s) u [] (temps c))
    (hm : Changed c (args c s) (start c s).vg.mem u.vg.mem) :
    execBlock I (restore c) u = some (finish c s u, exitEvents c s.vg.sp) := by
  have sp := ((ready h).frame f).sp
  cases c
  · change u.vg.sp = s.vg.sp - 192 at sp
    have e : u.vg.sp + BitVec.ofNat 64 (192 : Fin 4096).val = s.vg.sp := by rw [sp]; bv_omega
    simp only [restore, execBlock, I, Rind.AArch64.exec, e, Rind.AArch64.addrs, finish, atSp,
      exitEvents, Option.map_some, List.map_nil, List.nil_append]
  · change u.vg.sp = s.vg.sp - 352 at sp
    have hr : (⟨s.vg.sp - 352, 352⟩ : Region) ∈ u.vg.wr := by
      rw [((ready h).frame f).wr]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
    obtain ⟨h1,h2,h3,h4⟩ := saved_values h hm
    have e : u.vg.sp + BitVec.ofNat 64 (288 : Fin 4096).val = savedAt s.vg.sp 4 := by
      rw [sp]; unfold savedAt; bv_omega
    suffices execBlock I [.restorePair .x25 .x26, .restorePair .x23 .x24, .restorePair .x21 .x22,
        .restorePair .x19 .x20] (atSp u (savedAt s.vg.sp 4)) =
        some (finish .p384 s u, exitEvents .p384 s.vg.sp) by
      rw [restore, execBlock]
      change Option.map _ (execBlock I _ (atSp u (u.vg.sp + BitVec.ofNat 64 (288 : Fin 4096).val))) = _
      rw [e, this]; rfl
    refine pop (v := pair s .x25 .x26) h.aligned .x25 .x26 (by decide) 3 (by decide) ?_ ?_ ?_ ?_
    · rfl
    · exact hr
    · exact h4
    refine pop (v := pair s .x23 .x24) h.aligned .x23 .x24 (by decide) 2 (by decide) ?_ ?_ ?_ ?_
    · rfl
    · exact hr
    · exact h3
    refine pop (v := pair s .x21 .x22) h.aligned .x21 .x22 (by decide) 1 (by decide) ?_ ?_ ?_ ?_
    · rfl
    · exact hr
    · exact h2
    refine pop (v := pair s .x19 .x20) h.aligned .x19 .x20 (by decide) 0 (by decide) ?_ ?_ ?_ ?_
    · rfl
    · exact hr
    · exact h1
    rw [show savedAt s.vg.sp 0 = s.vg.sp by simp [savedAt]]
    rfl

theorem finish_frame (f : Frame (start c s) u [] (temps c)) :
    Frame s (finish c s u) [] volatileRegs := by
  refine ⟨?_, fun r hr => ?_, ?_, ?_, ?_⟩
  · intro r hr
    cases c <;> cases r <;> simp [volatileRegs] at hr
    all_goals simp [finish, restored, atSp, loadPair, pair]
    all_goals exact f.gpr _ (by decide)
  · cases c <;> exact f.v r hr
  · cases c <;> rfl
  · cases c <;> exact f.others
  · cases c <;> exact f.x29

end rind.aarch64.mix
