module
public import Rind.Aarch64.Sha256Scalar
@[expose] public section

/-! Loading the first sixteen words overlaps hashing them. Track each
word in memory, in a register before or after REV, or in a spill slot. -/

open VG VG.AArch64 Rind.AArch64.Sha256Scalar rind.aarch64.asm rind.spec

namespace rind.aarch64.sha256Scalar

set_option maxRecDepth 8000

private theorem sigma1 (x : W) :
    x.rotateRight 6 ^^^ (x ^^^ x.rotateRight 14).rotateRight 11 = s2n.hashSigma1 x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [s2n.hashSigma1, BitVec.getLsbD_rotateRight, BitVec.getLsbD_xor]
  interval_cases i <;> simp

private theorem sigma0 (x : W) :
    x.rotateRight 2 ^^^ (x ^^^ x.rotateRight 9).rotateRight 13 = s2n.hashSigma0 x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [s2n.hashSigma0, BitVec.getLsbD_rotateRight, BitVec.getLsbD_xor]
  interval_cases i <;> simp

/-- The addition of Σ₀ to the new a straddles a load. -/
def pending (s : S) (r : Reg → Reg) : List W :=
  [word s (r .x27) + word s (r .x17), word s (r .x20), word s (r .x21), word s (r .x22),
   word s (r .x23), word s (r .x24), word s (r .x25), word s (r .x26)]

set_option maxHeartbeats 2000000 in
theorem mix_correct (s : S) (r : Reg → Reg) (hr : Function.Injective r)
    (t : Reg) (ht : t = .x3 ∨ t = .x8)
    (hp : word s (r .x28) = word s (r .x21) ^^^ word s (r .x22))
    (hl : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr (r .x30)) 4) :
    ∃ u, execBlock I (mix r t) s = some (u, [.addr (s.vg.gpr (r .x30))]) ∧
      pending u r = s2n.round (digest s r) (word s (r .x19)) (word s (r .x0)) ∧
      word u (r .x19) = word u (r .x20) ^^^ word u (r .x21) ∧
      word u (r .x28) = s.vg.mem.read (s.vg.gpr (r .x30)) 4 ∧
      u.vg.gpr (r .x30) = s.vg.gpr (r .x30) + 4 ∧ u.vg.mem = s.vg.mem ∧
      Frame s u [] [r .x16, r .x17, r .x19, r .x28, r .x30, r .x23, r .x27, r t] := by
  unfold word at hp
  rcases ht with rfl | rfl
  all_goals
    apply ex_of_eq
    · rw [execBlock_acc, mix]
      a64_run [add, Rind.AArch64.Sha256Scalar.xor, rot, eorRot, VG.AArch64.State.read,
        hr.eq_iff, narrow, hp]
      rfl
    · rfl
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [pending, digest, word, s2n.round, List.getElem!_cons_zero, List.getElem!_cons_succ,
          gpr_write, gpr_write_w, hr.eq_iff, reduceCtorEq, ↓reduceIte, narrow, choice, majority,
          sigma0, sigma1, List.cons.injEq, and_true, true_and]
        constructor <;> ac_rfl
      · simp only [word, gpr_write, gpr_write_w, hr.eq_iff, reduceCtorEq, ↓reduceIte, narrow]
      · simp only [word, gpr_write, gpr_write_w, hr.eq_iff, reduceCtorEq, ↓reduceIte, narrow]
      · simp only [gpr_write, ↓reduceIte]
      · a64_out

/-- Number of words loaded before round i. -/
def count (i : Nat) := min 16 (i + i%2 + 2)

/-- The next pair is still little endian. Offsets 3 through 7 each
spend three rounds on the stack, because their registers become scratch. -/
def fetch (s : S) (sp : Addr) (src : Nat → W) (i j : Nat) : W :=
  if count i ≤ j then rev32 (src j)
  else if i < j then rev32 (word s (msg j))
  else if 3 ≤ j ∧ j + 8 ≤ i ∧ i < j + 11 then s.vg.mem.read (slot sp j) 4
  else word s (msg j)

def snapshot (s : S) (sp : Addr) (src : Nat → W) (i : Nat) : List W :=
  (List.range 16).map (fetch s sp src i)

structure Input (s : S) (sp inp : Addr) (src : Nat → W) (i : Nat) : Prop where
  rd : InRegions (s.vg.rd ++ s.vg.wr) inp 64
  sep : Mem.Sep inp 64 sp 16
  mem : ∀ j < 16, s.vg.mem.read (ptr inp j) 4 = src j
  next : i ≤ 12 → s.vg.gpr .x1 = ptr inp (count i)

private theorem Input.keep {s u : S} {sp inp : Addr} {src : Nat → W} {i j : Nat}
    (a : Input s sp inp src i) (p : Preserved s u sp)
    (n : j ≤ 12 → u.vg.gpr .x1 = ptr inp (count j)) : Input u sp inp src j := by
  have hr : u.vg.rd = s.vg.rd := congrArg (fun t => t.2.1) p.rest
  have hw : u.vg.wr = s.vg.wr := congrArg (fun t => t.2.2.1) p.rest
  refine ⟨by rw [hr, hw]; exact a.rd, a.sep, ?_, n⟩
  intro k hk
  rw [← a.mem k hk]
  apply Mem.read_congr
  intro b hb
  apply p.mem
  apply a.sep
  have h : ((ptr inp k + BitVec.ofNat 64 b) - ptr inp k).toNat < 4 := by
    rw [Mem.sub_ofNat_toNat _ (by omega)]; exact hb
  have := mem_sub h
  omega

private theorem tmp_not_input (i : Nat) (hi : i < 15) (hi' : i ≤ 12) :
    Reg.x1 ∉ [alloc i .x16, alloc i .x17, alloc i .x19, alloc i .x28, alloc i .x30,
      alloc i .x23, alloc i .x27, alloc i (if i < 11 then .x3 else .x8)] := by
  interval_cases i <;> decide

private theorem fetch_current (s : S) (sp : Addr) (src : Nat → W) (i : Nat) (hi : i < 15) :
    (snapshot s sp src i)[i]! = word s (alloc i .x0) := by
  simp [snapshot, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show i < (List.range 16).length by simp; omega),
    fetch, count, show ¬ min 16 (i + i % 2 + 2) ≤ i by omega, show ¬ i + 8 ≤ i by omega]
  rfl

set_option maxHeartbeats 1500000 in
private theorem snapshot_mix {s u : S} {i : Nat} (hi : i < 15)
    (hm : u.vg.mem = s.vg.mem)
    (hf : Frame s u [] [alloc i .x16, alloc i .x17, alloc i .x19, alloc i .x28, alloc i .x30,
      alloc i .x23, alloc i .x27, alloc i (if i < 11 then .x3 else .x8)]) (sp : Addr) (src : Nat → W) :
    snapshot u sp src i = snapshot s sp src i := by
  unfold snapshot
  apply List.map_congr_left
  intro j hj
  replace hj := List.mem_range.mp hj
  unfold fetch
  have hreg (hc : ¬count i ≤ j) (hc' : i < j ∨ ¬(3 ≤ j ∧ j+8 ≤ i ∧ i < j+11)) :
      word u (msg j) = word s (msg j) := by
    unfold word
    apply congrArg (BitVec.setWidth 32)
    apply hf.gpr
    have htmp : j ≠ (i + (if i < 11 then 3 else 8)) % 16 := by
      unfold count at hc
      split <;> omega
    have ok : ∀ x y : Fin 16, x.val ≠ (y.val + (if y.val < 11 then 3 else 8)) % 16 →
        msg x.val ∉ [alloc y.val .x16, alloc y.val .x17, alloc y.val .x19, alloc y.val .x28,
          alloc y.val .x30, alloc y.val .x23, alloc y.val .x27,
          alloc y.val (if y.val < 11 then .x3 else .x8)] := by decide +kernel
    exact ok ⟨j, hj⟩ ⟨i, by omega⟩ htmp
  split
  · rfl
  next hc =>
    split
    next h => rw [hreg hc (.inl h)]
    split
    · rw [hm]
    next h => rw [hreg hc (.inr h)]

/-- Public memory accesses between mixing the state and completing the round. -/
def finishTrace (sp inp : Addr) (i : Nat) : List Leak :=
  (if i%2 = 0 ∧ i < 12 ∨ i = 12 then [.addr (ptr inp (i+2)), .addr (ptr inp (i+3))]
   else if i ≥ 13 then [.addr (slot sp (i+2))] else []) ++
  (if i ≥ 10 then [.addr (slot sp (i+1))] else [])

private theorem stack_sep (sp : Addr) (x : Addr) (hx : ¬(x - sp).toNat < 16) (i : Nat) (hi : i ≤ 12) :
    ¬(x - (sp + BitVec.ofNat 64 i)).toNat < 4 :=
  fun h => hx (lt_of_lt_of_le (mem_sub h) (by omega))

private theorem read_other (m : Mem) (sp : Addr) (i j : Nat) (x : W)
    (hi : i ≤ 12) (hj : j ≤ 12) (hne : i + 4 ≤ j ∨ j + 4 ≤ i) :
    (m.write (sp + BitVec.ofNat 64 i) 4 x).read (sp + BitVec.ofNat 64 j) 4 =
      m.read (sp + BitVec.ofNat 64 j) 4 := by
  apply Mem.read_write_sep _ (by decide)
  intro a ha hb
  bv_omega

private theorem ptr_pair (b : Addr) (i : Nat) : ptr b i + 8 = ptr b (i + 2) := by
  unfold ptr
  rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  rfl

private theorem range16 : List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] := rfl

set_option maxHeartbeats 5000000 in
private theorem finish_correct {s : S} {sp base inp : Addr} {src : Nat → W}
    {i : Nat} (hi : i < 15) (c : Context s sp base) (d : Input s sp inp src i) :
    ∃ u, execBlock I (finish i) s = some (u, finishTrace sp inp i) ∧
      snapshot u sp src (i+1) = snapshot s sp src i ∧
      digest u (alloc (i+1)) = pending s (alloc i) ∧
      word u (alloc (i+1) .x28) = word s (alloc i .x19) ∧
      word u (alloc (i+1) .x19) = word s (alloc i .x28) ∧
      word u (alloc (i+1) .x21) = word s (alloc i .x20) ∧
      word u (alloc (i+1) .x22) = word s (alloc i .x21) ∧
      u.vg.gpr .x30 = s.vg.gpr .x30 ∧ u.vg.sp = sp ∧
      (i+1 ≤ 12 → u.vg.gpr .x1 = ptr inp (count (i+1))) ∧ Preserved s u sp := by
  have rd0 (hi : i ≤ 12) : InRegions (s.vg.rd ++ s.vg.wr) (ptr inp (count i)) 4 :=
    InRegions.sub d.rd _ _ (by unfold count; omega)
  have rd1 (hi : i ≤ 12) : InRegions (s.vg.rd ++ s.vg.wr) (ptr inp (count i) + 4) 4 := by
    rw [ptr_next]; exact InRegions.sub d.rd _ _ (by unfold count; omega)
  have wr : InRegions s.vg.wr (slot sp (i+1)) 4 := InRegions.sub c.spill _ _ (by omega)
  have rd : InRegions (s.vg.rd ++ s.vg.wr) (slot sp (i+2)) 4 := by
    obtain ⟨r, hr, hc⟩ := InRegions.sub c.spill (4*((i+2)%4)) 4 (by omega)
    exact ⟨r, List.mem_append_right _ hr, hc⟩
  have next := d.next
  unfold slot at wr rd
  interval_cases i
  all_goals
    try specialize rd0 (by decide)
    try specialize rd1 (by decide)
    apply ex_of_eq
    · rw [execBlock_acc, finish]
      simp (config := { decide := true }) only [↓reduceIte, List.cons_append, List.nil_append,
        msg, state, List.getD, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      a64_run [add, Rind.AArch64.loadPairW, guard, pure, bind, Option.bind, next, VG.AArch64.State.read,
        Bool.true_eq, Bool.not_true, Bool.false_eq_true, not_false_eq_true, or_true, true_or, narrow,
        not_true_eq_false, false_or, show (0 : Fin 64).val = 0 by rfl,
        show ∀ j, ptr inp j + BitVec.ofNat 64 0 = ptr inp j from fun _ => BitVec.add_zero _, Rind.AArch64.FrameBase.addr,
        Rind.AArch64.FrameBase.aligned, c.stack, c.aligned,
        show (Rind.AArch64.FrameBase.sp == .fp) = false by decide, Bool.false_or, beq_self_eq_true,
        Size.bytes, BitVec.setWidth_eq]
      rfl
    · try rw [ptr_next]
      rfl
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      case refine_10 =>
        refine ⟨rfl, rfl, rfl, fun x hx => ?_⟩
        first | rfl | exact Mem.write_apply (stack_sep _ _ hx _ (by decide))
      all_goals
        simp (config := { decide := true, maxSteps := 500000 }) (disch := decide) only
          [snapshot, range16, List.map_cons, List.map_nil, fetch, slot, digest, pending, word,
           alloc, Reg.index, msg, state, kreg, count, List.getD, Nat.reduceAdd, Nat.reduceSub,
           Nat.reduceMul, Nat.reduceMod, min_def, List.getElem?_cons_zero, List.getElem?_cons_succ,
           Option.getD_some, gpr_write, gpr_write_w, sp_write, sp_setMem, gpr_setMem,
           mem_setMem, ↓reduceIte, narrow, ptr_next, ptr_pair,
           d.mem, next, c.stack, read_self, read_other, false_implies, true_implies]

/-- During rounds 0–14 the hash, K and b XOR c advance while
the block is progressively loaded and byte reversed. -/
structure Loading (s : S) (sp base inp : Addr) (src : Nat → W) (i : Nat) (m h : List W) : Prop where
  ctx : Context s sp base
  input : Input s sp inp src i
  snap : snapshot s sp src i = m
  hash : digest s (alloc i) = s2n.compressRounds m h i
  prev : word s (alloc i .x28) = word s (alloc i .x21) ^^^ word s (alloc i .x22)
  key : word s (alloc i .x19) = table[i]!
  addr : s.vg.gpr .x30 = ptr base (i + 1)

theorem early_correct {s : S} {sp base inp : Addr} {src : Nat → W} {i : Nat} {m h : List W}
    (hi : i < 15) (a : Loading s sp base inp src i m h) :
    ∃ u, execBlock I (early i) s =
        some (u, .addr (ptr base (i+1)) :: finishTrace sp inp i) ∧
      Loading u sp base inp src (i+1) m h ∧ Preserved s u sp := by
  have ha : s.vg.gpr (alloc i .x30) = ptr base (i+1) := a.addr
  obtain ⟨v, e, hd, hp, hk, hv, hm, hf⟩ := mix_correct s _ (alloc_injective i (by omega))
    (if i < 11 then .x3 else .x8) (by split <;> simp) a.prev
    (by rw [ha]; exact InRegions.sub a.ctx.constants _ _ (by omega))
  rw [ha] at e hk hv
  have keep : Preserved s v sp :=
    ⟨funext fun r => hf.v r (by simp), hf.x29, hf.others, fun x _ => congrFun hm x⟩
  have cv := a.ctx.keep keep (hf.sp.trans a.ctx.stack)
  have dv : Input v sp inp src i := a.input.keep keep fun h =>
    (hf.gpr _ (tmp_not_input i hi h)).trans (a.input.next h)
  obtain ⟨u, eu, snap, hu, prev, key, b, c, addr, stack, next, keep'⟩ := finish_correct hi cv dv
  refine ⟨u, execBlock_append_of e eu, ⟨cv.keep keep' stack, dv.keep keep' next,
    snap.trans ((snapshot_mix hi hm hf sp src).trans a.snap), ?_, ?_, ?_, ?_⟩, keep.trans keep'⟩
  · have w : word s (alloc i .x0) = s2n.msgSchedule m i := by
      rw [s2n.msgSchedule_lt _ (by omega), ← a.snap, fetch_current _ _ _ _ hi]
    rw [hu, hd, a.hash, a.key, table_eq i (by omega), w]
    rfl
  · rw [prev, hp, b, c]
  · exact key.trans (hk.trans (a.ctx.k _ (by omega)))
  · exact addr.trans (hv.trans (ptr_next _ _))

def loadTrace (sp base inp : Addr) (j : Nat) : List Leak :=
  (List.range j).flatMap fun i => .addr (ptr base (i+1)) :: finishTrace sp inp i

private theorem loading_correct {s : S} {sp base inp : Addr} {src : Nat → W} {m h : List W}
    (a : Loading s sp base inp src 0 m h) (j : Nat) (hj : j ≤ 15) :
    ∃ u, execBlock I ((List.range j).flatMap early) s = some (u, loadTrace sp base inp j) ∧
      Loading u sp base inp src j m h ∧ Preserved s u sp := by
  induction j with
  | zero => exact ⟨s, rfl, a, rfl, rfl, rfl, fun _ _ => rfl⟩
  | succ j ih =>
    obtain ⟨v, hv, av, pv⟩ := ih (by omega)
    obtain ⟨u, hu, au, pu⟩ := early_correct hj av
    refine ⟨u, ?_, au, pv.trans pu⟩
    simp only [loadTrace, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact execBlock_append_of hv hu

private theorem loaded {s : S} {sp base inp : Addr} {src : Nat → W} {m h : List W}
    (a : Loading s sp base inp src 15 m h) : Round s sp base 15 0 m h true := by
  refine ⟨a.ctx, ?_, a.hash, a.prev, a.key, a.addr⟩
  rw [← a.snap]
  constructor <;> rw [s2n.msgSchedule_lt _ (by decide)] <;> rfl

/-- The full sequence of 64 SHA-256 rounds, starting after the first
pair of input words and first constant have been loaded. -/
def rounds : Prog I := .seq (.block ((List.range 15).flatMap early ++ late 15)) inner

def roundsTrace (sp base inp : Addr) : List Leak :=
  (loadTrace sp base inp 15 ++ [.addr (ptr base 16)]) ++ trace sp base

theorem rounds_correct {s : S} {sp base inp : Addr} {src : Nat → W} {m h : List W}
    (a : Loading s sp base inp src 0 m h) :
    ∃ u, Exec I rounds s (roundsTrace sp base inp) u ∧
      digest u (alloc 0) = s2n.compressRounds m h 64 ∧
      u.vg.gpr .x30 = ptr base 65 ∧ u.vg.sp = sp ∧ Preserved s u sp := by
  obtain ⟨v, hv, av, pv⟩ := loading_correct a 15 le_rfl
  obtain ⟨w, hw, aw, pw⟩ := late_correct (by decide) (by decide) (loaded av)
  obtain ⟨u, hu, au, pu⟩ := inner_correct aw
  exact ⟨u, .seq (.block (execBlock_append_of hv hw)) hu, au.hash, au.addr, au.ctx.stack,
    pv.trans (pw.trans pu)⟩

theorem rounds_constant_time (sp base inp : Addr) :
    ConstantTime I (fun s => ∃ src m h, Loading s sp base inp src 0 m h) (fun _ _ => True) rounds := by
  rintro s v t t' u u' ⟨_, _, _, hs⟩ ⟨_, _, _, hv⟩ _ es ev
  obtain ⟨_, e, _⟩ := rounds_correct hs
  obtain ⟨_, e', _⟩ := rounds_correct hv
  exact (es.det e).1.trans (e'.det ev).1

end rind.aarch64.sha256Scalar

/-- info: 'rind.aarch64.sha256Scalar.rounds_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.sha256Scalar.rounds_correct

/-- info: 'rind.aarch64.sha256Scalar.rounds_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.sha256Scalar.rounds_constant_time
