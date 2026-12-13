module
public import Rind.X86_64.Sha2Group
public import Rind.X86_64.Sha2Trace
@[expose] public section

/-! # The three passes of the SIMD loop and its final sixteen scalar rounds -/

open VG VG.X86_64 Rind.X86_64.Sha2 rind.x86_64.asm rind.spec

namespace rind.x86_64.sha2asm

def keyPtr (base : Addr) (i : Nat) := base + BitVec.ofNat 64 (128*i)

def keyAddr (base : Addr) (i j : Nat) := keyPtr base (i+1) + BitVec.ofNat 64 (32*j)

def testAddr (base : Addr) (i : Nat) := keyPtr base (i+1) + 131

/-- The three 128-byte groups after the head, and the sentinel in the byte-swap mask. -/
structure Table (base : Addr) (s : S) : Prop where
  region : ⟨base, 608⟩ ∈ s.vg.rd
  disjoint : Region.Disjoint ⟨base, 608⟩ (ringRegion (s.vg.gpr .rsp))
  aligned : ∀ i : Fin 3, ∀ j : Fin 4, (keyAddr base i j).toNat % 16 = 0
  words : ∀ i : Fin 3, ∀ j : Fin 4,
    s.vg.mem.readW (keyAddr base i j) 128 = pack k256 (16*i.val+4*j.val+16)
  byte : ∀ i : Fin 3, s.vg.mem (testAddr base i) = (k256 (32+16*i.val)).extractLsb' 24 8

theorem key_in (base : Addr) (i : Fin 3) (j : Fin 4) :
    Region.Contains ⟨base, 608⟩ (keyAddr base i j) 16 := by
  simp only [Region.Contains, keyAddr, keyPtr, BitVec.add_assoc, ← BitVec.ofNat_add,
    Mem.sub_ofNat_toNat _ (show 128*(i.val+1)+32*j.val < 2^64 by omega)]
  omega

theorem test_in (base : Addr) (i : Fin 3) :
    Region.Contains ⟨base, 608⟩ (testAddr base i) 1 := by
  change ((base + BitVec.ofNat 64 (128*(i.val+1)) + BitVec.ofNat 64 131 - base).toNat + 1 ≤ 608)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Mem.sub_ofNat_toNat _ (by omega)]
  omega

theorem Table.keep {base : Addr} {s u : S} (h : Table base s) (hc : context u = context s)
    (hf : VG.Frame [ringRegion (s.vg.gpr .rsp)] s.vg.mem u.vg.mem) : Table base u := by
  simp only [context, Prod.mk.injEq] at hc
  obtain ⟨sp, _, rd, _⟩ := hc
  refine ⟨rd.symm ▸ h.region, by rw [sp]; exact h.disjoint, h.aligned, ?_, ?_⟩
  · intro i j
    rw [hf.readW (key_in base i j) (by simpa using h.disjoint) (by decide)]
    exact h.words i j
  · intro i
    rw [hf _ (by simpa using h.disjoint _ (test_in base i))]
    exact h.byte i

theorem groups_run (p : Path) (hp : p = .avx ∨ p = .ssse3)
    {M H : Words} (hm : M.length = 16) (i : Fin 3) {base : Addr} {s : S}
    (h : Pass p (sha256.schedule M) H (16*i.val) 0 s) (hs : Stack s) (hk : Table base s)
    (hb : s.vg.gpr .rbp = keyPtr base (i.val+1)) (n : Nat) (hn : n ≤ 4) :
    ∃ u, Runs ((List.range n).flatMap (vectorGroup p)) s u ∧
      Pass p (sha256.schedule M) H (16*i.val) n u ∧
      context u = context s ∧ u.vg.gpr .rbp = keyPtr base (i.val+1) ∧
      VG.Frame [ringRegion (s.vg.gpr .rsp)] s.vg.mem u.vg.mem := by
  induction n with
  | zero => exact ⟨s, runs_nil.mpr rfl, h, rfl, hb, VG.Frame.refl _ _⟩
  | succ n ih =>
    obtain ⟨u, hu, pass, ctx, bp, frame⟩ := ih (by omega)
    let j : Fin 4 := ⟨n, by omega⟩
    have tab := hk.keep ctx frame
    have addr : u.vg.ea (m .rbp (32*n)) = keyAddr base i j := by
      simp only [State.ea, m, bp, BitVec.ofInt_natCast]; rfl
    have rd : InRegions (u.vg.rd ++ u.vg.wr) (keyAddr base i j) 16 :=
      ⟨_, List.mem_append_left _ tab.region, key_in base i j⟩
    obtain ⟨v, hv, next, hc, hbp, hf⟩ := vectorGroup_run p hp hm (by omega) j pass (hs.of_context ctx)
      (by rw [addr]; simp only [State.load128, rd, ↓reduceIte, tab.words i j])
      (by rw [addr]; exact tab.aligned i j)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [show u.vg.gpr .rsp = s.vg.gpr .rsp from congrArg Prod.fst ctx] at hf
    exact ⟨v, hu.append hv, next, hc.trans ctx, hbp.trans bp, frame.trans hf⟩

theorem Pass.advance {p : Path} {W H : Words} {t : Nat} {s : S} (h : Pass p W H t 4 s) :
    Pass p W H (t+16) 0 s := by
  refine ⟨⟨h.live.work, h.live.e, h.live.xor⟩, ?_, ?_, h.masks⟩
  · intro d hd
    have e : msg (0+d) = msg (4+d) := by interval_cases d <;> rfl
    rw [e]; exact h.quads d hd
  · intro k hk
    rw [h.ring k hk, ite_eq_left hk, ite_eq_right (Nat.not_lt_zero k), Nat.add_zero, Nat.add_right_comm]
    rfl


theorem pass_run (p : Path) (hp : p = .avx ∨ p = .ssse3)
    {M H : Words} (hm : M.length = 16) (i : Fin 3) {base : Addr} {s : S}
    (h : Pass p (sha256.schedule M) H (16*i.val) 0 s) (hs : Stack s) (hk : Table base s)
    (hb : s.vg.gpr .rbp = keyPtr base i) :
    ∃ u, Runs (vectorBody p) s u ∧
      Pass p (sha256.schedule M) H (16*(i.val+1)) 0 u ∧
      context u = context s ∧ u.vg.gpr .rbp = keyPtr base (i.val+1) ∧
      VG.Frame [ringRegion (s.vg.gpr .rsp)] s.vg.mem u.vg.mem ∧
      I.eval (.vg .ne) u = some (decide (i.val+1 < 3)) := by
  have inc : ∃ a, Runs [.vg (.alu .sub .rbp (.imm (-128)))] s a ∧
      Pass p (sha256.schedule M) H (16*i.val) 0 a ∧ context a = context s ∧
      a.vg.mem = s.vg.mem ∧ a.vg.gpr .rbp = keyPtr base (i.val+1) := by
    apply runs_of_eq
    · rw [execBlock_acc, execAcc_cons]; rfl
    · refine ⟨⟨⟨h.live.work, h.live.e, h.live.xor⟩, h.quads, h.ring, h.masks⟩, rfl, rfl, ?_⟩
      change s.vg.gpr .rbp - ((-128 : BitVec 32).signExtend 64) = _
      rw [hb, keyPtr, keyPtr, Nat.mul_succ, BitVec.ofNat_add]
      rw [← BitVec.add_assoc, BitVec.sub_eq_add_neg]; rfl
  obtain ⟨a, ha, hpass, ca, ma, ba⟩ := inc
  have ta := hk.keep ca (by rw [ma]; exact VG.Frame.refl _ _)
  obtain ⟨b, hrun, hnext, cb, bb, fb⟩ := groups_run p hp hm i hpass (hs.of_context ca) ta ba 4 le_rfl
  have tb := ta.keep cb fb
  have addr : b.vg.ea (m .rbp 131) = testAddr base i := by
    simp only [State.ea, m, bb]; rfl
  have rd : InRegions (b.vg.rd ++ b.vg.wr) (testAddr base i) 1 :=
    ⟨_, List.mem_append_left _ tb.region, test_in base i⟩
  let byte := (k256 (32+16*i.val)).extractLsb' 24 8
  let u : S := { b with vg := arithFlags b.vg byte false false }
  have test : Runs [.cmpByteZero (m .rbp 131)] b u := by
    rw [runs_cons]
    refine ⟨u, ?_, runs_nil.mpr rfl⟩
    simp only [Rind.X86_64.exec, addr, State.load8, rd, ↓reduceIte, tb.byte, Option.map_some]; rfl
  rw [show a.vg.gpr .rsp = s.vg.gpr .rsp from congrArg Prod.fst ca, ma] at fb
  have next := hnext.advance
  rw [Nat.mul_succ]
  refine ⟨u, (ha.append hrun).append test, ⟨⟨next.live.work, next.live.e, next.live.xor⟩,
    next.quads, next.ring, next.masks⟩, cb.trans ca, bb, fb, ?_⟩
  exact congrArg some (more256 i)

/-- A terminating inner loop, indexed by its public number of back edges. -/
inductive Passes (body : List Ins) : Nat → S → List Leak → S → Prop where
  | last {s u t} : execBlock I body s = some (u,t) → I.eval (.vg .ne) u = some false →
      Passes body 0 s (t ++ [.branch false]) u
  | more {n s a u t ts} : execBlock I body s = some (a,t) → I.eval (.vg .ne) a = some true →
      Passes body n a ts u → Passes body (n+1) s (t ++ .branch true :: ts) u

theorem Passes.exec {body : List Ins} {n s t u} (h : Passes body n s t u) :
    Exec I (.loop (.block body) (.vg .ne)) s t u := by
  induction h with
  | last he hc => exact .loopExit (.block he) hc
  | more he hc _ ih => exact .loopNext (.block he) hc ih

theorem Passes.trace {p : Path} {body : List Ins} {n s t u s' t' u'}
    (h : Passes body n s t u) (h' : Passes body n s' t' u')
    (ha : taint.Agree [p.name] pointers s s') (hp : Preserves p body pointers pointers) :
    t = t' ∧ taint.Agree [p.name] pointers u u' := by
  induction h generalizing s' t' u' with
  | last he _ =>
    cases h' with
    | last he' _ =>
      obtain ⟨rfl, hb⟩ := hp ha he he'
      exact ⟨rfl, hb⟩
  | more he _ _ ih =>
    cases h' with
    | more he' _ ht =>
      obtain ⟨rfl, hb⟩ := hp ha he he'
      obtain ⟨rfl, hc⟩ := ih ht hb
      exact ⟨rfl, hc⟩

theorem vector_loop (p : Path) (hp : p = .avx ∨ p = .ssse3)
    {M H : Words} (hm : M.length = 16) {base : Addr} {s : S}
    (h : Pass p (sha256.schedule M) H 0 0 s) (hs : Stack s) (hk : Table base s)
    (hb : s.vg.gpr .rbp = base) :
    ∃ u t, Passes (vectorBody p) 2 s t u ∧
      Pass p (sha256.schedule M) H 48 0 u ∧ context u = context s ∧
      VG.Frame [ringRegion (s.vg.gpr .rsp)] s.vg.mem u.vg.mem := by
  have b0 : s.vg.gpr .rbp = keyPtr base 0 := by simp [keyPtr, hb]
  obtain ⟨a, ⟨_, ea⟩, pa, ca, ba, fa, za⟩ := pass_run p hp hm 0 h hs hk b0
  obtain ⟨b, ⟨_, eb⟩, pb, cb, bb, fb, zb⟩ := pass_run p hp hm 1 pa (hs.of_context ca) (hk.keep ca fa) ba
  rw [show a.vg.gpr .rsp = s.vg.gpr .rsp from congrArg Prod.fst ca] at fb
  obtain ⟨c, ⟨_, ec⟩, pc, cc, _, fc, zc⟩ := pass_run p hp hm 2 pb (hs.of_context (cb.trans ca))
    (hk.keep (cb.trans ca) (fa.trans fb)) bb
  rw [show b.vg.gpr .rsp = s.vg.gpr .rsp from congrArg Prod.fst (cb.trans ca)] at fc
  exact ⟨c, _, .more ea za (.more eb zb (.last ec zc)), pc, cc.trans (cb.trans ca), (fa.trans fb).trans fc⟩

theorem drain_run (p : Path) (hp : p = .avx ∨ p = .ssse3) {W H : Words} {s : S}
    (h : Pass p W H 48 0 s) (hs : Stack s) :
    ∃ u, Runs ((List.range 16).flatMap (vectorRound p)) s u ∧
      vectorWorking u 0 = rounds W H 64 ∧ context u = context s ∧ u.vg.mem = s.vg.mem ∧ MaskRegs p u := by
  have read (d : Nat) (hd : d < 16) : s.vg.mem.readW (slot s 4 d) 32 = wk W (48+d) := by
    have e := read_lane _ _ _ _ _ (h.ring (d/4) (by omega)) (d%4) (by omega)
    simp only [ite_eq_right (Nat.not_lt_zero _), Nat.add_zero,
      show 4*(d/4)+d%4 = d by omega, show 48+4*(d/4)+d%4 = 48+d by omega] at e
    simpa only [slot, atWord, BitVec.ofInt_natCast, Nat.reduceDiv] using e
  obtain ⟨u, hu, hl, hc, hm, _, xmm⟩ := rounds_run p hp h.live 16 (by decide) (by decide)
    (by simpa using hs.read) (by simpa using read)
  simp only [Nat.mul_zero, Nat.zero_add] at hu
  exact ⟨u, hu, hl.work, hc, hm, by rw [MaskRegs, xmm]; exact h.masks⟩


def vectorRounds (p : Path) : Prog I :=
  .seq (.loop (.block (vectorBody p)) (.vg .ne)) (.block ((List.range 16).flatMap (vectorRound p)))

structure VectorStart (p : Path) (M H : Words) (s : S) : Prop where
  len : M.length = 16
  pass : Pass p (sha256.schedule M) H 0 0 s
  stack : Stack s
  table : Table (s.vg.gpr .rbp) s

/-- Nonfaulting execution from the initialized ring through all 64 rounds. -/
theorem vector_rounds (p : Path) (hp : p = .avx ∨ p = .ssse3) {M H : Words} {s : S}
    (h : VectorStart p M H s) :
    ∃ t u, Exec I (vectorRounds p) s t u ∧
      vectorWorking u 0 = rounds (sha256.schedule M) H 64 ∧ context u = context s ∧
      VG.Frame [ringRegion (s.vg.gpr .rsp)] s.vg.mem u.vg.mem ∧ MaskRegs p u := by
  obtain ⟨a, _, ha, pa, ca, fa⟩ := vector_loop p hp h.len h.pass h.stack h.table rfl
  obtain ⟨u, ⟨_, hu⟩, work, cu, mu, mask⟩ := drain_run p hp pa (h.stack.of_context ca)
  exact ⟨_, u, .seq ha.exec (.block hu), work, cu.trans ca, mu.symm ▸ fa, mask⟩

/-- Both back edges and the final exit are public, even for different input
blocks and different chaining values. -/
theorem vector_trace (p : Path) (hp : p = .avx ∨ p = .ssse3)
    {M H M' H' : Words} {s s' u u' : S} {t t' : List Leak}
    (h : VectorStart p M H s) (h' : VectorStart p M' H' s') (ha : taint.Agree [p.name] pointers s s')
    (he : Exec I (vectorRounds p) s t u) (he' : Exec I (vectorRounds p) s' t' u') :
    t = t' ∧ taint.Agree [p.name] pointers u u' := by
  obtain ⟨a, _, h₁, _, _, _⟩ := vector_loop p hp h.len h.pass h.stack h.table rfl
  obtain ⟨b, _, h₂, _, _, _⟩ := vector_loop p hp h'.len h'.pass h'.stack h'.table rfl
  have ht : Preserves p (vectorBody p) pointers pointers := by
    rcases hp with rfl | rfl <;> exact pass_trace _
  obtain ⟨eq, hab⟩ := h₁.trace h₂ ha ht
  cases he with
  | seq e d =>
    cases he' with
    | seq e' d' =>
      obtain ⟨rfl, rfl⟩ := exec_det e h₁.exec
      obtain ⟨rfl, rfl⟩ := exec_det e' h₂.exec
      cases d with
      | block hd =>
        cases d' with
        | block hd' =>
          obtain ⟨ed, hu⟩ := drain_trace p hp.symm hab hd hd'
          exact ⟨by rw [eq, ed], hu⟩

end rind.x86_64.sha2asm
