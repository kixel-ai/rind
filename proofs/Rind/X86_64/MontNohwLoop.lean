module
public import Rind.X86_64.MontNohwAsm
@[expose] public section

/-! A single induction for both scalar passes. At entry to word j + 1,
words below j have been stored, and the carries into that word are live. -/

open VG VG.X86_64 Rind.X86_64.MontNohw rind.x86_64.asm rind.x86_64.mul4x
namespace rind.x86_64.montNohw

/-- The loop and its final stores. -/
def chain (initial : Bool) : Prog I :=
  .seq (midLoop (if initial then firstHead else innerHead) (if initial then firstEnter else innerEnter))
    (.block (if initial then firstEnd else outerEnd))

/-- The initial jump has no event. Each test contributes exactly one branch. -/
def chainTrace (initial : Bool) (ap np tp : Addr) (j : Nat) : Nat → List Leak
  | 0 => .addr (wa np (j + 1)) :: .branch false :: endTrace initial ap tp j
  | m + 1 => .addr (wa np (j + 1)) :: .branch true ::
      (storeTrace initial ap tp j ++ chainTrace initial ap np tp (j + 1) m)

/-- Rotate one taken back edge through the initial test, preserving the trace. -/
theorem rotate {h e last : List Ins} {s u v w : S} {te th rest : List Leak}
    (he : Exec I (.block e) s te u) (hc : I.eval (Rind.X86_64.Cond.vg .ne) u = some true)
    (hh : Exec I (.block h) u th v) (hr : Exec I (.seq (midLoop h e) (.block last)) v rest w) :
    Exec I (.seq (midLoop h e) (.block last)) s (te ++ .branch true :: (th ++ rest)) w := by
  cases hr with
  | seq mid tail =>
    cases mid with
    | seq enter test =>
      cases test with
      | iteT hgo loop =>
        simpa only [midLoop, List.append_assoc, List.cons_append] using
          (Exec.seq (Exec.seq he (Exec.iteT (el := .block []) hc
            (Exec.loopNext (Exec.seq hh enter) hgo loop))) tail)
      | iteF hstop empty =>
        cases empty with
        | block hb =>
          simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          simpa only [midLoop, List.append_assoc, List.cons_append, List.nil_append] using
            (Exec.seq (Exec.seq he (Exec.iteT (el := .block []) hc
              (Exec.loopExit (Exec.seq hh enter) hstop))) tail)

/-- The word step used in the two pass models. -/
def wordStep (initial : Bool) (a n t : Nat → Addr) (b q : Addr) (j : Nat) (c : C) : Addr × C :=
  let A := product initial (a (j + 1)) b c.1 (t (j + 1))
  let N := acc (mac (n (j + 1)) q c.2) A.1
  (N.1, A.2, N.2)

/-- The register and memory invariant just before the multiply. -/
structure Ready (s₀ s : S) (initial : Bool) (tp : Addr) (a t : Nat → Addr)
    (f : Nat → C → Addr × C) (c : C) (j : Nat) : Prop where
  frame : Frame s₀ s work
  r15 : s.vg.gpr .r15 = BitVec.ofNat 64 (j + 1)
  r11 : s.vg.gpr .r11 = (carries f c j).1
  r13 : s.vg.gpr .r13 = (carries f c j).2
  rax : s.vg.gpr .rax = a (j + 1)
  r10 : initial = false → s.vg.gpr .r10 = t (j + 1)
  agree : Agree s₀.vg.mem s.vg.mem tp j
  words : ∀ i < j, s.vg.mem.readW (wa tp i) 64 = stored f c i

theorem test_ne (i k : Nat) (hi : i ≤ k) (hk : k < 2 ^ 32) :
    (!(BitVec.ofNat 64 i - BitVec.ofNat 64 k == 0)) = decide (i < k) := by
  by_cases h : i = k
  · subst i; simp
  · have ne : BitVec.ofNat 64 i - BitVec.ofNat 64 k ≠ 0#64 := by
      intro he
      have hh := congrArg BitVec.toNat he
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at hh
      omega
    simp [ne, show i < k by omega]

set_option maxHeartbeats 2000000 in
theorem chain_ok (initial : Bool) (s₀ : S) (k i : Nat) (ap bp np n0p tp b q : Addr)
    (a n t : Nat → Addr) (c : C) (hi : i < k) (ar : Arrays s₀ k ap bp np n0p tp)
    (hrsi : s₀.vg.gpr .rsi = ap) (hrcx : s₀.vg.gpr .rcx = np) (hrsp : s₀.vg.gpr .rsp = tp)
    (hrbx : s₀.vg.gpr .rbx = b) (hrbp : s₀.vg.gpr .rbp = q)
    (hr9 : s₀.vg.gpr .r9 = BitVec.ofNat 64 k) (hr14 : s₀.vg.gpr .r14 = BitVec.ofNat 64 i)
    (hA : ∀ l < k, s₀.vg.mem.readW (wa ap l) 64 = a l) (hN : ∀ l < k, s₀.vg.mem.readW (wa np l) 64 = n l)
    (hT : initial = false → ∀ l ≤ k, s₀.vg.mem.readW (wa tp l) 64 = t l) :
    let f := wordStep initial a n t b q
    ∀ m j s, j + 2 + m = k → Ready s₀ s initial tp a t f c j →
    ∃ s', Exec I (chain initial) s (chainTrace initial ap np tp j m) s' ∧
      s'.vg.gpr .rax = a 0 ∧ s'.vg.gpr .r14 = BitVec.ofNat 64 (i + 1) ∧
      (∀ l ≤ k, s'.vg.mem.readW (wa tp l) 64 =
        if initial then passOut0 f c k l else passOut f c k (t k) l) ∧
      Agree s₀.vg.mem s'.vg.mem tp (k + 1) ∧ Frame s₀ s' (.r14 :: work) ∧
      (initial = false → s'.vg.cf = some (decide (i + 1 < k))) := by
  intro f m
  induction m
  all_goals
    intro j s hj h
    have ht := ar.htp
    have g := h.frame.gpr
    obtain ⟨u, he, u15, uzf, um, up, uf⟩ :=
      enter_ok initial s j k ap bp np n0p tp _ _ (t (j + 1)) b q _ _ (by omega) (ar.frame h.frame)
        ((g .rcx (by decide)).trans hrcx) ((g .r9 (by decide)).trans hr9) h.r15
        ((g .rbx (by decide)).trans hrbx) ((g .rbp (by decide)).trans hrbp) h.r11 h.r13 h.rax h.r10
        ((h.agree.arr (by omega) ht ar.hnp ar.sepN (by omega : j + 1 < k)).trans (hN _ (by omega)))
    have F := h.frame.trans uf
    have go : I.eval (Rind.X86_64.Cond.vg .ne) u = some (decide (j + 2 < k)) := by
      simp only [Rind.X86_64.eval, VG.X86_64.eval, uzf, Option.map_some,
        test_ne (j + 2) k (by omega) ar.k32]
    have T : initial = false → u.vg.mem.readW (wa tp (j + 2)) 64 = t (j + 2) := by
      intro h0
      rw [um, h.agree.tp (by omega) (by omega) ht, hT h0 _ (by omega)]
  case zero =>
    simp only [Nat.add_zero] at hj
    subst k
    have A := (h.agree.arr (by omega) ht ar.hap ar.sepA (by omega : 0 < j + 2)).trans (hA _ (by omega))
    rw [wa_zero] at A
    obtain ⟨w, hw, ax, r14, wm, wf, cf⟩ :=
      end_ok initial u j i ap bp np n0p tp _ _ (t (j + 2)) _ _ _ hi (ar.frame F)
        ((F.gpr .rsi (by decide)).trans hrsi) ((F.gpr .rsp (by decide)).trans hrsp) u15
        ((F.gpr .r14 (by decide)).trans hr14) ((F.gpr .r9 (by decide)).trans hr9) up (um ▸ A) T
    simp only [lt_self_iff_false, decide_false] at go
    refine ⟨w, Exec.seq (Exec.seq (Exec.block he) (Exec.iteF go (Exec.block (s' := u) (t := []) rfl)))
      (Exec.block hw), ax, r14, ?_, ?_, (F.mono (by decide)).trans wf, cf⟩
    · intro l hl
      rw [wm, um]
      rcases (by omega : l < j ∨ l = j ∨ l = j + 1 ∨ l = j + 2) with hlt | rfl | rfl | rfl
      · rw [readW_tp_ne _ ht (by omega) (by omega) (by omega), readW_tp_ne _ ht (by omega) (by omega) (by omega),
          readW_tp_ne _ ht (by omega) (by omega) (by omega), h.words _ hlt]
        simp [passOut, passOut0, show l + 1 < j + 2 by omega]
      · rw [readW_tp_ne _ ht (by omega) (by omega) (by omega), readW_tp_ne _ ht (by omega) (by omega) (by omega),
          readW_writeW_self]
        simp [passOut, passOut0, stored, f, wordStep]
      · rw [readW_tp_ne _ ht (by omega) (by omega) (by omega), readW_writeW_self]
        cases initial <;> simp [passOut, passOut0, carries, f, wordStep]
      · rw [readW_writeW_self]
        cases initial <;> simp [passOut, passOut0, carries, f, wordStep]
    · rw [wm, um]
      exact ((h.agree.writeW _).writeW _).writeW _
  case succ m ih =>
    have hlt : j + 2 < k := by omega
    rw [decide_eq_true hlt] at go
    obtain ⟨v, hv, ax, r11, r13, r15, vm, vf, r10⟩ :=
      store_ok initial u j k ap bp np n0p tp _ _ (t (j + 2)) _ _ _ hlt (ar.frame F)
        ((F.gpr .rsi (by decide)).trans hrsi) ((F.gpr .rsp (by decide)).trans hrsp) u15 up
        (by rw [um, h.agree.arr (by omega) ht ar.hap ar.sepA hlt, hA _ hlt]) T
    rw [um] at vm
    have next : Ready s₀ v initial tp a t f c (j + 1) := by
      refine ⟨F.trans vf, r15, r11, r13, ax, r10, ?_, ?_⟩
      · rw [vm]; exact h.agree.writeW _
      · intro l hl
        rw [vm]
        by_cases e : l = j
        · subst l; rw [readW_writeW_self]; rfl
        · rw [readW_tp_ne _ ht (by omega) (by omega) e]; exact h.words _ (by omega)
    obtain ⟨w, hw, post⟩ := ih (j + 1) v (by omega) next
    exact ⟨w, rotate (Exec.block he) go (Exec.block hv) hw, post⟩

end rind.x86_64.montNohw
