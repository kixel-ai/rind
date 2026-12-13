module
public import Rind.X86_64.MontNohwTail
@[expose] public section

/-! Reducing the accumulator and overwriting its low words. -/
open VG VG.X86_64 Rind.X86_64.MontNohw rind.x86_64.asm rind.x86_64.mul4x
namespace rind.x86_64.montNohw

structure SubState (s₀ s : S) (k : Nat) (rp : Addr) (t n : Nat → Addr) (j : Nat) : Prop where
  frame : Frame s₀ s [.rax, .r14, .r15]
  ax : s.vg.gpr .rax = t j
  cf : s.vg.cf = some (borrow t n j)
  r14 : s.vg.gpr .r14 = BitVec.ofNat 64 j
  r15 : s.vg.gpr .r15 = BitVec.ofNat 64 (k - j)
  agree : Agree s₀.vg.mem s.vg.mem rp j
  words : ∀ i < j, s.vg.mem.readW (wa rp i) 64 = diff t n i

set_option maxHeartbeats 1000000 in
theorem subLoop_ok (s₀ : S) (k : Nat) (ap bp np n0p tp rp : Addr) (t n : Nat → Addr)
    (h2 : 2 ≤ k) (ar : Arrays s₀ k ap bp np n0p tp) (out : Out s₀ k np tp rp)
    (di : s₀.vg.gpr .rdi = rp) (cx : s₀.vg.gpr .rcx = np) (sp : s₀.vg.gpr .rsp = tp)
    (r9 : s₀.vg.gpr .r9 = BitVec.ofNat 64 k)
    (hN : ∀ i < k, s₀.vg.mem.readW (wa np i) 64 = n i) (hT : ∀ i ≤ k, s₀.vg.mem.readW (wa tp i) 64 = t i) :
    ∃ u v, Exec I (.block subtractStart) s₀ [.addr tp] u ∧
      Exec I (.loop (.block subtract) (Rind.X86_64.Cond.vg .ne)) u
        (loopTrace (subtractTrace np tp rp) 1 0 (k - 1)) v ∧ SubState s₀ v k rp t n k := by
  obtain ⟨u, hu, ax, r14, r15, cf, mem, F⟩ :=
    subtractStart_ok s₀ k ap bp np n0p tp (t 0) ar sp r9 (by simpa only [wa_zero] using hT 0 (by omega))
  have init : SubState s₀ u k rp t n 0 :=
    ⟨F, ax, cf, r14, r15, by rw [mem]; exact Agree.refl _ _ _, by simp⟩
  have hk := ar.k32
  have step : ∀ j s, SubState s₀ s k rp t n j → j < k →
      ∃ v, Exec I (.block subtract) s (subtractTrace np tp rp j) v ∧
        I.eval (Rind.X86_64.Cond.vg .ne) v = some (decide (j + 1 < k)) ∧ SubState s₀ v k rp t n (j + 1) := by
    intro j s h hj
    have f := h.frame
    obtain ⟨N, T⟩ := out_reads ar out h.agree (by omega) hN hT
    obtain ⟨v, hv, x, b, idx, count, z, m, g⟩ :=
      subtract_ok s k j (k - j) ap bp np n0p tp rp t n hj (ar.frame f) (out.frame f)
        ((f.gpr .rdi (by decide)).trans di) ((f.gpr .rcx (by decide)).trans cx)
        ((f.gpr .rsp (by decide)).trans sp) h.r14 h.r15 h.ax h.cf (N j hj) (T _ hj)
    obtain ⟨d1, d2⟩ := dec_ne (k - j) (by omega) (by omega)
    refine ⟨v, Exec.block hv, ?_, f.trans g, x, b, idx, ?_, ?_, ?_⟩
    · simp only [Rind.X86_64.eval, VG.X86_64.eval, z, Option.map_some, d2, Option.some.injEq, decide_eq_decide]
      omega
    · rw [count, d1, Nat.sub_sub]
    · rw [m]; exact h.agree.writeW _
    · intro i hi
      rw [m]
      by_cases e : i = j
      · subst i; exact readW_writeW_self ..
      · rw [readW_wa_ne _ out.hrp (by omega) hj e]; exact h.words _ (by omega)
  obtain ⟨v, hv, post⟩ := loop_ok (fun j s => SubState s₀ s k rp t n j) (fun j => j < k)
    (fun j => decide (j + 1 < k)) (subtractTrace np tp rp) 1 step (k - 1) 0 u init
    (fun i hi => by omega) (fun i hi => by simp; omega) (by simp; omega)
  rw [show 0 + 1 * (k - 1 + 1) = k by omega] at post
  exact ⟨u, v, Exec.block hu, hv, post⟩

/-- The two arrays are read before the current word of either is overwritten. -/
structure Selection (s₀ s : S) (k : Nat) (tp rp : Addr) (t n : Nat → Addr) (j : Nat) : Prop where
  frame : Frame s₀ s [.rcx, .rdx, .r14, .r15]
  r14 : s.vg.gpr .r14 = BitVec.ofNat 64 j
  r15 : s.vg.gpr .r15 = BitVec.ofNat 64 (k - j)
  agree : ∀ y, 8 * j ≤ (y - tp).toNat → 8 * j ≤ (y - rp).toNat → s.vg.mem y = s₀.vg.mem y
  result : ∀ i < k, s.vg.mem.readW (wa rp i) 64 = if i < j then select t n k i else diff t n i
  scratch : ∀ i < k, s.vg.mem.readW (wa tp i) 64 = if i < j then BitVec.ofNat 64 k else t i

theorem choose (mk x d : Addr) (h : mk = 0 ∨ mk = -1) :
    ((x &&& mk) ||| (d &&& (-1 ^^^ mk))) = if mk = 0 then d else x := by
  rcases h with rfl | rfl <;> bv_decide

set_option maxHeartbeats 1500000 in
theorem selectLoop_ok (s₀ : S) (k : Nat) (ap bp np n0p tp rp : Addr) (t n : Nat → Addr)
    (h2 : 2 ≤ k) (ar : Arrays s₀ k ap bp np n0p tp) (out : Out s₀ k np tp rp)
    (di : s₀.vg.gpr .rdi = rp) (sp : s₀.vg.gpr .rsp = tp) (r9 : s₀.vg.gpr .r9 = BitVec.ofNat 64 k)
    (ax : s₀.vg.gpr .rax = mask t n k) (bx : s₀.vg.gpr .rbx = -1 ^^^ mask t n k)
    (r14 : s₀.vg.gpr .r14 = 0) (r15 : s₀.vg.gpr .r15 = BitVec.ofNat 64 k)
    (hm : mask t n k = 0 ∨ mask t n k = -1)
    (hD : ∀ i < k, s₀.vg.mem.readW (wa rp i) 64 = diff t n i)
    (hT : ∀ i < k, s₀.vg.mem.readW (wa tp i) 64 = t i) :
    ∃ v, Exec I (.loop (.block selectWord) (Rind.X86_64.Cond.vg .ne)) s₀
      (loopTrace (selectTrace tp rp) 1 0 (k - 1)) v ∧ Selection s₀ v k tp rp t n k := by
  have init : Selection s₀ s₀ k tp rp t n 0 :=
    ⟨Frame.refl _ _, r14, r15, fun _ _ _ => rfl, by simpa using hD, by simpa using hT⟩
  have hk := ar.k32
  have hp := out.hrp
  have ht := ar.htp
  have step : ∀ j s, Selection s₀ s k tp rp t n j → j < k →
      ∃ v, Exec I (.block selectWord) s (selectTrace tp rp j) v ∧
        I.eval (Rind.X86_64.Cond.vg .ne) v = some (decide (j + 1 < k)) ∧ Selection s₀ v k tp rp t n (j + 1) := by
    intro j s h hj
    have f := h.frame
    obtain ⟨v, hv, idx, count, z, m, g⟩ :=
      selectWord_ok s k j (k - j) ap bp np n0p tp rp (t j) (diff t n j) (mask t n k) hj
        (ar.frame f) (out.frame f) ((f.gpr .rdi (by decide)).trans di) ((f.gpr .rsp (by decide)).trans sp)
        ((f.gpr .r9 (by decide)).trans r9) h.r14 h.r15 ((f.gpr .rax (by decide)).trans ax)
        ((f.gpr .rbx (by decide)).trans bx) (by simpa using h.result j hj) (by simpa using h.scratch j hj)
    obtain ⟨d1, d2⟩ := dec_ne (k - j) (by omega) (by omega)
    rw [choose _ _ _ hm] at m
    refine ⟨v, Exec.block hv, ?_, f.trans g, idx, ?_, ?_, ?_, ?_⟩
    · simp only [Rind.X86_64.eval, VG.X86_64.eval, z, Option.map_some, d2, Option.some.injEq, decide_eq_decide]
      omega
    · rw [count, d1, Nat.sub_sub]
    · intro y ht' hp'
      rw [m]
      unfold Mem.writeW
      rw [write_other _ _ _ _ _ (by rw [sub_wa hp hj (by omega)]; omega),
        write_other _ _ _ _ _ (by rw [sub_wa ht (by omega) (by omega)]; omega)]
      exact h.agree _ (by omega) (by omega)
    · intro i hi
      rw [m]
      by_cases e : i = j
      · subst i; simp only [readW_writeW_self, Nat.lt_succ_self, ↓reduceIte]; rfl
      · rw [readW_wa_ne _ hp hi hj e, readW_writeW_sep _ _ _ _ (apart_arrays ht hp out.sepT (by omega) hi),
          h.result i hi]
        split_ifs <;> first | rfl | omega
    · intro i hi
      rw [m, readW_writeW_sep _ _ _ _ (apart_arrays hp ht out.sepT.symm hj (by omega))]
      by_cases e : i = j
      · subst i; simp only [readW_writeW_self, Nat.lt_succ_self, ↓reduceIte]
      · rw [readW_wa_ne _ ht (by omega) (by omega) e, h.scratch i hi]
        split_ifs <;> first | rfl | omega
  obtain ⟨v, hv, post⟩ := loop_ok (fun j s => Selection s₀ s k tp rp t n j) (fun j => j < k)
    (fun j => decide (j + 1 < k)) (selectTrace tp rp) 1 step (k - 1) 0 s₀ init
    (fun i hi => by omega) (fun i hi => by simp; omega) (by simp; omega)
  rw [show 0 + 1 * (k - 1 + 1) = k by omega] at post
  exact ⟨v, hv, post⟩

end rind.x86_64.montNohw
