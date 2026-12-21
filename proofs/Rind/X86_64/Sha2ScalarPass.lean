module
public import Rind.X86_64.Sha2Scalar
import VerifiedGarbage.Proof.Framework.AddrArith
@[expose] public section

/-! # Scalar SHA-2, the first sixteen rounds and the expanding passes -/

open VG VG.X86_64 Rind.X86_64.Sha2 rind.x86_64.asm

namespace rind.x86_64.sha2asm.Scalar

variable {n : Nat}

def sentinel (base : Addr) (n b : Nat) := key base n (16*(b+2)) + BitVec.ofNat 64 (n/8-1)

/-- The input and constants stay readable as the sixteen slots are overwritten. -/
structure Data (a : Scalar n) (base : Addr) (M : Block n) (s : S) : Prop where
  len : M.length = 16
  stack : ∀ i < 16, InRegions s.vg.wr (atWord (s.vg.gpr .rsp) n i) (n/8)
  input : ∀ i < 16, InRegions (s.vg.rd ++ s.vg.wr) (atWord (s.vg.gpr .rsi) n i) (n/8)
  table : ∀ t < 16*(a.count+1), InRegions (s.vg.rd ++ s.vg.wr) (key base n t) (n/8)
  test : ∀ b < a.count, InRegions (s.vg.rd ++ s.vg.wr) (sentinel base n b) 1
  message : ∀ m, VG.Frame [region (s.vg.gpr .rsp) n] s.vg.mem m →
    ∀ i < 16, a.swap (m.readW (atWord (s.vg.gpr .rsi) n i) n) = M[i]!
  constants : ∀ m, VG.Frame [region (s.vg.gpr .rsp) n] s.vg.mem m →
    ∀ t < 16*(a.count+1), m.readW (key base n t) n = a.k t
  byte : ∀ m, VG.Frame [region (s.vg.gpr .rsp) n] s.vg.mem m →
    ∀ b < a.count, m (sentinel base n b) = (a.k (32+16*b)).extractLsb' (n-8) 8

theorem Data.keep {a : Scalar n} {base : Addr} {M : Block n} {s u : S}
    (h : Data a base M s) (hc : context u = context s)
    (hf : VG.Frame [region (s.vg.gpr .rsp) n] s.vg.mem u.vg.mem) : Data a base M u := by
  simp only [context, Prod.mk.injEq] at hc
  obtain ⟨sp, si, rd, wr, _⟩ := hc
  constructor <;> try simp only [sp, si, rd, wr]
  · exact h.len
  · exact h.stack
  · exact h.input
  · exact h.table
  · exact h.test
  · exact fun m fm => h.message m (hf.trans fm)
  · exact fun m fm => h.constants m (hf.trans fm)
  · exact fun m fm => h.byte m (hf.trans fm)

def history (W : Block n) (b i : Nat) (sp : Addr) (mem : Mem) : Prop :=
  match b with
  | 0 => ∀ k < i, mem.readW (atWord sp n k) n = W[k]!
  | q+1 => Window W (16*q) i sp mem

theorem history_write (a : Scalar n) {W : Block n} {b i : Nat} {sp : Addr} {mem : Mem}
    (h : history W b i sp mem) (hi : i < 16) :
    history W b (i+1) sp (mem.writeW (atWord sp n i) W[16*b+i]!) := by
  cases b with
  | succ q =>
    rw [show 16*(q+1)+i = 16*q+i+16 by omega]
    exact Window.write h a.width hi
  | zero =>
    simp only [history, Nat.mul_zero, Nat.zero_add] at h ⊢
    intro j hj
    by_cases e : j = i
    · subst j
      cases a
      · exact Mem.readW_writeW_self32 ..
      · exact Mem.readW_writeW_self64 ..
    rw [readW_writeW_disj, h j (by omega)]
    cases a <;> simp only [atWord, Offset.add_sub_add_left, BitVec.toNat_sub, BitVec.toNat_ofNat,
      Nat.reduceDiv] <;> omega

/-- Only the first fifteen rounds add Σ₀ immediately. -/
def vars (n : Nat) (s : S) (b i : Nat) :=
  if b = 0 ∧ i < 16 then working n s i else entering n s i

structure Inv (a : Scalar n) (base : Addr) (M H : Block n) (b i : Nat) (s : S) : Prop where
  work : vars n s b i = a.work M H (16*b+i)
  xor : scratch n s i
  keyptr : s.vg.gpr .rbp = key base n (16*b+i)
  ring : history (a.schedule M) b i (s.vg.gpr .rsp) s.vg.mem

theorem Inv.advance {a : Scalar n} {base : Addr} {M H : Block n} {b : Nat} {s : S}
    (h : Inv a base M H b 16 s) : Inv a base M H (b+1) 0 s := by
  have hw := h.work
  have hk := h.keyptr
  simp only [vars, Nat.lt_irrefl, and_false, ↓reduceIte] at hw
  constructor
  · simp only [vars, Nat.succ_ne_zero, false_and, ↓reduceIte, Nat.mul_succ, Nat.add_zero]; exact hw
  · exact h.xor
  · rw [Nat.add_zero, Nat.mul_succ]; exact hk
  · cases b with
    | zero =>
      intro k hk
      rw [ite_eq_right (Nat.not_lt_zero k), Nat.add_zero, Nat.mul_zero, Nat.zero_add]
      exact h.ring k hk
    | succ q =>
      rw [history, Nat.mul_succ]
      exact Window.advance h.ring

def prepare (a : Scalar n) (b i : Nat) := if b = 0 then initial a.path i else expand a.path i

theorem prepare_run {a : Scalar n} {M H : Block n} {b : Nat} {s : S} {base : Addr}
    (d : Data a base M s) (i : Fin 16) (hb : b ≤ a.count) (h : Inv a base M H b i s) :
    ∃ u, Runs (a.prepare b i) s u ∧ ready n u i ∧ working n u i = a.work M H (16*b+i.val) ∧
      word n u .r12 = (a.schedule M)[16*b+i.val]! ∧ u.vg.mem = s.vg.mem ∧
      u.vg.gpr .rbp = key base n (16*b+i.val) ∧ context u = context s := by
  cases b with
  | zero =>
    obtain ⟨u, he, hr, hw, hv, mem, bp, hc⟩ := initial_run a s i M d.len h.xor
      (d.input i i.isLt) (d.message _ (VG.Frame.refl _ _) i i.isLt)
    have hw' := h.work
    simp only [vars, i.isLt, and_self, ↓reduceIte] at hw'
    refine ⟨u, ⟨_, he⟩, hr, hw.trans hw', ?_, mem, bp.trans h.keyptr, hc⟩
    simpa using hv
  | succ q =>
    have hs (x : Nat) : InRegions (s.vg.rd ++ s.vg.wr) (ringSlot s n i x) (n/8) := by
      obtain ⟨r, hr, hc⟩ := d.stack ((i.val+x)%16) (Nat.mod_lt _ (by decide))
      refine ⟨r, List.mem_append_right _ hr, ?_⟩
      simpa only [ringSlot, slot, atWord, BitVec.ofInt_natCast] using hc
    obtain ⟨u, he, hr, hw, hv, mem, bp, hc⟩ := expand_run a s i (16*q) M (by omega) d.len h.ring h.xor hs
    refine ⟨u, he, hr, hw.trans h.work, ?_, mem, bp.trans h.keyptr, hc⟩
    rw [show 16*(q+1)+i.val = 16*q+i.val+16 by omega]; exact hv

def finish (a : Scalar n) (b i : Nat) : List Ins :=
  if b = 0 ∧ i < 15 then [alu a.path .add (r i 7) (.reg .r14)] else []

theorem finish_run (a : Scalar n) (b : Nat) (i : Fin 16) (s : S) (hx : scratch n s (i.val+1)) :
    ∃ u, Runs (a.finish b i) s u ∧ vars n u b (i.val+1) = entering n s (i.val+1) ∧
      scratch n u (i.val+1) ∧ u.vg.mem = s.vg.mem ∧ u.vg.gpr .rbp = s.vg.gpr .rbp ∧
      context u = context s := by
  have eq : i.val+1 < 16 ↔ i.val < 15 := by omega
  simp only [finish, vars, eq]
  split
  · obtain ⟨u, he, hw, hr⟩ := complete a s i hx
    exact ⟨u, ⟨_, he⟩, hw, hr⟩
  · exact ⟨s, runs_nil.mpr rfl, rfl, hx, rfl, rfl, rfl⟩

theorem round_run {a : Scalar n} {M H : Block n} {b : Nat} {s : S} {base : Addr}
    (d : Data a base M s) (i : Fin 16) (hb : b ≤ a.count) (h : Inv a base M H b i s) :
    ∃ u, Runs (scalarRound a.path (decide (b = 0)) i) s u ∧ Inv a base M H b (i.val+1) u ∧
      context u = context s ∧ VG.Frame [region (s.vg.gpr .rsp) n] s.vg.mem u.vg.mem := by
  have shape : scalarRound a.path (decide (b = 0)) i =
      a.prepare b i ++ scalarCore a.path i ++ a.finish b i := by
    by_cases e : b = 0 <;> simp [scalarRound, prepare, initial, finish, e]
  rw [shape]
  have ht : 16*b+i.val < 16*(a.count+1) := by omega
  obtain ⟨v, hv, hr, hw, word, mem, bp, hc⟩ := prepare_run d i hb h
  have ctx := hc
  simp only [context, Prod.mk.injEq] at ctx
  obtain ⟨sp, _, rd, wr, _⟩ := ctx
  let W := a.schedule M
  have f : VG.Frame [region (s.vg.gpr .rsp) n] s.vg.mem
      (s.vg.mem.writeW (atWord (s.vg.gpr .rsp) n i) W[16*b+i.val]!) := by
    apply (VG.Frame.refl _ _).writeW (List.mem_singleton_self _)
    cases a <;> simp only [region, atWord, Region.Contains, Offset.add_sub_cancel_left,
      BitVec.toNat_ofNat, Nat.reduceDiv] <;> omega
  obtain ⟨w, ew, work, hx, mw, bw, cw⟩ := a.core v i _ W ht hr word
    (by rw [sp, wr]; exact d.stack _ i.isLt)
    (by rw [rd, wr, bp]; exact d.table _ ht)
    (by rw [mem, sp, bp]; exact d.constants _ f _ ht)
  obtain ⟨u, eu, wu, xu, mu, bu, cu⟩ := a.finish_run b i w hx
  have c := (cu.trans cw).trans hc
  rw [mem, sp] at mw
  rw [mw] at mu
  refine ⟨u, (hv.append ew).append eu, ⟨?_, xu, ?_, ?_⟩, c, ?_⟩
  · rw [wu, work, hw]
    change _ = a.work M H (16*b+i.val+1)
    rw [Scalar.work, Scalar.work, List.range_succ, List.foldl_append]; rfl
  · rw [bu, bw, bp, a.key_next]
  · rw [mu, show u.vg.gpr .rsp = s.vg.gpr .rsp from congrArg Prod.fst c]
    exact history_write a h.ring i.isLt
  · rw [mu]; exact f

end rind.x86_64.sha2asm.Scalar
