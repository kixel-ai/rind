module
public import Rind.X86_64.MixAddValues
@[expose] public section

/-!
# Memory agreement with overlapping arguments

Track words by base register and byte displacement, independently of each
call's addresses. A store to the output forgets both inputs. A store to
the stack keeps them and the two saved P-384 pointers.
-/

namespace rind.x86_64.mixAdd

open VG VG.X86_64 Rind.X86_64.MixAdd taint

def base (s : S) (r : Reg) : Addr :=
  if r = .rbp ∨ r = .rcx then s.vg.gpr .rdx else s.vg.gpr r

def addr (s : S) (p : MemOp) := base s p.base + BitVec.ofNat 64 p.disp.toNat
def get (s u : S) (p : MemOp) := u.vg.mem.readW (addr s p) 64

def fits (w : Bool) (p : MemOp) : Bool := decide (
  p.index = none ∧ 0 ≤ p.disp ∧ (
    (p.base = .rsp ∧ p.disp.toNat + 8 ≤ 6 * width w) ∨
    (p.base = .rdi ∧ p.disp.toNat + 8 ≤ 3 * width w) ∨
    (p.base = .rsi ∧ p.disp.toNat + 8 ≤ 3 * width w) ∨
    ((p.base = .rbp ∨ p.base = .rcx) ∧ p.disp.toNat + 8 ≤ 2 * width w)))

def writable (p : MemOp) := decide (p.base = .rsp ∨ p.base = .rdi)
def keep (p q : MemOp) := decide (
  (q.base = p.base ∧ (p.disp.toNat + 8 ≤ q.disp.toNat ∨ q.disp.toNat + 8 ≤ p.disp.toNat)) ∨
  (p.base = .rsp ∧ q.base ≠ .rsp) ∨ (p.base = .rdi ∧ q.base = .rsp))

def assign (ls : List MemOp) (p : MemOp) (b : Bool) :=
  let rest := ls.filter (keep p)
  if b then p :: rest else rest

variable {w : Bool} {s t u v : S} {p q : MemOp}

theorem small (hp : fits w p) : p.disp.toNat + 8 < 2 ^ 64 := by
  obtain ⟨_, _, h⟩ := of_decide_eq_true hp
  cases w <;> simp only [width, ↓reduceIte, Bool.false_eq_true] at h <;> omega

theorem inStack (hp : fits w p) (h : p.base = .rsp) (s : S) : (stack w s).Contains (addr s p) 8 := by
  obtain ⟨_, _, h'⟩ := of_decide_eq_true hp
  simp only [h, reduceCtorEq, true_and, false_and, or_false] at h'
  simp only [addr, base, h, reduceCtorEq, or_self, ↓reduceIte]
  exact Offset.contains_base _ (Nat.le_trans h' (by cases w <;> decide)) (by have := small hp; omega)

theorem inOut (hp : fits w p) (h : p.base = .rdi) (s : S) : (output w s).Contains (addr s p) 8 := by
  obtain ⟨_, _, h'⟩ := of_decide_eq_true hp
  simp only [h, reduceCtorEq, true_and, false_and, or_false, false_or] at h'
  simp only [addr, base, h, reduceCtorEq, or_self, ↓reduceIte]
  exact Offset.contains_base _ h' (by have := small hp; omega)

theorem apart (hs : CorePre w s) (hp : fits w p) (h : p.base ≠ .rsp) :
    Mem.Sep (addr s p) 8 (s.vg.gpr .rsp) (scratchSize w) := by
  have hd : p.disp.toNat < 2 ^ 64 := by have := small hp; omega
  rcases (of_decide_eq_true hp).2.2 with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, hn⟩ | ⟨e, hn⟩
  · contradiction
  · exact hs.sep₃.symm.sep (inOut hp e s) (Region.contains_self _ _)
  · simp only [addr, base, e, reduceCtorEq, or_self, ↓reduceIte]
    exact hs.sep₁.symm.sep (Offset.contains_base _ hn hd) (Region.contains_self _ _)
  · simp only [addr, base, e, ↓reduceIte]
    exact hs.sep₂.symm.sep (Offset.contains_base _ hn hd) (Region.contains_self _ _)

theorem distinct (hs : CorePre w s) (hp : fits w p) (hq : fits w q) (hk : keep p q) :
    Mem.Sep (addr s q) 8 (addr s p) 8 := by
  rcases of_decide_eq_true hk with ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩
  · unfold addr
    rw [e]
    exact Offset.sep _ h.symm (Nat.le_of_lt (small hq)) (Nat.le_of_lt (small hp))
  · exact fun b x y => apart hs hq h b x ((inStack hp e s).byte y)
  · exact hs.sep₃.sep (inStack hq h s) (inOut hp e s)

def store (s u : S) (p : MemOp) (r : Reg) : S :=
  { u with vg := { u.vg with mem := u.vg.mem.writeW (addr s p) (u.vg.gpr r) } }

theorem get_other (hs : CorePre w s) (hp : fits w p) (hq : fits w q) (hk : keep p q) (r : Reg) :
    get s (store s u p r) q = get s u q :=
  Mem.readW_writeW_sep (w := 64) (w' := 64) (distinct hs hp hq hk) (by decide)

theorem saved_after_store (hs : CorePre true s) (hp : fits true p) (hw : writable p)
    {d : Nat} (hd : 288 ≤ d) (he : d + 8 ≤ 304) (r : Reg) :
    wordAt (store s u p r) (s.vg.gpr .rsp) d = wordAt u (s.vg.gpr .rsp) d := by
  apply Mem.readW_writeW_sep (w := 64) (w' := 64) _ (by decide)
  rcases of_decide_eq_true hw with h | h
  · have hh := (of_decide_eq_true hp).2.2
    simp only [h, reduceCtorEq, true_and, false_and, or_false] at hh
    simp only [addr, base, h, reduceCtorEq, or_self, ↓reduceIte]
    exact Offset.sep _ (.inr (Nat.le_trans hh hd)) (by omega) (Nat.le_of_lt (small hp))
  · exact hs.sep₃.sep (Offset.contains_base _ he (by omega)) (inOut hp h s)

structure Known where
  ptr : Facts
  regs : Taint
  words : List MemOp

structure Equal (w : Bool) (s t : S) (k : Known) (u v : S) : Prop where
  regs : Agree [] k.regs u v
  mem : ∀ p ∈ k.words, fits w p ∧ get s u p = get t v p

theorem Equal.write {k : Known} (h : Equal w s t k u v) (hs : CorePre w s) (ht : CorePre w t)
    (hp : fits w p) (r : Reg) :
    Equal w s t { k with words := assign k.words p (k.regs.pub r) } (store s u p r) (store t v p r) := by
  refine ⟨⟨⟨h.regs.1.1, h.regs.1.2⟩, h.regs.2⟩, ?_⟩
  intro q hq
  have other (hh : q ∈ k.words.filter (keep p)) : fits w q ∧
      get s (store s u p r) q = get t (store t v p r) q := by
    obtain ⟨hm, hk⟩ := List.mem_filter.mp hh
    obtain ⟨hf, e⟩ := h.mem q hm
    exact ⟨hf, (get_other hs hp hf hk r).trans (e.trans (get_other ht hp hf hk r).symm)⟩
  change q ∈ assign k.words p _ at hq
  unfold assign at hq
  split at hq
  · rename_i hr
    rcases List.mem_cons.mp hq with rfl | hh
    · exact ⟨hp, by simp only [get, store, Mem.readW_writeW_self64, h.regs.1.gpr hr]⟩
    · exact other hh
  · exact other hq

end rind.x86_64.mixAdd
