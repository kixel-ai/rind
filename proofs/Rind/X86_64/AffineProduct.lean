module
public import Rind.X86_64.AffineMul
@[expose] public section

namespace rind.x86_64.affine
open VG VG.X86_64 Rind.X86_64.Affine rind.x86_64.asm
open rind.x86_64.mul4x (wa)

/-- Concatenate runs after proving the public trace separately. -/
theorem append_run {s t u : S} {a b : List Ins}
    (ha : ∃ tr, execBlock I a s = some (t, tr)) (hb : ∃ tr, execBlock I b t = some (u, tr)) :
    ∃ tr, execBlock I (a ++ b) s = some (u, tr) := by
  obtain ⟨ta, ha⟩ := ha
  obtain ⟨tb, hb⟩ := hb
  exact ⟨ta ++ tb, by rw [execBlock_append, ha, Option.bind_some, hb]; rfl⟩

theorem syms_frame {s t : S} {gs : List Reg} (h : Frame s t gs) : t.vg.syms = s.vg.syms :=
  congrArg (fun x => x.2.2.2.2.2.2.2) h.others

def firstRow (adx : Bool) := if adx then mulX.take 21 else mulQ.take 33

theorem mul_parts (adx : Bool) :
    (if adx then mulX else mulQ) = firstRow adx ++ mid adx false ++ mid adx true ++ lastRow adx ++ mulTail adx := by
  cases adx <;> rfl

/-- The five register groups and memory words consumed by the multiplication. -/
def factors (adx : Bool) (s : S) (x y : Words) :=
  s.vg.gpr (if adx then .rdx else .rax) = x.a ∧ s.vg.gpr .r9 = y.a ∧
  s.vg.gpr .r10 = y.b ∧ s.vg.gpr .r11 = y.c ∧ s.vg.gpr .r12 = y.d

set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

/-- Both local multipliers run for arbitrary four-word inputs. The bound
for interpreting the output as a field element enters in Row.product_val. -/
theorem mul_ok (adx : Bool) (s : S) (x y : Words) (p q o k a src : Addr) (n len : Nat)
    (rA : (⟨src,len⟩ : Region) ∈ s.vg.rd ++ s.vg.wr) (ha : (p - src).toNat + 32 ≤ len)
    (rT : (⟨a,n⟩ : Region) ∈ s.vg.wr)
    (hq : (q - a).toNat + 32 ≤ n) (ho : (o - a).toNat + 32 ≤ n)
    (rN : (⟨k,200⟩ : Region) ∈ s.vg.rd ++ s.vg.wr) (hk : s.vg.syms polyName = k)
    (hn1 : s.vg.mem.readW (wa k 1) 64 = 0xffffffff) (hn3 : s.vg.mem.readW (wa k 3) 64 = 0xffffffff00000001)
    (hp : s.vg.gpr .rbx = p) (hs : s.vg.gpr .rsi = ptr adx q) (hd : s.vg.gpr .rdi = o)
    (hx : load s.vg.mem p = x) (hy : load s.vg.mem q = y) (hf : factors adx s x y) :
    ∃ u, (∃ tr, execBlock I (if adx then mulX else mulQ) s = some (u, tr)) ∧
      result u = (Row.product adx x y).finish ∧
      u.vg.mem = store s.vg.mem o (Row.product adx x y).finish ∧
      u.vg.gpr .r14 = 0xffffffff ∧ u.vg.gpr .r15 = 0xffffffff00000001 ∧ Frame s u mulRegs := by
  have rB := List.mem_append_right s.vg.rd rT
  obtain ⟨h0, h1, h2, h3, h4⟩ := hf
  have hb : s.vg.mem.readW (wa p 1) 64 = x.b := congrArg Words.b hx
  have hc : s.vg.mem.readW (wa p 2) 64 = x.c := congrArg Words.c hx
  have hd' : s.vg.mem.readW (wa p 3) 64 = x.d := congrArg Words.d hx
  let A := (Row.first adx x.a y).cancel
  let B := (Row.nextRow adx x.b y A).cancel
  let C := (Row.nextRow adx x.c y B).cancel
  have h : ∃ t, (∃ tr, execBlock I (firstRow adx) s = some (t, tr)) ∧
      afterA t = A ∧ t.vg.gpr (if adx then .rdx else .rax) = x.b ∧
      t.vg.gpr .r14 = k14 adx ∧ t.vg.gpr .r15 = 0xffffffff00000001 ∧
      t.vg.mem = s.vg.mem ∧ Frame s t working := by
    cases adx
    · exact firstQ_ok s x y p k src len rA ha rN hk hn1 hn3 hp h0 hb h1 h2 h3 h4
    · exact firstX_ok s x y p k src len rA ha rN hk hn3 hp h0 hb h1 h2 h3 h4
  obtain ⟨s₁, e₁, t₁, b, i, j, m₁, f₁⟩ := h
  obtain ⟨s₂, e₂, t₂, c, m₂, f₂⟩ := mid_ok adx false s₁ A x.b y p q src a len n
    (by rw [f₁.rd, f₁.wr]; exact rA) ha (by rw [f₁.rd, f₁.wr]; exact rB) hq ((f₁.gpr _ (by decide)).trans hp)
    ((f₁.gpr _ (by decide)).trans hs) b (by rw [m₁, hy]) t₁ i j
  have fw : ∀ r ∈ midRegs, r ∈ working := by decide
  have f₁₂ := f₁.trans (f₂.mono fw)
  obtain ⟨s₃, e₃, t₃, d, m₃, f₃⟩ := mid_ok adx true s₂ B x.c y p q src a len n
    (by rw [f₁₂.rd, f₁₂.wr]; exact rA) ha (by rw [f₁₂.rd, f₁₂.wr]; exact rB) hq ((f₁₂.gpr _ (by decide)).trans hp)
    ((f₁₂.gpr _ (by decide)).trans hs) (c.trans (m₁ ▸ hc : s₁.vg.mem.readW (wa p 2) 64 = x.c))
    (by rw [m₂, m₁, hy]) t₂ ((f₂.gpr _ (by decide)).trans i) ((f₂.gpr _ (by decide)).trans j)
  have f₂₃ := f₂.trans f₃
  have f₁₃ := f₁.trans (f₂₃.mono fw)
  obtain ⟨s₄, e₄, t₄, sv, u, v, m₄, f₄⟩ := last_ok adx s₃ C x.d y q k a n
    (by rw [f₁₃.rd, f₁₃.wr]; exact rB) hq (by rw [f₁₃.rd, f₁₃.wr]; exact rN)
    (by rw [syms_frame f₁₃, hk]) (by rw [m₃, m₂, m₁, hn1]) ((f₁₃.gpr _ (by decide)).trans hs)
    (by rw [d, m₂, m₁]; exact hd') (by rw [m₃, m₂, m₁, hy]) t₃
    ((f₂₃.gpr _ (by decide)).trans i) ((f₂₃.gpr _ (by decide)).trans j)
  have f₁₄ := (f₁₃.mono (gs' := mulRegs) (by decide)).trans f₄
  obtain ⟨s₅, e₅, r, m₅, f₅⟩ := tail_ok adx s₄ o a n (by rw [f₁₄.wr]; exact rT) ho
    ((f₁₄.gpr _ (by decide)).trans hd) sv u v
  rw [t₄] at r m₅
  rw [m₄, m₃, m₂, m₁] at m₅
  refine ⟨s₅, ?_, r, m₅, (f₅.gpr _ (by decide)).trans u, (f₅.gpr _ (by decide)).trans v,
    f₁₄.trans (f₅.mono (by decide))⟩
  rw [mul_parts]
  exact append_run (append_run (append_run (append_run e₁ e₂) e₃) e₄) e₅

end rind.x86_64.affine
