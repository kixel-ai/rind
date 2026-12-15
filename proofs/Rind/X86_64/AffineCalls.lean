module
public import Rind.X86_64.AffineStack
@[expose] public section

/-! Contracts at the mixed-addition call sites, with one slot update per
store and the SIMD registers preserved across every local call. -/

namespace rind.x86_64.affine
open VG VG.X86_64 Rind.X86_64.Affine rind.x86_64.asm
open rind.x86_64.mul4x (wa)

/-- The two words of POLY used for field reduction are readable throughout. -/
def Table (c : Context) : Prop := ∀ {v s}, Active c v true s →
  (⟨c.poly,200⟩ : Region) ∈ s.vg.rd ++ s.vg.wr ∧
  s.vg.mem.readW (wa c.poly 1) 64 = 0xffffffff ∧ s.vg.mem.readW (wa c.poly 3) 64 = 0xffffffff00000001

/-- The first square and product read an original input. Later calls read
a stack copy, under the same contract. -/
def Source (c : Context) (v : Slots) (p : Addr) (x : Words) : Prop :=
  ∀ {s}, Active c v true s → load s.vg.mem p = x ∧
    ∃ a n, (⟨a,n⟩ : Region) ∈ s.vg.rd ++ s.vg.wr ∧ (p - a).toNat + 32 ≤ n

theorem slotSource (c : Context) (v : Slots) (i : Nat) (hi : i < 15) :
    Source c v (c.slot i) (v i) := by
  intro s h
  refine ⟨h.slots i hi, c.fp, 552, List.mem_append_right _ ?_, ?_⟩
  · rw [h.wr]; exact List.mem_cons_self
  · rw [c.offset i hi]; omega

def mulCall (adx : Bool) : Prog I := .call "mul" (.block (if adx then mulX else mulQ))
def sqrCall (adx : Bool) : Prog I := .call "sqr" (.block (if adx then sqrX else sqrQ))
def subCall (adx : Bool) : Prog I := .call "sub" (.block (if adx then subX else subQ))
def subFromCall (adx : Bool) : Prog I := .call "subFrom" (.block (if adx then subFromX else subFromQ))

def product (adx : Bool) (x y : Words) := (Row.product adx x y).finish

def prepared (s : S) (x : Words) : Prop :=
  result s = x ∧ s.vg.gpr .r14 = 0xffffffff ∧ s.vg.gpr .r15 = 0xffffffff00000001

def squareIn (adx : Bool) (s : S) (x : Words) : Prop :=
  s.vg.gpr (if adx then .rdx else .rax) = x.a ∧
  s.vg.gpr .r14 = x.b ∧ s.vg.gpr .r15 = x.c ∧ s.vg.gpr .r8 = x.d

variable {c : Context} {v : Slots} {s : S}

theorem call_mul (adx : Bool) (h : Active c v false s) (tab : Table c) (p : Addr) (x : Words)
    (src : Source c v p x) (j o : Nat) (hj : j < 15) (ho : o < 15)
    (hp : s.vg.gpr .rbx = p) (hs : s.vg.gpr .rsi = ptr adx (c.slot j)) (hd : s.vg.gpr .rdi = c.slot o)
    (hf : factors adx s x (v j)) :
    ∃ u, (∃ tr, Exec I (mulCall adx) s tr u) ∧ Active c (put v o (product adx x (v j))) false u ∧
      u.vg.xmm = s.vg.xmm ∧ prepared u (product adx x (v j)) := by
  obtain ⟨a,call,ha,ga,xa⟩ := h.enter
  obtain ⟨rk,k1,k3⟩ := tab ha
  obtain ⟨hx,l,n,rl,hl⟩ := src ha
  have ft : factors adx a x (v j) := by
    obtain ⟨i,j,k,l,m⟩ := hf
    exact ⟨(ga _ (by cases adx <;> decide)).trans i,(ga _ (by decide)).trans j,
      (ga _ (by decide)).trans k,(ga _ (by decide)).trans l,(ga _ (by decide)).trans m⟩
  obtain ⟨b,e,r,m,i,k,f⟩ := mul_ok adx a x (v j) p (c.slot j) (c.slot o) c.poly c.fp l 552 n
    rl hl (by rw [ha.wr]; exact List.mem_cons_self) (by rw [c.offset j hj]; omega)
    (by rw [c.offset o ho]; omega) rk (by rw [ha.syms]; rfl) k1 k3
    ((ga _ (by decide)).trans hp) ((ga _ (by decide)).trans hs) ((ga _ (by decide)).trans hd)
    hx (ha.slots j hj) ft
  have hb := ha.write f (by decide) o ho _ m
  obtain ⟨u,eu,hu,gu,xu⟩ := hb.leave "mul" call ha.sp e (by rw [m, c.ret_word o ho])
  refine ⟨u,eu,hu,xu.trans (f.xmm.trans xa),?_,(gu _ (by decide)).trans i,(gu _ (by decide)).trans k⟩
  rw [result,gu _ (by decide),gu _ (by decide),gu _ (by decide),gu _ (by decide)]
  exact r

theorem call_sqr (adx : Bool) (h : Active c v false s) (tab : Table c) (p : Addr) (x : Words)
    (src : Source c v p x) (o : Nat) (ho : o < 15)
    (hp : s.vg.gpr .rsi = ptr adx p) (hd : s.vg.gpr .rdi = c.slot o) (hf : squareIn adx s x) :
    ∃ u, (∃ tr, Exec I (sqrCall adx) s tr u) ∧ Active c (put v o (Cross.output adx x)) false u ∧
      u.vg.xmm = s.vg.xmm ∧ upper u = Cross.output adx x ∧ u.vg.gpr .rbx = s.vg.gpr .rbx := by
  obtain ⟨a,call,ha,ga,xa⟩ := h.enter
  obtain ⟨rk,k1,k3⟩ := tab ha
  obtain ⟨hx,l,n,rl,hl⟩ := src ha
  obtain ⟨hx0,hx1,hx2,hx3⟩ := hf
  obtain ⟨b,e,r,m,f⟩ := sqr_ok adx a x p (c.slot o) c.poly c.fp l 552 n
    rl hl (by rw [ha.wr]; exact List.mem_cons_self) (by rw [c.offset o ho]; omega)
    rk (by rw [ha.syms]; rfl) k1 k3 ((ga _ (by decide)).trans hp) ((ga _ (by decide)).trans hd) hx
    ((ga _ (by cases adx <;> decide)).trans hx0) ((ga _ (by decide)).trans hx1)
    ((ga _ (by decide)).trans hx2) ((ga _ (by decide)).trans hx3)
  have hb := ha.write f (by decide) o ho _ m
  obtain ⟨u,eu,hu,gu,xu⟩ := hb.leave "sqr" call ha.sp e (by rw [m, c.ret_word o ho])
  refine ⟨u,eu,hu,xu.trans (f.xmm.trans xa),?_,(gu _ (by decide)).trans
    ((f.gpr _ (by decide)).trans (ga _ (by decide)))⟩
  rw [upper,gu _ (by decide),gu _ (by decide),gu _ (by decide),gu _ (by decide)]
  exact r

theorem call_subFrom (adx : Bool) (h : Active c v false s) (x : Words) (j o : Nat) (hj : j < 15) (ho : o < 15)
    (hp : s.vg.gpr .rbx = c.slot j) (hd : s.vg.gpr .rdi = c.slot o) (hx : prepared s x) :
    ∃ u, (∃ tr, Exec I (subFromCall adx) s tr u) ∧ Active c (put v o (x.sub (v j))) false u ∧
      u.vg.xmm = s.vg.xmm ∧ prepared u (x.sub (v j)) := by
  obtain ⟨a,call,ha,ga,xa⟩ := h.enter
  have rt : (⟨c.fp,552⟩ : Region) ∈ a.vg.wr := by rw [ha.wr]; exact List.mem_cons_self
  obtain ⟨hx,i,k⟩ := hx
  have ra : result a = x := by
    rw [result,ga _ (by decide),ga _ (by decide),ga _ (by decide),ga _ (by decide)]; exact hx
  obtain ⟨b,e,r,m,f⟩ := subFrom_ok adx a (c.slot j) (c.slot o) _ _ (List.mem_append_right _ rt) rt
    (by simp only [c.offset j hj]; omega) (by simp only [c.offset o ho]; omega)
    ((ga _ (by decide)).trans hp) ((ga _ (by decide)).trans hd) ((ga _ (by decide)).trans i)
    ((ga _ (by decide)).trans k)
  rw [ra, ha.slots j hj] at r m
  have hb := ha.write f (by decide) o ho _ m
  obtain ⟨u,eu,hu,gu,xu⟩ := hb.leave "subFrom" call ha.sp ⟨_,e⟩ (by rw [m, c.ret_word o ho])
  have g (d : Reg) (ne : d ≠ .rsp) (nf : d ∉ subClobbers) :=
    (gu d ne).trans ((f.gpr d nf).trans (ga d ne))
  refine ⟨u,eu,hu,xu.trans (f.xmm.trans xa),?_,(g _ (by decide) (by decide)).trans i,
    (g _ (by decide) (by decide)).trans k⟩
  rw [result,gu _ (by decide),gu _ (by decide),gu _ (by decide),gu _ (by decide)]
  exact r

theorem call_sub (adx : Bool) (h : Active c v false s) (x y : Words) (hl : lhs s = x) (hy : prepared s y) :
    ∃ u, (∃ tr, Exec I (subCall adx) s tr u) ∧ Active c v false u ∧ u.vg.xmm = s.vg.xmm ∧
      prepared u (x.sub y) ∧ u.vg.gpr .rdi = s.vg.gpr .rdi := by
  obtain ⟨a,call,ha,ga,xa⟩ := h.enter
  obtain ⟨hy,i,k⟩ := hy
  have ra : result a = y := by
    rw [result,ga _ (by decide),ga _ (by decide),ga _ (by decide),ga _ (by decide)]; exact hy
  have la : lhs a = x := by
    rw [lhs,ga _ (by decide),ga _ (by decide),ga _ (by decide),ga _ (by decide)]; exact hl
  obtain ⟨b,e,r,m,f⟩ := sub_ok adx a ((ga _ (by decide)).trans i) ((ga _ (by decide)).trans k)
  rw [ra, la] at r
  have hb := ha.same f (by decide) m
  obtain ⟨u,eu,hu,gu,xu⟩ := hb.leave "sub" call ha.sp ⟨_,e⟩ (by rw [m])
  have g (d : Reg) (ne : d ≠ .rsp) (nf : d ∉ subClobbers) :=
    (gu d ne).trans ((f.gpr d nf).trans (ga d ne))
  refine ⟨u,eu,hu,xu.trans (f.xmm.trans xa),⟨?_,(g _ (by decide) (by decide)).trans i,
    (g _ (by decide) (by decide)).trans k⟩,g _ (by decide) (by decide)⟩
  rw [result,gu _ (by decide),gu _ (by decide),gu _ (by decide),gu _ (by decide)]
  exact r

end rind.x86_64.affine
