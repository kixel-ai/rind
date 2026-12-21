module
public import Rind.X86_64.AffineCalls
@[expose] public section

/-! Register and memory operands at the stack-to-stack call sites. -/

namespace rind.x86_64.affine
open VG VG.X86_64 Rind.X86_64.Affine rind.x86_64.asm
open rind.x86_64.mul4x (wa)

set_option maxHeartbeats 3500000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

variable {c : Context} {v : Slots} {s : S}

theorem Active.region (h : Active c v false s) : (⟨c.base,544⟩ : Region) ∈ s.vg.wr := by
  rw [h.wr]; exact List.mem_cons_self

inductive MulSite (adx : Bool) : List Ins → Nat → Nat → Nat → Prop
  | cube : MulSite adx (cubeZ adx) 12 1 1
  | z : MulSite adx (resultZ adx) 12 2 9
  | y : MulSite adx (scaleY adx) 14 1 1
  | hhh : MulSite adx (cubeX adx) 4 2 5
  | w : MulSite adx (scaleX adx) 10 4 0
  | yh : MulSite adx ((productY adx).drop 4) 11 5 1
  | diff : MulSite adx (productDelta adx) 3 2 2

def setupRegs : List Reg := [.rax,.rdx,.r9,.r10,.r11,.r12,.rbx,.rsi,.rdi,.r14,.r15,.r8]

theorem prepare_mul (adx : Bool) (s : S) (b : Addr) {is : List Ins} {i j o : Nat}
    (site : MulSite adx is i j o) (hp : s.vg.gpr .rsp = b) (rT : (⟨b,544⟩ : Region) ∈ s.vg.wr) :
    ∃ u, (∃ tr, execBlock I is s = some (u,tr)) ∧
      u.vg.gpr .rbx = wa b (4*i) ∧ u.vg.gpr .rsi = ptr adx (wa b (4*j)) ∧
      u.vg.gpr .rdi = wa b (4*o) ∧ factors adx u (load s.vg.mem (wa b (4*i))) (load s.vg.mem (wa b (4*j))) ∧
      u.vg.mem = s.vg.mem ∧ Frame s u setupRegs := by
  cases site <;> cases adx <;>
    simp only [setupRegs, factors, ptr, Bool.false_eq_true, ↓reduceIte, load, wa, Nat.reduceMul,
      ea_comb, BitVec.reduceAdd, BitVec.reduceMul, BitVec.add_zero, BitVec.sub_eq_add_neg, BitVec.reduceNeg,
      BitVec.add_assoc] <;>
    affine_block [cubeZ, resultZ, scaleY, cubeX, scaleX, productY, productDelta, hp]

inductive SqrSite (adx : Bool) : List Ins → Nat → Nat → Prop
  | x : SqrSite adx (squareX adx) 2 4
  | y : SqrSite adx (squareY adx) 3 6

theorem prepare_sqr (adx : Bool) (s : S) (b : Addr) {is : List Ins} {i o : Nat}
    (site : SqrSite adx is i o) (hp : s.vg.gpr .rsp = b) (rT : (⟨b,544⟩ : Region) ∈ s.vg.wr) :
    ∃ u, (∃ tr, execBlock I is s = some (u,tr)) ∧
      u.vg.gpr .rsi = ptr adx (wa b (4*i)) ∧ u.vg.gpr .rdi = wa b (4*o) ∧
      squareIn adx u (load s.vg.mem (wa b (4*i))) ∧
      u.vg.mem = s.vg.mem ∧ Frame s u setupRegs := by
  cases site <;> cases adx <;>
    simp only [setupRegs, squareIn, ptr, Bool.false_eq_true, ↓reduceIte, load, wa, Nat.reduceMul,
      ea_comb, BitVec.reduceAdd, BitVec.reduceMul, BitVec.add_zero, BitVec.sub_eq_add_neg, BitVec.reduceNeg,
      BitVec.add_assoc] <;>
    affine_block [squareX, squareY, hp]

inductive DiffSite : List Ins → Nat → Nat → Prop
  | h : DiffSite diffX 10 2
  | r : DiffSite diffY 11 3
  | x : DiffSite resultX 5 7
  | y : DiffSite resultY 1 8

theorem prepare_diff (s : S) (b : Addr) {is : List Ins} {i o : Nat}
    (site : DiffSite is i o) (hp : s.vg.gpr .rsp = b) :
    ∃ u, (∃ tr, execBlock I is s = some (u,tr)) ∧
      u.vg.gpr .rbx = wa b (4*i) ∧ u.vg.gpr .rdi = wa b (4*o) ∧
      result u = result s ∧ u.vg.mem = s.vg.mem ∧ Frame s u [.rbx,.rdi] := by
  cases site <;> simp only [result, wa, Nat.reduceMul] <;>
    affine_block [diffX, diffY, resultX, resultY, hp]

theorem prepare_delta (s : S) (b : Addr) (hp : s.vg.gpr .rsp = b) (rT : (⟨b,544⟩ : Region) ∈ s.vg.wr) :
    ∃ u, (∃ tr, execBlock I delta s = some (u,tr)) ∧
      u.vg.gpr .rdi = wa b 8 ∧ lhs u = load s.vg.mem b ∧
      result u = result s ∧ u.vg.mem = s.vg.mem ∧ Frame s u [.rax,.rbp,.rcx,.r10,.rdi] := by
  simp only [result, lhs, load, wa]
  affine_block [delta, hp]

theorem save_delta (adx : Bool) (s : S) (b : Addr) (hp : s.vg.gpr .rdi = wa b 8)
    (rT : (⟨b,544⟩ : Region) ∈ s.vg.wr) :
    ∃ u, (∃ tr, execBlock I ((productY adx).take 4) s = some (u,tr)) ∧
      u.vg.mem = store s.vg.mem (wa b 8) (result s) ∧ Frame s u [] := by
  unfold wa at hp
  simp only [store, result, wa, ea_comb, BitVec.reduceAdd]
  affine_block [productY, hp]

/-- A prefix of the program can be followed by any continuation. -/
def Steps (s t : S) (l : List (Prog I)) : Prop :=
  ∀ {p u}, (∃ tr, Exec I p t tr u) → ∃ tr, Exec I (l.foldr Code.seq p) s tr u

theorem Steps.cons {s t u : S} {p : Prog I} {l : List (Prog I)}
    (a : ∃ tr, Exec I p s tr t) (b : Steps t u l) : Steps s u (p :: l) := by
  intro q w e
  obtain ⟨_,a⟩ := a
  obtain ⟨_,b⟩ := b e
  exact ⟨_, .seq a b⟩

theorem Steps.pair {s t u : S} {is : List Ins} {p : Prog I}
    (a : ∃ tr, execBlock I is s = some (t,tr)) (b : ∃ tr, Exec I p t tr u) :
    Steps s u [.block is,p] := by
  obtain ⟨_,a⟩ := a
  exact Steps.cons ⟨_,.block a⟩ (Steps.cons (l := []) (t := u) b (fun e => e))

theorem mul_site (adx : Bool) (h : Active c v false s) (tab : Table c)
    {is : List Ins} {i j o : Nat} (site : MulSite adx is i j o) :
    ∃ u, Steps s u [.block is,mulCall adx] ∧ Active c (put v o (product adx (v i) (v j))) false u ∧
      u.vg.xmm = s.vg.xmm ∧ prepared u (product adx (v i) (v j)) := by
  have hi : i < 15 := by cases site <;> decide
  have hj : j < 15 := by cases site <;> decide
  obtain ⟨a,e,r,l,d,f,m,g⟩ := prepare_mul adx s c.base site h.sp h.region
  change factors adx a (load _ (c.slot i)) (load _ (c.slot j)) at f
  rw [h.slots i hi, h.slots j hj] at f
  obtain ⟨u,b,hu,x,y⟩ := call_mul adx (h.same g (by decide) m) tab _ _ (slotSource c v i hi)
    j o hj (by cases site <;> decide) r l d f
  exact ⟨u,Steps.pair e b,hu,x.trans g.xmm,y⟩

theorem sqr_site (adx : Bool) (h : Active c v false s) (tab : Table c)
    {is : List Ins} {i o : Nat} (site : SqrSite adx is i o) :
    ∃ u, Steps s u [.block is,sqrCall adx] ∧ Active c (put v o (Cross.output adx (v i))) false u ∧
      u.vg.xmm = s.vg.xmm := by
  have hi : i < 15 := by cases site <;> decide
  obtain ⟨a,e,l,d,f,m,g⟩ := prepare_sqr adx s c.base site h.sp h.region
  change squareIn adx a (load _ (c.slot i)) at f
  rw [h.slots i hi] at f
  obtain ⟨u,b,hu,x,_⟩ := call_sqr adx (h.same g (by decide) m) tab _ _ (slotSource c v i hi)
    o (by cases site <;> decide) l d f
  exact ⟨u,Steps.pair e b,hu,x.trans g.xmm⟩

theorem diff_site (adx : Bool) (h : Active c v false s) {x : Words} (px : prepared s x)
    {is : List Ins} {i o : Nat} (site : DiffSite is i o) :
    ∃ u, Steps s u [.block is,subFromCall adx] ∧ Active c (put v o (x.sub (v i))) false u ∧
      u.vg.xmm = s.vg.xmm ∧ prepared u (x.sub (v i)) := by
  obtain ⟨a,e,l,d,r,m,g⟩ := prepare_diff s c.base site h.sp
  obtain ⟨u,b,hu,y,z⟩ := call_subFrom adx (h.same g (by decide) m) x i o
    (by cases site <;> decide) (by cases site <;> decide) l d
    ⟨r.trans px.1,(g.gpr _ (by decide)).trans px.2.1,(g.gpr _ (by decide)).trans px.2.2⟩
  exact ⟨u,Steps.pair e b,hu,y.trans g.xmm,z⟩

theorem twice_site (adx : Bool) (h : Active c v false s) {x : Words} (px : prepared s x) :
    ∃ u, Steps s u [.block twice,subCall adx] ∧ Active c v false u ∧
      u.vg.xmm = s.vg.xmm ∧ prepared u ((v 6).sub x.double) := by
  obtain ⟨a,e,r,l,m,g⟩ := twice_ok s c.base 544 (List.mem_append_right _ h.region)
    (by decide) h.sp px.2.1 px.2.2
  rw [px.1] at r
  obtain ⟨u,b,hu,y,z,_⟩ := call_sub adx (h.same g (by decide) m) (v 6) x.double
    (l.trans (h.slots 6 (by decide)))
    ⟨r,(g.gpr _ (by decide)).trans px.2.1,(g.gpr _ (by decide)).trans px.2.2⟩
  exact ⟨u,Steps.pair ⟨_,e⟩ b,hu,y.trans g.xmm,z⟩

theorem delta_site (adx : Bool) (h : Active c v false s) (tab : Table c) {x : Words} (px : prepared s x) :
    ∃ u, Steps s u [.block delta,subCall adx,.block (productY adx),mulCall adx] ∧
      Active c (put (put v 2 ((v 0).sub x)) 1 (product adx (v 11) (v 5))) false u ∧
      u.vg.xmm = s.vg.xmm := by
  obtain ⟨a,e,d,l,r,m,g⟩ := prepare_delta s c.base h.sp h.region
  obtain ⟨b,f,hb,y,z,d'⟩ := call_sub adx (h.same g (by decide) m) (v 0) x
    (l.trans (by simpa [Context.slot, wa] using h.slots 0 (by decide)))
    ⟨r.trans px.1,(g.gpr _ (by decide)).trans px.2.1,(g.gpr _ (by decide)).trans px.2.2⟩
  obtain ⟨w,ew,mw,gw⟩ := save_delta adx b c.base (d'.trans d) hb.region
  rw [z.1] at mw
  have hw := hb.write gw (by decide) 2 (by decide) _ mw
  obtain ⟨t,et,rt,lt,dt,ft,mt,gt⟩ := prepare_mul adx w c.base .yh hw.sp hw.region
  change factors adx t (load _ (c.slot 11)) (load _ (c.slot 5)) at ft
  rw [hw.slots 11 (by decide), hw.slots 5 (by decide)] at ft
  obtain ⟨u,eu,hu,xu,_⟩ := call_mul adx (hw.same gt (by decide) mt) tab _ _
    (slotSource c _ 11 (by decide)) 5 1 (by decide) (by decide) rt lt dt ft
  have eg := append_run ew et
  rw [List.take_append_drop] at eg
  refine ⟨u,?_,hu,xu.trans (gt.xmm.trans (gw.xmm.trans (y.trans g.xmm)))⟩
  intro p u ep
  exact Steps.pair e f (Steps.pair eg eu ep)

end rind.x86_64.affine
