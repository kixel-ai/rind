module
public import Rind.X86_64.ChaCha20Poly1305WideSave
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad
open rind.chacha20poly1305mem
open rind.spec.chacha20stream (bump)
open Rind.X86_64.ChaCha20Poly1305

/-!
# Full-width setup at a batch boundary

The previous counter supplies the next four counters or pairs. Each
saved row is readable for feed-forward, and the writes preserve the
key, original input and caller's frame.
-/

namespace rind.x86_64.chacha20poly1305asm.WideInit

open WideFeed (Block)

open Interleave.Small
open OpenXor (width data)

variable {s t : S} {p : Bool} {i : Nat} {st : Block} {b : Buffer} {kp r0 r1 : Addr}
  {key aad : List VG.Byte} {rest : List Region} {mm : Mem}

theorem outside_stack {a x sp : Addr} {o : Int} {w : Nat}
    (base : (a-sp).toNat ≤ 32) (lo : 48 ≤ (BitVec.ofInt 64 o).toNat)
    (hi : (BitVec.ofInt 64 o).toNat + w ≤ 288) (pos : 0 < w)
    (hx : (x-a).toNat < 48 ∨ 320 ≤ (x-sp).toNat) :
    w ≤ (x - (a + BitVec.ofInt 64 o)).toNat ∧ 1 ≤ (a + BitVec.ofInt 64 o - x).toNat := by
  bv_omega

theorem scratch (layout : Layout s) (out : Outside p s.vg (order p) s.vg.mem mm) :
    Buffer.Scratch s {s with vg := s.vg.withMem mm} := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, ?_⟩
  intro x hx
  change mm x = _
  rw [← Init.read_byte mm x, ← Init.read_byte s.vg.mem x]
  apply out
  intro j _
  exact outside_stack layout.base (bound p j).1 (bound p j).2.1 (by cases p <;> decide) hx

private theorem key_sep (p : Bool) (g : State) (j : Index) (o : Int)
    (ho : o = (if p then 64 else 48) ∨ o = (if p then 96 else 64)) :
    Sep (width p) (addr p g j) (spillAt g o) := by
  unfold Sep addr spillAt
  have cancel (a b c : Addr) : a+b-(a+c) = b-c := by bv_omega
  rw [cancel, cancel]
  rcases ho with rfl | rfl <;> revert p j <;> decide +kernel

private theorem slots (layout : Layout s) (frame : b.Frame s kp r0 r1 key aad rest)
    (table : Table s b) (prev : Previous p s.vg st i) (sigma : row st 0 = Table.lane 0)
    (rows : WideStore.Rows p s.vg st i id)
    (stored : ∀ j, mm.readW (addr p s.vg j) (8 * width p) = data p s.vg (reg j))
    (out : Outside p s.vg (order p) s.vg.mem mm) :
    WideStore.Slots p (s.vg.withMem mm) st i := by
  have f := scratch layout out
  have tbl := table.refresh layout f
  have rd (j : Index) := inRegions_rw (rd := s.vg.rd) (writable layout frame p j)
  cases p
  · obtain ⟨k0,k1,_⟩ := prev
    obtain ⟨⟨_,_,_,a⟩,⟨_,_,_,c⟩,⟨_,_,_,d⟩,_,_,_,e⟩ := rows
    have ctr (j : Index) : (s.vg.withMem mm).load128 (addr false s.vg j) = some (s.vg.xmm (reg j)) :=
      (ite_eq_left (rd j)).trans (congrArg some (stored j))
    have keep (o : Int) (ho : o = 48 ∨ o = 64) :
        (s.vg.withMem mm).load128 (spillAt s.vg o) = s.vg.load128 (spillAt s.vg o) := by
      have eq := out (spillAt s.vg o) 128 (fun j _ => key_sep false _ j o ho)
      simp only [State.load128, rd_withMem, wr_withMem, mem_withMem, eq]
    refine ⟨by rw [sigma]; exact tbl.load 0 (by decide), table.align _ _ (.inl rfl) (by decide),
      (keep _ (.inl rfl)).trans k0, (keep _ (.inr rfl)).trans k1,
      (ctr 3).trans (congrArg some a), (ctr 2).trans (congrArg some c),
      (ctr 1).trans (congrArg some d), (ctr 0).trans (congrArg some e), ?_⟩
    intro o ho
    apply layout.align _ _ (.inl rfl)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · obtain ⟨_,k0,k1,_⟩ := prev
    obtain ⟨⟨⟨_,_,_,a⟩,_,_,_,a'⟩,⟨⟨_,_,_,c⟩,_,_,_,c'⟩,⟨⟨_,_,_,d⟩,_,_,_,d'⟩,⟨_,_,_,e⟩,_,_,_,e'⟩ := rows
    have ctr (j : Index) : (s.vg.withMem mm).load256 (addr true s.vg j) = some (s.vg.ymm (reg j)) :=
      (ite_eq_left (rd j)).trans (congrArg some (stored j))
    have keep (o : Int) (ho : o = 64 ∨ o = 96) :
        (s.vg.withMem mm).load256 (spillAt s.vg o) = s.vg.load256 (spillAt s.vg o) := by
      have eq := out (spillAt s.vg o) 256 (fun j _ => key_sep true _ j o ho)
      simp only [State.load256, rd_withMem, wr_withMem, mem_withMem, eq]
    refine ⟨by rw [sigma]; exact tbl.pair 0 (by decide),
      (keep _ (.inl rfl)).trans k0, (keep _ (.inr rfl)).trans k1,
      (ctr 3).trans ?_, (ctr 2).trans ?_, (ctr 1).trans ?_, (ctr 0).trans ?_⟩
    all_goals simp [State.ymm, reg, a,a',c,c',d,d',e,e']

/-- State shared by the main rounds and the widest tails. -/
structure Ready (p : Bool) (s : S) (b : Buffer) (st : Block) (i : Nat)
    (kp r0 r1 : Addr) (key aad : List VG.Byte) (rest : List Region) : Prop where
  layout : Layout s
  frame : b.Frame s kp r0 r1 key aad rest
  table : Table s b
  len : st.length = 16
  rows : WideStore.Rows p s.vg st i id
  slots : WideStore.Slots p s.vg st i
  src : s.vg.gpr .rsi = b.atByte (64*i)
  left : (s.vg.gpr .rbx).toNat = b.len - 64*i
  done : b.Done s.vg.mem (64*i)
  le : 64*i ≤ b.len

theorem load (h : Boundary p s b st i kp r0 r1 key aad rest) :
    ∃ t w, execBlock I (Init.wideLoad p) s = some (t,w) ∧ WideStore.Rows p t.vg st i id ∧
      Boundary p t b st i kp r0 r1 key aad rest ∧ Buffer.Control s t ∧ t.vg.gpr = s.vg.gpr ∧
      t.vg.mem = s.vg.mem := by
  have loaded : ∃ t w, execBlock I (Init.wideLoad p) s = some (t,w) ∧ WideStore.Rows p t.vg st i id ∧
      novec t.vg = novec s.vg ∧ t.lo = s.lo ∧ t.k = s.k := by
    cases p
    · exact Init.load_sse h.size (h.prev.source h.layout h.table h.sigma (d := .s192) rfl)
    · exact Init.load_avx h.size (h.prev.source h.layout h.table h.sigma (d := .a384) rfl)
  obtain ⟨v, _, e, rows, nv, lo, _⟩ := loaded
  have regs := congrArg State.gpr nv
  have rd := congrArg State.rd nv
  have wr := congrArg State.wr nv
  have syms := congrArg State.syms nv
  have mxcsr := congrArg State.mxcsr nv
  have mem := congrArg State.mem nv
  have f : Buffer.Control s v := ⟨congrFun regs _, congrFun regs _, rd, wr, syms, lo, mxcsr⟩
  exact ⟨v, _, e, rows, h.same f (congrFun regs _) (congrFun regs _) mem, f, regs, mem⟩

theorem setup (h : Boundary p s b st i kp r0 r1 key aad rest) :
    ∃ t w, execBlock I (code p) s = some (t,w) ∧ Buffer.Scratch s t ∧ t.vg.gpr = s.vg.gpr ∧
      Ready p t (b.refresh s t) st i kp r0 r1 key aad rest := by
  obtain ⟨v, _, e, rows, hv, f, regs, mem⟩ := load h
  obtain ⟨mm, _, save, stored, out⟩ := run hv.layout hv.frame p
  let u := {v with vg := v.vg.withMem mm}
  have scratch' : Buffer.Scratch s u := by
    have g := scratch hv.layout out
    refine ⟨f.trans g.toControl, ?_⟩
    intro x hx
    rw [← mem]
    exact g.mem x (by rw [regs]; exact hx)
  exact ⟨u, _, execBlock_append_of e save, scratch', regs, h.layout.after scratch'.toControl,
    h.frame.refresh scratch', h.table.refresh h.layout scratch', h.size, rows,
    slots hv.layout hv.frame hv.table hv.prev hv.sigma rows stored out, hv.src, hv.len,
    h.done.refresh h.frame.stack scratch', h.le⟩

end rind.x86_64.chacha20poly1305asm.WideInit

/-- info: 'rind.x86_64.chacha20poly1305asm.WideInit.setup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.WideInit.setup
