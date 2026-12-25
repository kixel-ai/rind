module
public import Rind.X86_64.Sha2Feed
import VerifiedGarbage.Proof.Framework.AddrArith
@[expose] public section

/-! # One outer iteration of the two scalar SHA-2 programs -/

open VG VG.X86_64 Rind.X86_64.Sha2 rind.x86_64.asm rind.spec

namespace rind.x86_64.sha2asm

abbrev Block (p : Path) := List (BitVec (8*p.bytes))

def ring (p : Path) (sp : Addr) : Region := ⟨sp, 16*p.bytes⟩

def Data : (p : Path) → Block p → S → Prop
  | .scalar256, M, s => Scalar.Data .sha256 (s.vg.syms Path.scalar256.name) M s
  | .scalar512, M, s => Scalar.Data .sha512 (s.vg.syms Path.scalar512.name) M s

def core : Path → Prog I
  | .scalar256 => Scalar.program .sha256
  | .scalar512 => Scalar.program .sha512

def transform : (p : Path) → Block p → Block p → Block p
  | .scalar256, M, H => Scalar.work .sha256 M H 64
  | .scalar512, M, H => Scalar.work .sha512 M H 80

def compress (p : Path) (H M : Block p) : Block p :=
  List.zipWith (· + ·) (transform p M H) H

theorem compress512 (H M : List (BitVec 64)) :
    compress .scalar512 H M = fips512.compressBlock H M := rfl

theorem core_run {p : Path} {s : S} {M : Block p} (h : Data p M s) :
    ∃ t u, Exec I (core p) s t u ∧ result p u = transform p M (working (8*p.bytes) s 0) ∧
      context u = context s ∧ VG.Frame [ring p (s.vg.gpr .rsp)] s.vg.mem u.vg.mem := by
  cases p with
  | scalar256 => exact Scalar.rounds_run (a := .sha256) (M := M) (s := s) h
  | scalar512 => exact Scalar.rounds_run (a := .sha512) (M := M) (s := s) h

theorem core_trace {p : Path} {s s' u u' : S} {t t' : List Leak} {M M' : Block p}
    (h : Data p M s) (h' : Data p M' s') (ha : taint.Agree [p.name] input s s')
    (he : Exec I (core p) s t u) (he' : Exec I (core p) s' t' u') : t = t' := by
  cases p with
  | scalar256 => exact (Scalar.trace (a := .sha256) (M := M) (M' := M') h h' ha he he').1
  | scalar512 => exact (Scalar.trace (a := .sha512) (M := M) (M' := M') h h' ha he he').1

theorem block_exec {p : Path} {s v u : S} {t t' : List Leak} (h : Exec I (core p) s t v)
    (e : execBlock I (feedForward p) v = some (u, t')) : Exec I (block p) s (t ++ t') u := by
  cases p <;> cases h with
  | seq x y => rw [List.append_assoc]; exact .seq x (.seq y (.block e))

theorem width (p : Path) : 8*p.bytes = 32 ∨ 8*p.bytes = 64 := by cases p <;> decide

theorem state_in {n : Nat} (hn : n = 32 ∨ n = 64) (a : Addr) (i : Nat) (hi : i < 8) :
    (stateRegion a n).Contains (atWord a n i) (n/8) := by
  rcases hn with rfl | rfl <;>
    simp only [stateRegion, Region.Contains, atWord, Offset.add_sub_cancel_left, BitVec.toNat_ofNat,
      Nat.reduceDiv] <;> omega

theorem snapshot_write {n : Nat} (hn : n = 32 ∨ n = 64) (a : Addr) (m : Mem)
    (H : List (BitVec n)) (len : H.length = 8) :
    snapshot n (writeBack n m a H 8) a = H := by
  have stored := (writeBack_ok hn m a H 8 le_rfl).2
  apply List.ext_getElem
  · simp [snapshot, len]
  intro i hi hj
  simp only [snapshot, List.getElem_map, List.getElem_range]
  rw [stored i (by omega), getElem!_pos H i hj]

theorem snapshot_keep {n : Nat} (hn : n = 32 ∨ n = 64) {a : Addr} {m m' : Mem} {rs : List Region}
    (hf : VG.Frame rs m m') (hd : ∀ r ∈ rs, (stateRegion a n).Disjoint r) :
    snapshot n m' a = snapshot n m a := by
  apply List.map_congr_left
  intro i hi
  exact hf.readW (state_in hn a i (List.mem_range.mp hi)) hd (by omega)

structure BlockInput (p : Path) (M H : Block p) (s : S) (a stop : Addr) : Prop where
  data : Data p M s
  regs : working (8*p.bytes) s 0 = H
  state : snapshot (8*p.bytes) s.vg.mem a = H
  sep : (stateRegion a (8*p.bytes)).Disjoint (ring p (s.vg.gpr .rsp))
  feed : FeedData p s a stop

def changes (p : Path) (sp a : Addr) := [ring p sp, stateRegion a (8*p.bytes)]

structure BlockOutput (p : Path) (H : Block p) (s u : S) (a stop : Addr) : Prop where
  regs : working (8*p.bytes) u 0 = H
  state : snapshot (8*p.bytes) u.vg.mem a = H
  frame : VG.Frame (changes p (s.vg.gpr .rsp) a) s.vg.mem u.vg.mem
  next : u.vg.gpr .rsi = advance p (s.vg.gpr .rsi)
  test : I.eval (.vg .b) u = some (decide ((advance p (s.vg.gpr .rsi)).toNat < stop.toNat))
  stack : u.vg.gpr .rsp = s.vg.gpr .rsp
  rd : u.vg.rd = s.vg.rd
  wr : u.vg.wr = s.vg.wr
  sym : u.vg.syms = s.vg.syms
  lo : u.lo = s.lo

private theorem feed_keep {p : Path} {s u : S} {a stop : Addr} (h : FeedData p s a stop)
    (hc : context u = context s) (hf : VG.Frame [ring p (s.vg.gpr .rsp)] s.vg.mem u.vg.mem) :
    FeedData p u a stop := by
  simp only [context, Prod.mk.injEq] at hc
  obtain ⟨sp, _, rd, wr, _⟩ := hc
  have read (k : Nat) (hk : k ≤ 16) :
      u.vg.mem.readW (metadata p (s.vg.gpr .rsp) k) 64 =
        s.vg.mem.readW (metadata p (s.vg.gpr .rsp) k) 64 := by
    apply Mem.readW_congr
    intro i hi
    apply hf
    simp only [List.mem_singleton, forall_eq, ring, metadata, Region.Contains, BitVec.add_assoc,
      ← BitVec.ofNat_add, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
    cases p <;> simp only [Path.bytes, reduceCtorEq, ↓reduceIte] <;> omega
  constructor <;> simp only [sp, rd, wr, read 0 (by decide), read 16 le_rfl]
  · exact h.state
  · exact h.addr
  · exact h.limit
  · exact h.ptr
  · exact h.last

theorem block_run {p : Path} {M H : Block p} {s : S} {a stop : Addr} (h : BlockInput p M H s a stop) :
    ∃ t u, Exec I (block p) s t u ∧ BlockOutput p (compress p H M) s u a stop ∧
      ∃ tc v, Exec I (core p) s tc v ∧ t = tc ++ feedLeaks p (s.vg.gpr .rsp) a := by
  obtain ⟨tc, v, ec, work, ctx, frame⟩ := core_run h.data
  obtain ⟨u, ef, fed⟩ := feed_run p v a stop (feed_keep h.feed ctx frame)
  have same := snapshot_keep (width p) (a := a) frame (by simpa using h.sep)
  have sum := fed.sum
  rw [accumulated, work, h.regs, same, h.state] at sum
  simp only [context, Prod.mk.injEq] at ctx
  obtain ⟨sp, si, rd, wr, sym, lo⟩ := ctx
  refine ⟨_, u, block_exec ec ef, ⟨sum, ?_, ?_, ?_, ?_, fed.stack.trans sp, fed.rd.trans rd,
    fed.wr.trans wr, fed.sym.trans sym, fed.lo.trans lo⟩, tc, v, ec, by rw [sp]⟩
  · rw [fed.mem, snapshot_write (width p) _ _ _ (by simp [working])]
    exact sum
  · rw [fed.mem]
    exact (frame.mono (by simp [changes])).trans
      ((writeBack_ok (width p) _ _ _ 8 le_rfl).1.mono (by simp [changes]))
  · rw [fed.next, si]
  · rw [fed.test, si]

theorem block_trace {p : Path} {M H M' H' : Block p} {s s' u u' : S} {a stop : Addr}
    {t t' : List Leak} (h : BlockInput p M H s a stop) (h' : BlockInput p M' H' s' a stop)
    (ha : taint.Agree [p.name] input s s')
    (e : Exec I (block p) s t u) (e' : Exec I (block p) s' t' u') : t = t' := by
  obtain ⟨_, _, f, _, _, _, ec, eq⟩ := block_run h
  obtain ⟨_, _, f', _, _, _, ec', eq'⟩ := block_run h'
  rw [(exec_det e f).1, (exec_det e' f').1, eq, eq', core_trace h.data h'.data ha ec ec',
    ha.1.1 .rsp (by decide)]

end rind.x86_64.sha2asm
