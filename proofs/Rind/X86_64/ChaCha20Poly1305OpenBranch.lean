module
public import Rind.X86_64.ChaCha20Poly1305OpenGroups
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad
open rind.spec.chacha20stream (ksOf)
open Rind.X86_64.ChaCha20Poly1305

/-!
# Rejoin the generated open branches

The setup, count and feed-forward proofs split straight-line blocks at
their logical boundaries. The generated program combines these pieces
and puts the AVX2 count correction in a separate block.
-/

namespace rind.x86_64.chacha20poly1305asm

def Runs (p : Prog I) (s t : S) := ∃ w, Exec I p s w t

namespace Runs

variable {s u t : S} {a b : Prog I} {x y : List Ins}

theorem seq (f : Runs a s u) (g : Runs b u t) : Runs (.seq a b) s t := by
  obtain ⟨_, h⟩ := f
  obtain ⟨_, k⟩ := g
  exact ⟨_, Exec.seq h k⟩

theorem split (f : Runs (.seq a b) s t) : ∃ u, Runs a s u ∧ Runs b u t := by
  obtain ⟨_, h⟩ := f
  cases h with
  | seq l r => exact ⟨_, ⟨_, l⟩, ⟨_, r⟩⟩

theorem append (f : Runs (.block x) s u) (g : Runs (.block y) u t) : Runs (.block (x ++ y)) s t := by
  obtain ⟨_, h⟩ := f
  obtain ⟨_, k⟩ := g
  cases h with
  | block l => cases k with
    | block r => exact ⟨_, Exec.block (execBlock_append_of l r)⟩

theorem cut (f : Runs (.block (x ++ y)) s t) : ∃ u, Runs (.block x) s u ∧ Runs (.block y) u t := by
  obtain ⟨_, h⟩ := f
  cases h with
  | block e =>
    rw [execBlock_append] at e
    cases a : execBlock I x s with
    | none => simp [a] at e
    | some v =>
      obtain ⟨u, w⟩ := v
      cases b : execBlock I y u with
      | none => simp [a, b] at e
      | some v =>
        obtain ⟨z, l⟩ := v
        simp [a, b] at e
        rw [e.1] at b
        exact ⟨u, ⟨_, Exec.block a⟩, ⟨_, Exec.block b⟩⟩

end Runs

namespace Interleave.Small.OpenTail

def branch : OpenTail → Prog I
  | .indexed .s64 => seqs [.block OpenSse.tail_4, Indexed.hashLoop .s64, .block OpenSse.tail64Rounds_2]
  | .indexed .s128 => seqs [.block OpenSse.tail128, Indexed.hashLoop .s128, .block OpenSse.tail128Rounds_2]
  | .indexed .s192 => seqs [.block OpenSse.tail192, .loop (Indexed.body .s192) (.vg .ne),
      .block OpenSse.tail192Rounds_2, .ite (.vg .b) (.block [])
        (seqs [.block OpenSse.tail192Rounds_3, .ite (.vg .b) (.block []) (.block OpenSse.tail192Rounds_4)]),
      .block OpenSse.tail192Finish]
  | .indexed .a128 => seqs [.block OpenAvx2.mainLoopDone_4, Indexed.hashLoop .a128, .block OpenAvx2.tail128Rounds_2]
  | .cursor .a256 => seqs [.block OpenAvx2.tail256, .block OpenAvx2.cmpq1RcxAdcq0Rcx,
      .loop (Cursor.body .a256) (.vg .ne), .block OpenAvx2.tail256Rounds_2, Cursor.remaining, .block OpenAvx2.tail256Done]
  | .cursor .a384 => seqs [.block OpenAvx2.tail384, .loop (Cursor.body .a384) (.vg .ne),
      .block OpenAvx2.tail384RoundsAndX1hash_2, Cursor.remaining, .block OpenAvx2.tail384Done]

/-- Follow the large-message arm to the branch below the full-width tail. -/
def small : Prog I → Prog I
  | .seq (.ite .a _ arms) _ => arms
  | .seq (.ite .be _ large) _ => small large
  | .seq _ rest => small rest
  | .ite (.vg .e) _ tail => small tail
  | p => p

def arms (p : Bool) : Prog I :=
  let high := if p then OpenTail.cursor .a384 else .indexed .s192
  let mid := if p then OpenTail.cursor .a256 else .indexed .s128
  let low := if p then OpenTail.indexed .a128 else .indexed .s64
  let test := if p then OpenAvx2.mainLoopDone_2 else OpenSse.tail_2
  let test' := if p then OpenAvx2.mainLoopDone_3 else OpenSse.tail_3
  seqs [.block test, .ite .a (branch high) (seqs [.block test', .ite .a (branch mid) (branch low)])]

theorem small_eq (p : Bool) : small (if p then openAvx2 else openSse) = arms p := by cases p <;> rfl

variable {s t : S} {q : OpenTail}

private theorem rejoin (h : Runs (openCode q) s t) :
    Runs (.seq (branch q) (OpenXor.suffix (paired (width q)))) s t := by
  obtain ⟨_, prep, tail⟩ := h.split
  obtain ⟨_, init, run⟩ := prep.split
  obtain ⟨_, writes, suffix⟩ := tail.split
  refine Runs.seq ?_ suffix
  cases q with
  | indexed d =>
    obtain ⟨_, cnt, rest⟩ := Runs.split (a := .block (Indexed.prepare d))
      (b := .seq (Indexed.hashLoop d) (.block (feedCode (Indexed.width d)))) run
    obtain ⟨_, loop, feed⟩ := rest.split
    have first := init.append cnt
    have last := feed.append writes
    cases d
    · exact first.seq (loop.seq last)
    · exact first.seq (loop.seq last)
    · obtain ⟨_, rounds, extra⟩ := Runs.split (a := .loop (Indexed.body .s192) (.vg .ne)) (b := Indexed.lastTwo) loop
      obtain ⟨_, check, tests⟩ := Runs.split (a := .block OpenSse.tail192Rounds_2)
        (b := .ite (.vg .b) (.block []) (seqs [.block OpenSse.tail192Rounds_3,
          .ite (.vg .b) (.block []) (.block OpenSse.tail192Rounds_4)])) extra
      exact first.seq (rounds.seq (check.seq (tests.seq last)))
    · exact first.seq (loop.seq last)
  | cursor d =>
    change Runs (.seq (.block (Cursor.prepare d ++ Cursor.adjust d))
      (.seq (.seq (.loop (Cursor.body d) (.vg .ne)) (.seq (.block (Cursor.reset d)) Cursor.remaining))
        (.block (feedCode (Cursor.width d))))) _ _ at run
    obtain ⟨_, cnt, rest⟩ := run.split
    obtain ⟨_, loop, feed⟩ := rest.split
    obtain ⟨_, rounds, more⟩ := loop.split
    obtain ⟨_, reset, hash⟩ := more.split
    have last := rounds.seq (reset.seq (hash.seq (feed.append writes)))
    cases d
    · obtain ⟨_, load, fix⟩ := cnt.cut
      exact (init.append load).seq (fix.seq last)
    · rw [show Cursor.adjust .a384 = [] from rfl, List.append_nil] at cnt
      exact (init.append cnt).seq last

/-- Complete one selected branch, the shared vector loop, and the common suffix. -/
theorem correct {b : Buffer} {st : WideFeed.Block} {i n : Nat} {kp r0 r1 : Addr}
    {key aad : List VG.Byte} {rest : List Region} (h : Entry q s b st i kp r0 r1 key aad rest) (ks : b.ks = ksOf st n)
    (range' : range (s.vg.gpr .rbx).toNat q) (fit : fits q b i) :
    ∃ t w, Exec I (.seq (branch q) (OpenXor.suffix (paired (width q)))) s w t ∧ b.Returned false s t key aad rest := by
  obtain ⟨t, _, e, ret⟩ := through_return h ks range' fit
  obtain ⟨w, run⟩ := rejoin (q := q) ⟨_, e⟩
  exact ⟨t, w, run, ret⟩

end Interleave.Small.OpenTail

end rind.x86_64.chacha20poly1305asm

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.Small.OpenTail.correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr12_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr4_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr8_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb16._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb8._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pxor_W._native.bv_decide.ax_1_43,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12a._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12b._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7a._native.bv_decide.ax_1_45] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.Small.OpenTail.correct
