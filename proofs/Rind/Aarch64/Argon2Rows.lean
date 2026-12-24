module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Aarch64.Argon2Body
@[expose] public section

open VG VG.AArch64 Rind.AArch64.Argon2 rind.aarch64.asm
open Aeneas.Std Rind.Argon2 rind.argon2 rind.argon2.low.generic.argon2
namespace rind.aarch64.argon2

def initial (b : Argon2Block) (out : Option Argon2Block) :=
  match out with
  | none => b
  | some old => low.argon2Xor b old

def Old (p : Params) (m : Mem) (out : Option Argon2Block) :=
  p.mode = (if out.isSome then 1 else 0) ∧ ∀ b, out = some b → Has m p.dst b

def prepare (sha : Bool) : Prog I :=
  .ite (.vg (.nonzero .x .x3)) (.block (feed sha true .x6 .x5)) (.block (Rind.AArch64.Argon2.store sha .x5))

theorem keep_input (p : Params) (hp : Valid p) (sha : Bool) (b : Argon2Block)
    (out : Option Argon2Block) (n : Nat) (hn : n < 4) (s : S) (hc : control sha s = cursor p true n)
    (ho : Old p s.vg.mem out) (hx : first s = packed (lines true b n false))
    (hy : second sha s = packed (lines true b n true)) :
    ∃ t f, Runs (prepare sha) s t ∧ control sha t = cursor p true n ∧
      first t = packed (lines true b n false) ∧ second sha t = packed (lines true b n true) ∧
      t.vg.mem = writes s.vg.mem (ptr p.feed true n) true f 32 ∧
      ∀ j < 32, f j = cell (initial b out) (slot true n j) := by
  obtain ⟨rr,ww⟩ := regions hc
  have h3 : s.vg.gpr .x3 = p.mode := congrArg (fun u => u.2.2.2.1) hc
  have h5 : s.vg.gpr .x5 = ptr p.feed true n := congrArg (fun u => u.2.2.2.2.2.1) hc
  have h6 : s.vg.gpr .x6 = ptr p.dst true n := congrArg (fun u => u.2.2.2.2.2.2.1) hc
  have hw : InRegions s.vg.wr (s.vg.gpr .x5) 256 := by
    rw [ww,h5]; exact sub_window hp.feed true n hn
  have test : I.eval (.vg (.nonzero .x .x3)) s = some (s.vg.gpr .x3 != 0) := rfl
  rw [h3, ho.1] at test
  cases out with
  | none =>
    obtain ⟨t, e, c, a, d, w⟩ := store_spec sha .x5 s _ _ hx hy hw
    obtain ⟨tr, run⟩ := block e
    rw [h5] at w
    exact ⟨t, _, ⟨_, .iteF test run⟩, c.trans hc, a, d, w, values_lines true b n⟩
  | some old =>
    obtain ⟨t, e, c, a, d, w⟩ := feed_spec sha true s _ _ hx hy
      (by simp only [↓reduceIte, rr, h6]; exact sub_window (readable hp.dst) true n hn) hw
      (by simp only [↓reduceIte, h5,h6]; exact separate hp.feed_dst true n hn)
    obtain ⟨tr, run⟩ := block e
    simp only [↓reduceIte, h5, h6] at w
    refine ⟨t, _, ⟨_, .iteT test run⟩, c.trans hc, a, d, w, ?_⟩
    intro j hj
    rw [combined, values_lines _ _ _ _ hj, source_slot, ho.2 old rfl _ (slot_lt _ hn hj),
      initial, cell_xor _ _ _ (slot_lt _ hn hj)]

def Rows (p : Params) (sha : Bool) (m : Mem) (x y : Argon2Block) (out : Option Argon2Block)
    (n : Nat) (s : S) :=
  control sha s = cursor p true n ∧ Unchanged p m s.vg.mem ∧
  Has s.vg.mem p.left x ∧ Has s.vg.mem p.right y ∧ Old p s.vg.mem out ∧
  Done s.vg.mem p.buf true n (phase true (low.argon2Xor x y)) ∧
  Done s.vg.mem p.feed true n (initial (low.argon2Xor x y) out)

theorem row_body (p : Params) (hp : Valid p) (sha : Bool) (m : Mem) (x y : Argon2Block)
    (out : Option Argon2Block) (n : Nat) (hn : n < 4) (s : S) (h : Rows p sha m x y out n s) :
    ∃ t, Runs (rowBody sha) s t ∧ Rows p sha m x y out (n+1) t ∧
      I.eval (.flags .ne) t = some (decide (n+1 < 4)) := by
  obtain ⟨hc, hu, hx, hy, ho, hb, hf⟩ := h
  have rr := (regions hc).1
  have h1 : s.vg.gpr .x1 = ptr p.left true n := congrArg (fun u => u.2.1) hc
  have h2 : s.vg.gpr .x2 = ptr p.right true n := congrArg (fun u => u.2.2.1) hc
  obtain ⟨u, eu, su, ax, ay⟩ := input_spec sha s
    (by rw [rr,h1]; exact sub_window hp.left true n hn)
    (by rw [rr,h2]; exact sub_window hp.right true n hn)
  let b := low.argon2Xor x y
  have sl := slice_spec true n (input s) b (by
    intro j hj
    rw [input, h1, h2, source_slot, source_slot, hx _ (slot_lt _ hn hj), hy _ (slot_lt _ hn hj)]
    exact (cell_xor _ _ _ (slot_lt _ hn hj)).symm)
  rw [sl] at ax ay
  obtain ⟨cu, mu⟩ := unchanged_saved su
  obtain ⟨v, f, ev, cv, fx, fy, mv, ef⟩ := keep_input p hp sha b out n hn u (cu.trans hc) (mu.symm ▸ ho) ax ay
  obtain ⟨w, ew, wx, wy, sw⟩ := rounds_spec sha _ _ v fx fy
  rw [phase_line _ _ hn] at wx wy
  obtain ⟨cw, mw⟩ := unchanged_saved sw
  have hw := cw.trans cv
  have h4 : w.vg.gpr .x4 = ptr p.buf true n := congrArg (fun u => u.2.2.2.2.1) hw
  obtain ⟨r, er, cr, _, _, mr⟩ := store_spec sha .x4 w _ _ wx wy
    (by rw [(regions hw).2,h4]; exact sub_window hp.buf true n hn)
  obtain ⟨t, et, ct, mt, zt⟩ := tick sha p true n hn r (cr.trans hw)
  refine ⟨t, (block eu).seq (ev.seq (block (chain (chain ew er) et))), ?_, zt⟩
  unfold Rows
  rw [mt, mr, h4, mw, mv, mu]
  exact ⟨ct, (hu.more (.inr (.inr rfl)) hn).more (.inr (.inl rfl)) hn,
    Has.keep hp.buf_left (Has.keep hp.feed_left hx hn) hn,
    Has.keep hp.buf_right (Has.keep hp.feed_right hy hn) hn,
    ⟨ho.1, fun z hz => Has.keep hp.buf_dst (Has.keep hp.feed_dst (ho.2 z hz) hn) hn⟩,
    written (Done.keep hp.scratch.symm hb hn (by omega)) hn (values_lines true (phase true b) n),
    Done.keep hp.scratch (written hf hn ef) hn (by omega)⟩

end rind.aarch64.argon2
