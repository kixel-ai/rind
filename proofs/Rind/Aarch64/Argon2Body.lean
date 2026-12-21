module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Aarch64.Argon2Loops
@[expose] public section

open VG VG.AArch64 Rind.AArch64.Argon2 rind.aarch64.asm
open Aeneas.Std Rind.Argon2 rind.argon2 rind.argon2.low.generic.argon2
namespace rind.aarch64.argon2

def Perms (p : Params) := p.info.2.1 ++ p.info.2.2.1

def Apart (a b : Addr) := Region.Disjoint ⟨a,1024⟩ ⟨b,1024⟩
theorem Apart.symm {a b} (h : Apart a b) : Apart b a := fun x hx hy => h x hy hx

structure Valid (p : Params) : Prop where
  left : InRegions (Perms p) p.left 1024
  right : InRegions (Perms p) p.right 1024
  dst : InRegions p.info.2.2.1 p.dst 1024
  buf : InRegions p.info.2.2.1 p.buf 1024
  feed : InRegions p.info.2.2.1 p.feed 1024
  scratch : Apart p.buf p.feed
  buf_left : Apart p.buf p.left
  buf_right : Apart p.buf p.right
  buf_dst : Apart p.buf p.dst
  feed_left : Apart p.feed p.left
  feed_right : Apart p.feed p.right
  feed_dst : Apart p.feed p.dst

theorem readable {p : Params} {a} (h : InRegions p.info.2.2.1 a 1024) : InRegions (Perms p) a 1024 := by
  obtain ⟨r, hr, hc⟩ := h
  exact ⟨r, List.mem_append_right _ hr, hc⟩

def Unchanged (p : Params) (before after : Mem) :=
  ∀ a, ¬ Region.Contains ⟨p.dst,1024⟩ a 1 → ¬ Region.Contains ⟨p.buf,1024⟩ a 1 →
    ¬ Region.Contains ⟨p.feed,1024⟩ a 1 → after a = before a

theorem Unchanged.more {p : Params} {m t : Mem} (h : Unchanged p m t) {a : Addr}
    (ha : a = p.dst ∨ a = p.buf ∨ a = p.feed) {rows n f} (hn : n < 4) :
    Unchanged p m (writes t (ptr a rows n) rows f 32) := by
  intro x hd hb hf
  have hh : ¬ Region.Contains ⟨a,1024⟩ x 1 := by rcases ha with rfl|rfl|rfl <;> assumption
  suffices ∀ k ≤ 32, writes t (ptr a rows n) rows f k x = m x from this 32 (by decide)
  intro k hk
  induction k with
  | zero => exact h x hd hb hf
  | succ k ih =>
    rw [writes, addr_slot, write_other, ih (by omega)]
    have hs := slot_lt rows hn (show k < 32 by omega)
    simp only [Region.Contains] at hh
    bv_omega

theorem unchanged_saved {sha : Bool} {s t : S} (h : saved sha t = saved sha s) :
    control sha t = control sha s ∧ t.vg.mem = s.vg.mem := by
  simp only [control, saved, Prod.mk.injEq] at *
  tauto

theorem regions {p : Params} {rows n sha} {s : S} (h : control sha s = cursor p rows n) :
    s.vg.rd ++ s.vg.wr = Perms p ∧ s.vg.wr = p.info.2.2.1 := by
  simp only [control, cursor, Prod.mk.injEq] at h
  have he := h.2.2.2.2.2.2.2.2.2.1
  rw [Perms, ← he]; exact ⟨rfl, rfl⟩

def Cols (p : Params) (sha : Bool) (m : Mem) (b z : Argon2Block) (n : Nat) (s : S) :=
  control sha s = cursor p false n ∧ Unchanged p m s.vg.mem ∧
  Has s.vg.mem p.buf b ∧ Has s.vg.mem p.feed z ∧
  Done s.vg.mem p.dst false n (low.argon2Xor (phase false b) z)

theorem column_body (p : Params) (hp : Valid p) (sha : Bool) (m : Mem) (b z : Argon2Block)
    (n : Nat) (hn : n < 4) (s : S) (h : Cols p sha m b z n s) :
    ∃ t, Runs (colBody sha) s t ∧ Cols p sha m b z (n+1) t ∧
      I.eval (.flags .ne) t = some (decide (n+1 < 4)) := by
  obtain ⟨hs,hu,hb,hz,hd⟩ := h
  have hr := (regions hs).1
  have h4 : s.vg.gpr .x4 = ptr p.buf false n := congrArg (fun u => u.2.2.2.2.1) hs
  obtain ⟨u, gu, su, fx, fy⟩ := gather_spec sha s (by rw [hr,h4]; exact sub_window (readable hp.buf) false n hn)
  have sl := slice_spec false n (source s.vg.mem (s.vg.gpr .x4)) b (by
    intro j hj; rw [h4, source_slot, hb _ (slot_lt _ hn hj)])
  rw [sl] at fx fy
  obtain ⟨v, rv, ax, ay, sv⟩ := rounds_spec sha (lines false b n false) (lines false b n true) u fx fy
  rw [phase_line _ _ hn] at ax ay
  obtain ⟨hc,hm⟩ := unchanged_saved (sv.trans su)
  have hv := hc.trans hs
  obtain ⟨rr,ww⟩ := regions hv
  have h0 : v.vg.gpr .x0 = ptr p.dst false n := congrArg Prod.fst hv
  have h5 : v.vg.gpr .x5 = ptr p.feed false n := congrArg (fun u => u.2.2.2.2.2.1) hv
  obtain ⟨w, ew, cw, _, _, mw⟩ := feed_spec sha false v _ _ ax ay
    (by simp only [Bool.false_eq_true, ↓reduceIte, h5, rr]; exact sub_window (readable hp.feed) false n hn)
    (by simp only [Bool.false_eq_true, ↓reduceIte, h0, ww]; exact sub_window hp.dst false n hn)
    (by simp only [Bool.false_eq_true, ↓reduceIte, h0, h5]; exact separate hp.feed_dst.symm false n hn)
  obtain ⟨t, bt, ct, mt, zt⟩ := tick sha p false n hn w (cw.trans hv)
  refine ⟨t, block (chain (chain (chain gu rv) ew) bt), ?_, zt⟩
  simp only [Bool.false_eq_true, ↓reduceIte, h0, h5, hm] at mw
  unfold Cols
  rw [mt, mw]
  refine ⟨ct, hu.more (.inl rfl) hn, Has.keep hp.buf_dst.symm hb hn, Has.keep hp.feed_dst.symm hz hn,
    written hd hn ?_⟩
  intro j hj
  rw [combined, values_lines _ _ _ _ hj, source_slot, hz _ (slot_lt _ hn hj), cell_xor _ _ _ (slot_lt _ hn hj)]

end rind.aarch64.argon2
