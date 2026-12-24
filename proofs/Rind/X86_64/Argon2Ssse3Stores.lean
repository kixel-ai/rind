module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Argon2Ssse3Groups
@[expose] public section

open VG VG.X86_64 Rind.X86_64.Argon2Ssse3 rind.x86_64.asm
open Rind.X86_64.Argon2Avx2 (reg group mi)
open Rind.Argon2.Ssse3
namespace rind.x86_64.argon2ssse3asm

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def Away (s t : S) (p : Addr) (n : Nat) :=
  ∀ y, n ≤ (y - p).toNat → t.vg.mem y = s.vg.mem y

variable {s t u : S} {p q : Addr} {n m : Nat}

theorem Away.trans (h : Away s t p n) (k : Away t u p n) : Away s u p n :=
  fun y hy => (k y hy).trans (h y hy)

theorem Away.cell_eq (h : Away s t p n) (sep : Region.Disjoint ⟨q,m⟩ ⟨p,n⟩)
    (i : Nat) (hi : 16*i+16 ≤ m) : cell t q i = cell s q i := by
  have hc : Region.Contains ⟨q,m⟩ (ptr q i) 16 := by
    simp only [Region.Contains, ptr, add_sub_left, BitVec.toNat_ofNat]
    omega
  unfold cell Mem.readW
  rw [rind.asm.read_in hc (fun x hx => h x (rind.asm.outside (sep _ hx)))]

theorem away_ptr {i : Nat} (hi : 16*i+16 ≤ n) (y : Addr) (h : n ≤ (y-p).toNat) :
    16 ≤ (y - ptr p i).toNat := by unfold ptr; bv_omega

theorem sep_flip (h : Region.Disjoint ⟨p,n⟩ ⟨q,m⟩) : Region.Disjoint ⟨q,m⟩ ⟨p,n⟩ :=
  fun x hx hy => h x hy hx

/-- A scatter writes only its selected slots and leaves the other slots alone. -/
structure Writes (s t : S) (p : Addr) (n : Nat) (idx : Slot → Nat) (f : Slot → Vector) : Prop where
  away : Away s t p n
  hit : ∀ j, cell t p (idx j) = f j
  miss : ∀ k < 128, (∀ j, k ≠ idx j) → cell t p k = cell s p k

theorem writes {idx : Slot → Nat} {f : Slot → Vector}
    (lim : ∀ j, 16 * idx j + 16 ≤ n) (hn : n ≤ 2048)
    (hit : ∀ j, cell t p (idx j) = f j)
    (off : ∀ y, (∀ j, 16 ≤ (y - ptr p (idx j)).toNat) → t.vg.mem y = s.vg.mem y) :
    Writes s t p n idx f := by
  refine ⟨fun y hy => off y (fun j => away_ptr (lim j) y hy), hit, ?_⟩
  intro k hk ne
  unfold cell Mem.readW
  rw [read_congr s.vg.mem t.vg.mem _ _ (by
    intro i hi
    apply off
    intro j
    have := lim j
    have := ne j
    unfold ptr
    bv_omega)]

theorem fixed_write (s : S) (a : Addr) (x : Vector) : Fixed s (write s a x) :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def feed (s : S) (mode : Bool) (i : Fin 8) (j : Slot) :=
  if mode then value s j ^^^ cell s (s.vg.gpr .rdi) (ix false i j).val else value s j

theorem save_group (b : Bounds s) (i : Fin 8) (a : At s (pos false i) t) (mode : Bool) :
    ∃ u, Block (group (save mode)) t u ∧ At s (pos false i) u ∧
      (∀ j, value u j = value t j) ∧
      Writes t u (s.vg.gpr .rsp) 2048 (fun j => (ix false i j).val+64) (feed t mode i) := by
  let P := fun u => At s (pos false i) u ∧ (∀ j, value u j = value t j) ∧
    Away t u (s.vg.gpr .rsp) 2048
  let idx := fun j => (ix false i j).val + 64
  have step (u : S) (j : Slot) (hp : P u) (_ : True) :
      ∃ w, Block (save mode j) u w ∧ P w ∧ (∀ k : Slot, k ≠ j → True → True) ∧
      w.vg.mem = u.vg.mem.writeW (ptr (s.vg.gpr .rsp) (idx j)) (feed t mode i j) := by
    obtain ⟨ctx, regs, away⟩ := hp
    let z := ix false i j
    let d := ptr (s.vg.gpr .rsp) (idx j)
    have ea : u.vg.ea (mi .rsp (16 * ((j.val + 64 : Nat) : Int))) = d := by
      rw [ea_ptr u .rsp _ _ (j.val+64) (ctx.regs .rsp (by decide)) ctx.idx]
      simp [d, idx, ix, stride, Nat.add_assoc]
    have dest := ctx.stack b (idx j) (by unfold idx; omega)
    have al := aligned_ptr _ (idx j) (b.align .rsp (by decide))
    have keep (v : Vector) : Away t (write u d v) (s.vg.gpr .rsp) 2048 :=
      away.trans (fun y hy => write_other _ d 16 v y (away_ptr (by unfold idx; omega) y hy))
    cases mode
    · have r := store_step u (reg j) .rsp _ d ea al dest
      refine ⟨_, r, ⟨ctx.keep (fixed_write _ _ _) rfl, regs, keep _⟩,
        fun _ _ h => h, ?_⟩
      change u.vg.mem.writeW d (value u j) = u.vg.mem.writeW d (value t j)
      rw [regs]
    · have mv : Block [Rind.X86_64.Argon2Ssse3.x (.bin .movdqa .xmm8 (reg j))] u
          (put u .xmm8 (value u j)) := by apply single; rfl
      have x := xor_step (put u .xmm8 (value u j)) .xmm8 .rdi j.val (ptr (s.vg.gpr .rdi) z.val)
        (ea_ptr u .rdi _ _ _ (ctx.regs .rdi (by decide)) ctx.idx)
        (aligned_ptr _ _ (b.align .rdi (by decide))) (ctx.dest b z).read
      let w := put (put u .xmm8 (value u j)) .xmm8 (value u j ^^^ cell u (s.vg.gpr .rdi) z.val)
      have r := store_step w .xmm8 .rsp (16 * ((j.val+64 : Nat) : Int)) d ea al dest
      have fw : Fixed u w := (put_fixed u .xmm8 _ (by decide) (by decide)).trans (put_fixed _ _ _ (by decide) (by decide))
      refine ⟨_, mv.append (x.append r), ⟨ctx.keep (fw.trans (fixed_write _ _ _)) rfl, ?_, keep _⟩,
        fun _ _ h => h, ?_⟩
      · intro k
        change w.vg.xmm (reg k) = _
        rw [show w = put (put u .xmm8 (value u j)) .xmm8 _ from rfl, read_put, ite_eq_right (reg_other k).1, read_put, ite_eq_right (reg_other k).1]
        exact regs k
      · change u.vg.mem.writeW d (w.vg.xmm .xmm8) = u.vg.mem.writeW d _
        have old := away.cell_eq (b.apart .rdi (by decide)) z.val (by omega)
        simp only [w, read_put, ↓reduceIte, old, regs, feed, a.regs .rdi (by decide)]
        rfl
  obtain ⟨u, run, ⟨ctx, regs, _⟩, hit, off⟩ := store_all (save mode) P (fun _ _ => True)
    (s.vg.gpr .rsp) idx (feed t mode i) (by intro j; unfold idx; omega)
    (by intro j k h; apply distinct false i; exact Nat.add_right_cancel h) step t
    ⟨a, fun _ => rfl, fun _ _ => rfl⟩ (fun _ => trivial)
  exact ⟨u, run, ctx, regs, writes (by intro j; omega) (by decide) hit off⟩

end rind.x86_64.argon2ssse3asm

namespace rind.x86_64.argon2ssse3asm

variable {s t : S}

theorem spill_rows (b : Bounds s) (i : Fin 8) (a : At s (pos false i) t) :
    ∃ u, Block (group (emit false)) t u ∧ At s (pos false i) u ∧
      Writes t u (s.vg.gpr .rsp) 2048 (fun j => (ix false i j).val) (value t) := by
  let idx := fun j => (ix false i j).val
  have step (u : S) (j : Slot) (ctx : At s (pos false i) u) (hj : value u j = value t j) :
      ∃ w, Block (emit false j) u w ∧ At s (pos false i) w ∧
      (∀ k, k ≠ j → value u k = value t k → value w k = value t k) ∧
      w.vg.mem = u.vg.mem.writeW (ptr (s.vg.gpr .rsp) (idx j)) (value t j) := by
    have r := store_step u (reg j) .rsp (16 * (j.val : Int)) (ptr (s.vg.gpr .rsp) (idx j))
      (ea_ptr u .rsp _ _ j.val (ctx.regs .rsp (by decide)) ctx.idx)
      (aligned_ptr _ _ (b.align .rsp (by decide))) (ctx.stack b _ (by unfold idx; omega))
    refine ⟨_, r, ctx.keep (fixed_write _ _ _) rfl, fun _ _ h => h, ?_⟩
    rw [← hj]
    rfl
  obtain ⟨u, run, ctx, hit, off⟩ := store_all (emit false) (At s (pos false i))
    (fun u j => value u j = value t j) (s.vg.gpr .rsp) idx (value t)
    (by intro j; unfold idx; omega) (distinct false i) step t a (fun _ => rfl)
  exact ⟨u, run, ctx, writes (by intro j; omega) (by decide) hit off⟩

def output (s t : S) (i : Fin 8) (j : Slot) :=
  value t j ^^^ cell t (s.vg.gpr .rsp) ((ix true i j).val + 64)

theorem emit_columns (b : Bounds s) (i : Fin 8) (a : At s (pos true i) t) :
    ∃ u, Block (group (emit true)) t u ∧ At s (pos true i) u ∧
      Writes t u (s.vg.gpr .rdi) 1024 (fun j => (ix true i j).val) (output s t i) := by
  let idx := fun j => (ix true i j).val
  let P := fun u => At s (pos true i) u ∧ Away t u (s.vg.gpr .rdi) 1024
  have step (u : S) (j : Slot) (hp : P u) (hj : value u j = value t j) :
      ∃ w, Block (emit true j) u w ∧ P w ∧
      (∀ k, k ≠ j → value u k = value t k → value w k = value t k) ∧
      w.vg.mem = u.vg.mem.writeW (ptr (s.vg.gpr .rdi) (idx j)) (output s t i j) := by
    obtain ⟨ctx, away⟩ := hp
    let z := ix true i j
    let d := ptr (s.vg.gpr .rdi) (idx j)
    have ea : u.vg.ea (mi .rsp (16 * ((8*j.val+64 : Nat) : Int))) =
        ptr (s.vg.gpr .rsp) (z.val+64) := by
      rw [ea_ptr u .rsp _ _ (8*j.val+64) (ctx.regs .rsp (by decide)) ctx.idx]
      simp [z, ix, stride, Nat.add_assoc]
    have x := xor_step u (reg j) .rsp (8*j.val + 64) _ ea (aligned_ptr _ _ (b.align .rsp (by decide))) (ctx.stack b _ (by omega)).read
    let v := put u (reg j) (value u j ^^^ cell u (s.vg.gpr .rsp) (z.val+64))
    have r := store_step v (reg j) .rdi (16 * ((8*j.val : Nat) : Int)) d
      (ea_ptr v .rdi _ _ (8*j.val) (ctx.regs .rdi (by decide)) ctx.idx)
      (aligned_ptr _ _ (b.align .rdi (by decide))) (ctx.dest b z)
    have fv : Fixed u v := reg_fixed _ _ _
    refine ⟨_, x.append r, ⟨ctx.keep (fv.trans (fixed_write _ _ _)) rfl,
      away.trans (fun y hy => write_other _ d 16 _ y (away_ptr (by unfold idx; omega) y hy))⟩,
      ?_, ?_⟩
    · intro k hk e
      change v.vg.xmm (reg k) = _
      simp only [v, read_put, reg_inj.eq_iff, hk, ↓reduceIte]
      exact e
    · change u.vg.mem.writeW d (v.vg.xmm (reg j)) = u.vg.mem.writeW d _
      have eq := away.cell_eq (sep_flip (b.apart .rdi (by decide))) (z.val+64) (by omega)
      simp only [v, read_put, ↓reduceIte, eq, hj, output, z]
  obtain ⟨u, run, ⟨ctx, _⟩, hit, off⟩ := store_all (emit true) P
    (fun u j => value u j = value t j) (s.vg.gpr .rdi) idx (output s t i)
    (by intro j; unfold idx; omega) (distinct true i) step t ⟨a, fun _ _ => rfl⟩ (fun _ => rfl)
  exact ⟨u, run, ctx, writes (by intro j; omega) (by decide) hit off⟩

end rind.x86_64.argon2ssse3asm
