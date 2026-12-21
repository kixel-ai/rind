module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Argon2Ssse3Steps
@[expose] public section

open VG VG.X86_64 Rind.X86_64.Argon2Ssse3 rind.x86_64.asm
open Rind.X86_64.Argon2Avx2 (reg group)
open Rind.Argon2.Ssse3
namespace rind.x86_64.argon2ssse3asm

abbrev Slot := Fin 8

def value (s : S) (j : Slot) := s.vg.xmm (reg j)
def cell (s : S) (p : Addr) (i : Nat) := s.vg.mem.readW (ptr p i) 128

theorem reg_inj : Function.Injective reg := by unfold Function.Injective; decide +kernel

theorem reg_other (j : Slot) : reg j ≠ .xmm8 ∧ reg j ≠ .xmm10 ∧ reg j ≠ .xmm11 := by
  revert j
  decide +kernel

theorem put_fixed (s : S) (r : XReg) (x : Vector) (h : r ≠ .xmm10) (k : r ≠ .xmm11) :
    Fixed s (put s r x) := by
  refine ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [read_put, ite_eq_right h.symm]
  · rw [read_put, ite_eq_right k.symm]

theorem reg_fixed (s : S) (j : Slot) (x : Vector) : Fixed s (put s (reg j) x) :=
  put_fixed s _ _ (reg_other j).2.1 (reg_other j).2.2

/-- The values of all eight registers after the eight loads. -/
theorem fetch_all (ops : Slot → List Ins) (P : S → Prop) (f : Slot → Vector)
    (step : ∀ s j, P s → ∃ t, Block (ops j) s t ∧ P t ∧
      ∀ k, value t k = if k = j then f j else value s k)
    (s : S) (hs : P s) : ∃ t, Block (group ops) s t ∧ P t ∧ ∀ k, value t k = f k := by
  suffices aux : ∀ (js : List Slot) (s : S), P s → ∃ t, Block (js.flatMap ops) s t ∧ P t ∧
      ∀ k, value t k = if k ∈ js then f k else value s k by
    obtain ⟨t, h, p, e⟩ := aux (List.finRange 8) s hs
    exact ⟨t, h, p, fun k => by simpa using e k⟩
  intro js
  induction js with
  | nil => exact fun s h => ⟨s, ⟨[], rfl⟩, h, fun _ => by simp⟩
  | cons j js ih =>
    intro s h
    obtain ⟨u, b, p, e⟩ := step s j h
    obtain ⟨t, c, q, a⟩ := ih u p
    refine ⟨t, b.append c, q, fun k => ?_⟩
    simp only [a, e, List.mem_cons]
    by_cases hkj : k = j
    · subst k; simp
    · by_cases hmem : k ∈ js <;> simp [hkj, hmem]

/-- Store one group. Each step preserves the precondition for the as-yet
unconsumed registers. No address outside the eight writes can change. -/
theorem store_all (ops : Slot → List Ins) (P : S → Prop) (Q : S → Slot → Prop)
    (p : Addr) (idx : Slot → Nat) (f : Slot → Vector)
    (bound : ∀ j, idx j < 128) (inj : Function.Injective idx)
    (step : ∀ s j, P s → Q s j → ∃ t, Block (ops j) s t ∧ P t ∧
      (∀ k, k ≠ j → Q s k → Q t k) ∧ t.vg.mem = s.vg.mem.writeW (ptr p (idx j)) (f j))
    (s : S) (hs : P s) (hq : ∀ j, Q s j) :
    ∃ t, Block (group ops) s t ∧ P t ∧ (∀ j, cell t p (idx j) = f j) ∧
      ∀ y, (∀ j, 16 ≤ (y - ptr p (idx j)).toNat) → t.vg.mem y = s.vg.mem y := by
  suffices aux : ∀ (js : List Slot) (s : S), js.Nodup → P s → (∀ j ∈ js, Q s j) →
      ∃ t, Block (js.flatMap ops) s t ∧ P t ∧ (∀ j ∈ js, cell t p (idx j) = f j) ∧
        ∀ y, (∀ j ∈ js, 16 ≤ (y - ptr p (idx j)).toNat) → t.vg.mem y = s.vg.mem y by
    obtain ⟨t, b, q, v, off⟩ := aux (List.finRange 8) s (by decide) hs (fun j _ => hq j)
    exact ⟨t, b, q, fun j => v j (by simp), fun y hy => off y (fun j _ => hy j)⟩
  intro js
  induction js with
  | nil => exact fun s _ h _ => ⟨s, ⟨[], rfl⟩, h, by simp, fun _ _ => rfl⟩
  | cons j js ih =>
    intro s nd h ready
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp nd
    obtain ⟨u, b, pu, qu, mem⟩ := step s j h (ready j (by simp))
    obtain ⟨t, c, pt, vals, off⟩ := ih u nd pu (fun k hk =>
      qu k (by rintro rfl; contradiction) (ready k (by simp [hk])))
    refine ⟨t, b.append c, pt, ?_, ?_⟩
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · unfold cell Mem.readW
        rw [read_congr u.vg.mem t.vg.mem _ _ (by
          intro i hi
          apply off
          intro l hl
          have ne : idx k ≠ idx l := fun he => fresh (inj he ▸ hl)
          have a := bound k
          have d := bound l
          unfold ptr
          bv_omega), mem]
        exact Mem.readW_writeW_self _ _ 16 _ (by decide)
      · exact vals k hk
    · intro y hy
      rw [off y (fun k hk => hy k (List.mem_cons_of_mem _ hk)), mem]
      exact write_other _ _ 16 _ y (hy j (by simp))

end rind.x86_64.argon2ssse3asm

namespace rind.x86_64.argon2ssse3asm

def pos (col : Bool) (i : Fin 8) := if col then i.val else 8*i.val
def stride (col : Bool) (j : Slot) := if col then 8*j.val else j.val
def ix (col : Bool) (i : Fin 8) (j : Slot) : Fin 64 :=
  ⟨pos col i + stride col j, by cases col <;> simp [pos, stride] <;> omega⟩

def owner (col : Bool) (k : Fin 64) : Nat := if col then k.val % 8 else k.val / 8

theorem own (col : Bool) (i : Fin 8) (j : Slot) : owner col (ix col i j) = i.val := by
  cases col <;> simp [owner, ix, pos, stride]; omega

theorem covered (col : Bool) (i : Fin 8) (k : Fin 64) (h : owner col k = i.val) :
    ∃ j, ix col i j = k := by
  cases col <;> simp [owner] at h
  · exact ⟨⟨k.val % 8, by omega⟩, Fin.ext (by simp [ix, pos, stride]; omega)⟩
  · exact ⟨⟨k.val / 8, by omega⟩, Fin.ext (by simp [ix, pos, stride]; omega)⟩

theorem distinct (col : Bool) (i : Fin 8) : Function.Injective (fun j => (ix col i j).val) := by
  unfold Function.Injective
  revert col i
  decide +kernel

structure Bounds (s : S) : Prop where
  stack : InRegions s.vg.wr (s.vg.gpr .rsp) 2048
  dest : InRegions s.vg.wr (s.vg.gpr .rdi) 1024
  inputs : ∀ r ∈ [Reg.rsi, .rdx], InRegions s.vg.rd (s.vg.gpr r) 1024
  align : ∀ r ∈ [Reg.rsp, .rdi, .rsi, .rdx], (s.vg.gpr r).toNat % 16 = 0
  apart : ∀ r ∈ [Reg.rdi, .rsi, .rdx],
    Region.Disjoint ⟨s.vg.gpr r,1024⟩ ⟨s.vg.gpr .rsp,2048⟩
  m24 : s.vg.xmm .xmm10 = mask24
  m16 : s.vg.xmm .xmm11 = mask16

structure At (s : S) (k : Nat) (t : S) : Prop extends Fixed s t where
  idx : t.vg.gpr .rax = BitVec.ofNat 64 (16*k)

variable {s t u : S} {k : Nat}

theorem At.keep (a : At s k t) (h : Fixed t u) (e : u.vg.gpr .rax = t.vg.gpr .rax) :
    At s k u := ⟨a.toFixed.trans h, e.trans a.idx⟩

theorem At.stack (a : At s k t) (b : Bounds s) (i : Nat) (hi : i < 128) :
    Writable t (ptr (s.vg.gpr .rsp) i) := by
  unfold Writable
  rw [a.wr]
  exact inRegions_sub b.stack (by omega)

theorem At.dest (a : At s k t) (b : Bounds s) (i : Fin 64) :
    Writable t (ptr (s.vg.gpr .rdi) i.val) := by
  unfold Writable
  rw [a.wr]
  exact inRegions_sub b.dest (by omega)

theorem At.input (a : At s k t) (b : Bounds s) (r : Reg) (hr : r ∈ [.rsi,.rdx]) (i : Fin 64) :
    Readable t (ptr (s.vg.gpr r) i.val) := by
  obtain ⟨region, hm, hc⟩ := inRegions_sub (o := 16*i.val) (n := 16) (b.inputs r hr) (by omega)
  exact ⟨region, List.mem_append_left _ (a.rd.symm ▸ hm), hc⟩

theorem fetch_group (b : Bounds s) (col : Bool) (i : Fin 8) (a : At s (pos col i) t) :
    ∃ u, Block (group (fetch col)) t u ∧ (At s (pos col i) u ∧ u.vg.mem = t.vg.mem) ∧
      ∀ j, value u j = if col then cell t (s.vg.gpr .rsp) (ix col i j).val else
        cell t (s.vg.gpr .rsi) (ix col i j).val ^^^ cell t (s.vg.gpr .rdx) (ix col i j).val := by
  refine fetch_all _ (fun u => At s (pos col i) u ∧ u.vg.mem = t.vg.mem) _ ?_ t ⟨a,rfl⟩
  rintro u j ⟨ctx, mem⟩
  cases col
  · let z := ix false i j
    let p := ptr (s.vg.gpr .rsi) z.val
    let q := ptr (s.vg.gpr .rdx) z.val
    have l := load_step u (reg j) .rsi (16 * (j.val : Int)) p
      (ea_ptr u _ _ _ j.val (ctx.regs _ (by decide)) ctx.idx)
      (aligned_ptr _ _ (b.align .rsi (by decide))) (ctx.input b .rsi (by decide) z)
    let w := put u (reg j) (u.vg.mem.readW p 128)
    have x := xor_step w (reg j) .rdx j.val q
      (ea_ptr w .rdx _ _ j.val (ctx.regs .rdx (by decide)) ctx.idx)
      (aligned_ptr _ _ (b.align .rdx (by decide))) (ctx.input b .rdx (by decide) z)
    refine ⟨_, l.append x, ⟨ctx.keep ((reg_fixed _ _ _).trans (reg_fixed _ _ _)) rfl, mem⟩, ?_⟩
    intro k
    simp only [value, w, read_put, reg_inj.eq_iff, ↓reduceIte]
    by_cases h : k = j
    · subst k
      simp only [↓reduceIte, cell, ← mem]
      rfl
    · simp [h]
  · let z := ix true i j
    have l := load_step u (reg j) .rsp (16 * ((8*j.val : Nat) : Int)) (ptr (s.vg.gpr .rsp) z.val)
      (ea_ptr u .rsp _ _ (8*j.val) (ctx.regs .rsp (by decide)) ctx.idx)
      (aligned_ptr _ _ (b.align .rsp (by decide))) (ctx.stack b _ (by omega)).read
    refine ⟨_, l, ⟨ctx.keep (reg_fixed _ _ _) rfl, mem⟩, ?_⟩
    intro k
    simp only [value, read_put, reg_inj.eq_iff, ↓reduceIte, cell, mem, z]

end rind.x86_64.argon2ssse3asm
