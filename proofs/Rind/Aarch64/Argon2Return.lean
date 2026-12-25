module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Aarch64.Argon2Stack
@[expose] public section

open VG VG.AArch64 Rind.AArch64.Argon2 rind.aarch64.asm
open Aeneas.Std Rind.Argon2 rind.argon2 rind.argon2.low.generic.argon2
namespace rind.aarch64.argon2

theorem unspill {x y out s} (h : Layout false x y out s) {m}
    (hu : Unchanged (params false s) (stage false s) m)
    (d : Addr) (hd : d.toNat < 80) (ha : d.toNat % 8 = 0) :
    m.read (top false s + d) 8 = spillWord s (d.toNat/8) := by
  refine Eq.trans ?_ (spill_slot s _ (by omega))
  have ed : BitVec.ofNat 64 (8 * (d.toNat / 8)) = d := by
    rw [show 8*(d.toNat/8) = d.toNat by omega]; simp
  rw [wordAt, source, ed]
  apply read_congr
  intro k hk
  apply hu
  · apply h.separate .x0 (by simp)
    simp only [Region.Contains, base, Bool.false_eq_true, ↓reduceIte]
    bv_omega
  · simp only [Region.Contains, params, base]
    bv_omega
  · simp only [Region.Contains, params, base]
    bv_omega

def epilogue (sha : Bool) : List Ins :=
  .addSp 2048 :: if sha then [] else spills .ldp ++ [.addSp 80]

theorem restore {sha x y out s} (h : Layout sha x y out s) {u : S}
    (hc : control sha u = cursor (params sha s) false 4)
    (hu : Unchanged (params sha s) (stage sha s) u.vg.mem) :
    ∃ t, run (epilogue sha) u = some t ∧ t.vg.mem = u.vg.mem ∧ t.vg.sp = s.vg.sp ∧
      t.x29 = s.x29 ∧ callee true t = callee true s ∧ t.vg.dit = s.vg.dit := by
  have rr := regions hc
  have sp : u.vg.sp = top sha s - 2048 := congrArg (fun a => a.2.2.2.2.2.2.2.2.1) hc
  have fp : u.x29 = s.x29 := congrArg (fun a => a.2.2.2.2.2.2.2.2.2.2.1) hc
  have dit : u.vg.dit = s.vg.dit := congrArg (fun a => a.2.2.2.2.2.2.2.2.2.1.1) hc
  have hv : callee sha u = callee sha s := congrArg (fun a => a.2.2.2.2.2.2.2.2.2.2.2) hc
  cases sha
  case true =>
    simp only [epilogue, ↓reduceIte, run_cons, run_nil, Rind.AArch64.exec, Option.bind_some,
      Option.some.injEq, exists_eq_left', sp, show BitVec.ofNat 64 (2048 : Fin 4096).val = 2048 from rfl,
      BitVec.sub_add_cancel, true_and, fp]
    exact ⟨rfl, hv, dit⟩
  case false =>
    have perm : InRegions (u.vg.rd ++ u.vg.wr) (top false s) 80 := by
      rw [rr.1]
      obtain ⟨r, hr, hw⟩ := spill_permissions h
      exact ⟨r, List.mem_append_right _ hr, hw⟩
    simp only [callee, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hv
    simp +decide (maxSteps := 1000000) (disch := decide) only [epilogue, spills, ↓reduceIte,
      List.cons_append, List.nil_append, run_cons, run_nil, Rind.AArch64.exec, VG.AArch64.exec,
      Option.bind_some, Option.map_some, Option.some.injEq, exists_eq_left', sp, fp,
      show BitVec.ofNat 64 (2048 : Fin 4096).val = 2048 from rfl, BitVec.sub_add_cancel,
      VG.AArch64.State.load, gpr_write, sp_write, v_write, rd_write, wr_write, mem_write,
      BitVec.add_assoc, sub_at perm, unspill h hu, BitVec.setWidth_eq, callee, nonvolatile, hv, true_and]
    rw [top, show BitVec.ofNat 64 (80 : Fin 4096).val = 80 from rfl]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.sub_add_cancel, true_and]
    exact ⟨rfl, dit⟩

theorem preserved_abi {s t : S} (sp : t.vg.sp = s.vg.sp) (hc : callee true t = callee true s) :
    abiPreserved s.vg t.vg := by
  simp only [callee, ↓reduceIte, Prod.mk.injEq, Option.some.injEq, nonvolatile] at hc
  refine ⟨?_, sp, ?_⟩
  · intro r hr
    simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [hc]
  · intro r hr
    simp only [preservedV, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [hc]

end rind.aarch64.argon2
