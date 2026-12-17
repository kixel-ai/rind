module
public import Rind.Aarch64.BnMontHead
public import Rind.Aarch64.BnMontCopy
@[expose] public section

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
namespace rind.aarch64.bn
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {p : Args} {s u : S} {i j : Nat} {t : Digits}

private def tested (s : S) (n : Nat) : S :=
  let x := s.vg.gpr .x5 &&& Rind.AArch64.bitMask n 0
  {s with vg := {s.vg with nf := x.msb, zf := decide (x = 0), c := false, vf := false}}

private theorem misses (s : S) (n : Nat) (h : (s.vg.gpr .x5).toNat % 2^n ≠ 0) (hn : 2^n < 2^64) :
    (tested s n).vg.zf = false := by
  apply decide_eq_false
  intro e
  apply h
  have he := congrArg BitVec.toNat e
  rw [BitVec.toNat_and, Rind.AArch64.bitMask, BitVec.toNat_rotateRight_eq_add, Nat.zero_mod, Nat.pow_zero, Nat.div_one, Nat.sub_zero,
    Nat.add_mul_mod_self_right, BitVec.toNat_ofNat, Nat.mod_mod,
    Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod] at he
  exact he

private theorem dispatch (v : Pre s) : Walk .start s .save (tested s 2) [.branch false, .branch false] := by
  have h4 : (s.vg.gpr .x5).toNat % 4 ≠ 0 := v.generic
  have e1 := misses s 3 (by omega) (by decide)
  have e2 := misses s 2 h4 (by decide)
  have w1 : Walk .start s .test4 (tested s 3) [.branch false] := by
    apply Walk.one (t := []) (b := [.branch false]) rfl
    change (some (tested s 3).vg.zf).map (fun b => ([Leak.branch b], some (if b then Label.sqrTest else .test4))) = _
    rw [e1]; rfl
  have w2 : Walk .test4 (tested s 3) .save (tested s 2) [.branch false] := by
    apply Walk.one (t := []) (b := [.branch false]) rfl
    change (some (tested s 2).vg.zf).map (fun b => ([Leak.branch b], some (if b then Label.mulHead else .save))) = _
    rw [e2]; rfl
  intro u rest run; exact w1 (w2 run)

def saveTrace (p : Args) : List Leak :=
  [.addr p.fp, .addr (p.fp+8), .addr (p.fp+16), .addr (p.fp+24), .addr (p.fp+32), .addr (p.fp+40),
    .addr (p.fp+48), .addr (p.fp+56)]

theorem prepare (v : Pre s) :
    ∃ u, Walk .start s .firstHead u ([.branch false, .branch false] ++ saveTrace (args s)) ∧
      Prepared (args s) s u := by
  let p := args s
  let a := tested s 2
  have align : a.vg.sp.toNat % 16 = 0 := v.align
  have fp : a.vg.sp - 64#64 = p.fp := rfl
  have hfp : p.fp.toNat % 16 = 0 := Valid.align_fp v
  have wf : InRegions a.vg.wr p.fp 64 := Valid.wf (s := s) v
  have w0 : InRegions a.vg.wr p.fp 8 := by simpa using InRegions.sub wf 0 8 (by decide)
  have w8 : InRegions a.vg.wr (p.fp + 8#64) 8 := InRegions.sub wf 8 8 (by decide)
  have w16 : InRegions a.vg.wr (p.fp + 16#64) 8 := InRegions.sub wf 16 8 (by decide)
  have w24 : InRegions a.vg.wr (p.fp + 24#64) 8 := InRegions.sub wf 24 8 (by decide)
  have w32 : InRegions a.vg.wr (p.fp + 32#64) 8 := InRegions.sub wf 32 8 (by decide)
  have w40 : InRegions a.vg.wr (p.fp + 40#64) 8 := InRegions.sub wf 40 8 (by decide)
  have w48 : InRegions a.vg.wr (p.fp + 48#64) 8 := InRegions.sub wf 48 8 (by decide)
  have w56 : InRegions a.vg.wr (p.fp + 56#64) 8 := InRegions.sub wf 56 8 (by decide)
  have hr : ∃ u, execBlock I save a = some (u, saveTrace p) ∧ Prepared p s u := by
    apply ex_of_eq
    · mont_run [save, align, fp, hfp, BitVec.add_assoc, BitVec.reduceAdd,
        show (4 : Fin 33).val = 4 from rfl, show (2 : Fin 64).val = 2 from rfl,
        show (4 : Fin 64).val = 4 from rfl, show (6 : Fin 64).val = 6 from rfl]
    · rfl
    · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
      · simp only [spills, show p.fp + 0 = p.fp by simp, mem_setMem]; rfl
      · change s.vg.gpr .x5 = BitVec.ofNat 64 (s.vg.gpr .x5).toNat; simp
  obtain ⟨u, hx, hu⟩ := hr
  have w : Walk .save a .firstHead u (saveTrace p) := by
    rw [← List.append_nil (saveTrace p)]
    exact Walk.one (l := .save) hx rfl
  exact ⟨u, Walk.trans (dispatch v) w, hu⟩

end rind.aarch64.bn
