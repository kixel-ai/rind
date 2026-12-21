module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Asm
public import VerifiedGarbage.Proof.Framework.Mem
@[expose] public section

/-!
# What the proofs of rind's inline vector blocks share

`KeccakPermute` and `Sha256x8` each prove one `asm!` block that reserves a
buffer below RSP (`mov r11, rsp; and rsp, -32; sub rsp, n`, released by
`mov rsp, r11`) and runs vector rounds over it. These are the facts both use
about RSP, the writable regions and offsets into the buffer, and which parts
of the state a run of vector or of scalar instructions leaves alone.
-/

open VG VG.X86_64 rind.x86_64.asm

namespace rind.x86_64.block

/-! ## The buffer below RSP -/

theorem and_mask (x : BitVec 64) :
    (x &&& (0xffffffe0#32).signExtend 64).toNat = x.toNat / 32 * 32 := by
  rw [show ((0xffffffe0#32).signExtend 64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 32) by decide]
  rw [BitVec.toNat_and]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show x.toNat / 32 * 32 = x.toNat / 2^5 * 2^5 by rfl, Nat.testBit_mul_two_pow,
    BitVec.toNat_ofNat, show (2 ^ 64 - 32) % 2 ^ 64 = 2^64 - 32 by decide]
  by_cases h5 : 5 ≤ i
  · rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel h5, decide_eq_true h5, Bool.true_and]
    by_cases h : i < 64
    · have : (2 ^ 64 - 32 : Nat).testBit i = true := by interval_cases i <;> decide
      rw [this, Bool.and_true]
    · have hx : x.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hx, Bool.false_and]
  · have : (2 ^ 64 - 32 : Nat).testBit i = false := by interval_cases i <;> decide
    rw [this, Bool.and_false, decide_eq_false h5, Bool.false_and]

/-- `sub rsp, …` or `and rsp, …`: RSP moves down, and the writable region at
RSP grows to start there. -/
theorem moveSp_down {s : S} {v : Addr} {n : Nat} {rest : List Region}
    (hw : s.vg.wr = ⟨s.vg.gpr .rsp, n⟩ :: rest) (hlo : s.lo.toNat ≤ v.toNat) (hv : v.toNat ≤ (s.vg.gpr .rsp).toNat) :
    Rind.X86_64.moveSp s v = some { s with vg := { s.vg.setReg .rsp v with
      wr := ⟨v, n + ((s.vg.gpr .rsp).toNat - v.toNat)⟩ :: rest } } := by
  simp only [Rind.X86_64.moveSp, Rind.X86_64.claimed, hw, ↓reduceIte, Option.bind_some, hlo, hv, and_self,
    List.tail_cons]

/-- `mov rsp, …` upwards: the bytes RSP passes become unknown, and the
writable region at RSP shrinks to start at its new value. -/
theorem moveSp_up {s : S} {v : Addr} {n : Nat} {rest : List Region}
    (hw : s.vg.wr = ⟨s.vg.gpr .rsp, n⟩ :: rest) (hv : (s.vg.gpr .rsp).toNat < v.toNat)
    (hn : v.toNat - (s.vg.gpr .rsp).toNat ≤ n) :
    Rind.X86_64.moveSp s v = some { s with vg := { s.vg.setReg .rsp v with
      wr := ⟨v, n - (v.toNat - (s.vg.gpr .rsp).toNat)⟩ :: rest,
      mem := lose s.vg.mem (s.vg.gpr .rsp) (v.toNat - (s.vg.gpr .rsp).toNat) s.vg.unknowns,
      unknowns := fun i => s.vg.unknowns (i + 2 * ((v.toNat - (s.vg.gpr .rsp).toNat + 7) / 8)) } } := by
  have ne : ¬ v.toNat ≤ (s.vg.gpr .rsp).toNat := by omega
  simp only [Rind.X86_64.moveSp, Rind.X86_64.claimed, hw, ↓reduceIte, Option.bind_some, ne, and_false, hv, hn,
    and_self, List.tail_cons]

theorem add_ofNat (a : Addr) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem contains_offset {base : Addr} {o n len : Nat} (h : o + n ≤ len) :
    Region.Contains ⟨base, len⟩ (base + BitVec.ofNat 64 o) n := by
  simp only [Region.Contains, add_sub_left, BitVec.toNat_ofNat]
  omega

theorem sub_offset {base : Addr} {o n len : Nat} (h : o + n ≤ len) :
    Region.Sub ⟨base + BitVec.ofNat 64 o, n⟩ ⟨base, len⟩ := by
  intro a ha
  simp only [Region.Contains] at *
  have e : a - base = (a - (base + BitVec.ofNat 64 o)) + BitVec.ofNat 64 o := by bv_omega
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem inRegions_left {rs ws : List Region} {a : Addr} {n : Nat} (h : InRegions rs a n) :
    InRegions (rs ++ ws) a n :=
  let ⟨r, hr, hc⟩ := h; ⟨r, List.mem_append_left _ hr, hc⟩

theorem inRegions_right {rs ws : List Region} {a : Addr} {n : Nat} (h : InRegions ws a n) :
    InRegions (rs ++ ws) a n :=
  let ⟨r, hr, hc⟩ := h; ⟨r, List.mem_append_right _ hr, hc⟩

/-! ## What a run leaves alone -/

/-- `t` differs from `s` at most in vector registers and memory. -/
structure Same (s t : S) : Prop where
  vg : t.vg = { s.vg with xmm := t.vg.xmm, ymmHi := t.vg.ymmHi, zmmHi := t.vg.zmmHi, mem := t.vg.mem }
  lo : t.lo = s.lo
  k : t.k = s.k

theorem Same.refl (s : S) : Same s s := ⟨rfl, rfl, rfl⟩

theorem Same.trans {s t u : S} (h : Same s t) (h' : Same t u) : Same s u := by
  refine ⟨?_, h'.lo.trans h.lo, h'.k.trans h.k⟩
  rw [h'.vg, h.vg]

theorem Same.gpr {s t : S} (h : Same s t) : t.vg.gpr = s.vg.gpr := by rw [h.vg]
theorem Same.rd {s t : S} (h : Same s t) : t.vg.rd = s.vg.rd := by rw [h.vg]
theorem Same.wr {s t : S} (h : Same s t) : t.vg.wr = s.vg.wr := by rw [h.vg]

/-- `t` differs from `s` at most in the general registers and flags. -/
structure Scal (s t : S) : Prop where
  vg : t.vg = { s.vg with gpr := t.vg.gpr, cf := t.vg.cf, zf := t.vg.zf, sf := t.vg.sf, of := t.vg.of }
  lo : t.lo = s.lo
  k : t.k = s.k

theorem Scal.mem {s t : S} (h : Scal s t) : t.vg.mem = s.vg.mem := by rw [h.vg]
theorem Scal.xmm {s t : S} (h : Scal s t) : t.vg.xmm = s.vg.xmm := by rw [h.vg]
theorem Scal.ymmHi {s t : S} (h : Scal s t) : t.vg.ymmHi = s.vg.ymmHi := by rw [h.vg]

theorem Scal.trans {s t u : S} (h : Scal s t) (h' : Scal t u) : Scal s u := by
  refine ⟨?_, h'.lo.trans h.lo, h'.k.trans h.k⟩
  rw [h'.vg, h.vg]

/-- Everything but the vector registers, the general registers and flags,
and memory. -/
def restOf (s : S) :=
  (s.vg.rd, s.vg.wr, s.vg.ymmH, s.vg.zmmHiH, s.vg.mxcsr, s.vg.unknowns, s.vg.syms, s.lo, s.k)

theorem Scal.rest {s t : S} (h : Scal s t) : restOf t = restOf s := by
  unfold restOf; rw [h.vg, h.lo, h.k]

theorem Same.rest {s t : S} (h : Same s t) : restOf t = restOf s := by
  unfold restOf; rw [h.vg, h.lo, h.k]

/-! ## Single instructions -/

theorem exec_vop (s : S) (op : VOp) :
    Rind.X86_64.exec (.vg (.vop op)) s = some { s with vg := op.exec s.vg } := rfl

theorem exec_load {s : S} {op : VBinOp} {d x : XReg} {m : MemOp} {v : BitVec 256}
    (hv : s.vg.load256 (s.vg.ea m) = some v) :
    Rind.X86_64.exec (.vg (.vbinLoad op .l256 d x m)) s = some { s with vg := (s.vg.setV .l256 d
        (op.sse.eval (s.vg.lane x 0) (v.extractLsb' 0 128)) (op.sse.eval (s.vg.lane x 1) (v.extractLsb' 128 128))) } := by
  change ((s.vg.load256 (s.vg.ea m)).map _).map _ = _
  rw [hv]; rfl

theorem exec_movLoad {s : S} {d : XReg} {m : MemOp} {v : BitVec 256}
    (hv : s.vg.load256 (s.vg.ea m) = some v) :
    Rind.X86_64.exec (.vg (.vmovdquLoad .l256 d m)) s =
      some { s with vg := s.vg.setV .l256 d (v.extractLsb' 0 128) (v.extractLsb' 128 128) } := by
  change ((s.vg.load256 (s.vg.ea m)).map _).map _ = _
  rw [hv]; rfl

theorem eval_ne (s : S) : Rind.X86_64.isa.eval (.vg .ne) s = s.vg.zf.map (!·) := rfl

end rind.x86_64.block
