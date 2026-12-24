module
public import Rind.X86_64.Sha2Stack
import VerifiedGarbage.Proof.Framework.AddrArith
@[expose] public section

/-! # The argument slots and the six saved registers survive every block -/

open VG VG.X86_64 Rind.X86_64.Sha2 rind.x86_64.asm

namespace rind.x86_64.sha2asm

def setup (p : Path) (s : S) (fp : Addr) :=
  let g := s.vg.gpr
  let mem := saved s.vg.mem (g .rsp) g
  (((mem.writeW (metadata p fp 0) (g .rdi)).writeW (metadata p fp 8) (g .rsi)).writeW
    (metadata p fp 16) (limit p s)).writeW (metadata p fp 24) (g .rsp)

def spill : Nat → Reg
  | 8 => .rbx | 16 => .rbp | 24 => .r12 | 32 => .r13 | 40 => .r14 | _ => .r15

def SpillOffset (k : Nat) := k = 8 ∨ k = 16 ∨ k = 24 ∨ k = 32 ∨ k = 40 ∨ k = 48

variable {p : Path} {lo sp fp : Addr} {s : S}

theorem Space.ring (h : Space p lo sp fp) : Region.Sub (ring p fp) (scratch sp fp) :=
  Region.sub_prefix (by have := h.size; omega)

theorem Space.meta (h : Space p lo sp fp) {k : Nat} (hk : k ≤ 24) :
    (scratch sp fp).Contains (metadata p fp k) 8 := by
  have := h.size
  simp only [scratch, metadata, Region.Contains, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
  omega

theorem Space.spill (h : Space p lo sp fp) {k : Nat} (hk : SpillOffset k) :
    (scratch sp fp).Contains (sp - BitVec.ofNat 64 k) 8 := by
  have := h.size
  have e : 8 ≤ k ∧ k ≤ 48 := by unfold SpillOffset at hk; omega
  simp only [Region.Contains, scratch, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem writable {b : Addr} {n len : Nat}
    (hb : (scratch sp fp).Contains b len) : (claimed n sp fp).Contains b len := by
  simp only [Region.Contains, scratch, claimed] at *
  omega

theorem setup_frame (h : Space p s.lo (s.vg.gpr .rsp) fp) :
    VG.Frame [scratch (s.vg.gpr .rsp) fp] s.vg.mem (setup p s fp) := by
  unfold setup saved
  iterate 10 refine VG.Frame.writeW ?_ (List.mem_singleton_self _) _ ?_
  · exact VG.Frame.refl _ _
  all_goals
    have := h.size
    simp only [Region.Contains, scratch, metadata]
    bv_omega

structure Saved (p : Path) (s : S) (fp : Addr) (mem : Mem) : Prop where
  addr : mem.readW (metadata p fp 0) 64 = s.vg.gpr .rdi
  stop : mem.readW (metadata p fp 16) 64 = limit p s
  top : mem.readW (metadata p fp 24) 64 = s.vg.gpr .rsp
  regs : ∀ k, SpillOffset k → mem.readW (s.vg.gpr .rsp - BitVec.ofNat 64 k) 64 = s.vg.gpr (spill k)

theorem setup_saved (h : Space p s.lo (s.vg.gpr .rsp) fp) :
    Saved p s fp (setup p s fp) := by
  have size := h.size
  have gap (k i : Nat) (hk : 8 ≤ k ∧ k ≤ 48) (hi : i ≤ 24) :
      Apart (metadata p fp i) (s.vg.gpr .rsp - BitVec.ofNat 64 k) := by
    simp only [Apart, metadata, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have apart (i j : Nat) (hi : i ≤ 24) (hj : j ≤ 24) (hd : i+8 ≤ j ∨ j+8 ≤ i) :
      Apart (metadata p fp i) (metadata p fp j) := by
    simp only [Apart, metadata, Offset.add_sub_add_left, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  constructor
  case regs =>
    intro k hk
    have b : 8 ≤ k ∧ k ≤ 48 := by unfold SpillOffset at hk; omega
    simp only [setup, readW_writeW_sep _ _ _ _ (gap k _ b (show 24 ≤ 24 from le_rfl)),
      readW_writeW_sep _ _ _ _ (gap k _ b (show 16 ≤ 24 by decide)),
      readW_writeW_sep _ _ _ _ (gap k _ b (show 8 ≤ 24 by decide)),
      readW_writeW_sep _ _ _ _ (gap k _ b (show 0 ≤ 24 by decide))]
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := no_recover (unfold Apart; bv_omega)) only [saved, spill,
        BitVec.ofNat_eq_ofNat, readW_writeW_self, readW_writeW_sep]; rfl
  all_goals
    simp (disch := no_recover (apply apart <;> decide)) only [setup, readW_writeW_self, readW_writeW_sep]

theorem Saved.keep {mem m : Mem} (h : Saved p s fp mem) (hs : Space p s.lo (s.vg.gpr .rsp) fp)
    (sep : (stateRegion (s.vg.gpr .rdi) (8*p.bytes)).Disjoint (scratch (s.vg.gpr .rsp) fp))
    (hf : VG.Frame (changes p fp (s.vg.gpr .rdi)) mem m) : Saved p s fp m := by
  have keep (b : Addr) (hb : (scratch (s.vg.gpr .rsp) fp).Contains b 8)
      (off : 16*p.bytes ≤ (b-fp).toNat) : m.readW b 64 = mem.readW b 64 := by
    apply Mem.readW_congr
    intro i hi
    apply hf
    intro r hr
    have sub := hb.byte (x := b + BitVec.ofNat 64 i) (by rw [Mem.sub_ofNat_toNat _ (by omega)]; omega)
    simp only [changes, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · simp only [Region.Contains, ring, scratch] at hb ⊢
      rw [show b + BitVec.ofNat 64 i - fp = b - fp + BitVec.ofNat 64 i by bv_omega, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · exact sep.symm _ sub
  have slot_ok (i : Nat) (hi : i ≤ 24) := keep _ (hs.meta hi) (by
    have := hs.size
    simp only [metadata, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]; omega)
  refine ⟨(slot_ok 0 (by decide)).trans h.addr, (slot_ok 16 (by decide)).trans h.stop,
    (slot_ok 24 le_rfl).trans h.top, ?_⟩
  intro k hk
  refine (keep _ (hs.spill hk) ?_).trans (h.regs k hk)
  have := hs.size
  unfold SpillOffset at hk
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

end rind.x86_64.sha2asm
