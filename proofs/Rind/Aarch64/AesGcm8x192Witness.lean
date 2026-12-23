module
public import Rind.Aarch64.Abi
public import Rind.Aarch64.AesGcmBytes
public import Rind.Aarch64.RindPlacement
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Offset
@[expose] public section

/-!
# Entry states of the eight-way AES-192-GCM calls

`Sound` transfers a postcondition shown from every entry state and for every
readback, and `SailRun` holds vacuously of a state that no loaded machine
represents. A call short of any of the three would transfer every
postcondition, even `False`. Every call `AesGcmLinked` admits has them all,
with the tag at address 0, then the counter, the keys, the table, the frame
and the blocks.
-/

open Aeneas Aeneas.Std VG ArmPilot ArmPilot.Routine rind.simd rind.aarch64.asm
open Rind.AArch64 (function)

namespace rind.aarch64.gcm8x192

/-- An image holding `ws` at address 0. -/
def imageOf (ws : List Nat) : Image where
  symbols _ := 0
  fetch p := ws[p.toNat / 4]?.map (BitVec.ofNat 32)
  veneerAt _ := none
  ip0 _ := 0
  ip1 _ := 0
  nzcv _ := 0

theorem imageOf_loaded {c : Object} {ws : List Nat} (code : c.emitted = some (ws, []))
    (fit : ws.length < 2 ^ 62) : LoadedCode (imageOf ws) c 0 where
  plain i w h := by
    simp only [site, code, Option.bind_eq_bind, Option.bind_some, List.find?_nil, Option.bind_eq_some_iff] at h
    obtain ⟨v, at', eq⟩ := h
    obtain rfl : v = w := congrArg Prod.fst (Option.some.inj eq)
    have hi := (List.getElem?_eq_some_iff.mp at').1
    have index : (wordPc 0 i).toNat / 4 = i := by
      rw [pc_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
      change (0 + 4 * i % 2 ^ 64) % 2 ^ 64 / 4 = i
      omega
    change (ws[(wordPc 0 i).toNat / 4]?).map _ = _
    rw [index, at']; rfl
  address i d sym off h := by
    have h := h.1
    simp only [site, code, Option.bind_eq_bind, Option.bind_some, List.find?_nil, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, eq⟩ := h
    exact absurd (congrArg Prod.snd (Option.some.inj eq)) (by simp)

/-- Neither kernel has a relocation. -/
theorem emitted (enc : Bool) : ∃ ws, function (kernelProg enc) = some (ws, []) ∧ ws.length < 2 ^ 62 := by
  have h : (function (kernelProg enc)).any (fun x => x.2.isEmpty && decide (x.1.length < 2 ^ 62)) = true := by
    cases enc <;> decide +kernel
  match eq : function (kernelProg enc) with
  | none => simp [eq] at h
  | some (ws, rs) =>
    simp only [eq, Option.any_some, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
    exact ⟨ws, by rw [h.1], h.2⟩

/-- A machine at address 0 in the state `s`. -/
def machineOf (s : S) : Machine where
  x i := if i = 29 then s.x29 else
    ((AArch64.preserved ++ AArch64.argRegs ++ [.x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] :
      List AArch64.Reg).find? (·.index == i)).elim 0 s.vg.gpr
  sp := s.vg.sp
  pc := 0
  nzcv := flags s.vg
  dit := s.vg.dit
  vl := .b128
  z i := (([.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15,
    .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23, .v24, .v25, .v26, .v27, .v28, .v29, .v30, .v31] :
      List AArch64.VReg).find? (·.index == i)).elim 0 fun r => (s.vg.v r).setWidth 2048
  mem := s.vg.mem

theorem machineOf_related (s : S) : RindRelated s (machineOf s) where
  gpr r := by cases r <;> rfl
  sp := rfl
  nzcv := rfl
  dit := rfl
  low r := by cases r <;> exact BitVec.setWidth_setWidth_of_le (s.vg.v _) (show 128 ≤ 2048 by decide)
  mem := rfl
  fp := rfl

variable (blocks : Slice (Std.Array U8 16#usize)) (tag ivec : Std.Array U8 16#usize)
    (keys : Std.Array (Std.Array U8 16#usize) 13#usize) (htable : Std.Array (Std.Array U64 2#usize) 12#usize)

/-- The 16 bytes at address `16 * i`. -/
def cell (i : Nat) : BitVec 128 :=
  if i = 0 then loadBytes tag.val
  else if i = 1 then loadBytes ivec.val
  else if i < 15 then loadBytes keys.val[i - 2]!.val
  else if i < 27 then ghashNeon.pair htable.val[i - 15]!
  else loadBytes blocks.val[i - 32]!.val

def entryState : S where
  vg := {
    gpr := fun
      | .x0 | .x2 => BitVec.ofNat 64 (16 * 32)
      | .x1 => BitVec.ofNat 64 (128 * blocks.length)
      | .x3 => BitVec.ofNat 64 (16 * 0)
      | .x4 => BitVec.ofNat 64 (16 * 1)
      | .x5 => BitVec.ofNat 64 (16 * 2)
      | .x6 => BitVec.ofNat 64 (16 * 15)
      | _ => 0
    sp := 512
    mem := fun p => (cell blocks tag ivec keys htable (p.toNat / 16)).extractLsb' (8 * (p.toNat % 16)) 8
    rd := [⟨BitVec.ofNat 64 (16 * 2), 208⟩, ⟨BitVec.ofNat 64 (16 * 15), 192⟩]
    wr := [⟨BitVec.ofNat 64 (16 * 32), 16 * blocks.length⟩, ⟨BitVec.ofNat 64 (16 * 0), 16⟩,
      ⟨BitVec.ofNat 64 (16 * 1), 16⟩, ⟨512 - 80#64, 80⟩] }
  x29 := 0

theorem block_cell (b i : Nat) (h : b + i < 2 ^ 60) :
    block (entryState blocks tag ivec keys htable).vg.mem (BitVec.ofNat 64 (16 * b)) i =
      cell blocks tag ivec keys htable (b + i) := by
  rw [block, ← BitVec.ofNat_add, ← Nat.mul_add]
  apply Mem.read_eq_of_bytes
  intro j hj
  have at' : (BitVec.ofNat 64 (16 * (b + i)) + BitVec.ofNat 64 j).toNat = 16 * (b + i) + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  change (cell blocks tag ivec keys htable (_ / 16)).extractLsb' (8 * (_ % 16)) 8 = _
  rw [at', show (16 * (b + i) + j) / 16 = b + i by omega, show (16 * (b + i) + j) % 16 = j by omega]

theorem read_cell (b : Nat) (h : b < 2 ^ 60) :
    (entryState blocks tag ivec keys htable).vg.mem.read (BitVec.ofNat 64 (16 * b)) 16 =
      cell blocks tag ivec keys htable b := by
  simpa [block] using block_cell blocks tag ivec keys htable b 0 h

/-- Ordered ranges that do not wrap are apart, either way round. -/
theorem ordered {r₁ r₂ : Region} (h : r₁.base.toNat + r₁.len ≤ r₂.base.toNat)
    (h' : r₂.base.toNat + r₂.len ≤ 2 ^ 64) : r₁.Disjoint r₂ ∧ r₂.Disjoint r₁ :=
  have d := Offset.disjoint_of_le h h'
  ⟨d, fun a h₂ h₁ => d a h₁ h₂⟩

/-- The blocks lie above everything else. -/
theorem above {n : Nat} (hn : n < 2 ^ 57) {r : Region} (h : r.base.toNat + r.len ≤ 512) :
    Region.Disjoint ⟨512#64, 16 * n⟩ r :=
  (ordered h (by change 512 + 16 * n ≤ _; omega)).2

theorem entryState_arguments (hn : blocks.length < 2 ^ 57) :
    Arguments blocks tag ivec keys htable (entryState blocks tag ivec keys htable) where
  input i hi := by
    refine (block_cell blocks tag ivec keys htable 32 i (by omega)).trans ?_
    simp only [cell, show ¬ 32 + i = 0 by omega, show ¬ 32 + i = 1 by omega, show ¬ 32 + i < 15 by omega,
      show ¬ 32 + i < 27 by omega, ite_false, Nat.add_sub_cancel_left]
  xi := read_cell blocks tag ivec keys htable 0 (by decide)
  ctr := read_cell blocks tag ivec keys htable 1 (by decide)
  keys i hi := by
    refine (block_cell blocks tag ivec keys htable 2 i (by omega)).trans ?_
    simp only [cell, show ¬ 2 + i = 0 by omega, show ¬ 2 + i = 1 by omega, show 2 + i < 15 by omega,
      ite_false, ite_true, Nat.add_sub_cancel_left]
  table i hi := by
    refine (block_cell blocks tag ivec keys htable 15 i (by omega)).trans ?_
    simp only [cell, show ¬ 15 + i = 0 by omega, show ¬ 15 + i = 1 by omega, show ¬ 15 + i < 15 by omega,
      show 15 + i < 27 by omega, ite_false, ite_true, Nat.add_sub_cancel_left]
  bits := rfl
  fit := by change 512 + 16 * blocks.length < _; omega
  inPlace := rfl
  sp := by change (512#64).toNat % 16 = 0; decide
  rd := rfl
  wr := rfl
  frame := by
    have low : frameR (entryState blocks tag ivec keys htable) = ⟨432#64, 80⟩ :=
      congrArg (Region.mk · 80) (show 512#64 - 80#64 = 432#64 by decide)
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, low]
    change Region.Disjoint ⟨512#64, 16 * blocks.length⟩ ⟨432#64, 80⟩ ∧ Region.Disjoint ⟨0#64, 16⟩ ⟨432#64, 80⟩ ∧
      Region.Disjoint ⟨16#64, 16⟩ ⟨432#64, 80⟩ ∧ Region.Disjoint ⟨32#64, 208⟩ ⟨432#64, 80⟩ ∧
      Region.Disjoint ⟨240#64, 192⟩ ⟨432#64, 80⟩
    exact ⟨above hn (by decide), (ordered (by decide) (by decide)).1, (ordered (by decide) (by decide)).1,
      (ordered (by decide) (by decide)).1, (ordered (by decide) (by decide)).1⟩
  buf := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    change Region.Disjoint ⟨512#64, _⟩ ⟨0#64, 16⟩ ∧ Region.Disjoint ⟨512#64, _⟩ ⟨16#64, 16⟩ ∧
      Region.Disjoint ⟨512#64, _⟩ ⟨32#64, 208⟩ ∧ Region.Disjoint ⟨512#64, _⟩ ⟨240#64, 192⟩
    exact ⟨above hn (by decide), above hn (by decide), above hn (by decide), above hn (by decide)⟩
  ivec := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    change Region.Disjoint ⟨16#64, 16⟩ ⟨0#64, 16⟩ ∧ Region.Disjoint ⟨16#64, 16⟩ ⟨240#64, 192⟩
    exact ⟨(ordered (by decide) (by decide)).2, (ordered (by decide) (by decide)).1⟩

/-- `aapcs64_call.aesgcm` covers no call without an entry state that a machine
at the loaded kernel represents. -/
theorem linked_entry {α : Type} {c : SailCall α} (h : AesGcmLinked c) :
    ∃ s, c.entry s ∧ ∃ im a, LoadedCode im c.code a.pc ∧ RindRelated s a ∧ s.vg.syms = im.symbols := by
  cases h with
  | gcm192 enc blocks tag ivec keys table h0 hn =>
    obtain ⟨ws, code, fit⟩ := emitted enc
    exact ⟨_, entryState_arguments blocks tag ivec keys table hn, imageOf ws, machineOf _,
      imageOf_loaded code fit, machineOf_related _, rfl⟩

/-- Every exit state reads back as some Rust result. -/
theorem linked_output {α : Type} {c : SailCall α} (h : AesGcmLinked c) (s u : S) : ∃ r, c.output s u r := by
  cases h with
  | gcm192 enc blocks tag ivec keys table h0 hn =>
    let out := (List.range blocks.length).map fun i => aes.bytesOf (block u.vg.mem (s.vg.gpr .x0) i)
    have len : out.length = blocks.length := by simp [out]
    refine ⟨(Slice.from out (by rw [len]; exact blocks.property), aes.bytesOf (u.vg.mem.read (s.vg.gpr .x3) 16),
      aes.bytesOf (u.vg.mem.read (s.vg.gpr .x4) 16)), by simp [Slice.length, Slice.from_val, len], fun i hi => ?_,
      aes.loadBytes_bytesOf _, aes.loadBytes_bytesOf _⟩
    simp only [Slice.from_val]
    rw [getElem!_pos out i (by omega)]
    simp [out]

end rind.aarch64.gcm8x192
