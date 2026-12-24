module
public import Rind.Aarch64.Aapcs64Proof
public import Rind.Aarch64.Blockwise
public import Rind.Aarch64.Sha256HwAsm
@[expose] public section

/-! # What the call rule gives a block function's proof

A SHA-1 or SHA-256 block function takes its state at x0, its blocks at x1 and
their count at x2. The rule's bytes are here the words and blocks that the
proofs read, on RindIsa's state and on Arm's Sail machine alike. -/

open Aeneas Aeneas.Std VG VG.AArch64 rind.abi rind.aarch64.aapcs64
namespace rind.aarch64.shaCall

variable {m : Mem} {p : Addr}

/-- The words that memory holds, as a proof reads them. -/
theorem read_all {ws : List (BitVec 32)} {n : Nat} (h : memoryBytes m p (4 * n) = le ws) :
    (List.range n).map (fun i => m.read (p + BitVec.ofNat 64 (4 * i)) 4) = ws :=
  le_inj (k := 4) (by decide) ((memoryBytes_eq m p 4 n).symm.trans h)

theorem bytes_u32s {n : Usize} (xs : Std.Array U32 n) : bytes xs = le (words xs.val) := flatMap_le UScalar.bv xs.val

theorem bytes_u8s (xs : Slice U8) : bytes xs = bv xs.val :=
  (List.flatMap_congr fun x _ => by simp [bytes, BitVec.toLEBytes]).trans (List.map_eq_flatMap (f := U8.bv)).symm

/-- Block `i` of the bytes that memory holds. -/
theorem read_block {l : List (BitVec 8)} (h : memoryBytes m p l.length = l) {i : Nat} (hi : 64 * i + 64 ≤ l.length) :
    sha256hw.msgOf m (p + BitVec.ofNat 64 (64 * i)) = rind.spec.words ((l.drop (64 * i)).take 64) := by
  have len : ((l.drop (64 * i)).take 64).length = 64 := by simp; omega
  rw [sha256hw.msgOf, rind.spec.words, len]
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.mp hj
  have byte {c : Nat} (hc : c < 4) :
      m (p + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 c) =
      ((l.drop (64 * i)).take 64)[4 * j + c]! := by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, getElem!_pos _ _ (by omega),
      List.getElem_take, List.getElem_drop, ← List.getElem_of_eq h (by simp [memoryBytes]; omega)]
    simp [memoryBytes]
  have b0 := byte (c := 0) (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at b0
  exact congr (congr (congr (congrArg rind.spec.be32 b0) (byte (c := 1) (by decide))) (byte (c := 2) (by decide)))
    (byte (c := 3) (by decide))

section
variable {α : Type} [Layout α] {d : CallDesc α} {gpr : Reg → Addr} {sp : Addr} {syms : String → Addr}
  {N : Usize} {state : Std.Array U32 N} {blocks : Slice U8}

/-- The state, whole blocks and their count, apart from each other and from the stack. -/
structure Args (gpr : Reg → Addr) (sp : Addr) (m : Mem) (state : Std.Array U32 N) (blocks : Slice U8) (stack : Nat) :
    Prop where
  align : sp.toNat % 16 = 0
  state : (List.range N.val).map (fun i => m.read (gpr .x0 + BitVec.ofNat 64 (4 * i)) 4) = words state.val
  input : memoryBytes m (gpr .x1) (bv blocks.val).length = bv blocks.val
  count : (gpr .x2).toNat = blocks.length / 64
  stateFrame : Region.Disjoint ⟨gpr .x0, 4 * N.val⟩ ⟨sp - BitVec.ofNat 64 stack, stack⟩
  dataFrame : Region.Disjoint ⟨gpr .x1, 64 * (gpr .x2).toNat⟩ ⟨sp - BitVec.ofNat 64 stack, stack⟩
  dataState : Region.Disjoint ⟨gpr .x1, 64 * (gpr .x2).toNat⟩ ⟨gpr .x0, 4 * N.val⟩

abbrev Shape (d : CallDesc α) (state : Std.Array U32 N) (blocks : Slice U8) : Prop :=
  d.args = [(.x0, .refMut (bytes state)), (.x1, .ref (bytes blocks)), (.x2, .imm (BitVec.ofNat 64 (blocks.length / 64)))]

theorem owned (shape : Shape d state blocks) :
    d.owned gpr sp = [⟨sp - BitVec.ofNat 64 d.stack, d.stack⟩, ⟨gpr .x0, 4 * N.val⟩] := by
  simp [Operands.owned, refMuts, shape]

theorem Args.of (shape : Shape d state blocks) (h : Held d gpr sp m syms) (whole : blocks.length % 64 = 0)
    (fits : blocks.length < 2 ^ 63) : Args gpr sp m state blocks d.stack := by
  obtain ⟨⟨args, apart, shared⟩, align, -, -⟩ := h
  rw [owned shape] at apart shared
  rw [shape] at args shared
  simp only [List.forall_mem_cons, Arg.At] at args
  obtain ⟨⟨st, -⟩, ⟨inp, -⟩, cnt, -⟩ := args
  have count : (gpr .x2).toNat = blocks.length / 64 := by
    rw [show gpr .x2 = _ from cnt, BitVec.toNat_ofNat]
    omega
  have size : (bytes blocks).length = 64 * (gpr .x2).toNat := by
    rw [slice_length, count, size_u8, show blocks.val.length = blocks.length from rfl]; omega
  have reads := shared ⟨gpr .x1, (bytes blocks).length⟩ (by simp [refs])
  rw [size] at reads
  rw [bytes_u8s] at inp
  refine ⟨align, read_all ?_, inp, count, ?_, reads _ (.head _), reads _ (.tail _ (.head _))⟩
  · rw [← bytes_u32s, ← st]; simp
  · exact ((List.pairwise_cons.mp apart).1 _ (.head _)).symm

/-- What the proof may read besides its state and stack. -/
theorem readable (shape : Shape d state blocks) {stack : Nat} (a : Args gpr sp m state blocks stack)
    (whole : blocks.length % 64 = 0) : refs d.args gpr = [⟨gpr .x1, 64 * (gpr .x2).toNat⟩] := by
  have : 64 * (blocks.length / 64) = blocks.val.length := by
    have : blocks.val.length = blocks.length := rfl
    omega
  simp [shape, refs, a.count, this]

/-- The final state's words. -/
theorem returned {r : Std.Array U32 N} {d : CallDesc (Std.Array U32 N)} (shape : Shape d state blocks)
    (h : d.Returned gpr m r) :
    (List.range N.val).map (fun i => m.read (gpr .x0 + BitVec.ofNat 64 (4 * i)) 4) = words r.val := by
  refine read_all ?_
  rw [← bytes_u32s, h]
  simp [shape, refMuts, contents]

/-- The words of the call's one static, which its stack and state leave alone. -/
theorem table_held {sym : String} {ws : List (BitVec 32)} (statics : d.statics = [(sym, le ws)])
    (h : Held d gpr sp m syms) :
    refs d.tables syms = [⟨syms sym, 4 * ws.length⟩] ∧
      (∀ j < ws.length, m.read (syms sym + BitVec.ofNat 64 (4 * j)) 4 = ws[j]!) ∧
      ∀ w ∈ d.owned gpr sp, Region.Disjoint ⟨syms sym, 4 * ws.length⟩ w := by
  have tables : d.tables = [(sym, .ref (le ws))] := by rw [CallDesc.tables, statics]; rfl
  have held := h.statics
  have apart := h.constant
  rw [tables] at held apart
  have len : (le ws).length = 4 * ws.length := le_length (k := 4) ws
  refine ⟨by rw [tables, ← len]; rfl, fun j hj => ?_, fun w hw => ?_⟩
  · rw [getElem!_pos ws j hj]
    exact read_le (k := 4) (by decide) (held _ (.head _)).1 j hj
  · rw [← len]
    exact apart _ (.head _) w hw

/-- Everything the entry of a SHA-256 call holds. -/
theorem entry {s : asm.S} {sym : String} {ws : List (BitVec 32)} (h : Entry d s) (shape : Shape d state blocks)
    (statics : d.statics = [(sym, le ws)]) (whole : blocks.length % 64 = 0) (fits : blocks.length < 2 ^ 63) :
    Args s.vg.gpr s.vg.sp s.vg.mem state blocks d.stack ∧
      s.vg.rd = [⟨s.vg.gpr .x1, 64 * (s.vg.gpr .x2).toNat⟩, ⟨s.vg.syms sym, 4 * ws.length⟩] ∧
      s.vg.wr = [⟨s.vg.sp - BitVec.ofNat 64 d.stack, d.stack⟩, ⟨s.vg.gpr .x0, 4 * N.val⟩] ∧
      (∀ j < ws.length, s.vg.mem.read (s.vg.syms sym + BitVec.ofNat 64 (4 * j)) 4 = ws[j]!) ∧
      Region.Disjoint ⟨s.vg.syms sym, 4 * ws.length⟩ ⟨s.vg.sp - BitVec.ofNat 64 d.stack, d.stack⟩ ∧
      Region.Disjoint ⟨s.vg.syms sym, 4 * ws.length⟩ ⟨s.vg.gpr .x0, 4 * N.val⟩ := by
  have a := Args.of shape h.toHeld whole fits
  obtain ⟨tables, words, apart⟩ := table_held statics h.toHeld
  rw [owned shape] at apart
  exact ⟨a, by rw [h.rd, readable shape a whole, tables]; rfl, h.wr.trans (owned shape), words,
    apart _ (.head _), apart _ (.tail _ (.head _))⟩

/-- The exit of a SHA-256 call whose proof gives its state's words. -/
theorem exit {s u : asm.S} {d : CallDesc (Std.Array U32 N)} {out : List (BitVec 32)} (shape : Shape d state blocks)
    (clobbers : d.clobbers = volatile) (vectors : d.vectors = volatileV) (abi : abiPreserved s.vg u.vg)
    (x29 : u.x29 = s.x29) (dit : u.vg.dit = s.vg.dit)
    (mem : ∀ x, ¬ Region.Contains ⟨s.vg.gpr .x0, 4 * N.val⟩ x 1 →
      ¬ Region.Contains ⟨s.vg.sp - BitVec.ofNat 64 d.stack, d.stack⟩ x 1 → u.vg.mem x = s.vg.mem x)
    (hash : (List.range N.val).map (fun i => u.vg.mem.read (s.vg.gpr .x0 + BitVec.ofNat 64 (4 * i)) 4) = out) :
    Frame d s u ∧ ∀ r, d.Returned s.vg.gpr u.vg.mem r → words r.val = out := by
  refine ⟨.of_abi clobbers vectors abi x29 dit fun x hx => ?_, fun r h => (returned shape h).symm.trans hash⟩
  rw [owned shape] at hx
  exact mem x (hx _ (.tail _ (.head _))) (hx _ (.head _))
end

/-- The blocks a SHA-256 proof reads are the slice's. -/
theorem hashBlocks_held {s : asm.S} {N : Usize} {state : Std.Array U32 N} {blocks : Slice U8} {stack : Nat}
    (a : Args s.vg.gpr s.vg.sp s.vg.mem state blocks stack) (H : List (BitVec 32)) :
    rind.spec.s2n.hashBlocks (sha256hw.inputBlocks s) H (s.vg.gpr .x2).toNat =
      rind.spec.s2n.hashBlocks (fun i => rind.spec.words (((bv blocks.val).drop (64 * i)).take 64)) H
        (blocks.length / 64) := by
  rw [a.count]
  refine rind.spec.s2n.hashBlocks_congr _ fun i hi => ?_
  have len : (bv blocks.val).length = blocks.length := by simp [bv]
  rw [sha256hw.inputBlocks, a.count, ite_eq_left hi, sha256hw.msgs, read_block a.input (by omega)]

end rind.aarch64.shaCall
