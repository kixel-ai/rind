module
public import Rind.Aarch64.Abi.Sha256
public import Rind.Aarch64.ShaCall
public import Rind.Aarch64.Sha256Sail
@[expose] public section

/-!
# SHA-256's four-way compression on AArch64

`Sha256x4Asm` proves that the routine hashes four inputs of one length into
four states, `Sha256Sail` lifts it to Arm's Sail model, and
`aapcs64_call.sha256` carries it to the Rust wrapper. The inputs may coincide,
but the borrow of the states overlaps no input.
-/

open Aeneas Aeneas.Std Result VG VG.AArch64 rind.abi rind.aarch64.model rind.spec
namespace rind.aarch64.sha256x4

abbrev States := Std.Array (Std.Array U32 8#usize) 4#usize

theorem released : object release.sha256x8.sha256_compress_x4.body =
    ⟨Rind.AArch64.function Rind.AArch64.Sha256x4.prog⟩ := by release_words

theorem statics : release.sha256x8.sha256_compress_x4.statics.map (fun t => (t.symbol, t.bytes)) =
    [(Rind.AArch64.Sha256x4.kName, le s2n.constants)] := by decide +kernel

theorem states_held {m : Mem} {p : Addr} {n : Nat} {states : States} (h : memoryBytes m p n = bytes states) (l : L) :
    statesAt p m l = words (states.val[l.val]!).val :=
  shaCall.read_all (n := 8) ((part_held (k := 32) (fun x => by simp) h (i := l.val) (by simp)).trans
    (shaCall.bytes_u32s _))

section
variable {d : CallDesc States} {states : States} {b0 b1 b2 b3 : Slice U8} {s : asm.S}

abbrev Shape (d : CallDesc States) (states : States) (b0 b1 b2 b3 : Slice U8) : Prop :=
  d.args = [(.x0, .refMut (bytes states)), (.x1, .ref (bytes b0)), (.x2, .ref (bytes b1)), (.x3, .ref (bytes b2)),
    (.x4, .ref (bytes b3)), (.x5, .imm (BitVec.ofNat 64 (b0.length / 64)))]

theorem entry (h : Entry d s) (shape : Shape d states b0 b1 b2 b3) (stack : d.stack = 64)
    (statics : d.statics = [(Rind.AArch64.Sha256x4.kName, le s2n.constants)]) (hm : b0.length % 64 = 0)
    (hs : b0.length < 2 ^ 61) (hn : b0.length ≠ 0)
    (h1 : b1.length = b0.length) (h2 : b2.length = b0.length) (h3 : b3.length = b0.length) :
    d.owned s.vg.gpr s.vg.sp = [frameR s, stateR s] ∧ Pre s ∧ count s = b0.length / 64 ∧ statesAt (s.vg.gpr .x0) s.vg.mem = (fun l => words (states.val[l.val]!).val) ∧
      ∀ l : L, memoryBytes s.vg.mem (s.vg.gpr (ptr l)) (bv ([b0, b1, b2, b3].get l).val).length =
        bv ([b0, b1, b2, b3].get l).val := by
  obtain ⟨tables, constants, apart⟩ := shaCall.table_held statics h.toHeld
  have own : d.owned s.vg.gpr s.vg.sp = [frameR s, stateR s] := by
    simp [Operands.owned, refMuts, shape, stack, frameR, stateR]
  have regs := h.args
  rw [shape] at regs
  simp only [List.forall_mem_cons, Arg.At, shaCall.bytes_u8s] at regs
  obtain ⟨⟨st, -⟩, ⟨i0, -⟩, ⟨i1, -⟩, ⟨i2, -⟩, ⟨i3, -⟩, cnt, -⟩ := regs
  have cnt : count s = b0.length / 64 := by
    rw [count, show s.vg.gpr .x5 = _ from cnt, BitVec.toNat_ofNat]
    omega
  have size {b : Slice U8} (hb : b.length = b0.length) : b.val.length = 64 * count s := by
    rw [cnt, show b.val.length = b0.length from hb]
    omega
  have rd : refs d.args s.vg.gpr ++ refs d.tables s.vg.syms = inputs s := by
    rw [tables]
    simp [refs, shape, inputs, Rind.AArch64.Sha256x4.lanes, dataR, tableR, key, ptr, size rfl, size h1, size h2, size h3]
    rfl
  have shared : ∀ r ∈ inputs s, ∀ w ∈ [frameR s, stateR s], r.Disjoint w := by
    rw [← rd, ← own]
    exact fun r hr => (List.mem_append.mp hr).elim (h.shared r) (h.constant r)
  have disjoint := h.owned
  rw [own] at disjoint
  refine ⟨own, ⟨fun e => ?_, h.align, h.rd.trans rd, h.wr.trans own, fun r hr => ?_, fun r hr => shared r hr _ (.tail _ (.head _)),
    constants⟩, cnt, funext fun l => states_held st l, fun l => ?_⟩
  · have : 0 = b0.length / 64 := by rw [← cnt, count, e]; rfl
    omega
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact ((List.pairwise_cons.mp disjoint).1 _ (.head _)).symm
    · exact shared r hr _ (.head _)
  · fin_cases l <;> assumption
end

/-- Lane `l`'s state becomes `sha256_hash_blocks` of its input's blocks. -/
theorem sha256_compress_x4_spec (c : low.aarch64.cpu.HaveCryptoExt) (states : States) (b0 b1 b2 b3 : Slice U8)
    (hm : b0.length % 64 = 0) (h1 : b1.length = b0.length) (h2 : b2.length = b0.length) (h3 : b3.length = b0.length)
    (hs : b0.length < 2 ^ 61) (hn : b0.length ≠ 0) :
    low.aarch64.sha256x8.compress_x4 c states b0 b1 b2 b3 ⦃ r => ∀ l : L, words (r.val[l.val]!).val =
      s2n.hashBlocks (fun i => rind.spec.words (((bv ([b0, b1, b2, b3].get l).val).drop (64 * i)).take 64))
        (words (states.val[l.val]!).val) (b0.length / 64) ⦄ := by
  refine ((aapcs64_call.sha256 (.sha256X4 c states b0 b1 b2 b3 (by omega) (by omega) (by simp [h1, h2, h3]))).sail released) _ ?_
  intro s h
  obtain ⟨own, pre, cnt, held, input⟩ := entry h rfl rfl statics hm hs hn h1 h2 h3
  obtain ⟨t, u, run, post⟩ := sha256_compress_x4_sail.1 s pre
  refine ⟨t, u, run, .of_abi rfl rfl post.abi post.x29 post.dit fun x hx => ?_, fun r out l => ?_⟩
  · rw [own] at hx
    exact post.mem x (hx (stateR s) (.tail _ (.head _))) (hx (frameR s) (.head _))
  have out : memoryBytes u.vg.mem (s.vg.gpr .x0) _ = bytes r := (List.append_nil _).symm.trans (Eq.symm out)
  rw [← states_held out l, post.state, hashes, held, show (s.vg.gpr .x5).toNat = _ from cnt]
  refine sha256hw.hashBlocks_congr _ fun i hi => ?_
  have size : (bv ([b0, b1, b2, b3].get l).val).length = b0.length := by
    rw [bv_length]; fin_cases l <;> first | rfl | assumption
  rw [inputBlocks, cnt, ite_eq_left hi, atBlock, shaCall.read_block (input l) (by omega)]

end rind.aarch64.sha256x4
