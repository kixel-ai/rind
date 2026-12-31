module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.BytesLayout
public import Rind.X86_64.Abi.ChaCha20
public import Rind.X86_64.ChaCha20Ssse3Proof
public import Rind.X86_64.RsazAsm
public import Rind.X86_64.SysVProof
public import Rind.X86_64.Mxcsr
public import Rind.VgChaCha20Glue
public import Rind.ChaCha20Stream
@[expose] public section

/-! The generic call rule gives aws-lc's SSSE3 ChaCha20 its proof's entry state,
and turns the bytes it leaves into Rust's. -/

open Aeneas Aeneas.Std Result VG VG.X86_64 rind.abi rind.spec rind.x86_64.asm rind.x86_64.sysv
open Rind.X86_64.ChaCha20Ssse3 (Label Run piece rotName zeroName)
namespace rind.x86_64.chacha20ssse3

/-! ## MXCSR -/

/-- No section loads MXCSR. -/
theorem pieces_keep (l : Label) : (piece l).1.allInstrs mxcsr.keeps = true := by
  cases l <;> decide +kernel

theorem control_kept {l : Option Label} {s u : S} {t : List Leak} (run : Run l s t u) : u.vg.mxcsr = s.vg.mxcsr := by
  induction run with
  | stop => rfl
  | step run _ _ ih => exact ih.trans (mxcsr.kept (pieces_keep _) run)

/-! ## Rust values in memory -/

variable {m : Mem} {p : Addr}

/-- A vector's dwords hold its bytes. -/
theorem fourWords_bytes (v : V) : (fourWords v).flatMap BitVec.toLEBytes = v.toLEBytes := by
  conv_rhs => rw [← repack v, ofDwords]
  rw [spec.chacha20stream.toLEBytes_W]
  simp [fourWords]

/-- Four borrowed words are the dwords of the vector the code loads. -/
theorem fourWords_held {n : Nat} {ws : List U32} (h : memoryBytes m p n = ws.flatMap bytes) (i : Nat)
    (fit : 16 * i + 16 ≤ n) (count : 4 * i + 4 ≤ ws.length) :
    fourWords (m.readW (p + BitVec.ofNat 64 (16 * i)) 128) = ((ws.map (·.bv)).drop (4 * i)).take 4 := by
  have held : memoryBytes m (p + BitVec.ofNat 64 (16 * i)) 16 = ((le (ws.map (·.bv))).drop (4 * (4 * i))).take 16 := by
    rw [show 4 * (4 * i) = 16 * i by omega]
    exact range_held (h.trans (flatMap_le UScalar.bv ws)) fit
  refine le_inj (k := 4) (by decide) ?_
  rw [le, fourWords_bytes, show (m.readW (p + BitVec.ofNat 64 (16 * i)) 128).toLEBytes = _ from
    (congrArg BitVec.toLEBytes (BitVec.setWidth_eq _)).trans (read_bytes ..), held, le, spec.chacha20stream.flatMap_drop4]
  conv_lhs => rw [← List.take_append_drop 4 ((ws.map (·.bv)).drop (4 * i)), List.flatMap_append]
  refine List.take_left' ((le_length (k := 4) _).trans ?_)
  simp; omega

/-! ## The call -/

variable {α : Type} [abi.Layout α] {d : CallDesc α} {s : S}

/-- The call's stack and return address are clear of whatever each is clear of. -/
theorem stack_clear {r : Region} (below : r.Disjoint ⟨s.vg.gpr .rsp - 328, 328⟩) (top : r.Disjoint ⟨s.vg.gpr .rsp, 8⟩) :
    (stack s).Disjoint r := fun x h h' => by
  have low := below x h'
  have high := top x h'
  simp only [stack, sp, Region.Contains] at h low high
  bv_omega

/-- An aligned vector of a static that the call lends. -/
theorem literal_held (e : sysv.Entry d s) (stack : d.stack = 328) (ret : d.ret = true) {o : Nat} {v : V}
    (buffer : dataR s (len s) ∈ refMuts d.args s.vg.gpr) {sym : String} {ws : List (BitVec 64)}
    (static : (s.vg.syms sym, .ref (ws.flatMap BitVec.toLEBytes) 64) ∈ d.constants s)
    (holds : o + 16 ≤ (ws.flatMap BitVec.toLEBytes).length ∧ (ws.flatMap BitVec.toLEBytes).length ≤ 64 ∧ o % 16 = 0 ∧
      ((ws.flatMap BitVec.toLEBytes).drop o).take 16 = v.toLEBytes) : Literal s sym (BitVec.ofNat 64 o) v := by
  obtain ⟨fit, small, align, value⟩ := holds
  obtain ⟨held, aligned, rd⟩ := e.const static
  have clear := e.constant ⟨s.vg.syms sym, (ws.flatMap BitVec.toLEBytes).length⟩
    (List.mem_filterMap.mpr ⟨_, static, rfl⟩)
  have below := clear _ List.mem_cons_self
  have top := e.ret ret _ (List.mem_append_left _ rd)
  rw [stack] at below
  generalize (ws.flatMap BitVec.toLEBytes).length = n at *
  have part {r : Region} (h : (⟨s.vg.syms sym, n⟩ : Region).Disjoint r) :
      (⟨s.vg.syms sym + BitVec.ofNat 64 o, 16⟩ : Region).Disjoint r := fun x hx => h x (by
    simp only [Region.Contains] at hx ⊢
    bv_omega)
  refine ⟨?_, ⟨_, rd, ?_⟩, ?_, stack_clear (part below) (part top),
    (part (clear _ (.tail _ buffer))).symm⟩
  · change _ % 64 = 0 at aligned
    bv_omega
  · simp only [Region.Contains]
    bv_omega
  · refine List.singleton_inj.mp (le_inj (k := 16) (by decide) ?_)
    simp only [le, List.flatMap_singleton]
    rw [← value, ← range_held held fit, ← read_bytes]
    exact congrArg BitVec.toLEBytes (BitVec.setWidth_eq _)

/-- aws-lc's `ChaCha20_ctr32_ssse3_4x`, as `cipher_ssse3_4x` calls it, XORs
RFC 8439's keystream into a nonempty buffer in place, the block counter
wrapping. -/
theorem cipher_spec (token : low.x86_64.cpu.HaveSsse3) (key : Std.Array U32 8#usize)
    (counter_nonce : Std.Array U32 4#usize) (buffer : Slice U8) (some : 0 < buffer.length)
    (size : buffer.length < 2 ^ 63) :
    chacha20.low.x86_64.chacha20.cipher_ssse3_4x token key counter_nonce buffer ⦃ r =>
      bvs r.val = chacha20.encrypt (vg.wordBytes key.val) counter_nonce.val[0]!.bv
        (vg.wordBytes (counter_nonce.val.drop 1)) (bvs buffer.val) ⦄ := by
  refine sysv_x86_64_call.chacha20 (.ssse3 token key counter_nonce buffer size some) _ fun s e => ?_
  replace e : sysv.Entry _ s := e
  have count := e.args _ (.tail _ (.head _))
  obtain ⟨k, -, kr⟩ := e.ref (.tail _ (.tail _ (.head _)))
  obtain ⟨c, -, cr⟩ := e.ref (.tail _ (.tail _ (.tail _ (.head _))))
  have input := (e.args _ (.head _)).1
  have n : len s = buffer.length := by
    rw [len, show s.vg.gpr .rdx = _ from count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have bl : (bytes buffer).length = len s := by rw [n]; simp
  rw [bytes_length] at k kr c cr
  rw [bl] at input
  have lo := fourWords_held k 0 (by simp) (by simp)
  have hi := fourWords_held k 1 (by simp) (by simp)
  have cn := fourWords_held c 0 (by simp) (by simp)
  rw [show s.vg.gpr .rcx + BitVec.ofNat 64 (16 * 0) = _ from BitVec.add_zero _] at lo
  rw [show s.vg.gpr .r8 + BitVec.ofNat 64 (16 * 0) = _ from BitVec.add_zero _,
    List.take_of_length_le (by simp)] at cn
  have cn : fourWords (ctrNonce s) = counter_nonce.val.map (·.bv) := cn
  have key' : keyBytes s = vg.wordBytes key.val := by
    refine congrArg (List.flatMap BitVec.toLEBytes) ((congrArg₂ (· ++ ·) lo hi).trans ?_)
    rw [List.take_of_length_le (l := List.drop (4 * 1) _) (by simp)]
    exact List.take_append_drop 4 _
  have counter' : counter s = counter_nonce.val[0]!.bv := by
    refine (congrArg (·[0]!) cn).trans ?_
    simp [getElem!_pos]
  have nonce' : nonceBytes s = vg.wordBytes (counter_nonce.val.drop 1) := by
    rw [nonceBytes, nonceWords, cn, vg.wordBytes, List.map_drop]
  have data : dataR s (len s) ∈ refMuts (R := Reg) [(.rdi, .refMut (bytes buffer))] s.vg.gpr := by
    simp [refMuts, dataR, buf, bl]
  obtain ⟨t, u, run, post⟩ := chacha20_ctr32_ssse3_4x_correct.1 s {
    pos := n ▸ some
    bound := by omega
    src := e.same _ (.head _)
    wr := ⟨_, e.wr, data⟩
    key := kr
    nonce := cr
    room := e.stack
    align := e.sp16 rfl
    sep := stack_clear ((List.pairwise_cons.mp e.owned).1 _ data).symm (e.ret rfl _ (List.mem_append_right _ data))
    mask16 := literal_held e rfl rfl data (.head _) (o := 0) (by decide +kernel)
    mask8 := literal_held e rfl rfl data (.head _) (o := 16) (by decide +kernel)
    sigma := literal_held e rfl rfl data (.head _) (o := 32) (by decide +kernel)
    start := literal_held e rfl rfl data (.tail _ (.head _)) (o := 32) (by decide +kernel)
    inc := literal_held e rfl rfl data (.tail _ (.head _)) (o := 48) (by decide +kernel) }
  refine ⟨t, u, run, .saved rfl ⟨rfl, rfl, rfl⟩ post.preserved.abi.1 (control_kept run) ?_, fun r hr => ?_⟩
  · refine fun y hy => post.preserved.frame y fun r hr => ?_
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hy _ List.mem_cons_self
    · exact List.mem_singleton.mp hr ▸ hy _ (.tail _ data)
  · have out := (contents_one hr).symm
    have output := post.output
    rw [key', counter', nonce'] at output
    rw [show memoryBytes s.vg.mem (buf s) (len s) = _ from input,
      show bytes buffer = _ from flatMap_u8 buffer.val] at output
    exact (flatMap_u8 r.val).symm.trans (out.symm.trans ((congrArg _ bl).trans output))

end rind.x86_64.chacha20ssse3
