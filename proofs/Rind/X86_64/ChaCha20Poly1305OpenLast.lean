module
public import Rind.X86_64.ChaCha20Poly1305OpenXor
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec.poly1305
open Rind.X86_64.ChaCha20Poly1305
open rind.chacha20poly1305mem

/-!
# Open's last whole row

After the wide XOR loop the AVX2 path can still have 16–31 bytes.
It copies the low half to XMM1 for a short tail, or writes it and
moves the high half to XMM1. SSE4.1 always uses the low half.
-/

namespace rind.x86_64.chacha20poly1305asm.OpenXor

theorem bytes_pair (hi lo : BitVec 128) : (hi ++ lo).toLEBytes = lo.toLEBytes ++ hi.toLEBytes := by
  apply bytes_ext (by simp [BitVec.toLEBytes_length])
  rw [leNum_toLEBytes, leNum_append, leNum_toLEBytes, leNum_toLEBytes, BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt lo.isLt, Nat.shiftLeft_eq, BitVec.toLEBytes_length]
  norm_num
  omega

def last : Bool → Prog I
  | false => .block OpenSse.tail16Init
  | true => seqs [.block OpenAvx2.tail32Xor, .ite (.vg .b) (.block []) (.block OpenAvx2.tail32Xor_1),
      .block OpenAvx2.exit]

/-- Exactly the state needed by the final byte loop, including the next partial row in XMM1. -/
structure Last (b : Buffer) (s : S) (j : Nat) (t : S) : Prop where
  keep : Buffer.Keeps s t
  cursor : b.Cursor j t
  key : j < b.len → (t.vg.xmm .xmm1).toLEBytes = (b.ks.drop j).take 16

variable {b : Buffer} {s t : S} {j : Nat} {avx : Bool}

private theorem low (h : Rows avx b j t.vg) (lt : j < b.len) :
    (t.vg.xmm .xmm0).toLEBytes = (b.ks.drop j).take 16 := by
  have first := h 0 (by decide) (by simpa using lt)
  simp only [Nat.mul_zero, Nat.add_zero, reg] at first
  cases avx
  · exact first
  · have e := congrArg (List.take 16) first
    change ((t.vg.ymm .xmm0).toLEBytes.take 16) = ((b.ks.drop j).take 32).take 16 at e
    rw [State.ymm, bytes_pair, List.take_left' (by simp [BitVec.toLEBytes_length]), List.take_take] at e
    exact e

private theorem high (h : Rows true b j t.vg) (lt : j + 16 < b.len) :
    (t.vg.ymmHi .xmm0).toLEBytes = (b.ks.drop (j + 16)).take 16 := by
  have first := h 0 (by decide) (by omega)
  simp only [Nat.mul_zero, Nat.add_zero, reg] at first
  have e := congrArg (List.drop 16) first
  change ((t.vg.ymm .xmm0).toLEBytes.drop 16) = ((b.ks.drop j).take 32).drop 16 at e
  rw [State.ymm, bytes_pair, List.drop_left' (by simp [BitVec.toLEBytes_length]),
    show 32 = 16 + 16 by decide, ← List.take_drop, List.drop_drop] at e
  exact e

private def test16 (t : S) :=
  let x := t.vg.gpr .rbx
  let g := arithFlags t.vg (x - 16) (x.toNat < 16) (subOverflow x 16 (x - 16))
  { t with vg := g.setV .l128 .xmm1 (g.xmm .xmm0) 0 }

private theorem row16 (h : Inv true b s j t) (wr : InRegions s.vg.wr b.ptr b.len) (fit : j + 16 ≤ b.len) :
    ∃ u w, execBlock I OpenAvx2.tail32Xor_1 (test16 t) = some (u, w) ∧ Last b s (j + 16) u := by
  let v := test16 t
  let x := v.vg.gpr .rbx
  let a : S := {v with vg := (arithFlags v.vg (x - 16) (x.toNat < 16)
    (subOverflow x 16 (x - 16))).setReg .rbx (x - 16)}
  have ha : execBlock I [.vg (.alu .sub .rbx (.imm 16))] v = some (a, []) := rfl
  have hs : a.vg.ea (m .rsi 0) = t.vg.gpr .rsi := BitVec.add_zero _
  have hd : a.vg.ea (m .rdi 0) = t.vg.gpr .rdi := BitVec.add_zero _
  have hw : InRegions t.vg.wr (b.atByte j) 16 := by rw [h.keep.wr]; exact Buffer.access wr fit
  have hx := xorAvx128_store a .xmm1 .xmm0 (m .rsi 0) (m .rdi 0)
    (by rw [hs, h.cursor.src]; exact inRegions_rw hw) (by rw [hd, h.cursor.dst]; exact hw)
  dsimp only at hx
  rw [hs, hd] at hx
  have split : OpenAvx2.tail32Xor_1 = [.vg (.alu .sub .rbx (.imm 16))] ++
      [.vg (.vbinLoad .vpxor .l128 .xmm1 .xmm0 (m .rsi 0)), .vg (.vmovdquStore .l128 (m .rdi 0) .xmm1)] ++
      [.lea .rsi (m .rsi 16), .lea .rdi (m .rdi 16), Rind.X86_64.ChaCha20Poly1305.v (.vperm2i128 .xmm0 .xmm0 .xmm0 17),
        Rind.X86_64.ChaCha20Poly1305.v (.vmovdqa .l128 .xmm1 .xmm0)] := rfl
  refine ⟨?_, ?_, ?run, ?_⟩
  case run =>
    rw [split, execBlock_append, execBlock_append, ha]
    simp only [Option.bind_some, hx.1, Option.map_some, List.nil_append]
    rfl
  refine ⟨h.keep.trans ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    h.cursor.next fit rfl rfl rfl (t.vg.xmm .xmm0) (low h.rows (by omega)) rfl, high h.rows⟩
  intro r hr
  simp only [List.mem_cons, not_or] at hr
  change (if r = .rdi then _ else if r = .rsi then _ else if r = .rbx then _ else t.vg.gpr r) = _
  simp [hr.1, hr.2.1, hr.2.2.1]

private theorem clear {u : S} (h : Last b s j u) :
    ∃ t w, execBlock I OpenAvx2.exit u = some (t, w) ∧ Last b s j t := by
  refine ⟨?_, ?_, ?run, ?_⟩
  case run => rfl
  exact ⟨h.keep.trans ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨h.cursor.src, h.cursor.dst, h.cursor.len, h.cursor.done⟩, h.key⟩

private theorem finish (h : Inv avx b s j t) (wr : InRegions s.vg.wr b.ptr b.len) (le : j ≤ b.len)
    (lt : b.len < j + width avx) (aligned : j % 16 = 0) :
    ∃ u w, Exec I (last avx) t w u ∧ Last b s (16 * (b.len / 16)) u := by
  cases avx
  · change b.len < j + 16 at lt
    rw [show 16 * (b.len / 16) = j by omega]
    refine ⟨?_, ?_, Exec.block ?run, ?_⟩
    case run => rfl
    exact ⟨h.keep.trans ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨h.cursor.src, h.cursor.dst, h.cursor.len, h.cursor.done⟩, low h.rows⟩
  · change b.len < j + 32 at lt
    have e : execBlock I OpenAvx2.tail32Xor t = some (test16 t, []) := rfl
    have flag : I.eval (.vg .b) (test16 t) = some (decide (b.len < j + 16)) := by
      change some (decide ((t.vg.gpr .rbx).toNat < 16)) = _
      simp only [h.cursor.len, show b.len - j < 16 ↔ b.len < j + 16 by omega]
    by_cases short : b.len < j + 16
    · rw [decide_eq_true short] at flag
      have hs : Last b s j (test16 t) :=
        ⟨h.keep.trans ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          ⟨h.cursor.src, h.cursor.dst, h.cursor.len, h.cursor.done⟩, low h.rows⟩
      obtain ⟨u, _, eu, out⟩ := clear hs
      rw [show 16 * (b.len / 16) = j by omega]
      exact ⟨u, _, Exec.seq (Exec.block e) (Exec.seq (Exec.iteT flag (Exec.block rfl)) (Exec.block eu)), out⟩
    · rw [decide_eq_false short] at flag
      obtain ⟨v, _, ev, hv⟩ := row16 h wr (by omega)
      obtain ⟨u, _, eu, out⟩ := clear hv
      rw [show 16 * (b.len / 16) = j + 16 by omega]
      exact ⟨u, _, Exec.seq (Exec.block e) (Exec.seq (Exec.iteF flag (Exec.block ev)) (Exec.block eu)), out⟩

/-- From the last four vectors to the common suffix, including the skipped loops. -/
theorem correct (h : Inv avx b s j t) (wr : InRegions s.vg.wr b.ptr b.len)
    (le : j ≤ b.len) (aligned : j % 16 = 0) :
    ∃ u w, Exec I (.seq (code avx) (last avx)) t w u ∧ Last b s (16 * (b.len / 16)) u := by
  obtain ⟨v, _, k, ev, hv, jk, bound, lt, rem⟩ := loop h wr le
  have hk : k % 16 = 0 := by cases avx <;> simp [width] at rem <;> omega
  obtain ⟨u, _, eu, out⟩ := finish hv wr bound lt hk
  exact ⟨u, _, Exec.seq ev eu, out⟩

end rind.x86_64.chacha20poly1305asm.OpenXor

/-- info: 'rind.x86_64.chacha20poly1305asm.OpenXor.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.OpenXor.correct
