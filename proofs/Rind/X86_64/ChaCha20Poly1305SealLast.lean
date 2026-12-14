module
public import Rind.X86_64.ChaCha20Poly1305SealXor
public import Rind.X86_64.ChaCha20Poly1305OpenLast
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad
open Rind.X86_64.ChaCha20Poly1305

/-!
# The last whole row of seal

The AVX2 path hashes a final 16-byte store if the message reaches the
high lane. XMM0 then holds the next keystream row for the byte loop.
-/

namespace rind.x86_64.chacha20poly1305asm.SealHash

open OpenXor (width)

def last : Bool → Prog I
  | false => .block []
  | true => seqs [.block SealAvx2.shortTail, .ite (.vg .b) (.block []) (.block SealAvx2.shortTail_1),
      .block SealAvx2.exit]

def xorCode (p : Bool) : Prog I := .seq (OpenXor.vectorLoop p (body p)) (last p)

structure Last (b : Buffer) (s t : S) (r0 r1 : Addr) (aad : List VG.Byte) : Prop where
  keep : Buffer.Control s t
  cursor : b.Cursor b.full t
  acc : Acc t (b.accValue true r0 r1 aad)
  row : b.full < b.len → (t.vg.xmm .xmm0).toLEBytes = (b.ks.drop b.full).take 16

variable {p : Bool} {b : Buffer} {s t u : S} {j k : Nat} {kp r0 r1 : Addr}
  {key aad : List VG.Byte} {regions : List Region}

private theorem first (h : Inv p b s r0 r1 aad j t) (lt : b.len < j + width p) :
    OpenXor.Rows p b j t.vg := by
  intro i _ live
  have z : i = 0 := by cases p <;> simp [width] at lt live <;> omega
  subst i
  simp only [Nat.mul_zero, Nat.add_zero] at live ⊢
  have rows := h.rows
  rw [Stream] at rows
  exact rows.1 live

private theorem half (h : Inv true b s r0 r1 aad j t) (frame : b.Frame t kp r0 r1 key aad regions)
    (fit : j + 16 ≤ b.len) (lt : b.len < j + 32) :
    ∃ u w, execBlock I SealAvx2.shortTail_1 t = some (u,w) ∧ Last b s u r0 r1 aad := by
  have rows := first h lt
  obtain ⟨u, _, e, out, acc⟩ := step .half h.cursor fit h.aligned frame h.acc (OpenXor.low rows (by omega))
  have split : SealAvx2.shortTail_1 = Mode.half.body ++ [.lea .rdi (m .rdi 16),
    v (.vextracti128 .xmm0 .xmm0 1)] := rfl
  refine ⟨?_, ?_, ?run, ?_⟩
  case run => rw [split, execBlock_append, e]; rfl
  have atEnd : b.full = j + 16 := by have eq := h.aligned; unfold Buffer.full; omega
  refine ⟨h.keep.trans (out.toControl.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩), ?_, ?_, ?_⟩
  · rw [atEnd]
    refine ⟨out.src, ?_, out.len, out.done⟩
    have dst : u.vg.gpr .rdi = b.atByte j := out.dst
    change u.vg.gpr .rdi + 16 = _
    rw [dst, Buffer.atByte, Buffer.atByte, BitVec.ofNat_add, BitVec.add_assoc]; rfl
  · rw [Buffer.accValue, atEnd]
    exact ⟨acc.lt, acc.mod⟩
  · rw [atEnd]
    change j + 16 < b.len → (u.vg.ymmHi .xmm0).toLEBytes = _
    rw [(out.left .xmm0 (by decide) (.inr rfl)).2]
    exact OpenXor.high rows

private theorem clear (h : Last b s t r0 r1 aad) :
    ∃ u w, execBlock I SealAvx2.exit t = some (u,w) ∧ Last b s u r0 r1 aad := by
  refine ⟨?_, ?_, ?run, ?_⟩
  case run => rfl
  exact ⟨h.keep.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨h.cursor.src,h.cursor.dst,h.cursor.len,h.cursor.done⟩, ⟨h.acc.lt,h.acc.mod⟩, h.row⟩

private theorem short (h : Inv p b s r0 r1 aad j t) (le : j ≤ b.len) (lt : b.len < j + 16) :
    Last b s t r0 r1 aad := by
  have atEnd : b.full = j := by have eq := h.aligned; unfold Buffer.full; omega
  refine ⟨h.keep, by rw [atEnd]; exact h.cursor, by rw [Buffer.accValue, atEnd]; exact h.acc, ?_⟩
  rw [atEnd]
  exact OpenXor.low (first h (by cases p <;> simp [width] <;> omega))

private theorem finish (h : Inv p b s r0 r1 aad j t) (frame : b.Frame s kp r0 r1 key aad regions)
    (done : b.Done s.vg.mem k) (le : j ≤ b.len) (lt : b.len < j + width p) :
    ∃ u w, Exec I (last p) t w u ∧ Last b s u r0 r1 aad := by
  cases p
  · exact ⟨t, _, Exec.block rfl, short h le lt⟩
  · obtain ⟨e, flag, _⟩ := OpenXor.compare h.cursor.len false
    let v := OpenXor.test false t
    have test : Inv true b s r0 r1 aad j v := by
      refine ⟨h.keep.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
        ⟨h.cursor.src,h.cursor.dst,h.cursor.len,h.cursor.done⟩, h.aligned, ⟨h.acc.lt,h.acc.mod⟩, ?_⟩
      exact h.rows.congr (fun _ _ => rfl)
    change I.eval (.vg .b) v = some (decide (b.len < j + 16)) at flag
    by_cases small : b.len < j + 16
    · rw [decide_eq_true small] at flag
      obtain ⟨u, _, exit, out⟩ := clear (short test le small)
      exact ⟨u, _, Exec.seq (Exec.block e) (Exec.seq (Exec.iteT flag (Exec.block rfl)) (Exec.block exit)), out⟩
    · rw [decide_eq_false small] at flag
      obtain ⟨_, _, step, post⟩ := half test (frame.after done test.cursor.done test.keep) (by omega) lt
      obtain ⟨u, _, exit, out⟩ := clear post
      exact ⟨u, _, Exec.seq (Exec.block e) (Exec.seq (Exec.iteF flag (Exec.block step)) (Exec.block exit)), out⟩

theorem correct (h : Inv p b s r0 r1 aad j t) (frame : b.Frame s kp r0 r1 key aad regions)
    (done : b.Done s.vg.mem k) (le : j ≤ b.len) :
    ∃ u w, Exec I (xorCode p) t w u ∧ Last b s u r0 r1 aad := by
  obtain ⟨_, _, _, e, inv, _, bound, lt, _⟩ := loop h frame done le
  obtain ⟨u, _, run, out⟩ := finish inv frame done bound lt
  exact ⟨u, _, Exec.seq e run, out⟩

/-- The mask selected by the remainder must survive the full buffer's writes. -/
structure Mask (b : Buffer) (s : S) : Prop where
  aligned : (Partial.maskAddr s.vg.syms (b.len % 16)).toNat % 16 = 0
  load : s.vg.load128 (Partial.maskAddr s.vg.syms (b.len % 16)) = some (Partial.mask (b.len % 16))
  sep : Mem.Sep (Partial.maskAddr s.vg.syms (b.len % 16)) 16 b.ptr b.len

theorem Mask.after (h : Mask b s) (ctrl : Buffer.Control s t)
    (before : b.Done s.vg.mem j) (after : b.Done t.vg.mem k) : Mask b t := by
  let ptr := Partial.maskAddr s.vg.syms (b.len % 16)
  have eq : t.vg.mem.readW ptr 128 = s.vg.mem.readW ptr 128 := by
    apply Mem.readW_congr
    intro i hi
    have a := Buffer.outside after h.sep 0 16 (by decide) i hi
    have c := Buffer.outside before h.sep 0 16 (by decide) i hi
    simpa [ptr] using a.trans c.symm
  refine ⟨by rw [ctrl.syms]; exact h.aligned, ?_, by rw [ctrl.syms]; exact h.sep⟩
  rw [ctrl.syms, State.load128, ctrl.rd, ctrl.wr, show t.vg.mem.readW (Partial.maskAddr _ _) 128 = _ from eq]
  exact h.load

theorem through_return (h : Inv p b s r0 r1 aad j t) (frame : b.Frame s kp r0 r1 key aad regions)
    (done : b.Done s.vg.mem k) (le : j ≤ b.len) (mask : 0 < b.len % 16 → Mask b s) :
    ∃ u w, Exec I (.seq (xorCode p) (Finish.code true p)) t w u ∧ b.Returned true s u key aad regions := by
  obtain ⟨u, _, e, post⟩ := correct h frame done le
  have m (pos : 0 < b.len % 16) (_ : true = true) : Partial.MaskAt u (b.len % 16) := by
    have a := (mask pos).after post.keep done post.cursor.done
    exact ⟨a.aligned, a.load, by rw [post.cursor.dst]; exact Buffer.suffix_sep a.sep b.whole⟩
  have f := frame.after done post.cursor.done post.keep
  obtain ⟨out, _, run, ret⟩ := Buffer.finish true p post.cursor post.row f m post.acc
  exact ⟨out, _, Exec.seq e run, ret.before frame.stack done post.cursor.done post.keep⟩

end rind.x86_64.chacha20poly1305asm.SealHash

/-- info: 'rind.x86_64.chacha20poly1305asm.SealHash.through_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.SealHash.through_return
