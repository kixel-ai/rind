module
public import Rind.X86_64.ChaCha20Poly1305Slide
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad
open Rind.X86_64.ChaCha20Poly1305

/-!
# The final vector loop of seal

The output cursor catches up with the input after authenticating all
16 or 32 bytes. Every iteration starts with an authenticated prefix of
whole blocks and a stream long enough for the remaining message.
-/

namespace rind.x86_64.chacha20poly1305asm.SealHash

open OpenXor (data width)

variable {p : Bool} {b : Buffer} {s u t : S} {j k : Nat} {kp r0 r1 : Addr}
  {key aad : List VG.Byte} {regions : List Region}

structure Inv (p : Bool) (b : Buffer) (s : S) (r0 r1 : Addr) (aad : List VG.Byte) (j : Nat) (t : S) : Prop where
  keep : Buffer.Control s t
  cursor : b.Cursor j t
  aligned : j % 16 = 0
  acc : Acc t (value b r0 r1 aad j)
  rows : Stream p b t j (.xmm0 :: rest p)

private theorem move_dst (h : Hashed (mode p) b j s t) (acc : Acc t (value b r0 r1 aad (j+(mode p).size))) :
    ∃ u, execBlock I (advance p) t = some (u, []) ∧ Buffer.Control t u ∧ b.Cursor (j+width p) u ∧
      Acc u (value b r0 r1 aad (j+width p)) ∧ data p u.vg = data p t.vg := by
  cases p
  · exact ⟨t, rfl, .refl _, ⟨h.src, h.dst, h.len, h.done⟩, acc, rfl⟩
  · let u : S := {t with vg := t.vg.setReg .rdi (t.vg.gpr .rdi + 32)}
    refine ⟨u, rfl, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, ⟨h.src, ?_, h.len, h.done⟩, ⟨acc.lt,acc.mod⟩, rfl⟩
    have eq : t.vg.gpr .rdi = b.atByte j := h.dst
    change t.vg.gpr .rdi + 32 = _
    rw [eq, Buffer.atByte, Buffer.atByte, BitVec.ofNat_add, BitVec.add_assoc]
    rfl

private theorem live (h : Hashed (mode p) b j s t) (same : data p u.vg = data p t.vg)
    (rows : Stream p b s (j+width p) (rest p)) : Stream p b u (j+width p) (rest p) := by
  apply rows.congr
  intro r hr
  have ne : r ≠ .xmm3 ∧ r ≠ .xmm0 := by
    have ok : ∀ x ∈ rest p, x ≠ .xmm3 ∧ x ≠ .xmm0 := by cases p <;> decide
    exact ok _ hr
  have eq := h.left _ ne.1 (.inl ne.2)
  rw [same]
  cases p
  · exact eq.1
  · change t.vg.ymm r = s.vg.ymm r
    rw [State.ymm, eq.1, eq.2]; rfl

theorem iteration (h : Inv p b s r0 r1 aad j t) (frame : b.Frame t kp r0 r1 key aad regions)
    (fit : j + width p ≤ b.len) :
    ∃ u w, execBlock I (body p) t = some (u,w) ∧ Inv p b s r0 r1 aad (j + width p) u := by
  have rows := h.rows
  rw [Stream] at rows
  have size : (mode p).size = width p := by cases p <;> rfl
  have row : ((mode p).row t.vg).toLEBytes = (b.ks.drop j).take (mode p).size := by
    have pos : 0 < width p := by cases p <;> decide
    have first := rows.1 (by omega)
    cases p <;> exact first
  obtain ⟨u, _, e, written, acc⟩ := step (mode p) h.cursor (by rw [size]; exact fit) h.aligned frame h.acc row
  obtain ⟨v, move, g, c, a, same⟩ := move_dst written acc
  obtain ⟨out, shift, f, nextRows⟩ := slide_eq .xmm0 (by cases p <;> decide) (live written same rows.2)
  rw [body_eq]
  refine ⟨out, _, execBlock_append_of (execBlock_append_of e move) shift,
    h.keep.trans (written.toControl.trans (g.trans f.toControl)),
    ⟨by rw [f.gpr]; exact c.src, by rw [f.gpr]; exact c.dst, by rw [f.gpr]; exact c.len,
      by rw [f.mem]; exact c.done⟩, ?_, ?_, nextRows⟩
  · have eq := h.aligned
    cases p <;> simp [width] <;> omega
  · constructor <;> rw [f.gpr]
    · exact a.lt
    · exact a.mod

theorem loop (h : Inv p b s r0 r1 aad j t) (frame : b.Frame s kp r0 r1 key aad regions)
    (done : b.Done s.vg.mem k) (le : j ≤ b.len) :
    ∃ u w i, Exec I (OpenXor.vectorLoop p (body p)) t w u ∧ Inv p b s r0 r1 aad i u ∧
      j ≤ i ∧ i ≤ b.len ∧ b.len < i + width p ∧ (i-j) % width p = 0 := by
  apply OpenXor.vectors p (body p) (Inv p b s r0 r1 aad) (fun _ _ v => v.cursor.len) _ _ h le
  · intro i v a
    refine ⟨a.keep.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      ⟨a.cursor.src, a.cursor.dst, a.cursor.len, a.cursor.done⟩, a.aligned, ⟨a.acc.lt,a.acc.mod⟩, ?_⟩
    apply a.rows.congr
    intro r _
    cases p <;> rfl
  · intro i v a fit
    exact iteration a (frame.after done a.cursor.done a.keep) fit

end rind.x86_64.chacha20poly1305asm.SealHash

/-- info: 'rind.x86_64.chacha20poly1305asm.SealHash.loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.SealHash.loop
