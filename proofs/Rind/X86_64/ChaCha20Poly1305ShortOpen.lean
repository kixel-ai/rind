module
public import Rind.X86_64.ChaCha20Poly1305ShortStep
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad
open Rind.X86_64.ChaCha20Poly1305
open Rind.X86_64.PolyHashAd (addAt mul)

namespace rind.x86_64.chacha20poly1305asm.Interleave.ShortOpen

open OpenExit (Scalar scalar update)
open OpenXor (data width)
open SealHash (Mode Stream)

variable {s t u : S} {b : Buffer} {p : Bool} {d : Mode} {j k : Nat} {kp r0 r1 : Addr}
  {key aad : List VG.Byte} {regions : List Region}

open SealHash (mode)
open rind.spec.poly1305 (bytesAt_take)

/-!
# Short open through return

After every full vector the cursors and authenticated input agree.
The last half-vector can advance all three by a further 16 bytes.
-/

def rest (p : Bool) : List XReg :=
  if p then SealHash.rest true else [.xmm5,.xmm9,.xmm13,.xmm2,.xmm6,.xmm10,.xmm14]

def body (p : Bool) := if p then OpenAvx2.shortHashAndXorLoop_1 else OpenSse.upTo128XorHash_1

theorem body_eq (p : Bool) :
    body p = stepCode (mode p) ++ SealHash.slide p (head p) (rest p) := by cases p <;> rfl

structure Inv (p : Bool) (b : Buffer) (s : S) (r0 r1 : Addr) (aad : List VG.Byte) (j : Nat) (t : S) : Prop where
  keep : Buffer.Control s t
  cursor : b.Cursor j t
  aligned : j % 16 = 0
  acc : Acc t (b.openPrefix j r0 r1 aad)
  rows : Stream p b t j (head p :: rest p)

private theorem iteration (h : Inv p b s r0 r1 aad j t) (frame : b.Frame t kp r0 r1 key aad regions)
    (fit : j + width p ≤ b.len) :
    ∃ u w, execBlock I (body p) t = some (u,w) ∧ Inv p b s r0 r1 aad (j + width p) u := by
  have rows := h.rows
  rw [SealHash.Stream] at rows
  have size : (mode p).size = width p := by cases p <;> rfl
  have pos : 0 < width p := by cases p <;> decide
  have row := rows.1 (by omega)
  obtain ⟨u,_,e,out⟩ := step (mode p) h.cursor frame (by rw [size]; exact fit) h.aligned h.acc
    (by cases p <;> exact row)
  have live : Stream p b u (j+width p) (rest p) := by
    apply rows.2.congr
    intro r hr
    have ne : ∀ x ∈ rest p, x ≠ .xmm3 ∧ x ≠ source (mode p) := by cases p <;> decide
    have eq := out.left _ (ne _ hr).1 (.inl (ne _ hr).2)
    cases p
    · exact eq.1
    · change u.vg.ymm r = t.vg.ymm r
      rw [State.ymm,eq.1,eq.2]; rfl
  obtain ⟨v,shift,f,next⟩ := SealHash.slide_eq (head p) (by cases p <;> decide) live
  rw [body_eq]
  refine ⟨v,_,execBlock_append_of e shift,h.keep.trans (out.keep.trans f.toControl),?_,?_,?_,next⟩
  · rw [← size]
    exact ⟨by rw [f.gpr]; exact out.cursor.src,by rw [f.gpr]; exact out.cursor.dst,
      by rw [f.gpr]; exact out.cursor.len,by rw [f.mem]; exact out.cursor.done⟩
  · have eq := h.aligned
    cases p <;> simp [width] <;> omega
  · rw [← size]
    constructor <;> rw [f.gpr]
    · exact out.acc.lt
    · exact out.acc.mod

private theorem loop (h : Inv p b s r0 r1 aad 0 s) (frame : b.Frame s kp r0 r1 key aad regions) :
    ∃ u w i, Exec I (OpenXor.vectorLoop p (body p)) s w u ∧ Inv p b s r0 r1 aad i u ∧
      0 ≤ i ∧ i ≤ b.len ∧ b.len < i + width p ∧ (i-0) % width p = 0 := by
  apply OpenXor.vectors p (body p) (Inv p b s r0 r1 aad) (fun _ _ v => v.cursor.len) _ _ h (Nat.zero_le _)
  · intro i v a
    refine ⟨a.keep.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      ⟨a.cursor.src,a.cursor.dst,a.cursor.len,a.cursor.done⟩,a.aligned,⟨a.acc.lt,a.acc.mod⟩,?_⟩
    exact a.rows.congr (fun _ _ => by cases p <;> rfl)
  · intro i v a fit
    exact iteration a (frame.after h.cursor.done a.cursor.done a.keep) fit

structure Last (b : Buffer) (s t : S) (r0 r1 : Addr) (aad : List VG.Byte) : Prop where
  keep : Buffer.Control s t
  cursor : b.Cursor b.full t
  acc : Acc t (b.openPrefix b.full r0 r1 aad)
  row : b.full < b.len → (t.vg.xmm .xmm1).toLEBytes = (b.ks.drop b.full).take 16

private theorem half (c : b.Cursor j t) (frame : b.Frame t kp r0 r1 key aad regions)
    (keep : Buffer.Control s t) (a : Acc t (b.openPrefix j r0 r1 aad)) (aligned : j%16 = 0)
    (rows : OpenXor.Rows true b j t.vg) (fit : j+16 ≤ b.len) (lt : b.len < j+32) :
    ∃ u w, execBlock I OpenAvx2.shortTail32_1 t = some (u,w) ∧ Last b s u r0 r1 aad := by
  obtain ⟨u,_,e,out⟩ := step .half c frame fit aligned a (OpenXor.low rows (by omega))
  have split : OpenAvx2.shortTail32_1 = stepCode .half ++ [v (.vextracti128 .xmm1 .xmm0 1)] := rfl
  refine ⟨?_,?_,?run,?_⟩
  case run => rw [split,execBlock_append,e]; rfl
  have eq : b.full = j+16 := by unfold Buffer.full; omega
  refine ⟨keep.trans (out.keep.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩),?_,?_,?_⟩
  · rw [eq]
    exact ⟨out.cursor.src,out.cursor.dst,out.cursor.len,out.cursor.done⟩
  · rw [eq]; exact ⟨out.acc.lt,out.acc.mod⟩
  · rw [eq]
    change j+16 < b.len → (u.vg.ymmHi .xmm0).toLEBytes = _
    rw [(out.left .xmm0 (by decide) (.inr rfl)).2]
    exact OpenXor.high rows

private theorem clear (h : Last b s t r0 r1 aad) :
    ∃ u w, execBlock I OpenAvx2.shortTail32Exit t = some (u,w) ∧ Last b s u r0 r1 aad := by
  refine ⟨?_,?_,?run,?_⟩
  case run => rfl
  exact ⟨h.keep.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨h.cursor.src,h.cursor.dst,h.cursor.len,h.cursor.done⟩,⟨h.acc.lt,h.acc.mod⟩,h.row⟩

def tail : Prog I := seqs [.block OpenAvx2.shortTail32,
  .ite (.vg .b) (.block []) (.block OpenAvx2.shortTail32_1),.block OpenAvx2.shortTail32Exit]

private theorem last (h : Inv true b s r0 r1 aad j t) (frame : b.Frame s kp r0 r1 key aad regions)
    (done : b.Done s.vg.mem 0) (le : j ≤ b.len) (lt : b.len < j+32) :
    ∃ u w, Exec I tail t w u ∧ Last b s u r0 r1 aad := by
  let g := (OpenXor.test false t).vg
  let u : S := {t with vg := g.setV .l128 .xmm1 (g.xmm .xmm0) 0}
  have e : execBlock I OpenAvx2.shortTail32 t = some (u,[]) := rfl
  have flag : I.eval (.vg .b) u = some (decide (b.len < j+16)) := (OpenXor.compare h.cursor.len false).2.1
  have keep : Buffer.Control s u := h.keep.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have c : b.Cursor j u := ⟨h.cursor.src,h.cursor.dst,h.cursor.len,h.cursor.done⟩
  have a : Acc u (b.openPrefix j r0 r1 aad) := ⟨h.acc.lt,h.acc.mod⟩
  have rows : OpenXor.Rows true b j u.vg := by
    intro i _ live
    change j+32*i < b.len at live
    have z : i = 0 := by omega
    subst i
    have stream := h.rows
    rw [SealHash.Stream] at stream
    exact stream.1 (by omega)
  by_cases short : b.len < j+16
  · rw [decide_eq_true short] at flag
    have eq : b.full = j := by have := h.aligned; unfold Buffer.full; omega
    have post : Last b s u r0 r1 aad := by
      refine ⟨keep,?_,?_,?_⟩ <;> rw [eq]
      · exact c
      · exact a
      · have eqRow : u.vg.xmm .xmm1 = u.vg.xmm .xmm0 := rfl
        rw [eqRow]; exact OpenXor.low (t := u) rows
    obtain ⟨z,_,exit,out⟩ := clear post
    exact ⟨z,_,Exec.seq (Exec.block e) (Exec.seq (Exec.iteT flag (Exec.block rfl)) (Exec.block exit)),out⟩
  · rw [decide_eq_false short] at flag
    obtain ⟨_,_,run,post⟩ := half c (frame.after done c.done keep) keep a h.aligned rows (by omega) lt
    obtain ⟨z,_,exit,out⟩ := clear post
    exact ⟨z,_,Exec.seq (Exec.block e) (Exec.seq (Exec.iteF flag (Exec.block run)) (Exec.block exit)),out⟩

def code (p : Bool) : Prog I :=
  let vectors := OpenXor.vectorLoop p (body p)
  if p then .seq vectors tail else vectors

theorem after_ad (p : Bool) (c : b.Cursor 0 s) (frame : b.Frame s kp r0 r1 key aad regions)
    (acc : Acc s (b.openPrefix 0 r0 r1 aad)) (rows : Stream p b s 0 (head p :: rest p)) :
    ∃ z, Runs (.seq (code p) (Finish.code false p)) s z ∧ b.Returned false s z key aad regions := by
  obtain ⟨t,_,j,e,h,_,le,lt,_⟩ := loop (p := p) ⟨.refl _,c,rfl,acc,rows⟩ frame
  have endLoop : ∃ u w, Exec I (code p) s w u ∧ Last b s u r0 r1 aad := by
    cases p
    · change b.len < j+16 at lt
      have eq : b.full = j := by have := h.aligned; unfold Buffer.full; omega
      refine ⟨t,_,e,h.keep,?_,?_,?_⟩ <;> rw [eq]
      · exact h.cursor
      · exact h.acc
      · have stream := h.rows
        rw [SealHash.Stream] at stream
        exact stream.1
    · obtain ⟨u,_,run,out⟩ := last h frame c.done le lt
      exact ⟨u,_,Exec.seq e run,out⟩
  obtain ⟨u,_,run,out⟩ := endLoop
  have a : Acc u (b.accValue false r0 r1 aad) := by
    simp only [Buffer.accValue,Buffer.ciphertext,Bool.false_eq_true,↓reduceIte]
    rw [bytesAt_take _ _ (by have := b.whole; omega)]
    exact out.acc
  obtain ⟨z,_,finish,ret⟩ := Buffer.finish false p out.cursor out.row
    (frame.after c.done out.cursor.done out.keep) (by simp) a
  exact ⟨z,⟨_,Exec.seq run finish⟩,ret.before frame.stack c.done out.cursor.done out.keep⟩

end rind.x86_64.chacha20poly1305asm.Interleave.ShortOpen

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.ShortOpen.after_ad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.ShortOpen.after_ad
