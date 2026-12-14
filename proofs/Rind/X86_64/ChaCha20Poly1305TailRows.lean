module
public import Rind.X86_64.ChaCha20Poly1305Cursor
public import Rind.X86_64.ChaCha20Poly1305WideFeed
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.spec
open rind.spec.chacha20stream (bump bump_length keyBlock)
open Rind.X86_64.ChaCha20Poly1305

/-!
# Consecutive blocks in the register-only tails

The first block is in the highest live register group. The rounds may
visit that group first or last. Projecting just its four data registers
also ignores the 256-byte open's unused diagonal and the shared scratch.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave.Small

open WideFeed (Block)

abbrev Quad := BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128

def lane (f : XReg → BitVec 128) (r : Group) : Quad :=
  r.apply fun a b c d _ => (f a, f b, f c, f d)

private def turn (h : Half) (q : Quad) : Quad := h q.1 q.2.1 q.2.2.1 q.2.2.2

def words (x : Block) : Quad := (row x 0, row x 1, row x 2, row x 3)

def paired : Width → Bool
  | .s64 | .s128 | .s192 => false
  | _ => true

def get (hi : Bool) (r : Group) (g : State) := lane (if hi then g.ymmHi else g.xmm) r

private def Acts (f : State → State) (hi : Bool) (r : Group) : Prop :=
  ∀ g, get hi r (f g) = turn diagV (turn colV (get hi r g))

private theorem acts (d : Width) (hi : Bool) (r : Group) (live : r ∈ groups d)
    (valid : hi = true → paired d = true) : Acts (round d) hi r := by
  cases d <;> cases r <;> cases hi <;> simp [groups, paired] at live valid <;> intro g <;> rfl

private theorem cursor_acts (d : Cursor.Tail) (hi : Bool) (r : Group) (live : r ∈ groups (Cursor.width d)) :
    Acts (Cursor.round d) hi r := by
  cases d <;> cases r <;> cases hi <;> simp [Cursor.width, groups] at live <;> intro g <;> rfl

private theorem iterate {f : State → State} {hi : Bool} {r : Group} {g : State} {x : Block}
    (step : Acts f hi r) (hx : x.length = 16) (initial : get hi r g = words x) (j : Nat) :
    get hi r (f^[j] g) = words (chacha20.innerBlock^[j] x) := by
  induction j with
  | zero => exact initial
  | succ j ih =>
    rw [Function.iterate_succ_apply', step, ih, Function.iterate_succ_apply']
    have len : (chacha20.innerBlock^[j] x).length = 16 := by rw [iterate_length, hx]
    have h := quad_rows _ len _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩
    exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2))

def slot : Group → Nat
  | .first => 0
  | .second => 1
  | .third => 2

/-- Data counters start at one. Each AVX2 register holds two consecutive counters. -/
def counter (d : Width) (i : Nat) (r : Group) (hi : Bool) : Nat :=
  i + ((groups d).length - (slot r + 1)) * (if paired d then 2 else 1) + 1 + hi.toNat

/-- Only live lanes have initial rows or contribute to the output. -/
def Blocks (d : Width) (g : State) (st : Block) (i : Nat) (f : Block → Block) : Prop :=
  ∀ r ∈ groups d, ∀ hi, (hi = true → paired d = true) →
    get hi r g = words (f (bump st (counter d i r hi)))

variable {s t : S} {st : Block} {i : Nat}

private theorem blocks_iter {d : Width} {f : State → State}
    (step : ∀ r ∈ groups d, ∀ hi, (hi = true → paired d = true) → Acts f hi r)
    (h : st.length = 16) (initial : Blocks d s.vg st i id)
    (v : t = mix t { s with vg := f^[10] s.vg }) : Blocks d t.vg st i (chacha20.innerBlock^[10]) := by
  intro r live hi valid
  have eq := iterate (step r live hi valid) ((bump_length _ _).trans h) (initial r live hi valid) 10
  rw [v]
  cases hi <;> exact eq

/-- Ten rounds in any smaller seal tail or indexed open tail. -/
theorem rows {d : Width} (h : st.length = 16) (initial : Blocks d s.vg st i id)
    (v : t = mix t (vec d s 10)) : Blocks d t.vg st i (chacha20.innerBlock^[10]) :=
  blocks_iter (f := round d) (fun r live hi => acts d hi r live) h initial v

/-- Ten rounds in the AVX2 open tails with a moving input cursor. -/
theorem Cursor.rows {d : Cursor.Tail} (h : st.length = 16) (initial : Blocks (Cursor.width d) s.vg st i id)
    (v : t = mix t (Cursor.vec d s 10)) : Blocks (Cursor.width d) t.vg st i (chacha20.innerBlock^[10]) :=
  blocks_iter (f := Cursor.round d) (fun r live hi _ => cursor_acts d hi r live) h initial v

end rind.x86_64.chacha20poly1305asm.Interleave.Small

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.Small.rows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr12_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr4_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr8_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pxor_W._native.bv_decide.ax_1_43] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.Small.rows

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.Small.Cursor.rows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr12_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr4_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr8_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pxor_W._native.bv_decide.ax_1_43] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.Small.Cursor.rows
