module
public import Rind.X86_64.ChaCha20Poly1305Batch
public import Rind.X86_64.ChaCha20Poly1305StreamRows
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec
open rind.spec.chacha20stream (bump keyBlock ksOf ksOf_chunk length_ksOf)
open rind.chacha20poly1305mem
open Rind.X86_64.ChaCha20Poly1305

/-!
# Four SSE loads, XORs and stores

The fourth XOR reverses its operands. Its result lives in the temporary
register, leaving the counter row intact for the following batch.
-/

namespace rind.x86_64.chacha20poly1305asm.Batch

open WideFeed (Block)
open Interleave (Group)
open Interleave.Small (get words)

def inputs (o : Nat) : List Ins :=
  [.vg (.movdquLoad .xmm3 (m .rsi o)), .vg (.movdquLoad .xmm7 (m .rsi (↑(o + 16 : Nat)))),
    .vg (.movdquLoad .xmm11 (m .rsi (↑(o + 32 : Nat)))), .vg (.movdquLoad .xmm15 (m .rsi (↑(o + 48 : Nat))))]

def xor4 (r : Group) : List Ins := r.apply fun a b c d _ =>
  [x (.bin .pxor a .xmm3), x (.bin .pxor b .xmm7), x (.bin .pxor c .xmm11), x (.bin .pxor .xmm15 d)]

def dest (r : Group) : List XReg := r.apply fun a b c _ _ => [a,b,c,.xmm15]

def sse (r : Group) (o : Nat) := inputs o ++ xor4 r ++ stores false o (dest r)

example : (OpenSse.tail128Rounds_2.drop 8).take 12 = sse .second 0 := rfl
example : (OpenSse.tail192Finish.drop 12).take 24 = sse .third 0 ++ sse .second 64 := rfl
example : (SealSse.tail192RoundsAndX1hash_2.drop 12).take 24 = sse .third 0 ++ sse .second 64 := rfl
example : (OpenSse.tail256Hash_1.drop 29).take 24 = sse .third 64 ++ sse .second 128 := rfl

variable {s t : S} {b : Buffer} {j o i n : Nat} {r : Group} {st : Block}

def read (g : State) (o : Nat) := g.mem.readW (g.ea (m .rsi o)) 128

private def load (g : State) (o : Nat) :=
  (((g.setXmm .xmm3 (read g o)).setXmm .xmm7 (read g (o+16))).setXmm .xmm11
    (read g (o+32))).setXmm .xmm15 (read g (o+48))

private theorem inputs_eq (h : At b j o s) (fit : j + o + 64 ≤ b.len) :
    ∃ w, execBlock I (inputs o) s = some ({s with vg := load s.vg o}, w) := by
  have rd (k : Nat) (hk : k ≤ o + 48) : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .rsi k)) 16 := by
    rw [ea h.src]; exact inRegions_rw (Buffer.access h.wr (by omega))
  have ld (k : Nat) (hk : k ≤ o + 48) : s.vg.load128 (s.vg.ea (m .rsi k)) = some (read s.vg k) :=
    ite_eq_left (rd k hk)
  have addr (g : State) (r : XReg) (v : BitVec 128) (m : MemOp) : (g.setXmm r v).ea m = g.ea m := rfl
  simp only [inputs, execBlock, I, Rind.X86_64.isa, Rind.X86_64.exec, VG.X86_64.exec, load128_setXmm,
    addr, ld o (by omega), ld (o+16) (by omega), ld (o+32) (by omega), ld (o+48) (by omega),
    Option.map_some]
  exact ⟨_, rfl⟩

/-- All later groups still contain their original rows. -/
def Other (r : Group) (s t : S) : Prop :=
  ∀ q : Group, q ≠ r → ∀ hi, get hi q t.vg = get hi q s.vg

private def changes (g : State) (o : Nat) (r : Group) :=
  r.apply fun a b c d _ =>
    ((((load g o).setXmm a (g.xmm a ^^^ read g o)).setXmm b (g.xmm b ^^^ read g (o+16))).setXmm
      c (g.xmm c ^^^ read g (o+32))).setXmm .xmm15 (read g (o+48) ^^^ g.xmm d)

private def mixed (g : State) (o : Nat) (r : Group) := {g with xmm := (changes g o r).xmm}

private theorem changes_eq (g : State) (o : Nat) (r : Group) : mixed g o r = changes g o r := by
  refine eq_of_vec rfl ?_ ?_ ?_
  · change g.ymmHi = _
    cases r <;> simp only [changes, load, Group.apply, ymmHi_setXmm]
  · change g.zmmHi = _
    cases r <;> simp only [changes, load, Group.apply, zmmHi_setXmm]
  · have e : novec (mixed g o r) = novec g := rfl
    rw [e]
    cases r <;> simp only [changes, load, Group.apply, novec_setXmm]

private theorem xor4_eq (s : S) (o : Nat) (r : Group) :
    execBlock I (xor4 r) {s with vg := load s.vg o} = some ({s with vg := mixed s.vg o r}, []) := by
  rw [changes_eq]
  cases r <;> rfl

private theorem mixed_other (s : S) (o : Nat) (r : Group) : Other r s {s with vg := mixed s.vg o r} := by
  intro q ne hi
  cases hi
  · cases r <;> cases q <;> first | contradiction |
      simp [Interleave.Small.get, Interleave.Small.lane, mixed, changes, Group.apply, load, xmm_setXmm]
  · rfl

private theorem mix (r : Group) (h : At b j o s) (fit : j + o + 64 ≤ b.len) :
    ∃ t w, execBlock I (inputs o ++ xor4 r) s = some (t, w) ∧ At b j o t ∧ Buffer.Keeps s t ∧ Other r s t ∧
      (r.apply fun a b c d _ =>
        t.vg.xmm a = s.vg.xmm a ^^^ read s.vg o ∧
        t.vg.xmm b = s.vg.xmm b ^^^ read s.vg (o+16) ∧
        t.vg.xmm c = s.vg.xmm c ^^^ read s.vg (o+32) ∧
        t.vg.xmm .xmm15 = read s.vg (o+48) ^^^ s.vg.xmm d) := by
  obtain ⟨_, e⟩ := inputs_eq h fit
  refine ⟨_, _, execBlock_append_of e (xor4_eq s o r), ?_, ?_, mixed_other s o r, ?_⟩
  · exact ⟨h.src, h.dst, h.len, h.wr, h.done⟩
  · exact ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases r <;> simp [mixed, changes, Group.apply, xmm_setXmm]

private theorem chunks (h : At b j o s) (fit : j + o + 64 ≤ b.len) (len : st.length = 16)
    (ks : b.ks = ksOf st n) (idx : j + o = 64 * i)
    (rows : get false r s.vg = words (keyBlock (bump st (i + 1))))
    (xor : r.apply fun a b c d _ =>
        t.vg.xmm a = s.vg.xmm a ^^^ read s.vg o ∧
        t.vg.xmm b = s.vg.xmm b ^^^ read s.vg (o+16) ∧
        t.vg.xmm c = s.vg.xmm c ^^^ read s.vg (o+32) ∧
        t.vg.xmm .xmm15 = read s.vg (o+48) ^^^ s.vg.xmm d) :
    Chunks false b.output j (OpenXor.data false t.vg) o (dest r) := by
  have bound := b.enough
  rw [ks, length_ksOf _ len] at bound
  have chunk (k l : Nat) (hk : k < 4) (hl : l = o + 16*k) :
      (row (keyBlock (bump st (i+1))) k ^^^ read s.vg l).toLEBytes = (b.output.drop (j+l)).take 16 := by
    apply h.read (n := 16) (by omega) (by omega)
    rw [ks, show j+l = 64*i + 16*k by omega, ksOf_chunk _ len _ _ _ (by omega) hk]; rfl
  cases r <;>
    simp only [Interleave.Small.get, Bool.false_eq_true, ↓reduceIte, Interleave.Small.lane, Group.apply, words,
      Prod.mk.injEq, dest, Chunks, OpenXor.data, OpenXor.width, and_true] at rows xor ⊢
  all_goals
    rw [xor.1, xor.2.1, xor.2.2.1, xor.2.2.2, rows.1, rows.2.1, rows.2.2.1, rows.2.2.2,
      BitVec.xor_comm (read _ _)]
    exact ⟨chunk 0 o (by decide) rfl, chunk 1 (o+16) (by decide) rfl,
      chunk 2 (o+32) (by decide) rfl, chunk 3 (o+48) (by decide) rfl⟩

theorem sse_eq (h : At b j o s) (fit : j + o + 64 ≤ b.len) (len : st.length = 16)
    (ks : b.ks = ksOf st n) (idx : j + o = 64 * i)
    (rows : get false r s.vg = words (keyBlock (bump st (i + 1)))) :
    ∃ t w, execBlock I (sse r o) s = some (t, w) ∧ At b j (o+64) t ∧ Buffer.Keeps s t ∧ Other r s t := by
  obtain ⟨u, _, e, hu, f, other, xor⟩ := mix r h fit
  have out := chunks h fit len ks idx rows xor
  have size : (dest r).length = 4 := by cases r <;> rfl
  obtain ⟨t, _, stores, ht, g, lo, hi⟩ := write hu (dest r) (by rw [size]; exact fit) out
  rw [size] at ht
  refine ⟨t, _, execBlock_append_of e stores, ht, f.trans g, ?_⟩
  intro q ne high
  rw [← other q ne high, Interleave.Small.get, Interleave.Small.get, lo, hi]

/-- Open's full batch reads the last row directly from the spill. -/
def fromSpill (o : Nat) : List Ins := inputs o ++
  [x (.bin .pxor .xmm0 .xmm3), x (.bin .pxor .xmm4 .xmm7), x (.bin .pxor .xmm8 .xmm11),
    .xload .pxor .xmm15 (.op (m .rbp 80))] ++ stores false o (dest .first)

private theorem xor_spill (s : S) (d : BitVec 128)
    (aligned : (spillAt s.vg 80).toNat % 16 = 0) (slot : s.vg.load128 (spillAt s.vg 80) = some d) :
    ∃ t w, execBlock I [x (.bin .pxor .xmm0 .xmm3), x (.bin .pxor .xmm4 .xmm7),
      x (.bin .pxor .xmm8 .xmm11), .xload .pxor .xmm15 (.op (m .rbp 80))]
      s = some (t,w) ∧ Buffer.Keeps s t ∧ t.vg.mem = s.vg.mem ∧ t.vg.gpr = s.vg.gpr ∧
      t.vg.xmm .xmm0 = s.vg.xmm .xmm0 ^^^ s.vg.xmm .xmm3 ∧
      t.vg.xmm .xmm4 = s.vg.xmm .xmm4 ^^^ s.vg.xmm .xmm7 ∧
      t.vg.xmm .xmm8 = s.vg.xmm .xmm8 ^^^ s.vg.xmm .xmm11 ∧
      t.vg.xmm .xmm15 = s.vg.xmm .xmm15 ^^^ d := by
  rw [execBlock_acc]
  vec_run [ea_op_rbp,spillAt_fold,spillAt_setXmm,aligned,slot,reduceCtorEq]
  exact ⟨_,_,rfl,⟨fun _ _ => rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fromSpill_eq (h : At b j o s) (fit : j + o + 64 ≤ b.len) (len : st.length = 16)
    (ks : b.ks = ksOf st n) (idx : j + o = 64 * i) (d : BitVec 128)
    (aligned : (spillAt s.vg 80).toNat % 16 = 0) (slot : s.vg.load128 (spillAt s.vg 80) = some d)
    (rows : (s.vg.xmm .xmm0,s.vg.xmm .xmm4,s.vg.xmm .xmm8,d) = words (keyBlock (bump st (i + 1)))) :
    ∃ t w, execBlock I (fromSpill o) s = some (t, w) ∧ At b j (o+64) t ∧ Buffer.Keeps s t := by
  obtain ⟨_, e⟩ := inputs_eq h fit
  let v := {s with vg := load s.vg o}
  obtain ⟨u, _, run, f, mem, regs, xor⟩ := xor_spill v d aligned slot
  have same : Buffer.Keeps s v := ⟨fun _ _ => rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have keep := same.trans f
  let ref := {s with vg := s.vg.setXmm .xmm12 d}
  have href : At b j o ref := ⟨h.src,h.dst,h.len,h.wr,h.done⟩
  have hu : At b j o u := ⟨by rw [regs]; exact h.src, by rw [regs]; exact h.dst,
    by rw [regs]; exact h.len, by rw [keep.wr]; exact h.wr, by rw [mem]; exact h.done⟩
  have out := chunks (r := .first) (t := u) href fit len ks idx
    (by simpa [ref,Interleave.Small.get,Interleave.Small.lane,Group.apply,xmm_setXmm] using rows)
    (by simpa [ref,v,load,Group.apply,xmm_setXmm,read,State.ea,gpr_setXmm,mem_setXmm] using xor)
  obtain ⟨t, _, stores, ht, f, _⟩ := write (avx := false) hu (dest .first) fit out
  exact ⟨t, _, execBlock_append_of (execBlock_append_of e run) stores, ht, keep.trans f⟩

end rind.x86_64.chacha20poly1305asm.Batch

/-- info: 'rind.x86_64.chacha20poly1305asm.Batch.sse_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Batch.sse_eq
