module
public import Rind.X86_64.ChaCha20Poly1305WideOpen
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec
open rind.chacha20poly1305mem
open rind.spec.chacha20stream (bump keyBlock ksOf)
open Rind.X86_64.ChaCha20Poly1305

/-!
# Open's full-batch stores

The SSE4.1 loop borrows XMM12 for the first four stores. Its last
XOR reads the saved keystream directly from the stack. Both widths
advance the two pointers before subtracting the batch length.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave.OpenExit

open WideFeed (Block)
open WideStore
open Small.OpenTail (adjust)

variable {s u t : S} {p : Bool} {b : Buffer} {st : Block} {i j n : Nat} {kp r0 r1 : Addr}
  {key aad : List VG.Byte} {rest : List Region}

def blocks (p : Bool) : Nat := if p then 8 else 4

theorem advance (h : Batch.At b (64*i) (64*blocks p) s) (fit : 64*(i+blocks p) ≤ b.len) :
    ∃ t, execBlock I (adjust true (blocks p)) s = some (t,[]) ∧ Buffer.Control s t ∧
      b.Cursor (64*(i+blocks p)) t ∧ ∀ a, Acc s a → Acc t a := by
  let o := BitVec.ofNat 64 (64*blocks p)
  have run : ∃ t, execBlock I (adjust true (blocks p)) s = some (t,[]) ∧ Buffer.Control s t ∧
      t.vg.gpr .rsi = s.vg.gpr .rsi + o ∧ t.vg.gpr .rdi = s.vg.gpr .rdi + o ∧
      t.vg.gpr .rbx = s.vg.gpr .rbx - o ∧ t.vg.mem = s.vg.mem ∧ ∀ a, Acc s a → Acc t a := by
    cases p
    all_goals
      refine ⟨?_, ?_, ?_⟩
      pick_goal 2
      · rfl
      exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,fun _ a => ⟨a.lt,a.mod⟩⟩
  obtain ⟨t, e, f, src, dst, len, mem, acc⟩ := run
  rw [Nat.mul_add] at fit ⊢
  refine ⟨t, e, f, ⟨?_, ?_, ?_, by rw [mem]; exact h.done⟩, acc⟩
  · rw [src, h.src, Buffer.atByte, Buffer.atByte, BitVec.ofNat_add, BitVec.add_assoc]
  · rw [dst, h.dst, Buffer.atByte, Buffer.atByte, BitVec.ofNat_add, BitVec.add_assoc]
  · have size : o.toNat = 64*blocks p := by cases p <;> rfl
    rw [len, BitVec.toNat_sub_of_le (by change o.toNat ≤ _; rw [size,h.len]; omega), size, h.len]
    omega

theorem refresh_prefix (stack : Mem.Sep (s.vg.gpr .rsp) 376 b.ptr b.len) (u : S) (le : j ≤ b.len) :
    (b.refresh s u).openPrefix j r0 r1 aad = b.openPrefix j r0 r1 aad := by
  unfold Buffer.openPrefix
  rw [show (b.refresh s u).ptr = b.ptr from rfl, ← poly1305.bytesAt_take (b.refresh s u).mem b.ptr le,
    Buffer.refresh_input stack u, poly1305.bytesAt_take _ _ le]

def sseStores := serial .xmm12 0 freed ++ middle false ++ Batch.fromSpill 192

theorem sse_stores (h : Batch.At b (64*i) 0 s) (l : Layout s)
    (frame : b.Frame s kp r0 r1 key aad rest) (slot : Saved false s .xmm12 s)
    (fit : 64*i+256 ≤ b.len) (len : st.length = 16) (ks : b.ks = ksOf st n)
    (rows : WideFeed.four s.vg st i keyBlock) :
    ∃ t w, execBlock I sseStores s = some (t,w) ∧ Batch.At b (64*i) 256 t ∧ Buffer.Keeps s t := by
  obtain ⟨u, _, e, hu, f, same⟩ := first_sse h (by omega) .xmm12 (by decide) len ks rows.1
  obtain ⟨a,c⟩ := sse_rows rows same
  obtain ⟨v, _, run, hv, g, eq⟩ := middle_sse hu (by omega) len ks a c
  have keep := f.trans g
  have saved := slot.after l frame.stack keep.control h.done hv.done
  have lv := l.after keep.control
  have rd := inRegions_rw (rd := v.vg.rd) (writable lv (frame.after h.done hv.done keep.control) false)
  have ld : v.vg.load128 (spillAt v.vg 80) = some (s.vg.xmm .xmm12) :=
    (ite_eq_left rd).trans (congrArg some saved)
  have live := OpenXor.wide_sse rows false (by simp)
  simp only [Small.get, Small.lane, Group.apply, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at eq
  obtain ⟨t, _, last, ht, k⟩ := Batch.fromSpill_eq (i := i+3) hv (by omega) len ks (by omega)
    _ (aligned lv false) ld (by
      rw [eq.1,eq.2.1,eq.2.2.1,same _ (by decide),same _ (by decide),same _ (by decide)]
      exact live)
  exact ⟨t, _, execBlock_append_of (execBlock_append_of e run) last, ht, keep.trans k⟩

/-- A batch can change the reference scratch, preserving the caller's
return contract and the input to the next iteration. -/
structure Next (p : Bool) (s : S) (b : Buffer) (t : S) (b' : Buffer) (st : Block) (i : Nat)
    (kp r0 r1 : Addr) (key aad : List VG.Byte) (rest : List Region) : Prop where
  state : StateAt p t b' st (i+blocks p) kp r0 r1 key aad rest
  ks : b'.ks = b.ks
  len : b'.len = b.len
  back : ∀ z, b'.Returned false t z key aad rest → b.Returned false s z key aad rest

theorem step (l : Layout s) (frame : b.Frame s kp r0 r1 key aad rest) (table : Table s b)
    (done : b.Done s.vg.mem (64*i)) (sigma : row st 0 = Table.lane 0) (len : st.length = 16)
    (prev : Previous p s.vg st (i+blocks p)) (ctrl : Buffer.Control s u)
    (out : Batch.At b (64*i) (64*blocks p) u) (fit : 64*(i+blocks p) ≤ b.len)
    (acc : Acc u (b.openPrefix (64*(i+blocks p)) r0 r1 aad)) :
    ∃ t, execBlock I (adjust true (blocks p)) u = some (t,[]) ∧ Next p s b t b st i kp r0 r1 key aad rest := by
  obtain ⟨t, run, f, c, keep⟩ := advance out fit
  have g := ctrl.trans f
  exact ⟨t, run, ⟨⟨⟨l.after g,table.after g done c.done,frame.after done c.done g,
    prev.after l frame.stack g done c.done,sigma,len,fit,c.src,c.len,c.done⟩,c.dst,keep _ acc⟩,
    rfl,rfl,fun _ ret => ret.before frame.stack done c.done g⟩⟩

end rind.x86_64.chacha20poly1305asm.Interleave.OpenExit
