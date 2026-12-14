module
public import Rind.X86_64.ChaCha20Poly1305BufferFinish
public import Rind.X86_64.ChaCha20Poly1305SmallPath
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec.poly1305
open VG.Spec.Poly1305 (bytesAt)
open rind.chacha20poly1305mem

/-!
# Keeping the original input across spills

The output invariant describes every byte of memory. A counter store
replaces just the scratch part of its reference memory. The input,
the already-written prefix and all caller-visible bytes stay the same.
-/

namespace rind.x86_64.chacha20poly1305asm.Buffer

/-- The scratch area ends before the six callee saves. The first 48 bytes
at RBP hold the Poly1305 key, pad and length pair. -/
structure Scratch (s u : S) : Prop where
  bp : u.vg.gpr .rbp = s.vg.gpr .rbp
  sp : u.vg.gpr .rsp = s.vg.gpr .rsp
  rd : u.vg.rd = s.vg.rd
  wr : u.vg.wr = s.vg.wr
  lo : u.lo = s.lo
  mxcsr : u.vg.mxcsr = s.vg.mxcsr
  mem : ∀ x, (x - s.vg.gpr .rbp).toNat < 48 ∨ 320 ≤ (x - s.vg.gpr .rsp).toNat → u.vg.mem x = s.vg.mem x

def refresh (b : Buffer) (s u : S) : Buffer :=
  { b with mem := fun x => if (x - s.vg.gpr .rsp).toNat < 320 then u.vg.mem x else b.mem x }

variable {s u t : S} {b : Buffer} {j : Nat} {kp r0 r1 : Addr} {key aad : List VG.Byte} {rest : List Region}

theorem refresh_input (stack : Mem.Sep (s.vg.gpr .rsp) 376 b.ptr b.len) (u : S) :
    bytesAt (b.refresh s u).mem b.ptr b.len = bytesAt b.mem b.ptr b.len := by
  apply bytesAt_agree
  intro i hi
  have bound := b.bound
  have h := Mem.sub_ofNat_toNat b.ptr (show i < 2 ^ 64 by omega)
  exact ite_eq_right fun hx => stack (b.ptr + BitVec.ofNat 64 i) (by omega) (by omega)

theorem refresh_output (stack : Mem.Sep (s.vg.gpr .rsp) 376 b.ptr b.len) (u : S) :
    (b.refresh s u).output = b.output := by
  unfold output
  rw [show (b.refresh s u).ptr = b.ptr from rfl, show (b.refresh s u).len = b.len from rfl,
    refresh_input stack]
  rfl

theorem refresh_ct (stack : Mem.Sep (s.vg.gpr .rsp) 376 b.ptr b.len) (u : S) (isSeal : Bool) :
    (b.refresh s u).ciphertext isSeal = b.ciphertext isSeal := by
  cases isSeal
  · exact refresh_input stack u
  · exact refresh_output stack u

theorem Done.refresh (h : b.Done s.vg.mem j) (stack : Mem.Sep (s.vg.gpr .rsp) 376 b.ptr b.len)
    (scratch : Scratch s u) : (b.refresh s u).Done u.vg.mem j := by
  intro x
  rw [refresh_output stack]
  by_cases hx : (x - s.vg.gpr .rsp).toNat < 320
  · have out := stack x (by omega)
    rw [List.getElem?_eq_none (by rw [List.length_take, length]; change _ ≤ (x - b.ptr).toNat; omega),
      Option.getD_none]
    exact (ite_eq_left hx).symm
  · rw [scratch.mem _ (.inr (by omega)), h x, show (b.refresh s u).mem x = b.mem x from ite_eq_right hx]
    rfl

theorem Frame.refresh (f : b.Frame s kp r0 r1 key aad rest) (scratch : Scratch s u) :
    (b.refresh s u).Frame u kp r0 r1 key aad rest := by
  have frame : (b.refresh s u).Frame s kp r0 r1 key aad rest :=
    ⟨f.aadLen, f.slots, f.sep, f.writable, f.wr, f.stack, f.bound⟩
  have eq := frame.preserve scratch.bp scratch.sp scratch.rd scratch.wr
  apply eq
  intro o k hk i hi
  apply scratch.mem
  left
  rw [f.slots.r.rbp]
  bv_omega

theorem Returned.refresh {isSeal : Bool} (ret : (b.refresh s u).Returned isSeal u t key aad rest)
    (stack : Mem.Sep (s.vg.gpr .rsp) 376 b.ptr b.len) (scratch : Scratch s u) :
    b.Returned isSeal s t key aad rest := by
  refine ⟨by rw [← refresh_ct stack u]; exact ret.tag, by rw [← refresh_output stack u]; exact ret.bytes,
    ?_, ret.saved.before scratch.sp ?_, by rw [ret.sp, scratch.sp], ret.wr, ret.rd.trans scratch.rd,
    ret.lo.trans scratch.lo, ret.mxcsr.trans scratch.mxcsr⟩
  · intro x hx ho
    exact (ret.mem _ (by rw [scratch.sp]; exact hx) ho).trans (ite_eq_right (by omega))
  · intro o lower ho
    apply Mem.readW_congr
    intro i hi
    apply scratch.mem
    right
    bv_omega

end rind.x86_64.chacha20poly1305asm.Buffer

namespace rind.x86_64.chacha20poly1305asm.Interleave.Small

private theorem miss {bp sp x off : Addr} {size : Nat} (base : (bp - sp).toNat ≤ 32)
    (lo : 48 ≤ off.toNat) (hi : off.toNat + size ≤ 288) (pos : 0 < size)
    (outside : (x - bp).toNat < 48 ∨ 320 ≤ (x - sp).toNat) :
    size ≤ (x - (bp + off)).toNat ∧ 1 ≤ (bp + off - x).toNat := by
  bv_omega

/-- All live counter slots fit between the key area and the saved registers. -/
theorem Ready.scratch {d : Width} {s u : S} {st : WideFeed.Block} {i a n : Nat} {src r0 r1 dst : Addr}
    (h : Ready d s u st i src r0 r1 a n dst) (base : (s.vg.gpr .rbp - s.vg.gpr .rsp).toNat ≤ 32) :
    Buffer.Scratch s u := by
  refine ⟨h.keep _ (by decide), h.keep _ (by decide), ?_, ?_, h.lo, ?_, ?_⟩
  · have eq := congrArg State.rd h.data; exact eq
  · have eq := congrArg State.wr h.data; exact eq
  · have eq := congrArg State.mxcsr h.data; exact eq
  intro x hx
  rw [← Init.read_byte u.vg.mem x, ← Init.read_byte s.vg.mem x]
  apply h.mem
  intro r _
  apply miss base _ _ _ hx
  all_goals cases paired d <;> cases r <;> decide +kernel

end rind.x86_64.chacha20poly1305asm.Interleave.Small

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.Small.Ready.scratch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.Small.Ready.scratch
