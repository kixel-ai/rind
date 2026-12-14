module
public import Rind.X86_64.ChaCha20Poly1305Buffer
public import Rind.X86_64.ChaCha20Poly1305Finish
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec.poly1305
open VG.Spec.Poly1305 (bytesAt)
open rind.chacha20poly1305mem

/-!
# Joining the vector output to the partial block and tag

Opening authenticates the input before overwriting it. Sealing
authenticates the output. The last byte loop completes the same XOR
in either case, including when there are no bytes left.
-/

namespace rind.x86_64.chacha20poly1305asm.Buffer

def ciphertext (b : Buffer) (isSeal : Bool) := if isSeal then b.output else bytesAt b.mem b.ptr b.len

def full (b : Buffer) := 16 * (b.len / 16)

theorem whole (b : Buffer) : b.full + b.len % 16 = b.len := by unfold full; omega

theorem ct_length (b : Buffer) (isSeal : Bool) : (b.ciphertext isSeal).length = b.len := by
  cases isSeal <;> simp [ciphertext, length, bytesAt_length]

theorem full_length (b : Buffer) (isSeal : Bool) : ((b.ciphertext isSeal).take b.full).length = b.full := by
  rw [List.length_take, ct_length, min_eq_left (by have := b.whole; omega)]

variable {b : Buffer} {s t : S} {isSeal : Bool} {j n : Nat}

private theorem input_eq (c : b.Cursor j s) (endAt : j + n = b.len) :
    Partial.input s n = bytesAt b.mem (b.atByte j) n := by
  rw [Partial.input, c.src, c.done.read endAt.le]

private theorem output_eq (c : b.Cursor j s) (endAt : j + n = b.len) (short : n < 16)
    (key : j < b.len → (s.vg.xmm (if isSeal then .xmm0 else .xmm1)).toLEBytes = (b.ks.drop j).take 16) :
    Partial.output isSeal s n = (b.output.drop j).take n := by
  rw [Partial.output, input_eq c endAt, b.chunk endAt.le]
  by_cases z : n = 0
  · subst n; simp [VG.Spec.Poly1305.bytesAt]
  rw [key (by omega)]
  have take (l : List VG.Byte) :
      List.zipWith (· ^^^ ·) (bytesAt b.mem (b.atByte j) n) l =
        List.zipWith (· ^^^ ·) (bytesAt b.mem (b.atByte j) n) (l.take n) := by
    have eq : (List.zipWith (· ^^^ ·) (bytesAt b.mem (b.atByte j) n) l).length ≤ n := by
      rw [List.length_zipWith, bytesAt_length]; omega
    have h := List.take_of_length_le eq
    rw [List.take_zipWith, List.take_of_length_le (bytesAt_length _ _ _).le] at h
    exact h.symm
  rw [take ((b.ks.drop j).take 16), List.take_take, min_eq_left short.le]

private theorem ct_eq (c : b.Cursor j s) (endAt : j + n = b.len) (short : n < 16)
    (key : j < b.len → (s.vg.xmm (if isSeal then .xmm0 else .xmm1)).toLEBytes = (b.ks.drop j).take 16) :
    Finish.ciphertext isSeal s n ((b.ciphertext isSeal).take j) = b.ciphertext isSeal := by
  rw [Finish.ciphertext, Partial.ciphertext, output_eq c endAt short key, input_eq c endAt]
  cases isSeal
  · simp only [ciphertext, Bool.false_eq_true, ↓reduceIte, bytesAt_take _ _ (show j ≤ b.len by omega)]
    exact (bytesAt_add b.mem b.ptr j n).symm.trans (by rw [endAt])
  · simp only [ciphertext, ↓reduceIte, ← List.take_add, endAt, List.take_of_length_le b.length.le]

theorem suffix_sep {a : Addr} {k : Nat} (sep : Mem.Sep a k b.ptr b.len) (endAt : j + n = b.len) :
    Mem.Sep a k (b.atByte j) n := by
  intro x hx
  have bound := b.bound
  rw [atByte, toNat_sub_add x b.ptr j (by omega), ite_eq_left (Nat.le_trans (by omega) (Nat.le_of_not_gt (sep x hx)))]
  have := sep x hx
  omega

private theorem joined (c : b.Cursor j s) (endAt : j + n = b.len)
    (frame : Mem.Sep (s.vg.gpr .rsp) 376 b.ptr b.len)
    (out : bytesAt t.vg.mem (b.atByte j) n = (b.output.drop j).take n)
    (mem : ∀ x, 368 ≤ (x - s.vg.gpr .rsp).toNat → n ≤ (x - b.atByte j).toNat → t.vg.mem x = s.vg.mem x) :
    bytesAt t.vg.mem b.ptr b.len = b.output ∧
      ∀ x, 368 ≤ (x - s.vg.gpr .rsp).toNat → b.len ≤ (x - b.ptr).toNat → t.vg.mem x = b.mem x := by
  have bound := b.bound
  constructor
  · have pre : Agree t.vg.mem s.vg.mem b.ptr j := by
      intro k hk
      have atK := Mem.sub_ofNat_toNat b.ptr (show k < 2 ^ 64 by omega)
      apply mem
      · exact Nat.le_of_not_gt (fun h => frame (b.ptr + BitVec.ofNat 64 k) (by omega) (by omega))
      · rw [atByte, toNat_sub_add _ _ _ (by omega), ite_eq_right (by omega)]; omega
    have bytes := c.done.bytes 0 j (by rw [List.length_take, length]; omega)
      (by rw [List.length_take, length]; omega)
    have eq : bytesAt s.vg.mem b.ptr j = b.output.take j := by simpa [List.take_take] using bytes
    rw [← endAt, bytesAt_add, bytesAt_agree pre, eq, ← atByte, out, ← List.take_add, endAt,
      List.take_of_length_le b.length.le]
  · intro x hx hx'
    rw [mem x hx (by rw [atByte, toNat_sub_add _ _ _ (by omega), ite_eq_left (by omega)]; omega),
      c.done, List.getElem?_eq_none (by rw [List.length_take]; omega), Option.getD_none]

/-- Stack and memory facts supplied by the caller of the common suffix. -/
structure Frame (b : Buffer) (s : S) (kp r0 r1 : Addr) (key aad : List VG.Byte) (rest : List Region) : Prop where
  aadLen : aad.length < 2 ^ 64
  slots : Finish.Slots s kp r0 r1 key aad.length b.len
  sep : Mem.Sep kp 48 b.ptr b.len
  writable : InRegions s.vg.wr b.ptr b.len
  wr : s.vg.wr = ⟨s.vg.gpr .rsp, 376⟩ :: rest
  stack : Mem.Sep (s.vg.gpr .rsp) 376 b.ptr b.len
  bound : (s.vg.gpr .rsp).toNat + 368 < 2 ^ 64

def accValue (b : Buffer) (isSeal : Bool) (r0 r1 : Addr) (aad : List VG.Byte) :=
  let r := r0.toNat + 2 ^ 64 * r1.toNat
  padBlocks r (padBlocks r 0 aad) ((b.ciphertext isSeal).take b.full)

/-- The full output, authenticated tag and caller's frame after the epilogue. -/
structure Returned (b : Buffer) (isSeal : Bool) (s t : S) (key aad : List VG.Byte) (rest : List Region) : Prop where
  tag : (t.vg.gpr .rdx ++ t.vg.gpr .rax).toLEBytes =
    mac key (rind.spec.chacha20poly1305.macData aad (b.ciphertext isSeal))
  bytes : bytesAt t.vg.mem b.ptr b.len = b.output
  mem : ∀ x, 368 ≤ (x - s.vg.gpr .rsp).toNat → b.len ≤ (x - b.ptr).toNat → t.vg.mem x = b.mem x
  saved : Epilogue.Restored s t
  sp : t.vg.gpr .rsp = s.vg.gpr .rsp + 368#64
  wr : t.vg.wr = ⟨t.vg.gpr .rsp, 8⟩ :: rest
  rd : t.vg.rd = s.vg.rd
  lo : t.lo = s.lo
  mxcsr : t.vg.mxcsr = s.vg.mxcsr

/-- Finish authenticates the complete ciphertext and returns the whole buffer's XOR. -/
theorem finish (isSeal avx : Bool) (c : b.Cursor b.full s)
    (ks : b.full < b.len → (s.vg.xmm (if isSeal then .xmm0 else .xmm1)).toLEBytes = (b.ks.drop b.full).take 16)
    {kp r0 r1 : Addr} {key aad : List VG.Byte} {rest : List Region} (frame : b.Frame s kp r0 r1 key aad rest)
    (mask : 0 < b.len % 16 → isSeal → Partial.MaskAt s (b.len % 16))
    (acc : Acc s (b.accValue isSeal r0 r1 aad)) :
    ∃ t w, Exec I (Finish.code isSeal avx) s w t ∧
      b.Returned isSeal s t key aad rest := by
  have whole := b.whole
  have bound := b.bound
  have short : b.len % 16 < 16 := by omega
  have hb : s.vg.gpr .rbx = BitVec.ofNat 64 (b.len % 16) := by
    apply BitVec.eq_of_toNat_eq
    rw [c.len, BitVec.toNat_ofNat]; omega
  have access := Buffer.access frame.writable whole.le
  have len := b.full_length isSeal
  obtain ⟨t, w, run, tag, returned⟩ :=
    Finish.correct isSeal avx s _ short hb kp r0 r1 key aad ((b.ciphertext isSeal).take b.full)
      frame.aadLen (by omega) (by rw [len, full]; omega) (by rw [len, whole]; exact frame.slots)
      (by rw [c.dst]; exact suffix_sep frame.sep whole)
      (by rw [c.src]; exact fun _ => inRegions_rw access) (by rw [c.dst]; exact fun _ => access)
      mask rest frame.wr (by rw [c.dst]; exact suffix_sep frame.stack whole) frame.bound acc
  rw [ct_eq c whole short ks] at tag
  have bytes := returned.bytes
  have mem := returned.mem
  rw [c.dst, output_eq c whole short ks] at bytes
  rw [c.dst] at mem
  obtain ⟨out, kept⟩ := joined c whole frame.stack bytes mem
  exact ⟨t, w, run, tag, out, kept, returned.saved, returned.sp, returned.wr, returned.rd, returned.lo,
    returned.mxcsr⟩

variable {kp r0 r1 : Addr} {key aad : List VG.Byte} {rest : List Region}

theorem outside {m : Mem} {size : Nat} (done : b.Done m j) (sep : Mem.Sep kp size b.ptr b.len)
    (o k : Nat) (hk : o + k ≤ size) : Agree m b.mem (kp + BitVec.ofNat 64 o) k := by
  apply MemOut.agree done
  intro i hi
  rw [List.length_take, length]
  apply le_trans (min_le_right _ _)
  exact Nat.le_of_not_gt (sep _ (by bv_omega))

/-- Frame transport only requires agreement on the 48-byte key and length area. -/
theorem Frame.preserve (f : b.Frame s kp r0 r1 key aad rest)
    (bp : t.vg.gpr .rbp = s.vg.gpr .rbp) (sp : t.vg.gpr .rsp = s.vg.gpr .rsp)
    (rd : t.vg.rd = s.vg.rd) (wr : t.vg.wr = s.vg.wr)
    (agree : ∀ o k : Nat, o + k ≤ 48 → Agree t.vg.mem s.vg.mem (kp + BitVec.ofNat 64 o) k) :
    b.Frame t kp r0 r1 key aad rest := by
  have r := f.slots.r
  have first := Mem.readW_congr (w := 64) (agree 0 8 (by decide))
  have second := Mem.readW_congr (w := 64) (agree 8 8 (by decide))
  have pad := bytesAt_agree (agree 16 16 (by decide))
  have lengths := bytesAt_agree (agree 32 16 (by decide))
  refine ⟨f.aadLen, ⟨⟨bp.trans r.rbp, ?_, ?_, ?_, second.trans r.m1⟩, f.slots.lo, f.slots.hi, ?_,
    f.slots.clamped, (congrArg leNum pad).trans f.slots.pad, (congrArg leNum lengths).trans f.slots.lengths⟩,
    f.sep, ?_, ?_, ?_, ?_⟩
  · rw [rd, wr]; exact r.rd0
  · rw [rd, wr]; exact r.rd1
  · simpa using first.trans (show s.vg.mem.readW (kp + BitVec.ofNat 64 0) 64 = r0 by simpa using r.m0)
  · rw [rd, wr]; exact f.slots.readable
  · rw [wr]; exact f.writable
  · rw [wr, sp]; exact f.wr
  · rw [sp]; exact f.stack
  · rw [sp]; exact f.bound

/-- Both hashing and vector writes keep the stack and memory permissions. -/
structure Control (s t : S) : Prop where
  bp : t.vg.gpr .rbp = s.vg.gpr .rbp
  sp : t.vg.gpr .rsp = s.vg.gpr .rsp
  rd : t.vg.rd = s.vg.rd
  wr : t.vg.wr = s.vg.wr
  syms : t.vg.syms = s.vg.syms
  lo : t.lo = s.lo
  mxcsr : t.vg.mxcsr = s.vg.mxcsr

theorem Control.refl (s : S) : Control s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Control.trans {u : S} (f : Control s u) (g : Control u t) : Control s t :=
  ⟨g.bp.trans f.bp, g.sp.trans f.sp, g.rd.trans f.rd, g.wr.trans f.wr, g.syms.trans f.syms,
    g.lo.trans f.lo, g.mxcsr.trans f.mxcsr⟩

theorem Keeps.control (f : Keeps s t) : Control s t :=
  ⟨f.regs _ (by decide), f.regs _ (by decide), f.rd, f.wr, f.syms, f.lo, f.mxcsr⟩

/-- XOR writes leave the key, pad and length slots, and the frame for the epilogue, intact. -/
theorem Frame.after (f : b.Frame s kp r0 r1 key aad rest) (before : b.Done s.vg.mem j)
    (after : b.Done t.vg.mem n) (kept : Control s t) : b.Frame t kp r0 r1 key aad rest := by
  have agree (o k : Nat) (hk : o + k ≤ 48) : Agree t.vg.mem s.vg.mem (kp + BitVec.ofNat 64 o) k :=
    fun i hi => (outside after f.sep o k hk i hi).trans (outside before f.sep o k hk i hi).symm
  exact f.preserve kept.bp kept.sp kept.rd kept.wr agree

/-- An in-place prefix of vector writes cannot change the saved registers or permissions. -/
theorem Returned.before {u : S} (ret : b.Returned isSeal u t key aad rest)
    (stack : Mem.Sep (s.vg.gpr .rsp) 376 b.ptr b.len) (before : b.Done s.vg.mem j)
    (after : b.Done u.vg.mem n) (keep : Control s u) : b.Returned isSeal s t key aad rest := by
  have sp := keep.sp
  refine ⟨ret.tag, ret.bytes, by rw [← sp]; exact ret.mem, ret.saved.before sp ?_, by rw [ret.sp, sp], ret.wr,
    ret.rd.trans keep.rd, ret.lo.trans keep.lo, ret.mxcsr.trans keep.mxcsr⟩
  intro o _ ho
  exact Mem.readW_congr (fun i hi =>
    (outside after stack o 8 (by omega) i hi).trans (outside before stack o 8 (by omega) i hi).symm)

end rind.x86_64.chacha20poly1305asm.Buffer

/-- info: 'rind.x86_64.chacha20poly1305asm.Buffer.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Buffer.finish
