module
public import Rind.X86_64.Asm
public import Rind.X86_64.Taint
public import RindIsa.X86_64.ChaCha20Ssse3
@[expose] public section

/-! Correctness and constant time for the final SSSE3 ChaCha20 byte loop.

At loop entry, correctness assumes a positive remaining count in `rdx`,
the keystream bytes already in memory starting at `rsp + r10`, and
`TailBounds`: permission for every byte access and no overwrite of any
input or keystream byte that a later iteration reads. The correctness
theorem XORs with the bytes present at that stack address.

Constant time assumes both entries agree on the input, output and stack
pointers (`rsi`, `rdi`, `rsp`), byte index (`r10`), and remaining count
(`rdx`). The preceding code must establish these entry conditions. -/

open VG VG.X86_64 Rind.X86_64.ChaCha20Ssse3 rind.x86_64.taint rind.x86_64.asm

namespace rind.x86_64.chacha20ssse3

/-- The input, output, and keystream addresses, byte index, and remaining length
are public at the byte loop's entry. -/
def tailStart : Taint := ⟨2 ^ 2 + 2 ^ 4 + 2 ^ 6 + 2 ^ 7 + 2 ^ 10, false, false, 0⟩

/-- Two runs agree on the pointers, index and remaining length at loop entry. -/
def TailPub (s t : Rind.X86_64.State) : Prop :=
  s.vg.gpr .rsi = t.vg.gpr .rsi ∧ s.vg.gpr .rdi = t.vg.gpr .rdi ∧
    s.vg.gpr .rsp = t.vg.gpr .rsp ∧ s.vg.gpr .r10 = t.vg.gpr .r10 ∧
    s.vg.gpr .rdx = t.vg.gpr .rdx

theorem agree_of_tailPub {s t : Rind.X86_64.State} (h : TailPub s t) :
    Agree [] tailStart s t := by
  obtain ⟨hsi, hdi, hsp, h10, hdx⟩ := h
  refine Agree.of_agreeV ⟨fun r hr => ?_, fun hf => absurd hf (by decide), fun hf => absurd hf (by decide),
    fun _ hn => (List.not_mem_nil hn).elim⟩ rfl
  cases r <;> first | assumption | exact absurd hr (by decide)

theorem check_tail : (check [] tail tailStart).isSome = true := by decide +kernel

/-- The byte loop's branches and addresses agree regardless of the
input and keystream bytes. -/
theorem tail_constant_time : ConstantTime Rind.X86_64.isa (fun _ => True) TailPub tail := by
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp check_tail
  exact fun s₁ s₂ t₁ t₂ s₁' s₂' p₁ p₂ hp e₁ e₂ =>
    constantTime_of_check h s₁ s₂ t₁ t₂ s₁' s₂' p₁ p₂ (agree_of_tailPub hp) e₁ e₂

/-- The address at the current byte index from the given base register. -/
def tailAddr (s : S) (base : Reg) : Addr := s.vg.gpr base + s.vg.gpr .r10

/-- One iteration reads two bytes and changes memory by exactly one byte
write. In-place operation is allowed: the input load precedes the store. -/
theorem tail_step_run (s : S)
    (hi : InRegions (s.vg.rd ++ s.vg.wr) (tailAddr s .rsi) 1)
    (hk : InRegions (s.vg.rd ++ s.vg.wr) (tailAddr s .rsp) 1)
    (ho : InRegions s.vg.wr (tailAddr s .rdi) 1) :
    ∃ t, Exec I (.block tailStep) s
      [.addr (tailAddr s .rsi), .addr (tailAddr s .rsp), .addr (tailAddr s .rdi)] t ∧
      Frame s t [.rax, .rcx, .r10, .rdx] ∧
      t.vg.gpr .r10 = s.vg.gpr .r10 + 1 ∧
      t.vg.gpr .rdx = s.vg.gpr .rdx - 1 ∧
      t.vg.mem = s.vg.mem.writeW (tailAddr s .rdi)
        (s.vg.mem (tailAddr s .rsi) ^^^ s.vg.mem (tailAddr s .rsp)) ∧
      I.eval (.vg .ne) t = some (s.vg.gpr .rdx - 1 != 0) := by
  simp only [tailAddr] at hi hk ho ⊢
  let a := s.vg.mem (s.vg.gpr .rsi + s.vg.gpr .r10)
  let b := s.vg.mem (s.vg.gpr .rsp + s.vg.gpr .r10)
  let n := s.vg.gpr .rdx - 1
  let g₀ := s.vg.setReg .rax (a.setWidth 64)
  let g₁ := g₀.setReg .rcx (b.setWidth 64)
  let g₂ := g₁.setReg .r10 (s.vg.gpr .r10 + 1)
  let g := (g₂.setReg .rax ((a ^^^ b).setWidth 64)).setReg .rdx n
  let t : S := { s with vg := { arithFlags g n false (subOverflow (s.vg.gpr .rdx) 1 n) with
    cf := some false
    mem := s.vg.mem.writeW (s.vg.gpr .rdi + s.vg.gpr .r10) (a ^^^ b) } }
  unfold tailStep
  refine ⟨t, .block ?_, ⟨?_, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, ?_⟩
  · rw [execBlock_acc]
    simp [execAcc_cons, execAcc_nil, Rind.X86_64.exec, VG.X86_64.exec,
      Rind.X86_64.addrs, VG.X86_64.addrs, VG.X86_64.State.ea, VG.X86_64.State.load8,
      arithFlags, VG.X86_64.State.setFlags, VG.X86_64.State.setReg,
      VG.X86_64.State.store8, VG.X86_64.State.setReg32, readSrc32, execAlu32, srcAddrs,
      hi, hk, ho, BitVec.add_assoc, BitVec.setWidth_setWidth, t, g, g₂, g₁, g₀, n, a, b]
  · intro r hr
    cases r <;> simp_all [t, g, g₂, g₁, g₀]
  · rfl

/-- The byte at offset `j` from a pointer as it stands at loop entry. -/
def tailAt (s : S) (base : Reg) (j : Nat) : Addr := tailAddr s base + BitVec.ofNat 64 j

/-- Memory after XORing the first `j` pairs of original input and keystream bytes. -/
def tailMem (s : S) : Nat → Mem
  | 0 => s.vg.mem
  | j + 1 => (tailMem s j).writeW (tailAt s .rdi j)
      (s.vg.mem (tailAt s .rsi j) ^^^ s.vg.mem (tailAt s .rsp j))

/-- Previous iterations leave every address outside their writes intact. -/
theorem tailMem_outside (s : S) (j : Nat) (a : Addr)
    (h : ∀ i < j, a ≠ tailAt s .rdi i) : tailMem s j a = s.vg.mem a := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have ne : (a - tailAt s .rdi j).toNat ≠ 0 := by
      intro hz
      have eq : a - tailAt s .rdi j = 0 := BitVec.eq_of_toNat_eq hz
      exact h j (by omega) (by bv_omega)
    simp only [tailMem, Mem.writeW, Mem.write, show 8 / 8 = 1 by decide,
      ite_eq_right (Nat.not_lt.mpr (Nat.pos_of_ne_zero ne)), ih (fun i hi => h i (by omega))]

/-- All byte accesses fit, and each write leaves the input and keystream at
later offsets intact. This allows equal input and output pointers. -/
structure TailBounds (s : S) (n : Nat) : Prop where
  input : ∀ j < n, InRegions (s.vg.rd ++ s.vg.wr) (tailAt s .rsi j) 1
  stream : ∀ j < n, InRegions (s.vg.rd ++ s.vg.wr) (tailAt s .rsp j) 1
  output : ∀ j < n, InRegions s.vg.wr (tailAt s .rdi j) 1
  inputFresh : ∀ i j, i < j → j < n → tailAt s .rsi j ≠ tailAt s .rdi i
  streamFresh : ∀ i j, i < j → j < n → tailAt s .rsp j ≠ tailAt s .rdi i

/-- The two reads and the write, in execution order. -/
def tailReadsWrites (s : S) (j : Nat) : List Leak :=
  [.addr (tailAt s .rsi j), .addr (tailAt s .rsp j), .addr (tailAt s .rdi j)]

/-- Progress and frame at the head of the byte loop. -/
structure TailInv (s : S) (n j : Nat) (t : S) : Prop where
  frame : Frame s t [.rax, .rcx, .r10, .rdx]
  index : t.vg.gpr .r10 = s.vg.gpr .r10 + BitVec.ofNat 64 j
  left : (t.vg.gpr .rdx).toNat = n - j
  mem : t.vg.mem = tailMem s j

/-- One iteration advances the invariant and tests the remaining count. -/
theorem tail_iteration (s : S) (n : Nat) (h : TailBounds s n)
    (j : Nat) (t : S) (inv : TailInv s n j t) (hj : j < n) :
    ∃ u, Exec I (.block tailStep) t (tailReadsWrites s j) u ∧
      I.eval (.vg .ne) u = some (decide (j + 1 < n)) ∧ TailInv s n (j + 1) u := by
  have addr (r : Reg) (hr : r ∉ [.rax, .rcx, .r10, .rdx]) :
      tailAddr t r = tailAt s r j := by
    rw [tailAddr, tailAt, tailAddr, inv.frame.gpr _ hr, inv.index, BitVec.add_assoc]
  have ei := addr .rsi (by decide)
  have ek := addr .rsp (by decide)
  have eo := addr .rdi (by decide)
  obtain ⟨u, e, frame, index, left, mem, test⟩ := tail_step_run t
    (by rw [ei, inv.frame.rd, inv.frame.wr]; exact h.input j hj)
    (by rw [ek, inv.frame.rd, inv.frame.wr]; exact h.stream j hj)
    (by rw [eo, inv.frame.wr]; exact h.output j hj)
  have rem : (u.vg.gpr .rdx).toNat = n - (j + 1) := by
    have one : (1 : BitVec 64) ≤ t.vg.gpr .rdx := by
      change 1 ≤ (t.vg.gpr .rdx).toNat
      rw [inv.left]
      omega
    rw [left, BitVec.toNat_sub_of_le one, inv.left, Nat.sub_sub]
    rfl
  refine ⟨u, by simpa only [tailReadsWrites, ei, ek, eo] using e,
    ?_, ⟨inv.frame.trans frame, ?_, rem, ?_⟩⟩
  · rw [← left] at test
    rw [test]
    have nonzero : u.vg.gpr .rdx ≠ 0 ↔ j + 1 < n := by
      simp only [ne_eq, ← BitVec.toNat_inj, rem]
      change (n - (j + 1) ≠ 0) ↔ j + 1 < n
      omega
    rw [Option.some.injEq, Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq]
    exact nonzero
  · rw [index, inv.index, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  · rw [mem, eo, ei, ek, inv.mem, tailMem,
      tailMem_outside s j _ (fun i hi => h.inputFresh i j hi hj),
      tailMem_outside s j _ (fun i hi => h.streamFresh i j hi hj)]

/-- A nonempty tail writes the XOR of the two original byte strings and
decrements the remaining count to zero, with an exact public trace. -/
theorem tail_run (s : S) (m : Nat) (hn : (s.vg.gpr .rdx).toNat = m + 1)
    (h : TailBounds s (m + 1)) :
    ∃ u, Exec I tail s (loopTrace (tailReadsWrites s) 1 0 m) u ∧ TailInv s (m + 1) (m + 1) u := by
  simpa [tail] using
    loop_ok (TailInv s (m + 1)) (· < m + 1) (fun j => decide (j + 1 < m + 1))
      (tailReadsWrites s) 1 (tail_iteration s (m + 1) h) m 0 s
      ⟨Frame.refl _ _, by simp, by simpa using hn, rfl⟩
      (by simp) (by simp) (by simp)

end rind.x86_64.chacha20ssse3

/-- info: 'rind.x86_64.chacha20ssse3.tail_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20ssse3.tail_constant_time

/-- info: 'rind.x86_64.chacha20ssse3.tail_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20ssse3.tail_run
