module
public import Rind.X86_64.ChaCha20Ssse3
public import VerifiedGarbage.Proof.Framework.Mem
@[expose] public section

/-! Use the byte-loop proof on the final in-place fragment. -/

open VG VG.X86_64 rind.x86_64.asm Rind.X86_64.ChaCha20Ssse3

namespace rind.x86_64.chacha20ssse3

private theorem addr_zero (a : Addr) : a + 0 = a := by bv_omega

/-- The in-place specialization of the byte loop. Permission for the
remaining buffer and the stack block suffices for every access. -/
theorem tail_bounds (s : S) (n : Nat) (hn : n < 64)
    (hi : s.vg.gpr .rsi = s.vg.gpr .rdi) (hz : s.vg.gpr .r10 = 0)
    (hw : InRegions s.vg.wr (s.vg.gpr .rdi) n)
    (hr : InRegions s.vg.wr (s.vg.gpr .rsp) 64)
    (hs : Region.Disjoint ⟨s.vg.gpr .rsp,64⟩ ⟨s.vg.gpr .rdi,n⟩) : TailBounds s n := by
  obtain ⟨w, hw, wc⟩ := hw
  obtain ⟨r, hr, rc⟩ := hr
  constructor <;> simp only [tailAt, tailAddr, hi, hz, addr_zero]
  · intro j hj
    exact ⟨w, List.mem_append_right _ hw, wc.byte (by rw [Mem.sub_ofNat_toNat _ (by omega)]; exact hj)⟩
  · intro j hj
    exact ⟨r, List.mem_append_right _ hr, rc.byte (by rw [Mem.sub_ofNat_toNat _ (by omega)]; omega)⟩
  · intro j hj
    exact ⟨w, hw, wc.byte (by rw [Mem.sub_ofNat_toNat _ (by omega)]; exact hj)⟩
  · intro i j hij hj he
    have : (s.vg.gpr .rdi + BitVec.ofNat 64 j - s.vg.gpr .rdi).toNat =
        (s.vg.gpr .rdi + BitVec.ofNat 64 i - s.vg.gpr .rdi).toNat := by rw [he]
    simp only [add_sub_left, BitVec.toNat_ofNat] at this
    omega
  · intro i j hij hj he
    apply hs (s.vg.gpr .rsp + BitVec.ofNat 64 j)
    · simp only [Region.Contains, Mem.sub_ofNat_toNat _ (show j < 2^64 by omega)]; omega
    · rw [he]; simp only [Region.Contains, Mem.sub_ofNat_toNat _ (show i < 2^64 by omega)]; omega

theorem tailMem_at (s : S) {n i : Nat} (hi : i < n) (hn : n < 64) :
    tailMem s n (tailAt s .rdi i) = s.vg.mem (tailAt s .rsi i) ^^^ s.vg.mem (tailAt s .rsp i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [tailMem]
    by_cases eq : i = n
    · subst i
      simp [Mem.writeW, Mem.write]
    · rw [Mem.writeW, Mem.write_apply, ih (by omega) (by omega)]
      have cancel (a b c : Addr) : a + b - (a + c) = b - c := by bv_omega
      simp only [tailAt, cancel, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega

/-- In-place XOR with the stack block and no writes outside the fragment. -/
theorem bytes_run (s : S) (n : Nat) (hn : n < 64) (hp : 0 < n)
    (hc : (s.vg.gpr .rdx).toNat = n)
    (hi : s.vg.gpr .rsi = s.vg.gpr .rdi) (hz : s.vg.gpr .r10 = 0)
    (hw : InRegions s.vg.wr (s.vg.gpr .rdi) n)
    (hr : InRegions s.vg.wr (s.vg.gpr .rsp) 64)
    (hs : Region.Disjoint ⟨s.vg.gpr .rsp,64⟩ ⟨s.vg.gpr .rdi,n⟩) :
    ∃ u t, Exec I (piece .bytes).1 s t u ∧ asm.Frame s u [.rax,.rcx,.r10,.rdx] ∧
      VG.Frame [⟨s.vg.gpr .rdi,n⟩] s.vg.mem u.vg.mem ∧
      ∀ i < n, u.vg.mem (s.vg.gpr .rdi + BitVec.ofNat 64 i) =
        s.vg.mem (s.vg.gpr .rdi + BitVec.ofNat 64 i) ^^^ s.vg.mem (s.vg.gpr .rsp + BitVec.ofNat 64 i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨u, run, inv⟩ := tail_run s m hc (tail_bounds s _ hn hi hz hw hr hs)
  refine ⟨u, _, run, inv.frame, ?_, ?_⟩
  · intro a ha
    rw [inv.mem]
    apply tailMem_outside
    intro i hi eq
    apply ha _ (List.mem_singleton_self _)
    rw [eq]
    simp only [tailAt, tailAddr, hz, addr_zero, Region.Contains, Mem.sub_ofNat_toNat _ (show i < 2^64 by omega)]
    omega
  · intro i h
    rw [inv.mem]
    simpa only [tailAt, tailAddr, hi, hz, addr_zero] using tailMem_at s h hn

end rind.x86_64.chacha20ssse3

/-- info: 'rind.x86_64.chacha20ssse3.bytes_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20ssse3.bytes_run
