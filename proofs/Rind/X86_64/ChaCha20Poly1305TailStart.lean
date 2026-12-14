module
public import Rind.X86_64.ChaCha20Poly1305TailSave
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec
open Rind.X86_64.ChaCha20Poly1305 (seqs)

/-!
# Across the register-only tails' counter saves

Only the saved counter slots change. Reads of the masks, Poly1305 key
and ciphertext are therefore justified in the pre-setup memory.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave.Small.Init

open WideFeed (Block)

variable {d : Width} {s t : S} {st : Block} {i n a : Nat} {src r0 r1 : Addr}

def Miss (d : Width) (g : State) (a : Addr) (w : Nat) : Prop :=
  ∀ r ∈ groups d, bytes (paired d) ≤ (a - addr (paired d) g r).toNat ∧ w ≤ (addr (paired d) g r - a).toNat

/-- Counter writes miss the static and every byte about to be hashed. -/
structure Apart (d : Width) (g : State) (src : Addr) (n : Nat) : Prop where
  mask : ∀ o ∈ ([32, 64] : List Int), Miss d g (kAt g.syms o) (bytes (paired d))
  input : ∀ j < 16 * n, Miss d g (src + BitVec.ofNat 64 j) 1

private theorem key (d : Width) (g : State) (o : Addr) (ho : o = 0 ∨ o = 8) :
    Miss d g (g.gpr .rbp + o) 8 := by
  intro r _
  unfold addr spillAt
  have cancel (a b c : Addr) : a + b - (a + c) = b - c := by bv_omega
  rw [cancel, cancel]
  rcases ho with rfl | rfl <;> cases paired d <;> cases r <;> decide +kernel

private theorem masks_saved {mem : Mem} (h : masks d s.vg) (safe : Apart d s.vg src n)
    (rest : Unchanged d s.vg (groups d) s.vg.mem mem) : masks d (s.vg.withMem mem) := by
  have lo (p : paired d = false) (o : Int) (ho : o ∈ ([32, 64] : List Int)) :
      (s.vg.withMem mem).load128 (kAt s.vg.syms o) = s.vg.load128 (kAt s.vg.syms o) := by
    have m := safe.mask o ho
    rw [p] at m
    have e := rest _ 128 m
    simp only [State.load128, rd_withMem, wr_withMem, mem_withMem, e]
  have hi (p : paired d = true) (o : Int) (ho : o ∈ ([32, 64] : List Int)) :
      (s.vg.withMem mem).load256 (kAt s.vg.syms o) = s.vg.load256 (kAt s.vg.syms o) := by
    have m := safe.mask o ho
    rw [p] at m
    have e := rest _ 256 m
    simp only [State.load256, rd_withMem, wr_withMem, mem_withMem, e]
  have form (g : State) : masks d g = (if paired d then MasksY g else Masks g) := by cases d <;> rfl
  rw [form] at h ⊢
  split at h <;> rename_i p
  · rw [ite_eq_left p]
    exact ⟨(hi p 32 (by decide)).trans h.1, (hi p 64 (by decide)).trans h.2⟩
  · rw [ite_eq_right p]
    have e := Bool.eq_false_iff.mpr p
    exact ⟨h.1, h.2, (lo e 32 (by decide)).trans h.3, (lo e 64 (by decide)).trans h.4⟩

theorem read_byte (m : Mem) (x : Addr) : m.readW x 8 = m x := by
  simp only [Mem.readW, Mem.read, Nat.reduceDiv]
  bv_decide

private theorem hash_saved {mem : Mem} (safe : Apart d s.vg src n)
    (rest : Unchanged d s.vg (groups d) s.vg.mem mem) :
    VG.Spec.Poly1305.bytesAt mem src (16 * n) = VG.Spec.Poly1305.bytesAt s.vg.mem src (16 * n) := by
  unfold VG.Spec.Poly1305.bytesAt
  apply List.map_congr_left
  intro j hj
  have e := rest _ 8 (safe.input j (List.mem_range.mp hj))
  simpa only [read_byte] using e

structure Start (d : Width) (s : S) (st : Block) (i : Nat) (src r0 r1 : Addr) (a n : Nat) : Prop where
  len : st.length = 16
  source : Source d s.vg st i
  dest : Dest d s.vg
  apart : Apart d s.vg src n
  setup : Setup d s src r0 r1 n
  acc : Acc s a

/-- Run the common vector setup, including the counter stores, before either direction. -/
theorem start (h : Start d s st i src r0 r1 a n) :
    ∃ t w, execBlock I (setup d) s = some (t, w) ∧ Input d t st i ∧ Setup d t src r0 r1 n ∧
      Acc t a ∧ t.vg.gpr = s.vg.gpr ∧ hashed t src r0 r1 a n = hashed s src r0 r1 a n ∧
      novec t.vg = novec (s.vg.withMem t.vg.mem) ∧ t.lo = s.lo ∧ t.k = s.k ∧
      Unchanged d s.vg (groups d) s.vg.mem t.vg.mem := by
  obtain ⟨t, w, e, iv, eq, lo, k, rest⟩ := correct h.len h.source h.dest
  have gpr : t.vg.gpr = s.vg.gpr := by have f := congrArg State.gpr eq; exact f
  have rd : t.vg.rd = s.vg.rd := by have f := congrArg State.rd eq; exact f
  have wr : t.vg.wr = s.vg.wr := by have f := congrArg State.wr eq; exact f
  have m := masks_saved h.setup.mask h.apart rest
  have hm : masks d t.vg := by
    have m' : masks d (novec t.vg) := by
      rw [eq]
      cases d <;> first | exact ⟨m.1, m.2, m.3, m.4⟩ | exact ⟨m.1, m.2⟩
    cases d <;> first | exact ⟨m'.1, m'.2, m'.3, m'.4⟩ | exact ⟨m'.1, m'.2⟩
  refine ⟨t, w, e, iv, ⟨⟨rfl, ?_, ?_, ?_, ?_⟩, h.setup.hr0, h.setup.hr1, hm, ?_⟩, ?_, gpr, ?_, eq, lo, k, rest⟩
  · rw [rd, wr, gpr]; exact h.setup.key.rd0
  · rw [rd, wr, gpr]; exact h.setup.key.rd1
  · have first := rest _ 64 (key d s.vg 0#64 (.inl rfl))
    rw [BitVec.add_zero] at first
    rw [gpr, first]; exact h.setup.key.m0
  · rw [gpr, rest _ 64 (key d s.vg 8#64 (.inr rfl))]; exact h.setup.key.m1
  · rw [rd, wr]; exact h.setup.read
  · constructor <;> rw [gpr]
    · exact h.acc.lt
    · exact h.acc.mod
  · unfold hashed; rw [hash_saved h.apart rest]

end rind.x86_64.chacha20poly1305asm.Interleave.Small.Init

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.Small.Init.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.Small.Init.start
