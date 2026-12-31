module
public import Rind.X86_64.Abi.MontNohw
public import Rind.X86_64.Kraken.Calls
public import Rind.X86_64.Kraken.Rsa
public import Rind.X86_64.MontBridge
@[expose] public section

/-! The scalar Montgomery product: its proof over Kraken covers what Rust
passes, and the number it leaves is Rust's. -/

open Aeneas Aeneas.Std Result VG VG.X86_64 rind.abi rind.mont rind.x86_64.kraken Rind.X86_64.Ground rind.x86_64.asm
open rind.spec (wordsNat)
open rind.x86_64.mul4x (num words)
open rind.x86_64.montCall (Product held low_held)

namespace rind.x86_64.montNohw

/-- The kernel checks that the release's code is the text `MontNohw.prog` proves. -/
theorem nohw_binds : binds { stack := true } Rind.X86_64.MontNohw.prog kraken.MontNohw.code = true := by decide +kernel

theorem nohw_allowed : kraken.MontNohw.code.all (allowed ·.directive) = true := by decide +kernel

/-- A buffer apart from the call's stack is apart from the routine's frame. -/
theorem off {p sp : Addr} {n k : Nat} (h : Region.Disjoint ⟨p, n⟩ ⟨sp - BitVec.ofNat 64 (frameLen k), frameLen k⟩)
    (pos : 0 < n) (room : frameLen k ≤ sp.toNat) (fits : p.toNat + n < 2 ^ 64) : OffFrame p n sp k := by
  have := sysv.apart h pos (Nat.succ_pos _)
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
  have := sp.isLt
  exact ⟨fits.le, by omega⟩

variable {z x y m : Slice U64} {n0 : U64} (hz : z.length = m.length) (hx : x.length = m.length)
  (hy : y.length = m.length) (hm : 2 ≤ m.length ∧ m.length < 2 ^ 29)

include hz hx hy hm

/-- Rust's call meets what the proof assumes. -/
theorem nohw_enter (hn : (wordsNat m.val % 2 ^ 64 * n0.val + 1) % 2 ^ 64 = 0) (lt : wordsNat x.val < wordsNat m.val)
    {s : S} (e : Entered (montNohwCall z x y m n0 hz hx hy hm).desc s) : Pre s ∧ num s = m.length ∧
      val (words s.vg.mem (s.vg.gpr .rsi)) m.length = wordsNat x.val ∧
      val (words s.vg.mem (s.vg.gpr .rdx)) m.length = wordsNat y.val ∧
      val (words s.vg.mem (s.vg.gpr .rcx)) m.length = wordsNat m.val := by
  obtain ⟨⟨args, owned, shared⟩, lo, rd, wr, ret, fits⟩ := e
  have size (a : Slice U64) : (bytes a).length = 8 * a.length := by simp
  have word : (bytes n0).length = 8 := bytes_length n0
  simp only [montNohwCall, List.forall_mem_cons, Arg.At, size, word, hz, hx, hy] at args
  obtain ⟨-, ⟨xm, -⟩, ⟨ym, -⟩, ⟨mm, -⟩, ⟨im, -⟩, count, -⟩ := args
  simp only [montNohwCall, Operands.owned, refs, refMuts, List.filterMap_cons, List.filterMap_nil, size, word, hz, hx, hy,
    List.pairwise_cons, List.forall_mem_cons, List.cons_append, List.nil_append] at lo rd wr owned shared ret fits
  have k : num s = m.length := by
    change (place s (.reg .r9)).toNat = _
    rw [count, BitVec.toNat_ofNat]
    omega
  have xv : val (words s.vg.mem (s.vg.gpr .rsi)) x.val.length = wordsNat x.val := held xm
  have yv : val (words s.vg.mem (s.vg.gpr .rdx)) y.val.length = wordsNat y.val := held ym
  have mv : val (words s.vg.mem (s.vg.gpr .rcx)) m.length = wordsNat m.val := held mm
  rw [show x.val.length = m.length from hx] at xv
  rw [show y.val.length = m.length from hy] at yv
  have low : (words s.vg.mem (s.vg.gpr .rcx) 0).toNat = wordsNat m.val % 2 ^ 64 := low_held (xs := m.val) mm (by have := hm.1; exact Nat.lt_of_lt_of_le (by decide) this)
  have inv := read_words (xs := [n0]) (im.trans (List.append_nil _).symm) 0 Nat.one_pos
  rw [Nat.mul_zero, BitVec.add_zero] at inv
  have inv : (s.vg.mem.readW (s.vg.gpr .r8) 64).toNat = n0.val :=
    congrArg BitVec.toNat ((BitVec.setWidth_eq _).trans inv)
  have some : 0 < 8 * m.length := by omega
  have room : frameLen m.length ≤ (s.vg.gpr .rsp).toNat := by change 8 * _ + 1088 ≤ _; omega
  obtain ⟨sp, xf, yf, mf, nf, -, zf, -⟩ := fits
  have apart := sysv.apart ret.2.1 (Nat.succ_pos _) some
  refine ⟨?_, k, xv, yv, mv⟩
  constructor <;> (try rw [k]) <;> (try rw [wr]) <;> try rw [rd]
  · exact hm.1
  · omega
  · exact ⟨0, _, rfl, .head _⟩
  · exact .head _
  · exact .tail _ (.head _)
  · exact .tail _ (.tail _ (.head _))
  · exact .tail _ (.tail _ (.tail _ (.head _)))
  · exact lo.le
  · exact sp.le
  · exact off shared.1.1 some room xf
  · exact off shared.2.1.1 some room yf
  · exact off shared.2.2.1.1 some room mf
  · exact off shared.2.2.2.1.1 (by decide) room nf
  · exact off owned.1.1.symm some room zf
  · exact apart.symm
  · exact (sysv.apart shared.2.2.1.2.1 some some).symm
  · rw [low, inv]; exact hn
  · rw [xv, mv]; exact lt

/-- The routine leaves Rust the Montgomery product of its arguments. -/
theorem nohw_call_spec (hn : (wordsNat m.val % 2 ^ 64 * n0.val + 1) % 2 ^ 64 = 0)
    (lt : wordsNat x.val < wordsNat m.val) :
    low.x86_64.mont.nohw_call z x y m n0 ⦃ r => r.length = z.length ∧ Product x y m r ⦄ := by
  refine Rind.X86_64.Ground.sound (sysv_x86_64_call.montnohw (.montNohw z x y m n0 hz hx hy hm))
    Rind.X86_64.Ground.bn_mul_mont_nohw rfl rfl nohw_allowed nohw_binds
    (fun s e => (nohw_enter hz hx hy hm hn lt e).1) fun s t e p => ⟨fun r saved => ?_, fun r out => ?_⟩
  · refine p.abi.1 r ?_
    change .reg (reg r) ∉ kraken.volatile at saved
    cases r <;> first | decide | exact absurd (by decide) saved
  · obtain ⟨-, k, xv, yv, mv⟩ := nohw_enter hz hx hy hm hn lt e
    change bytes r = memoryBytes _ _ _ ++ [] at out
    rw [List.append_nil] at out
    have size (a : Slice U64) : (bytes a).length = 8 * a.length := by simp
    have len : (bytes r).length = (bytes z).length := (congrArg List.length out).trans (by simp [memoryBytes])
    rw [size, size] at len
    have len : r.length = z.length := by omega
    have rv : val (words t.vg.mem (s.vg.gpr .rdi)) r.val.length = wordsNat r.val := held out.symm
    rw [show r.val.length = m.length from len.trans hz] at rv
    have res := And.intro p.lt p.mont
    rw [k, xv, yv, mv, rv] at res
    exact ⟨len, res⟩

/-- info: 'rind.x86_64.montNohw.nohw_call_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sysv_x86_64_call.montnohw] -/
#guard_msgs in
#print axioms nohw_call_spec

end rind.x86_64.montNohw
