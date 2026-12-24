module
public import Rind.X86_64.RsazSqrBranch
public import Rind.X86_64.RsazSqrEpilogue
public import Rind.X86_64.RsazSqrNormalize
public import Rind.X86_64.RsazMulSpec
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.rsaz
open rind.x86_64.rsaz_mul (word320 limbs_congr Sep)

namespace rind.x86_64.rsaz_sqr

/-- The deepest stack path saves 48 bytes, reserves 832 for the square
and 320 for the modulus, then rounds down by at most 2047 more bytes. -/
def Off (p sp : Addr) : Prop := p.toNat + 320 + 3247 ≤ sp.toNat ∨ sp.toNat ≤ p.toNat

def num (s : S) (a : Addr) := limbs (word320 s.vg.mem a) 36

/-- The System V argument is an i32. Its high register half is unspecified. -/
def count (s : S) := ((s.vg.gpr .r8).setWidth 32).toNat

/-- A squaring accepts the output of either RSAZ product. Its destination
can alias the input, and only its first 36 words are written. -/
structure Pre (s : S) (n : Nat) (rest : List Region) : Prop where
  wr : s.vg.wr = ⟨s.vg.gpr .rsp, n⟩ :: rest
  lo : s.lo.toNat + 3248 ≤ (s.vg.gpr .rsp).toNat
  rR : ⟨s.vg.gpr .rdi, 320⟩ ∈ rest
  rA : ⟨s.vg.gpr .rsi, 320⟩ ∈ s.vg.rd ++ rest
  rM : ⟨s.vg.gpr .rdx, 320⟩ ∈ s.vg.rd ++ rest
  hR : (s.vg.gpr .rdi).toNat + 320 ≤ 2 ^ 64
  hA : (s.vg.gpr .rsi).toNat + 320 ≤ 2 ^ 64
  hM : (s.vg.gpr .rdx).toNat + 320 ≤ 2 ^ 64
  oR : Off (s.vg.gpr .rdi) (s.vg.gpr .rsp)
  oA : Off (s.vg.gpr .rsi) (s.vg.gpr .rsp)
  oM : Off (s.vg.gpr .rdx) (s.vg.gpr .rsp)
  sA : s.vg.gpr .rdi = s.vg.gpr .rsi ∨ Sep (s.vg.gpr .rdi) (s.vg.gpr .rsi)
  sM : Sep (s.vg.gpr .rdi) (s.vg.gpr .rdx)
  bA : ∀ k < 36, (word320 s.vg.mem (s.vg.gpr .rsi) (8 * k)).toNat ≤ 536870975
  bM : ∀ k < 36, (word320 s.vg.mem (s.vg.gpr .rdx) (8 * k)).toNat ≤ 536870911
  zM : ∀ k, 36 ≤ k → k < 40 → word320 s.vg.mem (s.vg.gpr .rdx) (8 * k) = 0
  hk : ((s.vg.gpr .rcx).toNat * (word320 s.vg.mem (s.vg.gpr .rdx) 0).toNat + 1) % 2 ^ 29 = 0
  small : num s (s.vg.gpr .rsi) < 2 * num s (s.vg.gpr .rdx)
  modulus : num s (s.vg.gpr .rdx) < 2 ^ 1024
  pos : 0 < count s

def PreAny (s : S) := ∃ n rest, Pre s n rest

/-- One in both input arrays and one square, with a separate destination. -/
def witness : S where
  vg := { gpr := fun r => if r = .rsp then 4096 else if r = .rdi then 8192
            else if r = .rcx then 0x1fffffff else if r = .r8 then 1 else 12288,
          cf := none, zf := none, sf := none, of := none,
          mem := fun p => if p = 12288 then 1 else 0,
          rd := [⟨12288, 320⟩], wr := [⟨4096, 8⟩, ⟨8192, 320⟩] }
  lo := 0

set_option exponentiation.threshold 1044 in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem pre_witness : PreAny witness := by
  have w : ∀ k < 40, word320 witness.vg.mem 12288 (8 * k) = if k = 0 then 1 else 0 := by decide
  have v : num witness 12288 = 1 := by
    rw [num, limbs_congr (g := fun c => if c = 0 then 1 else 0) 36
      (fun k hk => by rw [w k (by omega)]; simp)]
    decide
  have b : ∀ k < 36, (word320 witness.vg.mem 12288 (8 * k)).toNat ≤ 536870911 := by
    intro k hk
    rw [w k (by omega)]
    split <;> decide
  refine ⟨8, [⟨8192, 320⟩], ?_⟩
  refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    Or.inr (by decide), Or.inr (by decide), Or.inr (by decide), Or.inr (Or.inl (by decide)),
    Or.inl (by decide), fun i hi => (b i hi).trans (by decide), b, ?_, by decide, ?_, ?_, by decide⟩
  · intro k hk ht
    change word320 witness.vg.mem 12288 (8 * k) = 0
    rw [w k ht, ite_eq_right (by omega)]
  · change num witness 12288 < 2 * num witness 12288
    rw [v]; decide
  · change num witness 12288 < 2 ^ 1024
    rw [v]; decide

end rind.x86_64.rsaz_sqr

/-- info: 'rind.x86_64.rsaz_sqr.pre_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.rsaz_sqr.pre_witness
