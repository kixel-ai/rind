module
import Rind.BvAxioms
public import Rind.Rust.Arm
public import Rind.Rust.X86
import all Rind.Rust.Arm
import all Rind.Rust.X86
public import Rind.MlKemCoding
public import Mathlib.Algebra.BigOperators.Fin
@[expose] public section
set_option rind.requireWitness true

namespace Rind.Rust
open Spec Spec.MLKEM rind.spec.mlkem VG

theorem lane (b : VG.Byte) (i : Nat) (hi : i < 8) :
    (packed b).extractLsb' (16*i) 16 = if b.getLsbD i then 1665 else 0 := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with (_|_|_|_|_|_|_|_) <;> subst i <;>
    simp only [packed, VG.AArch64.ofVHalves, Nat.reduceMul] <;> bv_decide

def Decode (src dst : Addr) (m u : VG.Mem) :=
  ∀ B : 𝔹 (32 * 1), (∀ i < 32, m (src + off i) = B[i]!) → ∀ p : ℕ, p < 256 →
    ((u.read (row dst (p/8)) 16).extractLsb' (16*(p%8)) 16).toNat =
      (Polynomial.Decompress 1 (ByteDecode B (by decide)) (by decide))[p]!.val

theorem Correct.decode {src dst : Addr} {m u : VG.Mem} (h : Correct src dst m u 32) :
    Decode src dst m u := by
  intro B hs p hp
  rw [h _ (by omega), hs _ (by omega), lane _ _ (by omega)]
  rw [show ∀ b : VG.Byte, ∀ i, (if b.getLsbD i then 1665 else 0 : BitVec 16) =
    BitVec.ofNat 16 (1665 * (b.toNat.testBit i).toNat) by
      intro b i; change (if b.toNat.testBit i then _ else _) = _; cases b.toNat.testBit i <;> rfl]
  unfold Polynomial.Decompress
  rw [Vector.getElem!_map_eq _ _ _ hp, Decompress_val, ByteDecode_get _ _ _ hp]
  simp only [Fin.sum_univ_one, Fin.val_zero, Nat.mul_one, Nat.add_zero, pow_zero, bit,
    BitVec.toNat_ofNat, ZMod.val_natCast]
  rw [Nat.toNat_testBit]
  change _ = (3329 * (_ % 2 % 2) + 1) / 2 % 3329
  rw [Nat.mod_mod]
  have hb : B[p / 8]!.toNat / 2 ^ (p % 8) % 2 = 0 ∨ B[p / 8]!.toNat / 2 ^ (p % 8) % 2 = 1 := by omega
  rcases hb with hb | hb <;> rw [hb]

theorem Arm.copy_refines {s u : Arm.S} {t : List Leak} (h : Arm.CopyPre s) (e : Exec Arm.I armCopy s t u) :
    Arm.Preserved s u ∧ Copy (s.vg.gpr .x0) (s.vg.gpr .x2) (s.vg.gpr .x1) s.vg.mem u.vg.mem := by
  obtain ⟨_, f, post⟩ := Arm.copy_run s h
  rw [(e.det f).2]
  exact post

theorem X86.copy_refines {s u : X86.S} {t : List Leak} (h : X86.CopyPre s) (e : Exec X86.I x86Copy s t u) :
    X86.Preserved s u ∧ Copy (X86.dst s) (s.vg.gpr .rdx) (X86.src s) s.vg.mem u.vg.mem := by
  obtain ⟨_, f, post⟩ := X86.copy_run s h
  rw [(e.det f).2]
  exact post

theorem Arm.message_refines {s u : Arm.S} {t : List Leak} (h : Arm.MessagePre s)
    (e : Exec Arm.I armMessage s t u) :
    Arm.Preserved s u ∧ Decode (Arm.src s) (Arm.dst s) s.vg.mem u.vg.mem := by
  obtain ⟨_, f, saved, out⟩ := Arm.message_run s h
  rw [(e.det f).2]
  exact ⟨saved, out.decode⟩

theorem X86.message_refines {s u : X86.S} {t : List Leak} (h : X86.MessagePre s)
    (e : Exec X86.I x86Message s t u) :
    X86.Preserved s u ∧ Decode (X86.src s) (X86.dst s) s.vg.mem u.vg.mem := by
  obtain ⟨_, f, saved, out⟩ := X86.message_run s h
  rw [(e.det f).2]
  exact ⟨saved, out.decode⟩

namespace witness

/-- Concrete regions that neither overlap nor wrap. -/
private theorem apart {a b : Addr} {m n : Nat}
    (h : a.toNat + m ≤ b.toNat ∧ b.toNat + n < 2^64 ∨ b.toNat + n ≤ a.toNat ∧ a.toNat + m < 2^64) :
    Region.Disjoint ⟨a,m⟩ ⟨b,n⟩ := by
  intro x hx hy
  simp only [Region.Contains] at hx hy
  bv_omega

/-- `ct_copy::<32>`'s entry: source `x2`, destination `x1`, stack at 4096. -/
def armCopyEntry : Arm.S where
  x29 := 0
  vg := {
    gpr := fun | .x1 => 2048 | .x2 => 1024 | _ => 0
    sp := 4096
    mem := fun _ => 0
    rd := [⟨1024,32⟩]
    wr := [⟨4080,16⟩, ⟨2048,32⟩] }

theorem armCopyPre : Arm.CopyPre armCopyEntry :=
  { sd := apart (by decide), ss := apart (by decide), ds := apart (by decide),
    align := by decide, rd := rfl, wr := by decide }

/-- `from_message_bits`'s entry: source `x1`, destination `x0`. -/
def armMessageEntry : Arm.S where
  x29 := 0
  vg := {
    gpr := fun | .x0 => 2048 | .x1 => 1024 | _ => 0
    sp := 4096
    mem := fun _ => 0
    rd := [⟨1024,32⟩]
    wr := [⟨4080,16⟩, ⟨2048,512⟩] }

theorem armMessagePre : Arm.MessagePre armMessageEntry :=
  { sd := apart (by decide), ss := apart (by decide), ds := apart (by decide),
    align := by decide, rd := rfl, wr := by decide }

/-- `ct_copy::<32>`'s entry: source `rdx`, destination `rsi`, return at 4096. -/
def x86CopyEntry : X86.S where
  lo := 0
  vg := {
    gpr := fun | .rdx => 1024 | .rsi => 2048 | .rsp => 4096 | _ => 0
    cf := none, zf := none, sf := none, of := none
    mem := fun _ => 0
    rd := [⟨1024,32⟩]
    wr := [⟨3968,128⟩, ⟨2048,32⟩] }

theorem x86CopyPre : X86.CopyPre x86CopyEntry :=
  { sd := apart (by decide), ss := apart (by decide), ds := apart (by decide),
    ret := apart (by decide), rd := rfl, wr := by decide }

/-- `from_message_bits`'s entry: source `rsi`, destination `rdi`. -/
def x86MessageEntry : X86.S where
  lo := 0
  vg := {
    gpr := fun | .rsi => 1024 | .rdi => 2048 | .rsp => 4096 | _ => 0
    cf := none, zf := none, sf := none, of := none
    mem := fun _ => 0
    rd := [⟨1024,32⟩]
    wr := [⟨3968,128⟩, ⟨2048,512⟩] }

theorem x86MessagePre : X86.MessagePre x86MessageEntry :=
  { sd := apart (by decide), ss := apart (by decide), ds := apart (by decide),
    ret := apart (by decide), poly := by decide, rd := rfl, wr := by decide }

theorem armCopy : hypotheses_of% Arm.copy_refines :=
  have ⟨_, e, _⟩ := Arm.copy_run _ armCopyPre
  ⟨_, _, _, armCopyPre, e, trivial⟩

theorem armMessage : hypotheses_of% Arm.message_refines :=
  have ⟨_, e, _⟩ := Arm.message_run _ armMessagePre
  ⟨_, _, _, armMessagePre, e, trivial⟩

theorem x86Copy : hypotheses_of% X86.copy_refines :=
  have ⟨_, e, _⟩ := X86.copy_run _ x86CopyPre
  ⟨_, _, _, x86CopyPre, e, trivial⟩

theorem x86Message : hypotheses_of% X86.message_refines :=
  have ⟨_, e, _⟩ := X86.message_run _ x86MessagePre
  ⟨_, _, _, x86MessagePre, e, trivial⟩

-- Each run paired with itself, which agrees with itself on public data.
theorem armCopyCt : hypotheses_of% Arm.copy_ct :=
  have ⟨_, e, _⟩ := Arm.copy_run _ armCopyPre
  ⟨_, _, _, _, _, _, armCopyPre, armCopyPre, ⟨rfl, rfl, rfl⟩, e, e, trivial⟩

theorem armMessageCt : hypotheses_of% Arm.message_ct :=
  have ⟨_, e, _⟩ := Arm.message_run _ armMessagePre
  ⟨_, _, _, _, _, _, armMessagePre, armMessagePre, ⟨rfl, rfl, rfl⟩, e, e, trivial⟩

theorem x86CopyCt : hypotheses_of% X86.copy_ct :=
  have ⟨_, e, _⟩ := X86.copy_run _ x86CopyPre
  ⟨_, _, _, _, _, _, x86CopyPre, x86CopyPre, ⟨rfl, rfl, rfl⟩, e, e, trivial⟩

theorem x86MessageCt : hypotheses_of% X86.message_ct :=
  have ⟨_, e, _⟩ := X86.message_run _ x86MessagePre
  ⟨_, _, _, _, _, _, x86MessagePre, x86MessagePre, ⟨rfl, rfl, rfl⟩, e, e, trivial⟩

end witness

/-- info: Rind.Rust.witness.armCopy witnesses Rind.Rust.Arm.copy_refines; outside facts: [] -/
#guard_msgs in
#check_witness Arm.copy_refines using witness.armCopy
#bv_axioms Arm.copy_refines

/-- info: Rind.Rust.witness.armMessage witnesses Rind.Rust.Arm.message_refines; outside facts: [] -/
#guard_msgs in
#check_witness Arm.message_refines using witness.armMessage
#bv_axioms Arm.message_refines

/-- info: Rind.Rust.witness.x86Copy witnesses Rind.Rust.X86.copy_refines; outside facts: [] -/
#guard_msgs in
#check_witness X86.copy_refines using witness.x86Copy
#bv_axioms X86.copy_refines

/-- info: Rind.Rust.witness.x86Message witnesses Rind.Rust.X86.message_refines; outside facts: [] -/
#guard_msgs in
#check_witness X86.message_refines using witness.x86Message
#bv_axioms X86.message_refines

/-- info: Rind.Rust.witness.armCopyCt witnesses Rind.Rust.Arm.copy_ct; outside facts: [] -/
#guard_msgs in
#check_witness Arm.copy_ct using witness.armCopyCt
#bv_axioms Arm.copy_ct

/-- info: Rind.Rust.witness.armMessageCt witnesses Rind.Rust.Arm.message_ct; outside facts: [] -/
#guard_msgs in
#check_witness Arm.message_ct using witness.armMessageCt
#bv_axioms Arm.message_ct

/-- info: Rind.Rust.witness.x86CopyCt witnesses Rind.Rust.X86.copy_ct; outside facts: [] -/
#guard_msgs in
#check_witness X86.copy_ct using witness.x86CopyCt
#bv_axioms X86.copy_ct

/-- info: Rind.Rust.witness.x86MessageCt witnesses Rind.Rust.X86.message_ct; outside facts: [] -/
#guard_msgs in
#check_witness X86.message_ct using witness.x86MessageCt
#bv_axioms X86.message_ct

end Rind.Rust
