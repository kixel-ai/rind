module

public import VerifiedGarbage.Impl.P256.VerifyAllocated
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Observed
public import VerifiedGarbage.Proof.Weierstrass.AArch64.AllocatedFrame
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Checked
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.AllocatedCall
import VerifiedGarbage.Proof.Framework.Mem

@[expose] public section

namespace VG.Proof.P256.VerifyAllocated
open VG VG.AArch64 VG.Proof.Mont VG.Proof.Mont.AArch64
open VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass.AArch64.Forward
open VG.Impl.P256.VerifyArithmetic

/-- Dead doubling intermediates and private spill words are not observed. -/
def observe (k : Kind) (off : Nat) : Prop :=
  (k≠.doubleRR ∨ off<800 ∨ 992≤off) ∧ (off<7104 ∨ 7680≤off)
instance (k : Kind) (off : Nat) : Decidable (observe k off) := by
  unfold observe; infer_instance

def work : List (Nat × Nat) := [(512,480),(128,32),(7104,576)]

structure Case (k : Kind) where
  checked : CheckedObserved 8192 (observe k)
    (VG.Impl.P256.VerifyAllocated.raw k) (VG.Impl.P256.VerifyAllocated.code k)
  inputs : Inputs checked.nodes 8192
  initial : checked.initial=initialEnv
  leftBound : ∀ i∈VG.Impl.P256.VerifyAllocated.raw k,instrBound i≤8192
  rightBound : ∀ i∈VG.Impl.P256.VerifyAllocated.code k,instrBound i≤8192
  clob : ∀ r∈(VG.Impl.P256.VerifyAllocated.code k).flatMap instrClob,r∈allocatedRegs
  writes : ∀ w∈(VG.Impl.P256.VerifyAllocated.code k).flatMap instrWrites,
    ∃ w'∈work,w'.1≤w.1 ∧ w.1+w.2≤w'.1+w'.2
  link : ∀ i∈VG.Impl.P256.VerifyAllocated.code k,vclobbers i .v29 = false

theorem Case.refine {k : Kind} (c : Case k) {base : Addr} {s : State}
    (hs : Scr s base 8192) {Q : State → Prop}
    (hq : ∀ a, VG.Proof.Ed25519.AArch64.Keeps allocatedRegs s a →
      WP isa (.block (VG.Impl.P256.VerifyAllocated.raw k)) a Q) :
    WP isa (VG.Impl.P256.VerifyAllocated.program k) s fun t => ∃ u,Q u ∧
      (∀ off,observe k off → off%8=0 → off+8≤8192 →
        word t.mem base off=word u.mem base off) ∧ AllocatedFrame allocatedRegs base work s t := by
  have block : ∀ a, VG.Proof.Ed25519.AArch64.Keeps allocatedRegs s a →
      WP isa (.block (VG.Impl.P256.VerifyAllocated.code k)) a fun t => AllocatedFrame allocatedRegs base work a t ∧
        ∃ u,Q u ∧ ∀ off,observe k off → off%8=0 → off+8≤8192 → word t.mem base off=word u.mem base off := by
    intro a ha
    have he : Rel (nodeVal c.checked.nodes (word a.mem base)) base 8192 c.checked.initial a := by
      rw [c.initial]
      exact initial_rel c.inputs a base
    exact WP.mono (c.checked.refine (word a.mem base) (by decide) (hs.of_keeps ha allocatedRegs_x0) he c.leftBound
      c.rightBound (hq a ha)) fun _ ⟨u,hu,hw,hk,hm⟩ => ⟨⟨hk.mono c.clob,hm.cover c.writes⟩,u,hu,hw⟩
  unfold VG.Impl.P256.VerifyAllocated.program
  split
  · exact WP.mono (VG.Proof.Ecdsa.Verify.AArch64.AllocatedCall.call_wp (v := .v29) (body := .block (VG.Impl.P256.VerifyAllocated.code k))
      (P := fun a => VG.Proof.Ed25519.AArch64.Keeps allocatedRegs s a)
      (Q := fun t => ∃ u,Q u ∧ ∀ off,observe k off → off%8=0 → off+8≤8192 → word t.mem base off=word u.mem base off)
      (base := base) (W := work)
      (fun hk _ h => h.trans hk) (fun hk _ ⟨u,hu,hw⟩ => ⟨u,hu,fun off h1 h2 h3 => by rw [hk.mem]; exact hw off h1 h2 h3⟩)
      c.link block ⟨fun _ _ => rfl,rfl,rfl,rfl,rfl⟩)
      fun t ⟨hf,u,hu,hw⟩ => ⟨u,hu,hw,hf⟩
  · exact WP.mono (block s ⟨fun _ _ => rfl,rfl,rfl,rfl,rfl⟩) fun t ⟨hf,u,hu,hw⟩ => ⟨u,hu,hw,hf⟩

end VG.Proof.P256.VerifyAllocated
