module
public import Rind.Aarch64.RindWords
public import Rind.Aarch64.VgImage

@[expose] public section
namespace ArmPilot.Routine
open VG Rind.AArch64

/-- Fetch certificates for the normal and shared-entry layouts. An
unconditional edge may precede a block or close a non-fallthrough arm.
Instruction support is checked once per program (`supportedCode`). -/
inductive Layout (im : Image) : Prog isa → Addr → Addr → Prop
  | block {is p r} : Placed im is p r → Layout im (.block is) p r
  | seq {c d p q r} : Layout im c p q → Layout im d q r → Layout im (.seq c d) p r
  | branch {cond c d p q r} : Linked.Test im cond p q → Layout im c q r →
      Layout im d (p+4) r → Layout im (.ite cond c d) p r
  | loop {cond c p q} : Layout im c p q → Linked.Test im cond q p →
      Layout im (.loop c cond) p (q+4)
  | jump {c p q r} : Linked.Edge im p q → Layout im c q r → Layout im c p r
  | exit {c p q r} : Layout im c p q → Linked.Edge im q r → Layout im c p r
  | call {name c p q r off} : -2^25 ≤ off ∧ off < 2^25 →
      im.fetch p = (callWord off).map (BitVec.ofNat 32) →
      (im.veneerAt (p + BitVec.ofInt 64 (4 * off))).getD (p + BitVec.ofInt 64 (4 * off)) = q →
      Layout im c q r → im.fetch r = some (.ofNat 32 AArch64.retWord) →
      Layout im (.call name c) p (p+4)

variable {im : Image} {c : Prog isa} {p r : Addr}

theorem Layout.lifts (h : Layout im c p r) (ok : supportedCode c) : Lifts im c p r := by
  induction h with
  | block w => exact w.lifts (supported ok)
  | seq _ _ l r =>
    simp only [supportedCode, Bool.and_eq_true] at ok
    exact (l ok.1).seq (r ok.2)
  | branch test _ _ yes no =>
    simp only [supportedCode, Bool.and_eq_true] at ok
    obtain ⟨_, fetch, take⟩ := test.step
    exact .branch fetch take (by rw [test.dest]; exact yes ok.1) (no ok.2)
  | loop _ test body =>
    obtain ⟨_, fetch, take⟩ := test.step
    exact (body ok).loop fetch take test.dest
  | jump edge _ body =>
    obtain ⟨_, fetch, take⟩ := edge.step
    exact .jump fetch take (by rw [edge.dest]; exact body ok)
  | @exit c p q r _ edge body =>
    obtain ⟨_, fetch, take⟩ := edge.step
    obtain ⟨D, hd, go⟩ := body ok
    refine ⟨Chain D (Fixed [q]), hd.chain (uniqueFixed _), ?_⟩
    intro s a n rel v pc total
    obtain ⟨t,b,xs,l,z,e,path,rb,sym,pz,data,obs,log⟩ := go s a n rel v pc total
    refine ⟨_,_,_,_,_,e, .seq path (.word (pz ▸ fetch) (take z)),
      ⟨⟨rb.gpr, rb.sp, rb.nzcv, rb.dit, rb.low, rb.mem⟩, rb.fp⟩, sym,
      by simp [target,pz,edge.dest], data, ?_, log⟩
    rw [pz]
    simpa using (Chain.join (E := Fixed [q]) obs (u := []) (k := [q]) (y := []) ⟨rfl,rfl,rfl⟩)
  | call reach fetch dest _ ret b => exact .call _ _ reach fetch dest (b ok) ret

end ArmPilot.Routine
