module

public import VerifiedGarbage.Proof.Rsa.X86_64.PubChecked
public import VerifiedGarbage.Proof.Bignum.X86_64.CallPost
public import VerifiedGarbage.Proof.Framework.X86_64.Call
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
public import VerifiedGarbage.Proof.Framework.X86_64.CalleeSide
public import VerifiedGarbage.Proof.Framework.X86_64.TableFill
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.X86_64.CallFrame

/-! # A precomputed public operation for verified RSA callers -/

@[expose] public section

namespace VG.Proof.Rsa.X86_64

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64

/-- An implementation of `vg_rsa_public_precomputed_checked`, with the
properties its callers need. The suffix and features propagate to callers. -/
structure PublicImpl where
  name : String
  code : Prog isa
  ok : ∀ s, pdContract.clear.pre s → ∃ t s', Exec isa code s t s' ∧ abiPreserved s s' ∧ pdChkContract.post s s'
  ct : ConstantTime isa pdContract.clear.pre pdContract.pub code
  nosp : NoSp code
  /-- It may call functions that call none. -/
  depth : code.depth ≤ 1
  spSafe : code.all (fun i => !isa.writesSp i) = true
  /-- The level of its vector instructions. -/
  level : Impl.Scrub.X86_64.VecLevel
  /-- What the cleanup of a function that calls it needs of its code, at
  that level (`X86_64.Scrub.calleeSide`), evaluated here, once. -/
  side : X86_64.Scrub.calleeSide code level.level 8 = true
  /-- At the level `sse`, what the cleanup at that level of a caller that
  runs AVX functions through tables needs of its code (`X86_64.Scrub.upCallee`). -/
  up : level = .sse → X86_64.Scrub.upCallee code 8 = true
  suffix : String
  features : List String

/-- What `pdChkContract` says of memory is not of its callees' return addresses. -/
theorem pdChk_patch (s b : State) (hv : Mem) (u : Nat → BitVec 64) (hs : pdContract.pre s)
    (hc : Clear (hole (s.gpr .rsp)) s) (hp : pdChkContract.post s b) :
    pdChkContract.post s (b.patch (hole (s.gpr .rsp)) hv u) := by
  obtain ⟨-, -, hwr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hn, -⟩ := hs
  have hm := Clear.miss_wr hc (by rw [hwr]; simp) hn (Nat.le_refl _)
  intro nB hl hpre
  simp only [State.patch_gpr]
  rw [patch_mem, written_overlay hm]
  exact hp nB hl hpre

/-- `NoSp` by evaluating the code. -/
theorem noSp_of {c : Prog isa} (h : c.allInstrs (fun i => !Taint.clobbers i .rsp) = true) : NoSp c := by
  rw [Code.allInstrs_eq] at h
  exact fun i hi => by simpa using List.all_eq_true.mp h i hi

/-- Its stack. -/
theorem PublicImpl.x86_64Depth_le (P : PublicImpl) : P.code.x86_64Depth ≤ 8 := by
  have h := P.depth
  have h' := x86_64Depth_noSp P.nosp
  omega_using [h, h']

/-- Where the return address of its calls is. -/
theorem hole_below16 (sp : Addr) : Region.Sub (hole (sp - 8)) (below sp 16) := by
  rw [show hole (sp - 8) = ⟨sp - BitVec.ofNat 64 16, 8⟩ by
    simp only [hole, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.sub_sub, ← BitVec.ofNat_add]]
  exact Region.sub_prefix (by decide)

/-- The call of it, from a state whose buffers for it are apart from the
return address of its calls. -/
theorem PublicImpl.call_mx (P : PublicImpl) {n : String} {s : State} {rd wr : List Region}
    (hpre : pdContract.pre (s.callEntry.withRegions rd wr))
    (hcl : Clear (hole (s.gpr .rsp - 8)) (s.callEntry.withRegions rd wr))
    (hc : Covers (rd ++ wr) (s.rd ++ s.wr)) (hw : Covers wr s.wr) {Q : State → Prop}
    (hQ : ∀ s', s'.rd = s.rd → s'.wr = s.wr → (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) →
      Frame (wr ++ [below (s.gpr .rsp) 16]) s.mem s'.mem →
      (∃ s₂ : State, s₂.mem = s'.mem ∧ (∀ r, r ≠ .rsp → s₂.gpr r = s'.gpr r) ∧
        pdChkContract.post (s.callEntry.withRegions rd wr) s₂) →
      s'.mxcsr.extractLsb' 6 10 = s.mxcsr.extractLsb' 6 10 → Q s') :
    WP isa (.call n P.code) s Q := by
  have hd := P.depth
  refine WP.call_mx (k := ⟨pdContract.clear.pre, pdChkContract.post, pdContract.pub, none⟩) (rd := rd) (wr := wr)
    P.ok P.nosp (by omega_using [hd]) ⟨hpre, ?_⟩ hc hw fun s' hrd hwr hcs hf _ hp hm => hQ s' hrd hwr hcs ?_ hp hm
  · rw [State.withRegions_gpr, State.callEntry_rsp]; exact hcl
  · refine hf.sub fun r hr => ?_
    rcases List.mem_append.mp hr with hr | hr
    · exact ⟨r, List.mem_append_left _ hr, fun _ h => h⟩
    · rw [List.mem_singleton.mp hr]
      exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
        below_sub (by omega_using [hd]) (by decide)⟩

end VG.Proof.Rsa.X86_64
