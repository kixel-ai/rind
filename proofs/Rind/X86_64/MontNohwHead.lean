module
public import Rind.X86_64.Mul4xHead
@[expose] public section

/-! The scalar Montgomery routine's stack setup, from
[aws-lc's x86_64-mont.pl](https://github.com/aws/aws-lc/blob/d313cb9ce0014174205d54dce2fbd70b694afb8f/crypto/fipsmodule/bn/asm/x86_64-mont.pl)
and the frame arithmetic in rind's HOL Light proof of `bn_mul_mont_nohw`. -/

open VG VG.X86_64 Rind.X86_64.Mul4x rind.x86_64.asm rind.x86_64.mul4x

namespace rind.x86_64.montNohw

/-- The part before the first spill to the scratch area. -/
def head : Prog I :=
  .seq (.block (montPrologue 16)) (.ite .a (.loop (.block (.align 16 :: walk)) .a) (.block []))

/-- The stack addresses and branches taken during setup. -/
def headTrace (sp0 : Addr) (k : Nat) : List Leak :=
  let tp := scratchOf sp0 k 16
  prologueATrace sp0 ++ [.addr (tp + pagesOf sp0 tp)] ++ walkTrace tp ((pagesOf sp0 tp).toNat / 4096)

/-- The scratch pointer fits below the six saved registers and above the
bottom of the reserved frame. -/
theorem scratch_bounds (sp0 : Addr) (k : Nat) (h : 8 * k + 64 ≤ sp0.toNat) :
    let tp := scratchOf sp0 k 16
    tp.toNat + 8 * k + 64 ≤ sp0.toNat ∧ sp0.toNat ≤ tp.toNat + 8 * k + 1087 := by
  dsimp only
  rw [scratchOf_toNat sp0 k 16 (by omega)]
  omega

/-- The stack setup executes with a trace determined by the entry stack
pointer and width and leaves the scratch frame writable. -/
theorem head_ok (s : S) (k : Nat) (sp0 : Addr) (rest : List Region)
    (hk : k < 2 ^ 32) (hlo : s.lo.toNat + 8 * k + 1088 ≤ sp0.toNat)
    (hsp : sp0.toNat + 8 ≤ 2 ^ 64) (hrsp : s.vg.gpr .rsp = sp0)
    (hr9 : s.vg.gpr .r9 = BitVec.ofNat 64 k) (hwr : s.vg.wr = ⟨sp0, 8⟩ :: rest) :
    let tp := scratchOf sp0 k 16
    ∃ s', Exec I head s (headTrace sp0 k) s' ∧
      s'.vg.gpr .rsp = tp ∧ s'.vg.gpr .rax = sp0 ∧ s'.vg.gpr .r9 = BitVec.ofNat 64 k ∧
      s'.vg.wr = ⟨tp, sp0.toNat + 8 - tp.toNat⟩ :: rest ∧
      s'.vg.mem = (((((s.vg.mem.writeW (sp0 - BitVec.ofNat 64 8) (s.vg.gpr .rbx)).writeW
        (sp0 - BitVec.ofNat 64 16) (s.vg.gpr .rbp)).writeW (sp0 - BitVec.ofNat 64 24) (s.vg.gpr .r12)).writeW
        (sp0 - BitVec.ofNat 64 32) (s.vg.gpr .r13)).writeW (sp0 - BitVec.ofNat 64 40) (s.vg.gpr .r14)).writeW
        (sp0 - BitVec.ofNat 64 48) (s.vg.gpr .r15) ∧
      (∀ r, r ∉ [Reg.rsp, .rax, .r9, .r10, .r11] → s'.vg.gpr r = s.vg.gpr r) ∧
      others s'.vg = others s.vg ∧ s'.vg.mxcsr = s.vg.mxcsr ∧ s'.lo = s.lo := by
  obtain ⟨_, s', hp, hw, hs⟩ :=
    mul4x.head_ok s k 16 sp0 rest [.align 16] (fun _ => rfl) hk (by omega) hsp hrsp hr9 hwr
  exact ⟨s', Exec.seq hp hw, hs⟩

/-- Entry conditions for the stack setup alone. -/
structure HeadPre (s : S) : Prop where
  width : (s.vg.gpr .r9).toNat < 2 ^ 32
  lo : s.lo.toNat + 8 * (s.vg.gpr .r9).toNat + 1088 ≤ (s.vg.gpr .rsp).toNat
  hi : (s.vg.gpr .rsp).toNat + 8 ≤ 2 ^ 64
  wr : ∃ rest, s.vg.wr = ⟨s.vg.gpr .rsp, 8⟩ :: rest

/-- The stack setup has equal leakage for equal entry stack pointers and widths. -/
theorem head_constant_time : ConstantTime I HeadPre
    (fun s t => s.vg.gpr .rsp = t.vg.gpr .rsp ∧ s.vg.gpr .r9 = t.vg.gpr .r9) head := by
  have runs (s : S) (h : HeadPre s) :
      ∃ s', Exec I head s (headTrace (s.vg.gpr .rsp) (s.vg.gpr .r9).toNat) s' := by
    obtain ⟨rest, hwr⟩ := h.wr
    obtain ⟨s', he, -⟩ := head_ok s _ _ rest h.width h.lo h.hi rfl (by simp) hwr
    exact ⟨s', he⟩
  intro s t st tt s' t' hs ht ⟨hsp, hk⟩ es et
  obtain ⟨_, rs⟩ := runs s hs
  obtain ⟨_, rt⟩ := runs t ht
  rw [(exec_det es rs).1, (exec_det et rt).1, hsp, hk]

end rind.x86_64.montNohw
