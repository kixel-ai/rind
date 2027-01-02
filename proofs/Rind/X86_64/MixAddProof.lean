module
public import Rind.X86_64.MixAddLayout
public import Rind.X86_64.MixAddCall
public import Rind.X86_64.MixAddCt
@[expose] public section

/-! Execution, frame, leakage and entry witnesses of the four inline blocks.
The stack pointer on exit still points at the caller's return slot. -/

namespace rind.x86_64.mixAdd
open VG VG.X86_64 Rind.X86_64.MixAdd taint

def program (w : Bool) (f : Field) : Prog I :=
  .seq (.block (.endbr64 :: enterCode w saves)) (.seq (core w f) (.block (leaveCode w saves)))

def pub (s t : S) : Prop :=
  s.vg.gpr .rdi = t.vg.gpr .rdi ∧ s.vg.gpr .rsi = t.vg.gpr .rsi ∧
  s.vg.gpr .rdx = t.vg.gpr .rdx ∧ s.vg.gpr .rsp = t.vg.gpr .rsp

def clobbers : List Reg := [.rax, .rcx, .rdx, .rdi, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

structure Post (w : Bool) (f : Field) (s u : S) : Prop where
  regs : ∀ r ∉ clobbers, u.vg.gpr r = s.vg.gpr r
  saved : ∀ r ∈ saves, u.vg.gpr r = s.vg.gpr r
  rd : u.vg.rd = s.vg.rd
  wr : u.vg.wr = s.vg.wr
  rest : preserved u = preserved s
  mem : Frame [reserve w s, output w s] s.vg.mem u.vg.mem
  seen : Seen w f (observe s s (left w)) (observe s s (right w)) (observe s u (result w))

theorem execute {w : Bool} {f : Field} {s : S} (hc : ok w f) (hs : Pre w s) :
    ∃ t u, Exec I (program w f) s t u ∧ Post w f s u := by
  obtain ⟨a, b, z, t₁, t₂, t₃, ha, he, hz, hv⟩ := around hc hs (rs := saves) hs.enter rfl (by decide)
  have hsp : z.vg.gpr .rsp = s.vg.gpr .rsp := by simpa [cursor] using hv.sp
  refine ⟨t₁ ++ (t₂ ++ t₃), z, .seq (.block ?_) (.seq he (.block hz)),
    ?_, hv.regs, hv.rd, hv.wr.trans hs.enter.wr.symm, hv.rest, hv.mem, hv.seen⟩
  · rw [execBlock, show I.exec .endbr64 s = some s from rfl]
    simp only [ha, Option.map_some]; rfl
  · intro r hr
    cases r <;> first | exact hsp | exact hv.regs _ (by decide) | exact absurd hr (by decide)

/-- A wrapper returning through [RSP] reads exactly the entry word, under
the original ABI's additional separation of the output from that slot. -/
theorem Post.returnSlot {w f s u} (h : Post w f s u)
    (ho : Region.Disjoint ⟨s.vg.gpr .rsp, 8⟩ (output w s)) :
    u.vg.mem.readW (u.vg.gpr .rsp) 64 = s.vg.mem.readW (s.vg.gpr .rsp) 64 := by
  rw [h.regs .rsp (by decide)]
  apply h.mem.readW (Region.contains_self _ 8) _ (by decide)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Offset.base_disjoint_below _ (by cases w <;> decide)
  · exact ho

def witness (w : Bool) : S :=
  let g : Reg → Addr := fun r => if r = .rsp then 4096 else 0
  {vg := {gpr := g, mem := fun _ => 0, cf := none, of := none, sf := none, zf := none,
          rd := [⟨0, 3 * width w⟩, ⟨0, 2 * width w⟩], wr := [⟨4096, 0⟩, ⟨0, 3 * width w⟩]}
   lo := 0}

theorem pre_witness (w : Bool) : Pre w (witness w) := by
  refine ⟨rfl, rfl, by cases w <;> decide, ?_, ?_, ?_⟩
  all_goals apply Region.Disjoint.symm; apply Offset.disjoint_of_le <;> cases w <;> decide

theorem correct (w : Bool) (f : Field) (hc : ok w f)
    (ct : ConstantTime I (fun _ => True) (Agree [] publicRegs) (program w f)) :
    (∀ s, Pre w s → ∃ t u, Exec I (program w f) s t u ∧ Post w f s u) ∧
    ConstantTime I (Pre w) pub (program w f) ∧ ∃ s, Pre w s := by
  refine ⟨fun _ hs => execute hc hs, ?_, witness w, pre_witness w⟩
  · intro s t _ _ _ _ _ _ hp he hf
    refine ct s t _ _ _ _ trivial trivial (.of_agreeV ⟨?_, fun h => absurd h (by decide), fun h => absurd h (by decide), by simp⟩ rfl) he hf
    intro r hr
    cases r <;> first | exact hp.1 | exact hp.2.1 | exact hp.2.2.1 | exact hp.2.2.2 | contradiction

theorem p256_correct :
    (∀ s, Pre false s → ∃ t u, Exec I (block256 p256) s t u ∧ Post false p256 s u) ∧
    ConstantTime I (Pre false) pub (block256 p256) ∧ ∃ s, Pre false s :=
  correct _ _ checked256 p256_ct

theorem p256_alt_correct :
    (∀ s, Pre false s → ∃ t u, Exec I (block256 p256Alt) s t u ∧ Post false p256Alt s u) ∧
    ConstantTime I (Pre false) pub (block256 p256Alt) ∧ ∃ s, Pre false s :=
  correct _ _ checked256Alt p256_alt_ct

theorem p384_correct :
    (∀ s, Pre true s → ∃ t u, Exec I (block384 p384) s t u ∧ Post true p384 s u) ∧
    ConstantTime I (Pre true) pub (block384 p384) ∧ ∃ s, Pre true s :=
  correct _ _ checked384 p384_ct

theorem p384_alt_correct :
    (∀ s, Pre true s → ∃ t u, Exec I (block384 p384Alt) s t u ∧ Post true p384Alt s u) ∧
    ConstantTime I (Pre true) pub (block384 p384Alt) ∧ ∃ s, Pre true s :=
  correct _ _ checked384Alt p384_alt_ct

end rind.x86_64.mixAdd
