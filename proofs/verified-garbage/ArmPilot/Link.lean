module
public import ArmPilot.Layout
public import ArmPilot.Scope
import Std.Tactic.BVDecide

@[expose] public section
namespace ArmPilot
open VG.AArch64
open Rind.AArch64 (nopWord layout)

/-- Function and fall-through padding consists of individual HINT #0 words. -/
theorem nop (a : Machine) :
    nopWord = (0xd503201f#32).toNat ∧ step execute 0xd503201f a = some { a with pc := a.pc + 4 } :=
  ⟨rfl, rfl⟩

def padding (o k : Nat) : Nat :=
  let w := 2^(k-2)
  (w - o % w) % w

theorem align_layout (o k : Nat) (hk : 4 ≤ k ∧ k ≤ 6) :
    layout (.block [.vg (.align k)]) o = some (List.replicate (padding o k) nopWord, []) ∧
    (4 * (o + padding o k)) % 2^k = 0 ∧ padding o k < 2^(k-2) ∧
    printer.instr (.align k) = [.text s!".p2align {k}"] := by
  have ks : k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases ks with rfl | rfl | rfl <;>
    refine ⟨rfl, ?_, ?_, rfl⟩ <;> simp [padding] <;> omega

/-- For every prefix of a padding run the related model state and trace
are unchanged, even when the required padding is empty. -/
theorem pad (s : State) (a : Machine) (h : Related s a) (n : Nat) :
    ∃ b, (List.replicate n nopWord).foldlM (fun a w => step execute (.ofNat 32 w) a) a = some b ∧
      VGEffects s a b [] (a.pc + BitVec.ofNat 64 (n * 4)) := by
  induction n generalizing a with
  | zero =>
    exact ⟨a, rfl, h, ⟨rfl, rfl, by simp, by simp⟩, rfl⟩
  | succ n ih =>
    obtain ⟨b, steps, r⟩ := ih { a with pc := a.pc + 4 } ⟨h.gpr, h.sp, h.nzcv, h.dit, h.low, h.mem⟩
    refine ⟨b, ?_, r.toRelated, ⟨r.x18, r.vl, ?_, r.trace⟩, r.x29⟩
    · rw [List.replicate_succ, List.foldlM_cons]
      exact steps
    · rw [r.pc, Nat.succ_mul, Nat.add_comm (n * 4), BitVec.ofNat_add]
      simp only [BitVec.add_assoc]
      rfl

/-- VG and RindIsa both model alignment as one silent step. The number
of instructions implementing it depends on the preceding word count. -/
theorem alignment (s : Rind.AArch64.State) (a : Machine) (h : RindRelated s a)
    (o k : Nat) (hk : 4 ≤ k ∧ k ≤ 6) :
    let i := Instr.align k
    let ws := List.replicate (padding o k) nopWord
    layout (.block [.vg i]) o = some (ws, []) ∧
    exec i s.vg = some s.vg ∧ Rind.AArch64.exec (.vg i) s = some s ∧
    ∃ b, ws.foldlM (fun a w => step execute (.ofNat 32 w) a) a = some b ∧
      VGEffects s.vg a b (addrs i s.vg) (a.pc + BitVec.ofNat 64 (ws.length * 4)) ∧ RindRelated s b := by
  obtain ⟨b, steps, r⟩ := pad s.vg a h.toRelated (padding o k)
  refine ⟨(align_layout o k hk).1, rfl, rfl, b, steps, ?_, r.toRelated, r.x29.trans h.fp⟩
  rw [List.length_replicate]
  exact r

theorem ret_layout (c : VG.Prog Rind.AArch64.isa) {ws rs} (h : layout c 0 = some (ws, rs)) :
    Rind.AArch64.function c = some (ws ++ [retWord], rs) ∧
    printer.ret = [.text "// ret", .text (instLine retWord)] ∧
    ∃ w : BitVec 32, retWord = w.toNat ∧ ∀ a, step execute w a = some { a with pc := a.x 30 } :=
  ⟨by simp [Rind.AArch64.function, h], rfl, 0xd65f03c0, rfl, fun _ => rfl⟩

theorem returns (entry s t : State) (a : Machine) (h : Related s a) (ok : ret entry s = some t) :
    ∃ b, step execute (.ofNat 32 retWord) a = some b ∧ VGEffects t a b [] (entry.gpr .x30) := by
  simp only [ret, Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨lr, rfl⟩ := ok
  exact ⟨{ a with pc := a.x 30 }, rfl, ⟨h.gpr, h.sp, h.nzcv, h.dit, h.low, h.mem⟩, ⟨rfl, rfl, (h.gpr .x30).trans lr, by simp⟩, rfl⟩

def linked (a : Machine) (pc : BitVec 64) := { a.writeX 30 (a.pc + 4) with pc }

theorem direct (off : Int) (h : -2^25 ≤ off ∧ off < 2^25) :
    printer.call = "bl" ∧ ∃ w : BitVec 32, callWord off = some w.toNat ∧
      ∀ a, step execute w a = some (linked a (a.pc + BitVec.ofInt 64 (4 * off))) := by
  have hi : (off % 2^26).toNat < 2^26 := by omega
  have field : BitVec.ofInt 26 off = .ofNat 26 (off % 2^26).toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]
    rfl
  have word : ∃ w : BitVec 32, callWord off = some w.toNat ∧ dispatch w = some (.bl (.ofInt 26 off) 1) := by
    simp only [field, callWord, ite_eq_left h, Option.some.injEq]
    apply pack
    · repeat' first | apply Nat.or_lt_two_pow | omega
    · simp only [BitVec.ofNat_or, widen hi]
      simp [dispatch, ite_eq_iff]
      bv_decide
  obtain ⟨w, hw, dec⟩ := word
  refine ⟨rfl, w, hw, fun a => ?_⟩
  simp [step, dec, Fields.branch]
  simp only [execute, run, decode_b_uncond_aarch64_instrs_branch_unconditional_immediate,
    displacement (n := 26) (by decide) (by decide) off h]
  rfl

theorem indirect (n : Reg) :
    ∃ w : BitVec 32, Instr.encode (.blr n) = some [w.toNat] ∧
      ∀ s a dest, Related s a → icall (.blr n) s = some dest →
        step execute w a = some (linked a dest) := by
  have word : Decodes (.blr n) (.blr 0 (reg n) 0 0 1 0) := by
    have := reg_lt n
    simp only [Decodes, Instr.encode, Option.some.injEq, List.cons.injEq, and_true]
    apply pack
    · repeat' first | apply Nat.or_lt_two_pow | omega
    · simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr]
      simp [dispatch, ite_eq_iff, reg]
      bv_decide
  obtain ⟨w, hw, dec⟩ := word
  refine ⟨w, hw, ?_⟩
  intro s a dest h ok
  simp only [icall, Option.some.injEq] at ok
  subst dest
  simp [step, dec, Fields.branch]
  simp only [execute, run, decode_blr_aarch64_instrs_branch_unconditional_register,
    execute_aarch64_instrs_branch_unconditional_register, reg_nat, X_read, normal, ← h.gpr]
  rfl

/-- AAPCS64 permits x16, x17 and NZCV to change before entry. The
linker supplies the target and any veneer. Assume its data trace is empty. -/
def veneer (a : Machine) (dest ip0 ip1 : BitVec 64) (nzcv : BitVec 4) :=
  { (a.writeX 16 ip0).writeX 17 ip1 with pc := dest, nzcv }

/-- Instantiate the first four VG unknowns with the observed ABI values.
The remaining unknowns are exactly those the callee started with. -/
theorem enter (s : State) (a : Machine) (h : Related s a) (via dest ip0 ip1 : BitVec 64) (bits : BitVec 4) :
    ∃ u t, call { s with unknowns := u } = some t ∧ t.unknowns = s.unknowns ∧
      VGEffects t a (veneer (linked a via) dest ip0 ip1 bits) [] dest := by
  let u : Nat → BitVec 64
    | 0 => a.pc + 4
    | 1 => ip0
    | 2 => ip1
    | 3 => (bits.extractLsb' 0 1 ++ bits.extractLsb' 2 1 ++
        bits.extractLsb' 3 1 ++ bits.extractLsb' 1 1).setWidth 64
    | i+4 => s.unknowns i
  refine ⟨u, _, rfl, rfl, ⟨?_, h.sp, ?_, h.dit, h.low, h.mem⟩, ⟨rfl, rfl, rfl, by simp [veneer, linked, Machine.writeX]⟩, rfl⟩
  · intro r
    have same := h.gpr r
    cases r <;> first | rfl | exact same
  · simp [flags, veneer, u]
    bv_decide

end ArmPilot
