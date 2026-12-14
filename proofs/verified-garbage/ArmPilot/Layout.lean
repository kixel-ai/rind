module
public import ArmPilot.Branch
public import VerifiedGarbage.TCB.AArch64.Print

@[expose] public section
namespace ArmPilot
open VG.AArch64
open Rind.AArch64 (layout)
local notation "Prog" => VG.Prog Rind.AArch64.isa

/-- The entire machine is unchanged except for the selected PC. -/
def BranchAt (c : Rind.AArch64.Cond) (off : Int) (w : BitVec 32) : Prop :=
  ∀ s a taken, Related s.vg a → Rind.AArch64.isa.eval c s = some taken →
    step execute w a = some (target a off taken)

def JumpAt (off : Int) (w : BitVec 32) : Prop :=
  ∀ a, step execute w a = some (target a off true)

theorem loop_layout (body : Prog) (o : Nat) (c : Rind.AArch64.Cond) {ws rs}
    (bodyOk : layout body o = some (ws, rs)) (reach : ws.length ≤ 2^18) :
    ∃ w : BitVec 32, layout (.loop body c) o = some (ws ++ [w.toNat], rs) ∧
      BranchAt c (-ws.length : Int) w := by
  obtain ⟨w, enc, run⟩ := branch c (-ws.length : Int) (by omega)
  exact ⟨w, by simp [layout, bodyOk, enc], run⟩

theorem skip_layout (e : Prog) (o : Nat) (c : Rind.AArch64.Cond) {ws rs}
    (bodyOk : layout e (o+1) = some (ws, rs)) (reach : ws.length + 1 < 2^18) :
    ∃ w : BitVec 32, layout (.ite c (.block []) e) o = some (w.toNat :: ws, rs) ∧
      BranchAt c (ws.length + 1 : Nat) w := by
  obtain ⟨w, enc, run⟩ := branch c (ws.length + 1 : Nat) (by omega)
  refine ⟨w, ?_, run⟩
  rw [Rind.AArch64.layout.eq_6, bodyOk, Option.bind_eq_bind, Option.bind_some]
  dsimp only
  rw [enc, Option.bind_eq_bind, Option.bind_some]
  rfl

/-- The odd-block prologue and the even path share the same pair loop.
The first branch skips its alignment padding, the second the entire loop. -/
theorem pairs_layout (pairs odd rest : Prog) (o : Nat) {wo ro wp rp}
    (ne : pairs ≠ .block []) (ho : layout odd (o+1) = some (wo, ro))
    (hp : layout pairs (o+wo.length+2) = some (wp, rp))
    (hr : layout rest (o+wo.length+2) = some (wp, rp))
    (pad : Nat) (aligned : Rind.AArch64.pairPadding pairs (o+wo.length+2) = pad)
    (reach : wo.length + 2 + pad < 2^18 ∧ wp.length + 1 < 2^18) :
    ∃ b d : BitVec 32, layout (.ite (.flags .eq) pairs
        (.seq odd (.ite (.flags .ls) (.block []) rest))) o =
        some (b.toNat :: wo ++ d.toNat :: wp, ro ++ rp) ∧
      BranchAt (.flags .eq) (wo.length + 2 + pad : Nat) b ∧
      BranchAt (.flags .ls) (wp.length + 1 : Nat) d := by
  obtain ⟨b, hb, rb⟩ := branch (.flags .eq) (wo.length + 2 + pad : Nat) (by omega)
  obtain ⟨d, hd, rd⟩ := branch (.flags .ls) (wp.length + 1 : Nat) (by omega)
  refine ⟨b, d, ?_, rb, rd⟩
  rw [Rind.AArch64.layout.eq_7 o pairs odd rest ne, ho, Option.bind_eq_bind, Option.bind_some]
  dsimp only
  rw [hp, Option.bind_some, hr, Option.bind_some]
  simp only [beq_self_eq_true, guard, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  rw [aligned, hb, Option.bind_some, hd, Option.bind_some]

theorem ite_layout (t e : Prog) (o : Nat) (c : Rind.AArch64.Cond) {wt rt we re}
    (ne : t ≠ .block [])
    (ordinary : ∀ odd rest, c = .flags .eq → e = .seq odd (.ite (.flags .ls) (.block []) rest) → False)
    (he : layout e (o+1) = some (we, re))
    (ht : layout t (o+we.length+2) = some (wt, rt))
    (pad : Nat) (aligned : Rind.AArch64.blockPadding t (o+we.length+2) = pad)
    (reach : we.length + 2 + pad < 2^18 ∧ wt.length + 1 < 2^25) :
    ∃ b j : BitVec 32, layout (.ite c t e) o = some (b.toNat :: we ++ j.toNat :: wt, re ++ rt) ∧
      BranchAt c (we.length + 2 + pad : Nat) b ∧ JumpAt (wt.length + 1) j := by
  obtain ⟨b, hb, rb⟩ := branch c (we.length + 2 + pad : Nat) (by omega)
  obtain ⟨j, hj, rj⟩ := jump (wt.length + 1) (by omega)
  refine ⟨b, j, ?_, rb, rj⟩
  rw [Rind.AArch64.layout.eq_8 o c t e ne ordinary, he, Option.bind_eq_bind, Option.bind_some]
  dsimp only
  rw [ht, Option.bind_eq_bind, Option.bind_some]
  dsimp only
  rw [aligned, hb, Option.bind_some, hj, Option.bind_some]
  rfl

/-- The fixed jump returns to CMP. The initial EQ observation is unchanged.
Each later NE observation determines the opposite outcome at the same EQ. -/
theorem shared_layout (body : Prog) (o : Nat) (r : Reg) {ws rs}
    (bodyOk : layout body (o+2) = some (ws, rs)) (reach : ws.length + 2 < 2^18) :
    ∃ b j : BitVec 32, ∃ cmp,
      Rind.AArch64.Instr.encode (.cmpImm r 0) = some [cmp] ∧
      layout (.seq (.block [.cmpImm r 0]) (.ite (.flags .eq) (.block [])
        (.loop (.seq body (.block [.cmpImm r 0])) (.flags .ne)))) o =
          some ([cmp, b.toNat] ++ ws ++ [j.toNat], rs) ∧
      JumpAt (-((ws.length + 2 : Nat) : Int)) j ∧
      BranchAt (.flags .eq) (ws.length + 2 : Nat) b ∧
      ∀ s a taken, Related s.vg a → Rind.AArch64.isa.eval (.flags .ne) s = some taken →
        step execute b a = some (target a (ws.length + 2 : Nat) (!taken)) := by
  obtain ⟨b, hb, rb⟩ := branch (.flags .eq) (ws.length + 2 : Nat) (by omega)
  obtain ⟨j, hj, rj⟩ := jump (-((ws.length + 2 : Nat) : Int)) (by omega)
  refine ⟨b, j, _, rfl, ?_, rj, rb, ?_⟩
  · rw [Rind.AArch64.layout.eq_4]
    simp only [beq_self_eq_true, guard, Rind.AArch64.Instr.encode,
      Enc.addSubImm, show 0 < 4096 by decide, ↓reduceIte, Option.map_some,
      Option.pure_def, Option.bind_eq_bind, Option.bind_some]
    rw [bodyOk, Option.bind_some]
    dsimp only
    rw [hb, Option.bind_some, hj, Option.bind_some]
    rfl
  · intro s a taken related ok
    apply rb s a _ related
    change some (!s.vg.zf) = some taken at ok
    rw [← Option.some.inj ok, Bool.not_not]
    rfl

/-- Print each VG edge with the polarity, width and register that branchWord
encodes. Labels denote word positions supplied by the assembler. -/
def edge (c : Cond) (l : String) : VG.Line :=
  match c with
  | .zero sz r => .text s!"cbz {r.name sz}, {l}"
  | .nonzero sz r => .text s!"cbnz {r.name sz}, {l}"

private theorem printed (c : Cond) (l : String) : printer.branch c l = [edge c l] := by
  cases c <;> rfl

open VG (labelNum)

theorem vg_loop (c : Cond) (body : VG.Prog isa) (n : Nat) {lb kb nb}
    (hb : printer.lower body (n+1) = (lb, kb, nb)) :
    printer.lower (.loop body c) n =
      ([.text (labelNum n ++ ":")] ++ lb ++ [edge c (labelNum n ++ "b")], kb, nb) := by
  rw [VG.Printer.lower.eq_5, hb]
  dsimp only
  rw [printed]

theorem vg_ite (c : Cond) (t e : VG.Prog isa) (n : Nat) {le ke ne lt kt nt}
    (hot : ∀ body, t ≠ .seq (.seq (.block []) (.block [])) body)
    (he : printer.lower e (n+2) = (le, ke, ne)) (ht : printer.lower t ne = (lt, kt, nt)) :
    printer.lower (.ite c t e) n =
      ([edge c (labelNum n ++ "f")] ++ le ++
        [.text ("b " ++ (labelNum (n+1) ++ "f")), .text (labelNum n ++ ":")] ++ lt ++
        [.text (labelNum (n+1) ++ ":")], ke ++ kt, nt) := by
  rw [VG.Printer.lower.eq_4 _ _ _ _ _ hot, he]
  dsimp only
  rw [ht, printed]
  rfl

/-- Cold arms live in a separate list, including nested cold arms. The
unconditional branch returns to the label following the hot else-arm. -/
theorem vg_cold (c : Cond) (t e : VG.Prog isa) (n : Nat) {le ke ne lt kt nt}
    (he : printer.lower e (n+2) = (le, ke, ne)) (ht : printer.lower t ne = (lt, kt, nt)) :
    printer.lower (.iteCold c t e) n =
      ([edge c (labelNum n ++ "f")] ++ le ++ [.text (labelNum (n+1) ++ ":")],
        ke ++ [.text (labelNum n ++ ":")] ++ lt ++
          [.text ("b " ++ (labelNum (n+1) ++ "b"))] ++ kt, nt) := by
  rw [VG.Code.iteCold, VG.Printer.lower.eq_3, he]
  dsimp only
  rw [ht, printed]
  rfl

theorem cold_layout (body : VG.Prog isa) {hot cold next}
    (h : printer.lower body 0 = (hot, cold, next)) :
    printer.function body = hot ++ printer.ret ++ cold := by
  rw [VG.Printer.function, h]

/-- Word positions are relative to the same arbitrary base PC. This also
accounts for a backwards edge or wrapping the 64-bit address space. -/
theorem resolved (a : Machine) (base : BitVec 64) (src dst : Int) (taken : Bool)
    (pc : a.pc = base + BitVec.ofInt 64 (4 * src)) :
    (target a (dst-src) taken).pc =
      if taken then base + BitVec.ofInt 64 (4 * dst) else a.pc + 4 := by
  cases taken
  · rfl
  · simp only [target, ite_true, pc, BitVec.add_assoc, ← BitVec.ofInt_add]
    rw [show 4 * src + 4 * (dst - src) = 4 * dst by omega]

/-- Whichever label the assembler resolves, its signed offset must be
from the branch itself. No extra fall-through correction is needed. -/
theorem vg_branch (c : Cond) (src dst : Int) (h : -2^18 ≤ dst-src ∧ dst-src < 2^18) :
    ∃ w : BitVec 32, Rind.AArch64.branchWord (.vg c) (dst-src) = some w.toNat ∧
      ∀ s a taken, Related s a → eval c s = some taken →
        step execute w a = some (target a (dst-src) taken) := by
  obtain ⟨w, enc, run⟩ := branch (.vg c) (dst-src) h
  exact ⟨w, enc, fun s a taken rel ok => run ⟨s, a.x 29⟩ a taken rel ok⟩

end ArmPilot
