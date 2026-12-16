module
public import ArmPilot.Branch
public import VerifiedGarbage.TCB.AArch64.Print

@[expose] public section
namespace ArmPilot
open VG.AArch64
open Rind.AArch64 (layout layoutBlock layoutInstr layoutRounds layoutPairs nopWord pairPadding blockPadding pad16)
local notation "Prog" => VG.Prog Rind.AArch64.isa

/-- The entire machine is unchanged except for the selected PC. -/
def BranchAt (c : Rind.AArch64.Cond) (off : Int) (w : BitVec 32) : Prop :=
  ∀ s a taken, Related s.vg a → Rind.AArch64.isa.eval c s = some taken →
    step execute w a = some (target a off taken)

def JumpAt (off : Int) (w : BitVec 32) : Prop :=
  ∀ a, step execute w a = some (target a off true)

/-- Every successful instruction emission appends words. In particular a
later alignment or symbol relocation cannot replace an earlier NOP. -/
private theorem block_prefix (o : Nat) (is : List Rind.AArch64.Instr) {ws rs out}
    (h : is.foldlM (layoutInstr o) (ws, rs) = some out) : ws <+: out.1 := by
  induction is generalizing ws rs with
  | nil =>
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst out
    exact List.prefix_refl _
  | cons i is ih =>
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨ws', rs'⟩, hw, tail⟩ := h
    refine List.IsPrefix.trans ?_ (ih tail)
    simp only [layoutInstr] at hw
    split at hw
    · simp only [Rind.AArch64.address, Option.some.injEq, Prod.mk.injEq] at hw
      exact ⟨_, hw.1⟩
    · simp only [Rind.AArch64.address, Option.some.injEq, Prod.mk.injEq] at hw
      exact ⟨_, hw.1⟩
    · split at hw
      · exact ⟨_, congrArg Prod.fst (Option.some.inj hw)⟩
      · contradiction
    · obtain ⟨w, _, eq⟩ := Option.map_eq_some_iff.mp hw
      exact ⟨w, congrArg Prod.fst eq⟩

theorem block_padding (t : Prog) (start : Nat) {ws rs}
    (h : layout t start = some (ws, rs)) :
    List.replicate (blockPadding t start) nopWord <+: ws := by
  unfold blockPadding
  split
  · rw [layout, layoutBlock, List.foldlM_cons] at h
    exact block_prefix start _ (ws := List.replicate (pad16 start) nopWord)
      (rs := []) (out := (ws, rs)) h
  · exact List.nil_prefix

theorem pair_padding (t : Prog) (start : Nat) {ws rs}
    (h : layout t start = some (ws, rs)) :
    List.replicate (pairPadding t start) nopWord <+: ws := by
  unfold pairPadding
  split
  · exact List.nil_prefix
  · rw [layout] at h
    simp only [layout, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨w, r⟩, hw, ⟨w', r'⟩, _, hout⟩ := h
    have e : some (List.replicate (pad16 start) nopWord, ([] : List Rind.AArch64.Reloc)) =
        some (w, r) := hw
    cases Option.some.inj e
    exact ⟨w', congrArg Prod.fst (Option.some.inj hout)⟩
    · intros; apply_assumption; assumption
    · intro _ _ _ eq; cases eq
  · exact List.nil_prefix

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
  rw [layout, bodyOk, Option.bind_eq_bind, Option.bind_some]
  dsimp only
  rw [enc, Option.bind_eq_bind, Option.bind_some]
  rfl

-- Compose successful emissions directly. Rewriting the whole nested bind
-- at each step forces the kernel to reduce the relocation comparison.
private theorem bind_ok {α β : Type} {x : Option α} {y : α} {k : α → Option β} {z : β}
    (hx : x = some y) (hk : k y = some z) : x.bind k = some z := by
  rw [hx]
  exact hk

/-- The odd-block prologue and the even path share the same pair loop.
The first branch skips its alignment padding, the second the entire loop. -/
theorem pairs_layout (pairs odd rest : Prog) (o : Nat) {wo ro wp rp}
    (ne : pairs ≠ .block [])
    (plain : ∀ body, pairs = .ite (.flags .eq) (.block []) (.loop body (.flags .ne)) → False)
    (ho : layout odd (o+1) = some (wo, ro))
    (hp : layout pairs (o+wo.length+2) = some (wp, rp))
    (hr : layout rest (o+wo.length+2) = some (wp, rp))
    (reach : wo.length + 2 + pairPadding pairs (o+wo.length+2) < 2^18 ∧ wp.length + 1 < 2^18) :
    ∃ b d : BitVec 32, layout (.ite (.flags .eq) pairs
        (.seq odd (.ite (.flags .ls) (.block []) rest))) o =
        some (b.toNat :: wo ++ d.toNat :: wp, ro ++ rp) ∧
      BranchAt (.flags .eq) (wo.length + 2 + pairPadding pairs (o+wo.length+2) : Nat) b ∧
      BranchAt (.flags .ls) (wp.length + 1 : Nat) d ∧
      List.replicate (pairPadding pairs (o+wo.length+2)) nopWord <+: wp := by
  obtain ⟨b, hb, rb⟩ := branch (.flags .eq) (wo.length + 2 + pairPadding pairs (o+wo.length+2) : Nat) (by omega)
  obtain ⟨d, hd, rd⟩ := branch (.flags .ls) (wp.length + 1 : Nat) (by omega)
  refine ⟨b, d, ?_, rb, rd, pair_padding _ _ hp⟩
  rw [layout]
  unfold layoutPairs
  refine bind_ok ho ?_
  refine bind_ok hp ?_
  refine bind_ok hr ?_
  have same : (guard ((wp, rp) == (wp, rp)) : Option Unit) = some () := by
    rw [beq_self_eq_true]
    rfl
  exact bind_ok same (bind_ok hb (bind_ok hd rfl))
  all_goals first | exact ne | exact plain

theorem ite_layout (t e : Prog) (o : Nat) (c : Rind.AArch64.Cond) {wt rt we re}
    (ne : t ≠ .block [])
    (plain : ∀ body, t = .ite (.flags .eq) (.block []) (.loop body (.flags .ne)) → False)
    (ordinary : ∀ odd rest, c = .flags .eq → e = .seq odd (.ite (.flags .ls) (.block []) rest) → False)
    (he : layout e (o+1) = some (we, re))
    (ht : layout t (o+we.length+2) = some (wt, rt))
    (reach : we.length + 2 + blockPadding t (o+we.length+2) < 2^18 ∧ wt.length + 1 < 2^25) :
    ∃ b j : BitVec 32, layout (.ite c t e) o = some (b.toNat :: we ++ j.toNat :: wt, re ++ rt) ∧
      BranchAt c (we.length + 2 + blockPadding t (o+we.length+2) : Nat) b ∧ JumpAt (wt.length + 1) j ∧
      List.replicate (blockPadding t (o+we.length+2)) nopWord <+: wt := by
  obtain ⟨b, hb, rb⟩ := branch c (we.length + 2 + blockPadding t (o+we.length+2) : Nat) (by omega)
  obtain ⟨j, hj, rj⟩ := jump (wt.length + 1) (by omega)
  refine ⟨b, j, ?_, rb, rj, block_padding _ _ ht⟩
  rw [layout]
  exact bind_ok he (bind_ok ht (bind_ok hb (bind_ok hj rfl)))
  all_goals first | exact ne | exact plain | exact ordinary

/-- The branch on `c` lands on the loop's B.NE, whose first NE test is the
model's EQ test inverted. The B skips the loop, whose B.NE returns to `body`. -/
theorem entry_layout (body e : Prog) (o : Nat) (c : Rind.AArch64.Cond) {wb rb we re}
    (he : layout e (o+1) = some (we, re))
    (hb : layout body (o+we.length+2) = some (wb, rb))
    (reach : we.length + 2 + wb.length < 2^18) :
    ∃ b j k : BitVec 32,
      layout (.ite c (.ite (.flags .eq) (.block []) (.loop body (.flags .ne))) e) o =
        some (b.toNat :: we ++ j.toNat :: wb ++ [k.toNat], re ++ rb) ∧
      BranchAt c (we.length + 2 + wb.length : Nat) b ∧ JumpAt (wb.length + 2) j ∧
      BranchAt (.flags .ne) (-wb.length : Int) k := by
  obtain ⟨b, hb', rb'⟩ := branch c (we.length + 2 + wb.length : Nat) (by omega)
  obtain ⟨j, hj, rj⟩ := jump (wb.length + 2) (by omega)
  obtain ⟨k, hk, rk⟩ := branch (.flags .ne) (-wb.length : Int) (by omega)
  refine ⟨b, j, k, ?_, rb', rj, rk⟩
  rw [layout]
  exact bind_ok he (bind_ok hb (bind_ok hb' (bind_ok hj (bind_ok hk rfl))))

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
  · rw [layout]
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

/-- The initial B jumps over NOPs and the body to the shared entry.
The back edge goes to the first body instruction, after the NOPs. -/
theorem rounds_layout (entry body : List Rind.AArch64.Instr) (c : Rind.AArch64.Cond)
    (o : Nat) {wb rb we re} :
    let pad := pad16 (o + 1)
    let start := o + 1 + pad
    layoutBlock body start = some (wb, rb) →
    layoutBlock entry (start + wb.length) = some (we, re) →
    wb.length + we.length ≤ 2^18 →
    ∃ j b : BitVec 32,
      layout (.seq (.block entry) (.ite c (.loop (.seq (.block body) (.block entry)) c)
        (.block []))) o =
        some (j.toNat :: List.replicate pad nopWord ++ wb ++ we ++ [b.toNat], rb ++ re) ∧
      JumpAt (1 + pad + wb.length) j ∧ BranchAt c (-((wb.length + we.length) : Int)) b := by
  intro pad start bodyOk entryOk reach
  have small : pad < 4 := Nat.mod_lt _ (by decide)
  obtain ⟨j, hj, rj⟩ := jump (1 + pad + wb.length) (by omega)
  obtain ⟨b, hb, rb'⟩ := branch c (-((wb.length + we.length) : Int)) (by omega)
  refine ⟨j, b, ?_, rj, rb'⟩
  rw [layout, layoutRounds]
  have same : (guard (entry == entry && c == c) : Option Unit) = some () := by
    rw [beq_self_eq_true, beq_self_eq_true]
    rfl
  refine bind_ok same ?_
  refine bind_ok bodyOk ?_
  refine bind_ok entryOk ?_
  exact bind_ok hj (bind_ok hb rfl)

open Rind.AArch64 (functionBody scheduleArm Reloc)

/-- A key-size arm occupies exactly the words up to the next aligned
label. The encoder resolves its forward CBZ once the common exit is known. -/
def ArmAt (arm : Prog) (o next exit : Nat) (ws : List Nat) (rs : List Reloc) : Prop :=
  next = o + ws.length ∧ next % 4 = 0 ∧
    ∃ emit, scheduleArm arm o = some (next, rs, emit) ∧ emit exit = some ws

/-- Each schedule tests for exit with CBZ where the model tests for more
rounds with CBNZ. The unconditional jump repeats the same encoded head. -/
theorem arm_layout (init head tail again : Prog) (r : Reg) (o exit : Nat)
    {wi ri wh rh} {wt : List Nat} {rt : List Reloc}
    (hi : layout init o = some (wi, ri))
    (hh : layout head (o + wi.length) = some (wh, rh))
    (ha : layout again (o + wi.length) = some (wh, rh)) :
    let test := o + wi.length + wh.length
    let stop := test + wt.length + 2
    let pad := pad16 stop
    let off := (exit : Int) - test
    let back := -((wh.length + wt.length + 1 : Nat) : Int)
    layout tail (test + 1) = some (wt, rt) →
    -2^18 ≤ off ∧ off < 2^18 → -2^25 ≤ back →
    ∃ b j : BitVec 32,
      ArmAt (.seq init (.seq head (.ite (.vg (.nonzero .x r))
        (.loop (.seq tail again) (.vg (.nonzero .x r))) (.block [])))) o (stop + pad) exit
        (wi ++ wh ++ b.toNat :: wt ++ j.toNat :: List.replicate pad nopWord) (ri ++ rh ++ rt) ∧
      JumpAt back j ∧ BranchAt (.vg (.zero .x r)) off b ∧
      ∀ s a taken, Related s.vg a → Rind.AArch64.isa.eval (.vg (.nonzero .x r)) s = some taken →
        step execute b a = some (target a off (!taken)) := by
  intro test stop pad off back ht reach near
  obtain ⟨b, hb, rb⟩ := branch (.vg (.zero .x r)) off reach
  obtain ⟨j, hj, rj⟩ := jump back (by omega)
  refine ⟨b, j, ⟨?_, ?_, ?_⟩, rj, rb, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_replicate]
    omega
  · unfold pad pad16
    omega
  · have same : (guard ((wh, rh) == (wh, rh)) : Option Unit) = some () := by
      rw [beq_self_eq_true]
      rfl
    have reg : (guard (r == r) : Option Unit) = some () := by
      rw [beq_self_eq_true]
      rfl
    refine ⟨fun dst => do
      let out ← Rind.AArch64.branchWord (.vg (.zero .x r)) ((dst : Int) - test)
      return wi ++ wh ++ out :: wt ++ j.toNat :: List.replicate pad nopWord, ?_, ?_⟩
    · unfold scheduleArm
      refine bind_ok reg ?_
      refine bind_ok hi ?_
      refine bind_ok hh ?_
      refine bind_ok ha ?_
      refine bind_ok same ?_
      refine bind_ok ht ?_
      exact bind_ok hj rfl
    · exact bind_ok hb rfl
  · intro s a taken related ok
    apply rb s a _ related
    change some (s.vg.read .x r != 0) = some taken at ok
    change some (s.vg.read .x r == 0) = some (!taken)
    rw [← Option.some.inj ok, bne, Bool.not_not]

/-- HI selects the large key, EQ the medium key. All three arms target
the first word of the same final transform. -/
theorem schedule_layout (init small medium large last : Prog)
    {wi ri ws rs wm rm wl rl wf rf m l exit}
    (hi : layout init 0 = some (wi, ri))
    (hs : ArmAt small (wi.length + 2) m exit ws rs)
    (hm : ArmAt medium m l exit wm rm)
    (hl : ArmAt large l exit exit wl rl)
    (hf : layout last exit = some (wf, rf))
    (reach : l < wi.length + 2^18) :
    ∃ b d : BitVec 32,
      functionBody (.seq init (.seq (.ite (.flags .hi) large (.ite (.flags .eq) medium small)) last)) =
        some (wi ++ [b.toNat, d.toNat] ++ ws ++ wm ++ wl ++ wf, ri ++ rs ++ rm ++ rl ++ rf) ∧
      BranchAt (.flags .hi) ((l : Int) - wi.length) b ∧
      BranchAt (.flags .eq) ((m : Int) - wi.length - 1) d := by
  obtain ⟨sm, _, fs, hfs, es⟩ := hs
  obtain ⟨ml, _, fm, hfm, em⟩ := hm
  obtain ⟨_, _, fl, hfl, el⟩ := hl
  obtain ⟨b, hb, rb⟩ := branch (.flags .hi) ((l : Int) - wi.length) (by omega)
  obtain ⟨d, hd, rd⟩ := branch (.flags .eq) ((m : Int) - wi.length - 1) (by omega)
  refine ⟨b, d, ?_, rb, rd⟩
  rw [functionBody]
  refine bind_ok hi ?_
  refine bind_ok hfs ?_
  refine bind_ok hfm ?_
  refine bind_ok hfl ?_
  refine bind_ok hb ?_
  refine bind_ok hd ?_
  refine bind_ok hf ?_
  exact bind_ok es (bind_ok em (bind_ok el rfl))

/-- Empty CBC input jumps to the encryption RET. The direction test
skips that RET and its padding. Encryption jumps to its aligned loop. -/
theorem cbc_layout (init enc dec : Prog) (r d : Reg) {wi ri} {we wd : List Nat} {re rd : List Reloc}
    (hi : layout init 3 = some (wi, ri)) :
    let pad := pad16 (4 + wi.length)
    let start := 4 + wi.length + pad
    let abort := start + we.length
    let skip := pad16 (abort + 1)
    let decrypt := abort + 1 + skip
    layout enc start = some (we, re) → layout dec decrypt = some (wd, rd) →
    abort < 2^18 → decrypt < 2^18 + 2 →
    ∃ (b e j : BitVec 32) (cmp : Nat),
      Rind.AArch64.Instr.encode (.cmpImmW d 0) = some [cmp] ∧
      functionBody (.ite (.vg (.zero .x r)) (.block []) (.seq (.block [.cmpImmW d 0])
        (.ite (.flags .eq) dec (.seq init enc)))) =
        some (b.toNat :: [cmp] ++ [e.toNat] ++ wi ++ j.toNat :: List.replicate pad nopWord ++ we ++
          retWord :: List.replicate skip nopWord ++ wd, ri ++ re ++ rd) ∧
      BranchAt (.vg (.zero .x r)) abort b ∧ BranchAt (.flags .eq) ((decrypt : Int) - 2) e ∧
      JumpAt (pad + 1) j := by
  intro pad start abort skip decrypt he hd reach near
  have small : pad < 4 := Nat.mod_lt _ (by decide)
  obtain ⟨b, hb, rb⟩ := branch (.vg (.zero .x r)) abort (by omega)
  obtain ⟨e, heq, req⟩ := branch (.flags .eq) ((abort : Int) + 1 + skip - 2) (by omega)
  obtain ⟨j, hj, rj⟩ := jump (pad + 1) (by omega)
  refine ⟨b, e, j, _, rfl, ?_, rb, ?_, rj⟩
  · rw [functionBody]
    refine bind_ok (show Rind.AArch64.Instr.encode (.cmpImmW d 0) = some [_] from rfl) ?_
    refine bind_ok hi ?_
    refine bind_ok hj ?_
    refine bind_ok he ?_
    refine bind_ok hb ?_
    refine bind_ok heq ?_
    exact bind_ok hd rfl
  · rw [show (decrypt : Int) = (abort : Int) + 1 + skip by omega]
    exact req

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
  rw [VG.Printer.lower.eq_6, hb]
  dsimp only
  rw [printed]

/-- An empty then-arm skips the else-arm with one branch. -/
theorem vg_skip (c : Cond) (e : VG.Prog isa) (n : Nat) {le ke ne}
    (he : printer.lower e (n+1) = (le, ke, ne)) :
    printer.lower (.ite c (.block []) e) n =
      ([edge c (labelNum n ++ "f")] ++ le ++ [.text (labelNum n ++ ":")], ke, ne) := by
  rw [VG.Printer.lower.eq_4, he]
  dsimp only
  rw [printed]

theorem vg_ite (c : Cond) (t e : VG.Prog isa) (n : Nat) {le ke ne lt kt nt}
    (hot : ∀ body, t ≠ .seq (.seq (.block []) (.block [])) body) (nonempty : t ≠ .block [])
    (he : printer.lower e (n+2) = (le, ke, ne)) (ht : printer.lower t ne = (lt, kt, nt)) :
    printer.lower (.ite c t e) n =
      ([edge c (labelNum n ++ "f")] ++ le ++
        [.text ("b " ++ (labelNum (n+1) ++ "f")), .text (labelNum n ++ ":")] ++ lt ++
        [.text (labelNum (n+1) ++ ":")], ke ++ kt, nt) := by
  rw [VG.Printer.lower.eq_5 _ _ _ _ _ hot nonempty, he]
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
