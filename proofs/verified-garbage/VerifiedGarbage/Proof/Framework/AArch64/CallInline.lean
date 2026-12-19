module

public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.Proof.Framework.AArch64.Call
public import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.Framework.AArch64.LaneRestore
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.Merge

/-!
# Calls as inlined code (AArch64)

Code whose generator calls pieces of itself (`.call n piece`) does what the
code with the pieces in place (`Code.inl`) does, but for what a call leaves
unknown: `x16`, `x17`, `x30` and the flags. `Dirty.chk` follows through the
code which of these the inlined run may not have in common with the real one,
and fails on an instruction that reads one; so a run of `c.inl` gives a run of
`c` that leaks the same and ends in the same state but for those registers
(`Exec.of_inl`).

Code that calls keeps the link register in a half of a vector register
that nothing else of it mentions (`linked`, `Impl/AArch64Sh.lean`); the
inlined code has no such instructions. Calls nest to any depth, each level
with a vector register of its own.

The inlined code is compared with the code a proof is about after both are
normalized (`Code.nrm`: sequences right-nested, adjacent blocks joined), so
that a piece may be called from inside a block.

`Verified.of_inl` moves a `Verified` proof of the code to the code with calls,
and `WP.of_inlK` and `RelCT.of_inlK` what is known of a piece of a function.
-/

@[expose] public section

namespace VG.AArch64.Dirty

/-! ## What an instruction reads and writes

Masks: bit `r.ctorIdx` for a register, bit 29 for the flags, bit `32 +
2 v.ctorIdx + l` for the half `l` of a vector register. A half an instruction
writes is also one it reads here. The instructions not covered read `BAD`, which is
dirty wherever the analysis is used. -/

def gb (r : Reg) : Nat := Nat.pow 2 r.ctorIdx
/-- The half `l` of a vector register, and both. -/
def hb (v : VReg) (l : Nat) : Nat := Nat.pow 2 (Nat.add (Nat.add 32 (Nat.mul 2 v.ctorIdx)) l)
def vb (v : VReg) : Nat := Nat.lor (hb v 0) (hb v 1)
/-- The flags. -/
def FL : Nat := 0x20000000
/-- The link register. -/
def X30 : Nat := 0x10000000
/-- What the instructions the analysis does not cover read. -/
def BAD : Nat := 0x40000000
/-- What a call leaves unknown: `x16`, `x17`, `x30` and the flags. -/
def CALL : Nat := 0x30030000

def g1 (a : Reg) : Nat := gb a
def g2 (a b : Reg) : Nat := Nat.lor (gb a) (gb b)
def g3 (a b c : Reg) : Nat := Nat.lor (gb a) (g2 b c)
def v1 (a : VReg) : Nat := vb a
def v2 (a b : VReg) : Nat := Nat.lor (vb a) (vb b)
def v3 (a b c : VReg) : Nat := Nat.lor (vb a) (v2 b c)
def v4 (a b c d : VReg) : Nat := Nat.lor (vb a) (v3 b c d)

/-- What `ins` writes: the half, or (of a narrower lane) the register. -/
def insb : VArr → VReg → Nat → Nat
  | .d2, d, l => hb d l
  | _, d, _ => vb d

/-- The registers of a vector operation. -/
def vuses : VOp → Nat
  | .movi0 d => v1 d
  | .dup _ d n => Nat.lor (vb d) (gb n)
  | .ins a d l n => Nat.lor (insb a d l) (gb n)
  | .mov d n | .dupS d n _ | .dupE _ d n _ | .insE _ d _ n _ | .not d n | .addv _ d n | .uaddlv _ d n
  | .shift _ _ d n _ | .rev _ d n | .aese d n | .aesd d n | .aesmc d n | .aesimc d n | .sha1h d n | .sha1su1 d n
  | .sha256su0 d n | .sha512su0 d n | .sm4e d n | .xarS d n _ => v2 d n
  | .cmeq _ d n m | .cmp _ _ d n m | .bsel _ d n m | .logic _ d n m | .add _ d n m | .sub _ d n m | .ext d n m _
  | .perm _ _ d n m | .tbl d n m | .umull _ d n m | .umlal _ d n m | .umullH _ d n m | .umlalH _ d n m | .mul d n m
  | .mla d n m | .mls d n m | .sqdmulh d n m | .umin d n m | .mulH _ d n m | .mulHE _ d n m _ | .pmull _ d n m
  | .pmull8 _ d n m | .sha1 _ d n m | .sha1su0 d n m | .sha256h d n m | .sha256h2 d n m | .sha256su1 d n m
  | .sha512h d n m | .sha512h2 d n m | .sha512su1 d n m | .sm4ekey d n m | .sm3tt _ d n m _ | .sm3partw1 d n m
  | .sm3partw2 d n m | .rax1 d n m | .xar d n m _ => v3 d n m
  | .sm3ss1 d n m a | .eor3 d n m a | .bcax d n m a => v4 d n m a
  | .tblN .. => BAD

/-- What an instruction reads. -/
def uses : Instr → Nat
  | .add _ _ n m | .sub _ _ n m | .adds _ _ n m | .subs _ _ n m | .tst _ n m | .logic _ _ _ n m
  | .logicRor _ _ _ n m _ | .bicRor _ _ n m _ | .extr _ _ n m _ | .mul _ _ n m | .umulh _ n m | .umull _ n m => g2 n m
  | .adcs _ _ n m | .sbcs _ _ n m | .adc _ _ n m | .sbc _ _ n m | .csel _ _ n m | .cselc _ _ n m _
  | .csneg _ _ n m _ => Nat.lor FL (g2 n m)
  | .ccmp _ n _ _ _ => Nat.lor FL (gb n)
  | .addImm _ _ n _ | .subImm _ _ n _ | .ror _ _ n _ | .lsr _ _ n _ | .lsl _ _ n _ | .clz _ _ n | .rbit _ _ n
  | .rev32 _ n | .rev _ n | .ldr _ _ n _ | .ldrb _ n _ | .ldp _ _ n _ | .ldrTbl _ _ n _ _ _ => g1 n
  | .madd _ _ n m a | .umaddl _ n m a => g3 n m a
  | .movk _ d _ _ => g1 d
  | .str _ t n _ | .strb t n _ => g2 t n
  | .stp t1 t2 n _ => g3 t1 t2 n
  | .strSp t _ => g1 t
  | .vop op => vuses op
  | .ldrq t n _ | .strq t n _ | .ldrqTbl t n _ _ _ => Nat.lor (vb t) (gb n)
  | .ldpq t1 t2 n _ | .stpq t1 t2 n _ => Nat.lor (vb t1) (Nat.lor (vb t2) (gb n))
  | .umov .x _ n l => hb n l
  | .umov .w _ n _ => v1 n
  | .adrSym .. | .movz .. | .movn .. | .ldrSp .. | .addSp .. | .align _ | .mrsDit _ | .msrDitImm _ | .barrier _ => 0
  | .blr _ | .push _ | .pop _ | .alloc _ | .free _ => BAD

/-- What an instruction writes, whatever it was. -/
def defs : Instr → Nat
  | .adds _ d _ _ | .adcs _ d _ _ | .subs _ d _ _ | .sbcs _ d _ _ => Nat.lor FL (gb d)
  | .tst .. | .ccmp .. => FL
  | .add _ d _ _ | .sub _ d _ _ | .adc _ d _ _ | .sbc _ d _ _ | .csel _ d _ _ | .cselc _ d _ _ _
  | .csneg _ d _ _ _ | .adrSym d _ | .addImm _ d _ _ | .subImm _ d _ _ | .logic _ _ d _ _ | .logicRor _ _ d _ _ _
  | .bicRor _ d _ _ _ | .ror _ d _ _ | .extr _ d _ _ _ | .lsr _ d _ _ | .lsl _ d _ _ | .madd _ d _ _ _ | .mul _ d _ _
  | .umulh d _ _ | .umaddl d _ _ _ | .umull d _ _ | .clz _ d _ | .rbit _ d _ | .rev32 d _ | .rev d _ | .movz _ d _ _ | .movn _ d _ _
  | .movk _ d _ _ | .ldr _ d _ _ | .ldrb d _ _ | .ldrSp d _ | .addSp d _ | .ldrTbl _ d _ _ _ _ | .umov _ d _ _
  | .mrsDit d => g1 d
  | .ldp d1 d2 _ _ => g2 d1 d2
  | .str .. | .strb .. | .stp .. | .strSp .. | .vop _ | .ldrq .. | .strq .. | .ldpq .. | .stpq .. | .ldrqTbl .. | .align _ | .msrDitImm _
  | .barrier _ | .blr _ | .push _ | .pop _ | .alloc _ | .free _ => 0

/-- `D` without `d`. -/
def dif (D d : Nat) : Nat := Nat.xor D (Nat.land D d)

/-- `k n`, with `n` evaluated (as `RegSet.force`). -/
def force {α : Type} (n : Nat) (k : Nat → α) : α :=
  Nat.casesOn (motive := fun _ => α) (Nat.succ n) (k n) (fun n => k n)

theorem force_eq {α : Type} (n : Nat) (k : Nat → α) : force n k = k n := rfl

/-- The dirty registers after a block, or 0 if it reads one, or writes one of `m`. -/
noncomputable def blk (m : Nat) : List Instr → Nat → Nat
  | [], D => D
  | i :: is, D =>
    bif Nat.beq (Nat.lor (Nat.land D (uses i)) (Nat.land m (defs i))) 0 then force (dif D (defs i)) (blk m is) else 0

/-- The analysis's state: the dirty registers, the half of a vector register (its bit)
that keeps the link register, 0 if it is in `x30` (which is then not
written), and those free to keep it, of `L`. -/
structure T where
  D : Nat
  lk : Nat
  free : Nat
  L : Nat

/-- A half of a vector register. -/
abbrev Lane : Type := VReg × Nat

/-- The bit of a half. -/
def lb (v : Lane) : Nat := hb v.1 v.2

/-- Keeping the link register in a half, or restoring it. -/
def link : List Instr → Option (Bool × Lane)
  | [.vop (.ins .d2 v l .x30)] => bif Nat.blt l 2 then some (true, v, l) else none
  | [.umov .x .x30 v l] => bif Nat.blt l 2 then some (false, v, l) else none
  | _ => none

/-- The register a branch reads. -/
def creg : Cond → Nat
  | .zero _ r | .nonzero _ r => gb r

/-- Every bit of `a` is one of `b`. -/
def sub (a b : Nat) : Bool := Nat.beq (Nat.land a b) a

/-- `s` with dirty registers `D`. -/
def T.withD (s : T) (D : Nat) : T := ⟨D, s.lk, s.free, s.L⟩

/-- The analysis of a block that neither keeps nor restores the link register. -/
noncomputable def chkBlk (l : List Instr) (s : T) : Option T :=
  force (blk (bif Nat.beq s.lk 0 then X30 else 0) l s.D) fun D => bif Nat.beq D 0 then none else some (s.withD D)

/-- Two states joined: the registers dirty in either. -/
noncomputable def join (a b : T) : Option T :=
  bif Nat.beq a.lk b.lk && (Nat.beq a.free b.free && Nat.beq a.L b.L) then force (Nat.lor a.D b.D) fun D => some (a.withD D) else none

/-- The state after a loop body (`f`) that leaves `s` as it found it, but for
fewer dirty registers. -/
noncomputable def loopOk (c : Cond) (f : T → Option T) (s : T) : Option T :=
  (f s).bind fun a => bif sub a.D s.D && Nat.beq a.lk s.lk && Nat.beq a.free s.free &&
    Nat.beq (Nat.land a.D (creg c)) 0 then some a else none

/-- The analysis: the state after the code, or `none` if an instruction or a
branch reads a dirty register. -/
noncomputable def chk : Prog isa → T → Option T
  | .block l, s =>
    match link l with
    | none => chkBlk l s
    | some (true, v) =>
      bif Nat.beq s.lk 0 && sub (lb v) s.free then some ⟨s.D, lb v, dif s.free (lb v), s.L⟩ else none
    | some (false, v) => bif Nat.beq s.lk (lb v) then force (Nat.lor s.D X30) fun D => some ⟨D, 0, s.free, s.L⟩ else none
  | .seq a b, s => (chk a s).bind (chk b)
  | .ite c t e, s => bif Nat.beq (Nat.land s.D (creg c)) 0 then
      (chk t s).bind fun a => (chk e s).bind fun b => join a b else none
  | .loop b c, s => (chk b s).bind fun a =>
      bif sub a.D s.D then loopOk c (chk b) s else force (Nat.lor s.D a.D) fun D => loopOk c (chk b) (s.withD D)
  | .call _ b, s => bif Nat.beq s.lk 0 then none else force (Nat.lor s.D CALL) fun D =>
      (chk b ⟨D, 0, s.free, s.L⟩).bind fun a => bif Nat.beq a.lk 0 then some (s.withD a.D) else none
  | .frame .., _ => none
  | .icall .., _ => none

/-- The code with its calls in place, and no link register kept. -/
def _root_.VG.Code.inl : Prog isa → Prog isa
  | .block l => match link l with | none => .block l | some _ => .block []
  | .seq a b => .seq a.inl b.inl
  | .ite c t e => .ite c t.inl e.inl
  | .loop b c => .loop b.inl c
  | .call _ b => b.inl
  | .frame i b j => .frame i b.inl j
  | .icall i n b nx => .icall i n b.inl nx.inl

end VG.AArch64.Dirty

/-! ## Normal form -/

namespace VG

/-- `l`, then `k`. -/
def Code.cons {I C : Type} (l : List I) (k : Code I C) : Code I C :=
  match l with
  | [] => k
  | l => match k with
    | .block m => .block (l ++ m)
    | .seq (.block m) k => .seq (.block (l ++ m)) k
    | k => .seq (.block l) k

/-- `c`, then `k`. -/
def Code.snoc {I C : Type} (c k : Code I C) : Code I C :=
  match k with
  | .block [] => c
  | k => .seq c k

/-- `c` in normal form, then `k`: sequences right-nested, and adjacent blocks joined. -/
def Code.nrmK {I C : Type} : Code I C → Code I C → Code I C
  | .block l, k => Code.cons l k
  | .seq a b, k => a.nrmK (b.nrmK k)
  | .ite c t e, k => Code.snoc (.ite c (t.nrmK (.block [])) (e.nrmK (.block []))) k
  | .loop b c, k => Code.snoc (.loop (b.nrmK (.block [])) c) k
  | .call n b, k => Code.snoc (.call n b) k
  | .frame i b j, k => Code.snoc (.frame i b j) k
  | .icall i n b nx, k => Code.snoc (.icall i n b nx) k

/-- `c` in normal form. -/
abbrev Code.nrm {I C : Type} (c : Code I C) : Code I C := c.nrmK (.block [])

variable {M : ISA}

theorem Exec.nil_seq {c : Prog M} {s s' : M.State} {t : List Leak} :
    Exec M (.seq (.block []) c) s t s' ↔ Exec M c s t s' := by
  constructor
  · intro h
    cases h with | seq h₁ h₂ => cases h₁ with | block h₁ =>
    cases h₁; exact h₂
  · intro h; exact .seq (t₁ := []) (.block rfl) h

theorem Exec.seq_nil {c : Prog M} {s s' : M.State} {t : List Leak} :
    Exec M (.seq c (.block [])) s t s' ↔ Exec M c s t s' := by
  constructor
  · intro h
    cases h with | seq h₁ h₂ => cases h₂ with | block h₂ =>
    cases h₂; rw [List.append_nil]; exact h₁
  · intro h
    have := Exec.seq (M := M) h (.block (is := []) rfl)
    rwa [List.append_nil] at this

theorem Exec.seq_assoc' {a b c : Prog M} {s s' : M.State} {t : List Leak} :
    Exec M (.seq (.seq a b) c) s t s' ↔ Exec M (.seq a (.seq b c)) s t s' := by
  constructor
  · intro h
    cases h with | seq h₁ h₂ => cases h₁ with | seq h₁ h₃ =>
    rw [List.append_assoc]; exact .seq h₁ (.seq h₃ h₂)
  · intro h
    cases h with | seq h₁ h₂ => cases h₂ with | seq h₂ h₃ =>
    rw [← List.append_assoc]; exact .seq (.seq h₁ h₂) h₃

theorem Exec.seq_congr {a a' b b' : Prog M} (ha : ∀ s t s', Exec M a s t s' ↔ Exec M a' s t s')
    (hb : ∀ s t s', Exec M b s t s' ↔ Exec M b' s t s') {s s' : M.State} {t : List Leak} :
    Exec M (.seq a b) s t s' ↔ Exec M (.seq a' b') s t s' := by
  constructor <;> intro h <;> cases h with | seq h₁ h₂ => exact .seq (by simpa only [ha] using h₁) (by simpa only [hb] using h₂)

theorem Exec.cons (l : List M.Instr) (k : Prog M) {s s' : M.State} {t : List Leak} :
    Exec M (Code.cons l k) s t s' ↔ Exec M (.seq (.block l) k) s t s' := by
  unfold Code.cons
  split
  · exact Exec.nil_seq.symm
  · split
    · exact Exec.block_append
    · exact (Exec.seq_congr (fun _ _ _ => Exec.block_append) (fun _ _ _ => Iff.rfl)).trans Exec.seq_assoc'
    · exact Iff.rfl

theorem Exec.snoc (c k : Prog M) {s s' : M.State} {t : List Leak} :
    Exec M (Code.snoc c k) s t s' ↔ Exec M (.seq c k) s t s' := by
  unfold Code.snoc
  split
  · exact Exec.seq_nil.symm
  · exact Iff.rfl

theorem Exec.loopMono {b b' : Prog M} (hb : ∀ s t s', Exec M b s t s' → Exec M b' s t s') {c : M.Cond}
    {s s' : M.State} {t : List Leak} (h : Exec M (.loop b c) s t s') : Exec M (.loop b' c) s t s' := by
  generalize hp : (Code.loop b c : Prog M) = p at h
  induction h with
  | loopExit h hc => cases hp; exact .loopExit (hb _ _ _ h) hc
  | loopNext h hc _ _ ih => cases hp; exact .loopNext (hb _ _ _ h) hc (ih rfl)
  | _ => cases hp

theorem Exec.nrmK : ∀ (c k : Prog M) {s s' : M.State} {t : List Leak},
    Exec M (c.nrmK k) s t s' ↔ Exec M (.seq c k) s t s'
  | .block l, k, _, _, _ => Exec.cons l k
  | .seq a b, k, _, _, _ => by
    rw [Code.nrmK, Exec.nrmK a, Exec.seq_assoc']
    exact Exec.seq_congr (fun _ _ _ => Iff.rfl) (fun _ _ _ => Exec.nrmK b k)
  | .ite c t e, k, _, _, _ => by
    have ht : ∀ s t' s', Exec M (t.nrmK (.block [])) s t' s' ↔ Exec M t s t' s' :=
      fun _ _ _ => (Exec.nrmK t _).trans Exec.seq_nil
    have he : ∀ s t' s', Exec M (e.nrmK (.block [])) s t' s' ↔ Exec M e s t' s' :=
      fun _ _ _ => (Exec.nrmK e _).trans Exec.seq_nil
    rw [Code.nrmK, Exec.snoc]
    refine Exec.seq_congr (fun _ _ _ => ?_) (fun _ _ _ => Iff.rfl)
    constructor <;> intro h <;> cases h with
    | iteT hc h => exact .iteT hc (by simpa only [ht] using h)
    | iteF hc h => exact .iteF hc (by simpa only [he] using h)
  | .loop b c, k, _, _, _ => by
    have hb : ∀ s t' s', Exec M (b.nrmK (.block [])) s t' s' ↔ Exec M b s t' s' :=
      fun _ _ _ => (Exec.nrmK b _).trans Exec.seq_nil
    rw [Code.nrmK, Exec.snoc]
    exact Exec.seq_congr (fun _ _ _ => ⟨Exec.loopMono fun _ _ _ => (hb _ _ _).mp, Exec.loopMono fun _ _ _ => (hb _ _ _).mpr⟩)
      (fun _ _ _ => Iff.rfl)
  | .call .., _, _, _, _ => Exec.snoc _ _
  | .frame .., _, _, _, _ => Exec.snoc _ _
  | .icall .., _, _, _, _ => Exec.snoc _ _

/-- Code in normal form runs as the code does, and leaks the same. -/
theorem Exec.nrm (c : Prog M) {s s' : M.State} {t : List Leak} : Exec M c.nrm s t s' ↔ Exec M c s t s' :=
  (Exec.nrmK c _).trans Exec.seq_nil

end VG

namespace VG.AArch64.Dirty

/-! ## Soundness: instructions -/

/-- Whether register `r` (vector register `v`, the flags) is one of the mask's. -/
abbrev hasG (D : Nat) (r : Reg) : Bool := D.testBit r.ctorIdx
abbrev hasV (D : Nat) (v : VReg) (l : Nat) : Bool := D.testBit (32 + 2 * v.ctorIdx + l)
/-- The half `l` of a vector register. -/
abbrev half (s : State) (v : VReg) (l : Nat) : BitVec 64 := (s.v v).extractLsb' (64 * l) 64
abbrev hasF (D : Nat) : Bool := D.testBit 29

/-- `r` is `s` but for the registers of `D` (and the unknowns). -/
structure Sim (D : Nat) (r s : State) : Prop where
  gpr : ∀ q, hasG D q = false → r.gpr q = s.gpr q
  v : ∀ w l, l < 2 → hasV D w l = false → half r w l = half s w l
  fl : hasF D = false → r.c = s.c ∧ r.nf = s.nf ∧ r.zf = s.zf ∧ r.vf = s.vf
  sp : r.sp = s.sp
  dit : r.dit = s.dit
  mem : r.mem = s.mem
  rd : r.rd = s.rd
  wr : r.wr = s.wr
  syms : r.syms = s.syms

theorem Sim.refl (D : Nat) (s : State) : Sim D s s :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem testBit_gb (r : Reg) (k : Nat) : (gb r).testBit k = decide (r.ctorIdx = k) := by
  rw [gb, show Nat.pow 2 r.ctorIdx = 2 ^ r.ctorIdx from rfl, Nat.testBit_two_pow]
theorem testBit_hb (v : VReg) (l k : Nat) : (hb v l).testBit k = decide (32 + 2 * v.ctorIdx + l = k) := by
  rw [hb, show Nat.pow 2 (Nat.add (Nat.add 32 (Nat.mul 2 v.ctorIdx)) l) = 2 ^ (32 + 2 * v.ctorIdx + l) from rfl,
    Nat.testBit_two_pow]
theorem FL_eq : FL = 2 ^ 29 := rfl
theorem X30_eq : X30 = 2 ^ 28 := rfl
theorem BAD_eq : BAD = 2 ^ 30 := rfl

theorem testBit_dif (D d k : Nat) : (dif D d).testBit k = (D.testBit k && !d.testBit k) := by
  rw [dif, show Nat.xor D (Nat.land D d) = D ^^^ (D &&& d) from rfl, Nat.testBit_xor, Nat.testBit_and]
  cases D.testBit k <;> cases d.testBit k <;> rfl

/-- Nothing of `m` is dirty. -/
abbrev Clean (D m : Nat) : Prop := Nat.land D m = 0

theorem Clean.bit {D m : Nat} (h : Clean D m) {k : Nat} (hk : m.testBit k = true) : D.testBit k = false := by
  have := congrArg (Nat.testBit · k) (show D &&& m = 0 from h)
  simpa [Nat.testBit_and, hk] using this

theorem Clean.lor {D a b : Nat} (h : Clean D (Nat.lor a b)) : Clean D a ∧ Clean D b := by
  have e : (D &&& a) ||| (D &&& b) = 0 := by
    rw [← Nat.and_or_distrib_left]; exact h
  exact Nat.or_eq_zero_iff.mp e

theorem Sim.g {D : Nat} {r s : State} (h : Sim D r s) {q : Reg} (hc : Clean D (gb q)) : r.gpr q = s.gpr q :=
  h.gpr q (hc.bit (by rw [testBit_gb]; simp))

theorem Sim.hf {D : Nat} {r s : State} (h : Sim D r s) {q : VReg} {l : Nat} (hl : l < 2) (hc : Clean D (hb q l)) :
    half r q l = half s q l :=
  h.v q l hl (hc.bit (by rw [testBit_hb]; simp))

theorem halves {x y : BitVec 128} (h0 : x.extractLsb' 0 64 = y.extractLsb' 0 64)
    (h1 : x.extractLsb' 64 64 = y.extractLsb' 64 64) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < 64
  · have := congrArg (·.getLsbD i) h0
    simpa [BitVec.getLsbD_extractLsb', h] using this
  · have := congrArg (·.getLsbD (i - 64)) h1
    simp only [BitVec.getLsbD_extractLsb'] at this
    rwa [show 64 + (i - 64) = i by omega, decide_eq_true (show i - 64 < 64 by omega), Bool.true_and, Bool.true_and] at this

theorem Sim.w {D : Nat} {r s : State} (h : Sim D r s) {q : VReg} (hc : Clean D (vb q)) : r.v q = s.v q :=
  halves (h.hf (by decide) (Clean.lor hc).1) (h.hf (by decide) (Clean.lor hc).2)

theorem Sim.f {D : Nat} {r s : State} (h : Sim D r s) (hc : Clean D FL) :
    r.c = s.c ∧ r.nf = s.nf ∧ r.zf = s.zf ∧ r.vf = s.vf :=
  h.fl (hc.bit (by rw [FL_eq, Nat.testBit_two_pow]; rfl))

theorem Sim.mono {D D' : Nat} {r s : State} (h : Sim D r s) (hs : ∀ k, D.testBit k = true → D'.testBit k = true) :
    Sim D' r s := by
  have hf : ∀ k, D'.testBit k = false → D.testBit k = false := fun k hk => by
    cases hd : D.testBit k
    · rfl
    · rw [hs k hd] at hk; exact hk
  exact { h with gpr := fun q hq => h.gpr q (hf _ hq), v := fun w l hl hw => h.v w l hl (hf _ hw), fl := fun hq => h.fl (hf _ hq) }

theorem Sim.dif0 {D : Nat} {r s : State} (h : Sim D r s) : Sim (dif D 0) r s :=
  h.mono fun k hk => by rw [testBit_dif, hk]; simp

theorem Sim.write {D : Nat} {r s : State} (h : Sim D r s) (sz : Size) (d : Reg) (x : BitVec sz.bits) :
    Sim (dif D (gb d)) (r.write sz d x) (s.write sz d x) where
  gpr q hq := by
    simp only [State.write]
    split
    · rfl
    · rename_i hne
      refine h.gpr q ?_
      have hd : d.ctorIdx ≠ q.ctorIdx := fun e => hne (by
        rw [← Reg.ofNat_ctorIdx q, ← e, Reg.ofNat_ctorIdx])
      simpa only [hasG, testBit_dif, testBit_gb, hd, decide_false, Bool.not_false, Bool.and_true] using hq
  v w l hl hw := h.v w l hl (by
    have hd : d.ctorIdx ≠ 32 + 2 * w.ctorIdx + l := by
      have : d.ctorIdx < 32 := by cases d <;> decide
      omega
    simpa only [hasV, testBit_dif, testBit_gb, hd, decide_false, Bool.not_false, Bool.and_true] using hw)
  fl hf := h.fl (by
    have hd : d.ctorIdx ≠ 29 := by cases d <;> decide
    simpa only [hasF, testBit_dif, testBit_gb, hd, decide_false, Bool.not_false, Bool.and_true] using hf)
  sp := h.sp
  dit := h.dit
  mem := h.mem
  rd := h.rd
  wr := h.wr
  syms := h.syms

/-- Setting the flags makes them clean. -/
theorem Sim.flags {D : Nat} {r s : State} (h : Sim D r s) (c n z v : Bool) :
    Sim (dif D FL) { r with c := c, nf := n, zf := z, vf := v } { s with c := c, nf := n, zf := z, vf := v } where
  gpr q hq := h.gpr q (by
    have hd : 29 ≠ q.ctorIdx := by cases q <;> decide
    simpa only [hasG, testBit_dif, FL_eq, Nat.testBit_two_pow, hd, decide_false, Bool.not_false, Bool.and_true] using hq)
  v w l hl hw := h.v w l hl (by
    have hd : 29 ≠ 32 + 2 * w.ctorIdx + l := by omega
    simpa only [hasV, testBit_dif, FL_eq, Nat.testBit_two_pow, hd, decide_false, Bool.not_false, Bool.and_true] using hw)
  fl _ := ⟨rfl, rfl, rfl, rfl⟩
  sp := h.sp
  dit := h.dit
  mem := h.mem
  rd := h.rd
  wr := h.wr
  syms := h.syms

theorem dif_dif (D a b : Nat) : dif (dif D a) b = dif D (Nat.lor b a) := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [testBit_dif, show Nat.lor b a = b ||| a from rfl, Nat.testBit_or]
  cases D.testBit k <;> cases a.testBit k <;> cases b.testBit k <;> rfl

theorem Sim.awc {D : Nat} {r s : State} (h : Sim D r s) (sz : Size) (d : Reg) (a b : BitVec sz.bits) (c : Bool) :
    Sim (dif D (Nat.lor FL (gb d))) (r.addWithCarry sz d a b c) (s.addWithCarry sz d a b c) := by
  rw [← dif_dif]
  exact (h.write sz d _).flags _ _ _ _

theorem Sim.setV {D : Nat} {r s : State} (h : Sim D r s) (d : VReg) (x : BitVec 128) :
    Sim (dif D 0) (r.setV d x) (s.setV d x) := Sim.dif0 { h with
  v := fun w l hl hw => by
    simp only [half, State.setV]
    split
    · rfl
    · exact h.v w l hl hw }

/-- `ins` of a half. -/
theorem Sim.ins {D : Nat} {r s : State} (h : Sim D r s) (d : VReg) {k : Nat} (hk : k < 2) (x : BitVec 64) :
    Sim (dif D 0) (r.setV d (setLane (r.v d) 64 k x)) (s.setV d (setLane (s.v d) 64 k x)) := Sim.dif0 { h with
  v := fun w l hl hw => by
    simp only [half, State.setV]
    split
    · rename_i e
      subst e
      rw [extract_setLane64 _ _ hk hl, extract_setLane64 _ _ hk hl]
      split
      · rfl
      · exact h.v w l hl hw
    · exact h.v w l hl hw }

theorem Sim.load {D : Nat} {r s : State} (h : Sim D r s) (a : Addr) (n : Nat) : r.load a n = s.load a n := by
  simp only [State.load, h.mem, h.rd, h.wr]

theorem Sim.store {D : Nat} {r s : State} (h : Sim D r s) {a : Addr} {n : Nat} {x : BitVec (8 * n)} {s' : State}
    (he : s.store a n x = some s') : ∃ r', r.store a n x = some r' ∧ Sim D r' s' ∧ r'.gpr = r.gpr ∧ r'.v = r.v := by
  simp only [State.store] at he ⊢
  split at he
  · rename_i hin
    rw [← h.wr] at hin
    cases he
    exact ⟨_, ite_eq_left_of_eq_true _ _ (eq_true hin), { h with mem := by simp only [h.mem] }, rfl, rfl⟩
  · cases he

/-- `ins` of a 64-bit half. -/
def _root_.VG.AArch64.VOp.isInsD : VOp → Bool
  | .ins .d2 .. => true
  | _ => false

theorem vop_eval {D : Nat} {r s : State} (h : Sim D r s) {op : VOp} (hc : Clean D (vuses op))
    (hx : BAD &&& D = BAD) (hop : op.isInsD = false) : op.eval r = op.eval s := by
  cases op
  case tblN =>
    rw [vuses, Clean, show Nat.land D BAD = BAD &&& D from Nat.and_comm _ _, hx] at hc
    cases hc
  all_goals simp only [vuses, v1, v2, v3, v4] at hc
  case movi0 => rfl
  case dup a d n => obtain ⟨_, hc⟩ := Clean.lor hc; cases a <;> simp only [VOp.eval, h.g hc]
  case ins a d _ n =>
    obtain ⟨hd, hn⟩ := Clean.lor hc
    cases a
    case d2 => cases hop
    all_goals simp only [VOp.eval, h.g hn, h.w hd]
  all_goals (
    repeat' (obtain ⟨_, hc⟩ := Clean.lor hc)
    simp (disch := assumption) only [VOp.eval, h.w])

/-- A step keeps the link register, if it is one of `m`, and the dirty vector registers. -/
structure Kept (m D : Nat) (r r' : State) : Prop where
  x30 : m = X30 → r'.gpr .x30 = r.gpr .x30
  v : ∀ w l, l < 2 → hasV D w l = true → half r' w l = half r w l

theorem Kept.refl (m D : Nat) (r : State) : Kept m D r r := ⟨fun _ => rfl, fun _ _ _ _ => rfl⟩

theorem Kept.trans {m D D' : Nat} {a b c : State} (h : Kept m D a b) (h' : Kept m D' b c)
    (hD : ∀ w l, hasV D w l = true → hasV D' w l = true) : Kept m D a c :=
  ⟨fun e => (h'.x30 e).trans (h.x30 e), fun w l hl hw => (h'.v w l hl (hD w l hw)).trans (h.v w l hl hw)⟩

theorem not_x30 {d : Reg} (h : Nat.land X30 (gb d) = 0) : d ≠ .x30 := by
  rintro rfl; revert h; decide

theorem Kept.write {m D : Nat} (r : State) (sz : Size) {d : Reg} (x : BitVec sz.bits) (h : Nat.land m (gb d) = 0) :
    Kept m D r (r.write sz d x) :=
  ⟨fun e => by simp only [State.write, (not_x30 (e ▸ h)).symm, ite_false], fun _ _ _ _ => rfl⟩

theorem Kept.awc {m D : Nat} (r : State) (sz : Size) {d : Reg} (a b : BitVec sz.bits) (c : Bool)
    (h : Nat.land m (gb d) = 0) : Kept m D r (r.addWithCarry sz d a b c) :=
  ⟨(Kept.write (D := D) r sz _ h).x30, fun _ _ _ _ => rfl⟩

theorem Kept.setV {m D : Nat} (r : State) {d : VReg} (x : BitVec 128) (h : Clean D (vb d)) :
    Kept m D r (r.setV d x) := ⟨fun _ => rfl, fun w l hl hw => by
  have : w ≠ d := by
    rintro rfl
    obtain ⟨h0, h1⟩ := Clean.lor h
    have : Clean D (hb w l) := by
      rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl
      · exact h0
      · exact h1
    rw [hasV, this.bit (by rw [testBit_hb]; simp)] at hw; cases hw
  simp only [half, State.setV, this, ite_false]⟩

theorem Kept.ins {m D : Nat} (r : State) {d : VReg} {k : Nat} (hk : k < 2) (x : BitVec 64) (h : Clean D (hb d k)) :
    Kept m D r (r.setV d (setLane (r.v d) 64 k x)) := ⟨fun _ => rfl, fun w l hl hw => by
  simp only [half, State.setV]
  split
  · rename_i e
    subst e
    rw [extract_setLane64 _ _ hk hl]
    split
    · rename_i e
      subst e
      rw [hasV, h.bit (by rw [testBit_hb]; simp)] at hw; cases hw
    · rfl
  · rfl⟩

theorem vop_dst {op : VOp} {D : Nat} (hc : Clean D (vuses op)) {s : State} {d : VReg} {x : BitVec 128}
    (hx : BAD &&& D = BAD) (hop : op.isInsD = false) (he : op.eval s = some (d, x)) : Clean D (vb d) := by
  cases op
  case tblN =>
    rw [vuses, Clean, show Nat.land D BAD = BAD &&& D from Nat.and_comm _ _, hx] at hc
    cases hc
  all_goals simp only [vuses, v1, v2, v3, v4] at hc
  case ins a _ _ _ =>
    replace hc := (Clean.lor hc).1
    cases a
    case d2 => cases hop
    all_goals
      simp only [VOp.eval] at he
      split at he <;> [skip; cases he]
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      rw [← he.1]
      exact hc
  case dup a _ _ => replace hc := (Clean.lor hc).1; cases a <;> (simp only [VOp.eval, Option.some.injEq, Prod.mk.injEq] at he; rw [← he.1]; exact hc)
  case movi0 d => cases he; exact hc
  all_goals replace hc := (Clean.lor hc).1
  all_goals simp only [VOp.eval] at he
  all_goals repeat' split at he
  all_goals first
    | (cases he; done)
    | (simp only [Option.some.injEq, Prod.mk.injEq] at he; rw [← he.1]; exact hc)

theorem exec_sim {m D : Nat} {r s s' : State} {i : Instr} (h : Sim D r s) (hx : BAD &&& D = BAD)
    (hc : Clean D (uses i)) (hd : Nat.land m (defs i) = 0) (he : exec i s = some s') :
    ∃ r', exec i r = some r' ∧ Sim (dif D (defs i)) r' s' ∧ Kept m D r r' ∧ addrs i r = addrs i s := by
  have nope : ¬ Clean D BAD := fun hc => by
    rw [Clean, show Nat.land D BAD = BAD &&& D from Nat.and_comm _ _, hx] at hc; cases hc
  have dl : ∀ {a b}, Nat.land m (Nat.lor a b) = 0 → Nat.land m a = 0 ∧ Nat.land m b = 0 := Clean.lor
  cases i <;> simp only [uses, defs, g1, g2, g3, v1] at hc hd ⊢
  case blr | push | pop | alloc | free => exact absurd hc nope
  case vop op =>
    simp only [reduceExec, Option.map_eq_some_iff] at he ⊢
    obtain ⟨⟨d, x⟩, hp, rfl⟩ := he
    cases hop : op.isInsD
    · exact ⟨_, ⟨_, (vop_eval h hc hx hop).trans hp, rfl⟩, h.setV d x, Kept.setV r x (vop_dst hc hx hop hp), rfl⟩
    · unfold VOp.isInsD at hop
      split at hop <;> [skip; cases hop]
      rename_i d' k n
      obtain ⟨hd, hn⟩ := Clean.lor hc
      simp only [VOp.eval] at hp
      split at hp <;> [skip; cases hp]
      rename_i hk
      cases hp
      refine ⟨_, ⟨(_, _), by simp only [VOp.eval, ite_eq_left_of_eq_true _ _ (eq_true hk)]; rfl, rfl⟩, ?_, ?_, rfl⟩
      · rw [h.g hn]; exact h.ins _ hk _
      · exact Kept.ins _ hk _ hd
  case ldr sz t n off =>
    have e := h.g hc
    simp only [reduceExec, addr, h.load, e, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he ⊢
    obtain ⟨a, ha, x, hl, rfl⟩ := he
    exact ⟨_, ⟨a, ha, x, hl, rfl⟩, h.write .., Kept.write _ _ _ hd, by simp only [addrs, e]⟩
  case ldrb t n off =>
    have e := h.g hc
    simp only [reduceExec, addr, h.load, e, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he ⊢
    obtain ⟨a, ha, x, hl, rfl⟩ := he
    exact ⟨_, ⟨a, ha, x, hl, rfl⟩, h.write .., Kept.write _ _ _ hd, by simp only [addrs, e]⟩
  case ldrq t n off =>
    obtain ⟨hv, hn⟩ := Clean.lor hc
    have e := h.g hn
    simp only [reduceExec, addr, h.load, e, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he ⊢
    obtain ⟨a, ha, x, hl, rfl⟩ := he
    exact ⟨_, ⟨a, ha, x, hl, rfl⟩, h.setV .., Kept.setV _ _ hv, by simp only [addrs, e]⟩
  case ldrqTbl t n off nm ws =>
    obtain ⟨hv, hn⟩ := Clean.lor hc
    have e := h.g hn
    simp only [reduceExec, e, h.syms] at he ⊢
    split at he <;> [skip; cases he]
    rename_i hif
    simp only [ite_eq_left_of_eq_true _ _ (eq_true hif)]
    cases he
    exact ⟨_, rfl, h.setV .., Kept.setV _ _ hv, by simp only [addrs]⟩
  case ldrTbl sz t n off nm ws =>
    have e := h.g hc
    simp only [reduceExec, e, h.syms] at he ⊢
    split at he <;> [skip; cases he]
    rename_i hif
    simp only [ite_eq_left_of_eq_true _ _ (eq_true hif)]
    cases he
    exact ⟨_, rfl, h.write .., Kept.write _ _ _ hd, by simp only [addrs]⟩
  case ldrSp t off =>
    simp only [reduceExec, h.load, h.sp] at he ⊢
    split at he <;> [skip; cases he]
    rename_i hif
    simp only [ite_eq_left_of_eq_true _ _ (eq_true hif)]
    simp only [Option.map_eq_some_iff] at he ⊢
    obtain ⟨x, hl, rfl⟩ := he
    exact ⟨_, ⟨x, hl, rfl⟩, h.write .., Kept.write _ _ _ hd, by simp only [addrs, h.sp]⟩
  case ldp t1 t2 n off =>
    have e := h.g hc
    obtain ⟨d1, d2⟩ := dl hd
    simp only [reduceExec, h.load, e] at he ⊢
    split at he <;> [skip; cases he]
    rename_i hif
    simp only [ite_eq_left_of_eq_true _ _ (eq_true hif)]
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at he ⊢
    obtain ⟨x, hl, y, hl', rfl⟩ := he
    refine ⟨_, ⟨x, hl, y, hl', rfl⟩, ?_, ?_, by simp only [addrs, e]⟩
    · have := ((h.write .x t1 (x.setWidth 64)).write .x t2 (y.setWidth 64))
      rw [dif_dif] at this
      refine this.mono fun k hk => ?_
      simp only [testBit_dif, show ∀ a b, Nat.lor a b = a ||| b from fun _ _ => rfl, Nat.testBit_or] at hk ⊢
      rw [Bool.or_comm]; exact hk
    · exact (Kept.write (D := D) r .x _ d1).trans (Kept.write (D := D) _ .x _ d2) fun _ _ h => h
  case str sz t n off =>
    obtain ⟨ht, hn⟩ := Clean.lor hc
    have e := h.g hn
    have e' := h.g ht
    simp only [reduceExec, addr, e, State.read, e', Option.bind_eq_some_iff] at he ⊢
    obtain ⟨a, ha, hs⟩ := he
    obtain ⟨r', hr, hs', g, v⟩ := h.store hs
    exact ⟨r', ⟨a, ha, hr⟩, hs'.dif0, ⟨fun _ => by rw [g], fun _ _ _ _ => by rw [half, half, v]⟩, by simp only [addrs, e]⟩
  case strb t n off =>
    obtain ⟨ht, hn⟩ := Clean.lor hc
    have e := h.g hn
    have e' := h.g ht
    simp only [reduceExec, addr, e, State.read, e', Option.bind_eq_some_iff] at he ⊢
    obtain ⟨a, ha, hs⟩ := he
    obtain ⟨r', hr, hs', g, v⟩ := h.store hs
    exact ⟨r', ⟨a, ha, hr⟩, hs'.dif0, ⟨fun _ => by rw [g], fun _ _ _ _ => by rw [half, half, v]⟩, by simp only [addrs, e]⟩
  case strq t n off =>
    obtain ⟨ht, hn⟩ := Clean.lor hc
    have e := h.g hn
    have e' := h.w ht
    simp only [reduceExec, addr, e, e', Option.bind_eq_some_iff] at he ⊢
    obtain ⟨a, ha, hs⟩ := he
    obtain ⟨r', hr, hs', g, v⟩ := h.store hs
    exact ⟨r', ⟨a, ha, hr⟩, hs'.dif0, ⟨fun _ => by rw [g], fun _ _ _ _ => by rw [half, half, v]⟩, by simp only [addrs, e]⟩
  case strSp t off =>
    have e := h.g hc
    simp only [reduceExec, State.read, e, h.sp] at he ⊢
    split at he <;> [skip; cases he]
    rename_i hif
    simp only [ite_eq_left_of_eq_true _ _ (eq_true hif)]
    obtain ⟨r', hr, hs', g, v⟩ := h.store he
    exact ⟨r', hr, hs'.dif0, ⟨fun _ => by rw [g], fun _ _ _ _ => by rw [half, half, v]⟩, by simp only [addrs, h.sp]⟩
  case stp t1 t2 n off =>
    obtain ⟨h1, hc⟩ := Clean.lor hc
    obtain ⟨h2, hn⟩ := Clean.lor hc
    have e := h.g hn
    have e1 := h.g h1
    have e2 := h.g h2
    simp only [reduceExec, State.read, e, e1, e2] at he ⊢
    split at he <;> [skip; cases he]
    rename_i hif
    simp only [ite_eq_left_of_eq_true _ _ (eq_true hif)]
    simp only [Option.bind_eq_some_iff] at he ⊢
    obtain ⟨m, hm, hs⟩ := he
    obtain ⟨r1, hr1, hs1, g1, v1⟩ := h.store hm
    obtain ⟨r2, hr2, hs2, g2, v2⟩ := hs1.store hs
    exact ⟨r2, ⟨r1, hr1, hr2⟩, hs2.dif0, ⟨fun _ => by rw [g2, g1], fun _ _ _ _ => by rw [half, half, v2, v1]⟩, by simp only [addrs, e]⟩
  case stpq t1 t2 n off =>
    obtain ⟨h1, hc⟩ := Clean.lor hc
    obtain ⟨h2, hn⟩ := Clean.lor hc
    have e := h.g hn
    have e1 := h.w h1
    have e2 := h.w h2
    simp only [reduceExec, e, e1, e2] at he ⊢
    split at he <;> [skip; cases he]
    rename_i hif
    simp only [ite_eq_left_of_eq_true _ _ (eq_true hif)]
    simp only [Option.bind_eq_some_iff] at he ⊢
    obtain ⟨m, hm, hs⟩ := he
    obtain ⟨r1, hr1, hs1, g1, v1⟩ := h.store hm
    obtain ⟨r2, hr2, hs2, g2, v2⟩ := hs1.store hs
    exact ⟨r2, ⟨r1, hr1, hr2⟩, hs2.dif0, ⟨fun _ => by rw [g2, g1], fun _ _ _ _ => by rw [half, half, v2, v1]⟩, by simp only [addrs, e]⟩
  case ldpq t1 t2 n off =>
    obtain ⟨h1, hc⟩ := Clean.lor hc
    obtain ⟨h2, hn⟩ := Clean.lor hc
    have e := h.g hn
    simp only [reduceExec, h.load, e] at he ⊢
    split at he <;> [skip; cases he]
    rename_i hif
    simp only [ite_eq_left_of_eq_true _ _ (eq_true hif)]
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at he ⊢
    obtain ⟨x, hl, y, hl', rfl⟩ := he
    refine ⟨_, ⟨x, hl, y, hl', rfl⟩, ?_, ?_, by simp only [addrs, e]⟩
    · have := (h.setV t1 x).setV t2 y
      rwa [dif_dif] at this
    exact (Kept.setV r _ h1).trans (Kept.setV _ _ h2) fun _ _ h => h
  case ccmp sz n imm nzcv cond =>
    obtain ⟨hf, hn⟩ := Clean.lor hc
    have e := h.g hn
    obtain ⟨c, n', z, v⟩ := h.f hf
    have hh : cond.holds r = cond.holds s := by cases cond <;> simp only [CondCode.holds, c, n', z, v]
    simp only [reduceExec, State.read, e, hh] at he ⊢
    split at he <;> [skip; cases he]
    rename_i hif
    simp only [ite_eq_left_of_eq_true _ _ (eq_true hif)]
    cases he
    refine ⟨_, rfl, ?_, ?_, by simp only [addrs]⟩
    · split
      · exact h.flags ..
      · exact h.flags ..
    · split <;> exact ⟨fun _ => rfl, fun _ _ _ _ => rfl⟩
  case cselc sz d n m cond =>
    obtain ⟨hf, hc⟩ := Clean.lor hc
    obtain ⟨hn, hm⟩ := Clean.lor hc
    obtain ⟨c, n', z, v⟩ := h.f hf
    have hh : cond.holds r = cond.holds s := by cases cond <;> simp only [CondCode.holds, c, n', z, v]
    simp only [reduceExec, State.read, h.g hn, h.g hm, hh] at he ⊢
    cases he
    exact ⟨_, rfl, h.write .., Kept.write _ _ _ hd, by simp only [addrs]⟩
  case csneg sz d n m cond =>
    obtain ⟨hf, hc⟩ := Clean.lor hc
    obtain ⟨hn, hm⟩ := Clean.lor hc
    obtain ⟨c, n', z, v⟩ := h.f hf
    have hh : cond.holds r = cond.holds s := by cases cond <;> simp only [CondCode.holds, c, n', z, v]
    simp only [reduceExec, State.read, h.g hn, h.g hm, hh] at he ⊢
    cases he
    exact ⟨_, rfl, h.write .., Kept.write _ _ _ hd, by simp only [addrs]⟩
  case tst sz n m =>
    obtain ⟨hn, hm⟩ := Clean.lor hc
    simp only [reduceExec, State.read, h.g hn, h.g hm] at he ⊢
    cases he
    exact ⟨_, rfl, h.flags .., ⟨fun _ => rfl, fun _ _ _ _ => rfl⟩, by simp only [addrs]⟩
  case adds sz d n m | subs sz d n m =>
    obtain ⟨hn, hm⟩ := Clean.lor hc
    simp only [reduceExec, State.read, h.g hn, h.g hm] at he ⊢
    cases he
    exact ⟨_, rfl, h.awc .., Kept.awc _ _ _ _ _ (dl hd).2, by simp only [addrs]⟩
  case adcs sz d n m | sbcs sz d n m =>
    obtain ⟨hf, hc⟩ := Clean.lor hc
    obtain ⟨hn, hm⟩ := Clean.lor hc
    simp only [reduceExec, State.read, h.g hn, h.g hm, (h.f hf).1] at he ⊢
    cases he
    exact ⟨_, rfl, h.awc .., Kept.awc _ _ _ _ _ (dl hd).2, by simp only [addrs]⟩
  case adc sz d n m | sbc sz d n m | csel sz d n m =>
    obtain ⟨hf, hc⟩ := Clean.lor hc
    obtain ⟨hn, hm⟩ := Clean.lor hc
    simp only [reduceExec, State.read, h.g hn, h.g hm, (h.f hf).1] at he ⊢
    cases he
    exact ⟨_, rfl, h.write .., Kept.write _ _ _ hd, by simp only [addrs]⟩
  case madd sz d n m a | umaddl d n m a =>
    obtain ⟨hn, hc⟩ := Clean.lor hc
    obtain ⟨hm, ha⟩ := Clean.lor hc
    simp only [reduceExec, State.read, h.g hn, h.g hm, h.g ha] at he ⊢
    cases he
    exact ⟨_, rfl, h.write .., Kept.write _ _ _ hd, by simp only [addrs]⟩
  case umov sz d n k =>
    simp only [reduceExec] at he ⊢
    split at he <;> [skip; cases he]
    rename_i hif
    simp only [ite_eq_left_of_eq_true _ _ (eq_true hif)]
    cases he
    cases sz with
    | w => rw [h.w hc]; exact ⟨_, rfl, h.write .., Kept.write _ _ _ hd, by simp only [addrs]⟩
    | x =>
      have hk : k < 2 := by simp only [Size.bits] at hif; omega
      have e := h.hf hk hc
      simp only [half] at e
      rw [show (r.v n).extractLsb' (Size.x.bits * k) Size.x.bits = (s.v n).extractLsb' (Size.x.bits * k) Size.x.bits from e]
      exact ⟨_, rfl, h.write .., Kept.write _ _ _ hd, by simp only [addrs]⟩
  case adrSym | mrsDit =>
    simp only [reduceExec, h.syms, h.dit] at he ⊢
    cases he
    exact ⟨_, rfl, h.write .., Kept.write _ _ _ hd, by simp only [addrs]⟩
  case addSp =>
    simp only [reduceExec, h.sp] at he ⊢
    split at he <;> [skip; cases he]
    rename_i hif
    simp only [ite_eq_left_of_eq_true _ _ (eq_true hif)]
    cases he
    exact ⟨_, rfl, h.write .., Kept.write _ _ _ hd, by simp only [addrs]⟩
  case msrDitImm on =>
    simp only [reduceExec] at he ⊢
    cases he
    exact ⟨_, rfl, Sim.dif0 { h with dit := rfl }, ⟨fun _ => rfl, fun _ _ _ _ => rfl⟩, by simp only [addrs]⟩
  case align | barrier =>
    simp only [reduceExec] at he ⊢
    cases he
    exact ⟨_, rfl, h.dif0, Kept.refl _ _ _, by simp only [addrs]⟩
  case add sz d n m | sub sz d n m | mul sz d n m | umulh d n m | umull d n m | logic op sz d n m =>
    obtain ⟨hn, hm⟩ := Clean.lor hc
    simp only [reduceExec, State.read, h.g hn, h.g hm] at he ⊢
    cases he
    exact ⟨_, rfl, h.write .., Kept.write _ _ _ hd, by simp only [addrs]⟩
  case logicRor op sz d n m sh | bicRor sz d n m sh | extr sz d n m sh =>
    obtain ⟨hn, hm⟩ := Clean.lor hc
    simp only [reduceExec, State.read, h.g hn, h.g hm] at he ⊢
    split at he <;> [skip; cases he]
    rename_i hif
    simp only [ite_eq_left_of_eq_true _ _ (eq_true hif)]
    cases he
    exact ⟨_, rfl, h.write .., Kept.write _ _ _ hd, by simp only [addrs]⟩
  case addImm sz d n k | subImm sz d n k | ror sz d n k | lsr sz d n k | lsl sz d n k =>
    simp only [reduceExec, State.read, h.g hc] at he ⊢
    split at he <;> [skip; cases he]
    rename_i hif
    simp only [ite_eq_left_of_eq_true _ _ (eq_true hif)]
    cases he
    exact ⟨_, rfl, h.write .., Kept.write _ _ _ hd, by simp only [addrs]⟩
  case clz sz d n | rbit sz d n | rev32 d n | rev d n =>
    simp only [reduceExec, State.read, h.g hc] at he ⊢
    cases he
    exact ⟨_, rfl, h.write .., Kept.write _ _ _ hd, by simp only [addrs]⟩
  case movz sz d imm hw | movn sz d imm hw =>
    simp only [reduceExec] at he ⊢
    split at he <;> [skip; cases he]
    rename_i hif
    simp only [ite_eq_left_of_eq_true _ _ (eq_true hif)]
    cases he
    exact ⟨_, rfl, h.write .., Kept.write _ _ _ hd, by simp only [addrs]⟩
  case movk sz d imm hw =>
    simp only [reduceExec, State.read, h.g hc] at he ⊢
    split at he <;> [skip; cases he]
    rename_i hif
    simp only [ite_eq_left_of_eq_true _ _ (eq_true hif)]
    cases he
    exact ⟨_, rfl, h.write .., Kept.write _ _ _ hd, by simp only [addrs]⟩

/-! ## Soundness: code -/

theorem defs_none (i : Instr) {k : Nat} (hg : ∀ r : Reg, (gb r).testBit k = false) (hf : FL.testBit k = false) :
    (defs i).testBit k = false := by
  have hl : ∀ a b : Nat, a.testBit k = false → b.testBit k = false → (Nat.lor a b).testBit k = false := fun a b ha hb => by
    rw [show Nat.lor a b = a ||| b from rfl, Nat.testBit_or, ha, hb]; rfl
  cases i <;> simp only [defs, g1, g2] <;> first
    | exact hg _ | exact hf | exact hl _ _ hf (hg _) | exact hl _ _ (hg _) (hg _) | exact Nat.zero_testBit _

theorem defs_v (i : Instr) (k l : Nat) : (defs i).testBit (32 + 2 * k + l) = false :=
  defs_none i (fun r => by
      rw [testBit_gb, decide_eq_false_iff_not]
      have : r.ctorIdx < 32 := by cases r <;> decide
      omega)
    (by rw [FL_eq, Nat.testBit_two_pow, decide_eq_false_iff_not]; omega)

theorem bad_dirty {D : Nat} (h : D.testBit 30 = true) : BAD &&& D = BAD := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, BAD_eq, Nat.testBit_two_pow]
  by_cases hk : 30 = k
  · subst hk; simp [h]
  · simp [hk]

theorem defs_bad (i : Instr) : (defs i).testBit 30 = false :=
  defs_none i (fun r => by rw [testBit_gb, decide_eq_false_iff_not]; cases r <;> decide)
    (by rw [FL_eq, Nat.testBit_two_pow]; rfl)

/-- The registers of `L` that are not free keep their values. -/
def KeptV (L free : Nat) (r r' : State) : Prop :=
  ∀ w l, l < 2 → hasV L w l = true → hasV free w l = false → half r' w l = half r w l

theorem KeptV.trans {L f f' : Nat} {a b c : State} (h : KeptV L f a b) (h' : KeptV L f' b c)
    (hf : ∀ w l, hasV f' w l = true → hasV f w l = true) : KeptV L f a c := fun w l hl hw hfw => by
  refine (h' w l hl hw ?_).trans (h w l hl hw hfw)
  cases hc : hasV f' w l
  · rfl
  · rw [hf w l hc] at hfw; cases hfw

/-- Where the link register's value on entry, `x`, is. -/
structure Ok (x : BitVec 64) (σ : T) (r : State) : Prop where
  bad : σ.D.testBit 30 = true
  lane : ∀ w l, hasV σ.L w l = true → hasV σ.D w l = true
  free : ∀ w l, hasV σ.free w l = true → hasV σ.L w l = true
  inReg : σ.lk = 0 → r.gpr .x30 = x
  inVec : ∀ v : Lane, v.2 < 2 → σ.lk = lb v →
    half r v.1 v.2 = x ∧ hasV σ.L v.1 v.2 = true ∧ hasV σ.free v.1 v.2 = false

theorem blk_zero (m : Nat) (l : List Instr) : blk m l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [blk, force_eq, show dif 0 (defs i) = 0 by simp [dif]]
    cases Nat.beq _ 0
    · rfl
    · exact ih

theorem blk_sim : ∀ {m : Nat} {l : List Instr} {D : Nat} {r s s' : State} {t : List Leak}, D.testBit 30 = true →
    blk m l D ≠ 0 → Sim D r s → execBlock isa l s = some (s', t) →
    ∃ r', execBlock isa l r = some (r', t) ∧ Sim (blk m l D) r' s' ∧ (m = X30 → r'.gpr .x30 = r.gpr .x30) ∧
      (∀ w k, k < 2 → hasV D w k = true → half r' w k = half r w k) ∧
      (∀ w k, hasV D w k = true → hasV (blk m l D) w k = true) ∧
      (blk m l D).testBit 30 = true
  | m, [], D, r, s, s', t, hx, _, h, he => by
    simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨r, rfl, h, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ h => h, hx⟩
  | m, i :: l, D, r, s, s', t, hx, hb, h, he => by
    rw [blk, force_eq] at hb ⊢
    cases hc : Nat.beq (Nat.lor (Nat.land D (uses i)) (Nat.land m (defs i))) 0
    · rw [hc] at hb; exact absurd rfl hb
    rw [hc, Bool.cond_true] at hb
    rw [Bool.cond_true]
    have hc' := Nat.or_eq_zero_iff.mp (Nat.eq_of_beq_eq_true hc)
    simp only [execBlock] at he
    cases hi : exec i s with
    | none => rw [hi] at he; cases he
    | some s₁ =>
      rw [hi] at he
      simp only [Option.map_eq_some_iff] at he
      obtain ⟨⟨s₂, t₂⟩, he, heq⟩ := he
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨r₁, hr, h₁, k, ha⟩ := exec_sim h (bad_dirty hx) hc'.1 hc'.2 hi
      have hx₁ : (dif D (defs i)).testBit 30 = true := by
        rw [testBit_dif, hx, defs_bad]; rfl
      have hv₁ : ∀ w l, hasV D w l = true → hasV (dif D (defs i)) w l = true := fun w l hw => by
        rw [hasV, testBit_dif, defs_v, show D.testBit _ = true from hw]; rfl
      obtain ⟨r₂, hr₂, h₂, x, kv, gv, hx₂⟩ := blk_sim hx₁ hb h₁ he
      refine ⟨r₂, ?_, h₂, fun e => (x e).trans (k.x30 e), fun w l hl hw => (kv w l hl (hv₁ w l hw)).trans (k.v w l hl hw),
        fun w l hw => gv w l (hv₁ w l hw), hx₂⟩
      simp only [execBlock, hr, hr₂, Option.map_some, ha]

theorem link_some {l : List Instr} {v : Lane} :
    (link l = some (true, v) → l = [.vop (.ins .d2 v.1 v.2 .x30)] ∧ v.2 < 2) ∧
      (link l = some (false, v) → l = [.umov .x .x30 v.1 v.2] ∧ v.2 < 2) := by
  unfold link
  split
  · rename_i w k
    cases hk : Nat.blt k 2
    · simp
    · simp only [Bool.cond_true, Option.some.injEq, Prod.mk.injEq, Bool.true_eq_false, false_and, false_implies, and_true, true_and]
      rintro rfl
      exact ⟨rfl, Nat.blt_eq.mp hk⟩
  · rename_i w k
    cases hk : Nat.blt k 2
    · simp
    · simp only [Bool.cond_true, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, false_and, false_implies, true_and]
      rintro rfl
      exact ⟨rfl, Nat.blt_eq.mp hk⟩
  · simp

theorem eval_sim {D : Nat} {r s : State} (h : Sim D r s) {c : Cond} (hc : Nat.beq (Nat.land D (creg c)) 0 = true) :
    isa.eval c r = isa.eval c s := by
  have := h.g (q := match c with | .zero _ q | .nonzero _ q => q)
    (by cases c <;> exact Nat.eq_of_beq_eq_true hc)
  cases c with
  | zero sz q => exact congrArg (fun x : BitVec 64 => some (x.setWidth sz.bits == 0)) this
  | nonzero sz q => exact congrArg (fun x : BitVec 64 => some (x.setWidth sz.bits != 0)) this

theorem sub_bit {a b : Nat} (h : sub a b = true) {k : Nat} (hk : a.testBit k = true) : b.testBit k = true := by
  have e : a &&& b = a := Nat.eq_of_beq_eq_true h
  rw [← e, Nat.testBit_and, Bool.and_eq_true] at hk
  exact hk.2

theorem hasV_lb {D : Nat} {v : Lane} (h : sub (lb v) D = true) : hasV D v.1 v.2 = true :=
  sub_bit h (by rw [lb, testBit_hb]; simp)

theorem vreg_inj {v w : VReg} (h : v.ctorIdx = w.ctorIdx) : v = w := by
  rw [← VReg.ofNat_ctorIdx v, ← VReg.ofNat_ctorIdx w, h]

theorem lb_inj {v w : Lane} (hv : v.2 < 2) (hw : w.2 < 2) (h : lb v = lb w) : v = w := by
  have := congrArg (Nat.testBit · (32 + 2 * w.1.ctorIdx + w.2)) h
  simp only [lb, testBit_hb, decide_true, decide_eq_true_eq] at this
  exact Prod.ext (vreg_inj (by omega)) (by omega)

theorem lb_big (v : Lane) : 1 < lb v :=
  show 2 ^ 0 < 2 ^ (32 + 2 * v.1.ctorIdx + v.2) from Nat.pow_lt_pow_right (by decide) (by omega)

theorem lb_ne (v : Lane) : lb v ≠ 0 := by have := lb_big v; omega

theorem lor_l {a b k : Nat} (h : a.testBit k = true) : (Nat.lor a b).testBit k = true := by
  rw [show Nat.lor a b = a ||| b from rfl, Nat.testBit_or, h]; rfl

theorem lor_r {a b k : Nat} (h : b.testBit k = true) : (Nat.lor a b).testBit k = true := by
  rw [show Nat.lor a b = a ||| b from rfl, Nat.testBit_or, h, Bool.or_true]

/-- What a run of the code from `r` that ends in `r'`, as the inlined code's in `s'`, gives. -/
structure Out (x : BitVec 64) (σ σ' : T) (r r' s' : State) : Prop where
  sim : Sim σ'.D r' s'
  ok : Ok x σ' r'
  kept : KeptV σ.L σ.free r r'
  free : ∀ w l, hasV σ'.free w l = true → hasV σ.free w l = true
  L : σ'.L = σ.L

theorem Out.trans {x : BitVec 64} {σ σ₁ σ₂ : T} {r r₁ r₂ s₁ s₂ : State} (h : Out x σ σ₁ r r₁ s₁)
    (h' : Out x σ₁ σ₂ r₁ r₂ s₂) : Out x σ σ₂ r r₂ s₂ :=
  ⟨h'.sim, h'.ok, h.kept.trans (h.L ▸ h'.kept) h.free, fun w l hw => h.free w l (h'.free w l hw), h'.L.trans h.L⟩

/-- `c` runs as `c.inl`, and `c.inl` as `c`, from the state `σ` of the analysis to `σ'`. -/
structure Runs (c : Prog isa) (σ σ' : T) : Prop where
  out : ∀ x s t s' r, Exec isa c.inl s t s' → Sim σ.D r s → Ok x σ r → ∃ r', Exec isa c r t r' ∧ Out x σ σ' r r' s'
  back : ∀ x s t r r', Exec isa c r t r' → Sim σ.D r s → Ok x σ r → ∃ s', Exec isa c.inl s t s'

/-- A run of `c`, as one of `c.inl`. -/
theorem Runs.both {c : Prog isa} {σ σ' : T} (h : Runs c σ σ') {x : BitVec 64} {s r r' : State} {t : List Leak}
    (he : Exec isa c r t r') (hs : Sim σ.D r s) (hok : Ok x σ r) :
    ∃ s', Exec isa c.inl s t s' ∧ Out x σ σ' r r' s' := by
  obtain ⟨s', hi⟩ := h.back _ _ _ _ _ he hs hok
  obtain ⟨r'', he', o⟩ := h.out _ _ _ _ _ hi hs hok
  obtain ⟨-, rfl⟩ := VG.Exec.det he he'
  exact ⟨s', hi, o⟩

theorem Sim.symm {D : Nat} {r s : State} (h : Sim D r s) : Sim D s r :=
  ⟨fun q hq => (h.gpr q hq).symm, fun w l hl hw => (h.v w l hl hw).symm,
    fun hf => let ⟨a, b, c, d⟩ := h.fl hf; ⟨a.symm, b.symm, c.symm, d.symm⟩,
    h.sp.symm, h.dit.symm, h.mem.symm, h.rd.symm, h.wr.symm, h.syms.symm⟩

theorem Ok.mono {x : BitVec 64} {σ : T} {r : State} (h : Ok x σ r) {D : Nat}
    (hD : ∀ k, σ.D.testBit k = true → D.testBit k = true) : Ok x (σ.withD D) r :=
  ⟨hD _ h.bad, fun w l hw => hD _ (h.lane w l hw), h.free, h.inReg, h.inVec⟩

theorem runs_loop {b : Prog isa} {c : Cond} {f : T → Option T} (hf : ∀ σ σ', f σ = some σ' → Runs b σ σ')
    {σ σ' : T} (h : loopOk c f σ = some σ') : Runs (.loop b c) σ σ' := by
  simp only [loopOk, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, h⟩ := h
  cases hc : (sub a.D σ.D && Nat.beq a.lk σ.lk && Nat.beq a.free σ.free && Nat.beq (Nat.land a.D (creg c)) 0)
  · rw [hc] at h; cases h
  rw [hc, Bool.cond_true, Option.some.injEq] at h
  subst h
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
  replace h2 := Nat.eq_of_beq_eq_true h2
  replace h3 := Nat.eq_of_beq_eq_true h3
  have hb := hf _ _ ha
  have up : ∀ k, a.D.testBit k = true → σ.D.testBit k = true := fun k => sub_bit h1
  -- The state after a pass, as the one before it.
  have again : ∀ {x r r₁ s₁}, Out x σ a r r₁ s₁ → Sim σ.D r₁ s₁ ∧ Ok x σ r₁ := fun {x r r₁ s₁} o => by
    refine ⟨o.sim.mono up, ?_⟩
    have := o.ok.mono up
    rwa [show a.withD σ.D = σ by
      rw [T.withD, h2, h3, o.L]] at this
  have rot : ∀ {x r r₁ r₂ s₁ s₂}, Out x σ a r r₁ s₁ → Out x σ a r₁ r₂ s₂ → Out x σ a r r₂ s₂ := fun o o' =>
    ⟨o'.sim, o'.ok, o.kept.trans o'.kept fun _ _ h => h, o'.free, o'.L⟩
  refine ⟨fun x s t s' r he hs hok => ?_, fun x s t r r' he hs hok => ?_⟩
  · rw [show (Code.loop b c : Prog isa).inl = Code.loop b.inl c from rfl] at he
    generalize hp : (Code.loop b.inl c : Prog isa) = p at he
    induction he generalizing r with
    | loopExit hb' hc' =>
      cases hp
      obtain ⟨r', e, o⟩ := hb.out _ _ _ _ _ hb' hs hok
      exact ⟨r', .loopExit e ((eval_sim o.sim h4).trans hc'), o⟩
    | loopNext hb' hc' _ _ ih =>
      cases hp
      obtain ⟨r₁, e, o⟩ := hb.out _ _ _ _ _ hb' hs hok
      obtain ⟨s2, o2⟩ := again o
      obtain ⟨r₂, e', o'⟩ := ih _ s2 o2 rfl
      exact ⟨r₂, .loopNext e ((eval_sim o.sim h4).trans hc') e', rot o o'⟩
    | _ => cases hp
  · show ∃ s', Exec isa (Code.loop b.inl c) s t s'
    generalize hp : (Code.loop b c : Prog isa) = p at he
    induction he generalizing s with
    | loopExit hb' hc' =>
      cases hp
      obtain ⟨s', e, o⟩ := hb.both hb' hs hok
      exact ⟨s', .loopExit e ((eval_sim o.sim h4).symm.trans hc')⟩
    | loopNext hb' hc' _ _ ih =>
      cases hp
      obtain ⟨s₁, e, o⟩ := hb.both hb' hs hok
      obtain ⟨s2, o2⟩ := again o
      obtain ⟨s', e'⟩ := ih _ s2 o2 rfl
      exact ⟨s', .loopNext e ((eval_sim o.sim h4).symm.trans hc') e'⟩
    | _ => cases hp

theorem Runs.widen {c : Prog isa} {σ σ' : T} {D : Nat} (hD : ∀ k, σ.D.testBit k = true → D.testBit k = true)
    (h : Runs c (σ.withD D) σ') : Runs c σ σ' :=
  ⟨fun x s t s' r he hs hok =>
    let ⟨r', e, o⟩ := h.out x s t s' r he (hs.mono hD) (hok.mono hD)
    ⟨r', e, o.sim, o.ok, o.kept, o.free, o.L⟩,
   fun x s t r r' he hs hok => h.back x s t r r' he (hs.mono hD) (hok.mono hD)⟩

theorem runs_blk {l : List Instr} (hl : link l = none) {σ σ' : T} (h : chkBlk l σ = some σ') : Runs (.block l) σ σ' := by
  simp only [chkBlk, force_eq] at h
  generalize hm : (bif Nat.beq σ.lk 0 then X30 else 0) = m at h
  cases hz : Nat.beq (blk m l σ.D) 0
  case true => rw [hz] at h; cases h
  rw [hz, Bool.cond_false, Option.some.injEq] at h
  subst h
  have hi : (Code.block l : Prog isa).inl = .block l := by simp only [Code.inl, hl]
  refine ⟨fun x s t s' r he hs hok => ?_, fun x s t r r' he hs hok => ?_⟩
  · rw [hi] at he
    cases he with | block he =>
    obtain ⟨r', e, s1, x1, kv, gv, hx⟩ := blk_sim hok.bad (Nat.ne_of_beq_eq_false hz) hs he
    refine ⟨r', .block e, s1, ⟨hx, fun w l hw => gv w l (hok.lane w l hw), hok.free, fun h => ?_, fun v hl hv => ?_⟩,
      fun w l hl hw _ => kv w l hl (hok.lane w l hw), fun _ _ h => h, rfl⟩
    · rw [show σ.lk = 0 from h] at hm
      exact (x1 hm.symm).trans (hok.inReg h)
    · obtain ⟨a, b, c⟩ := hok.inVec v hl hv
      exact ⟨(kv _ _ hl (hok.lane _ _ b)).trans a, b, c⟩
  · rw [hi]
    cases he with | block he =>
    obtain ⟨s', e, -⟩ := blk_sim hok.bad (Nat.ne_of_beq_eq_false hz) hs.symm he
    exact ⟨s', .block e⟩

theorem runs_restore {v : Lane} (hl : v.2 < 2) {σ : T} (hc : σ.lk = lb v) :
    Runs (.block [.umov .x .x30 v.1 v.2]) σ ⟨Nat.lor σ.D X30, 0, σ.free, σ.L⟩ := by
  have hi : (Code.block [.umov .x .x30 v.1 v.2] : Prog isa).inl = .block [] := by
    simp only [Code.inl, link, show Nat.blt v.2 2 = true from Nat.blt_eq.mpr hl, Bool.cond_true]
  refine ⟨fun x s t s' r he hs hok => ?_, fun x s t r r' he hs hok => ?_⟩ <;> rw [hi] at *
  · obtain ⟨a, b, c⟩ := hok.inVec v hl hc
    cases he with | block he =>
    cases he
    refine ⟨r.write .x .x30 x, .block ?_, ?_, ⟨lor_l hok.bad, fun w l hw => lor_l (hok.lane w l hw), hok.free, fun _ => ?_,
      fun v _ h => absurd h.symm (lb_ne v)⟩, fun _ _ _ _ _ => rfl, fun _ _ h => h, rfl⟩
    · have : exec (.umov .x .x30 v.1 v.2) r = some (r.write .x .x30 x) := by
        have hk : v.2 * Size.x.bits < 128 := by simp only [Size.bits]; omega
        simp only [reduceExec, hk, ↓reduceIte]
        rw [← a]
      simp only [execBlock, this, Option.map_some]; rfl
    · refine { hs.mono (D' := Nat.lor σ.D X30) fun _ h => lor_l h with gpr := fun q hq => ?_ }
      have : q ≠ .x30 := by
        rintro rfl
        rw [hasG, lor_r (by rfl)] at hq
        cases hq
      simp only [State.write, this, ite_false]
      refine hs.gpr q ?_
      cases hd : hasG σ.D q
      · rfl
      · rw [hasG, lor_l hd] at hq; cases hq
    · simp [State.write]
  · cases he with | block he =>
    simp only [execBlock] at he
    refine ⟨s, ?_⟩
    split at he
    · cases he
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
      rw [← he.2]
      exact .block rfl

theorem runs_keep {v : Lane} (hl : v.2 < 2) {σ : T} (h0 : σ.lk = 0) (hfr : sub (lb v) σ.free = true) :
    Runs (.block [.vop (.ins .d2 v.1 v.2 .x30)]) σ ⟨σ.D, lb v, dif σ.free (lb v), σ.L⟩ := by
  have hi : (Code.block [.vop (.ins .d2 v.1 v.2 .x30)] : Prog isa).inl = .block [] := by
    simp only [Code.inl, link, show Nat.blt v.2 2 = true from Nat.blt_eq.mpr hl, Bool.cond_true]
  refine ⟨fun x s t s' r he hs hok => ?_, fun x s t r r' he hs hok => ?_⟩ <;> rw [hi] at *
  · cases he with | block he =>
    cases he
    have hx := hok.inReg h0
    have hL := hok.free _ _ (hasV_lb hfr)
    refine ⟨r.setV v.1 (setLane (r.v v.1) 64 v.2 x), .block ?_, ?_, ⟨hok.bad, hok.lane, fun w l hw => ?_,
      fun h => absurd h (lb_ne v), fun w hw2 hw => ?_⟩, fun w l hl' hw hf => ?_, fun w l hw => ?_, rfl⟩
    · have : exec (.vop (.ins .d2 v.1 v.2 .x30)) r = some (r.setV v.1 (setLane (r.v v.1) 64 v.2 x)) := by
        simp only [reduceExec, reduceVOpEval, hl, ↓reduceIte, Option.map_some, hx]
      simp only [execBlock, this, Option.map_some]; rfl
    · refine { hs with v := fun w l hl' hw => ?_ }
      simp only [half, State.setV]
      split
      · rename_i e
        subst e
        rw [extract_setLane64 _ _ hl hl']
        split
        · rename_i e
          subst e
          rw [hok.lane _ _ hL] at hw
          cases hw
        · exact hs.v _ l hl' hw
      · exact hs.v w l hl' hw
    · rw [hasV, testBit_dif, Bool.and_eq_true] at hw; exact hok.free w l hw.1
    · obtain rfl := lb_inj hl hw2 hw
      refine ⟨?_, hL, by rw [hasV, testBit_dif, lb, testBit_hb]; simp⟩
      rw [half, RegUpd.v_setV_self, extract_setLane64 _ _ hl hl, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    · simp only [half, State.setV]
      split
      · rename_i e
        subst e
        rw [extract_setLane64 _ _ hl hl']
        split
        · rename_i e
          subst e
          rw [hasV_lb hfr] at hf
          cases hf
        · rfl
      · rfl
    · rw [hasV, testBit_dif, Bool.and_eq_true] at hw; exact hw.1
  · cases he with | block he =>
    simp only [execBlock] at he
    refine ⟨s, ?_⟩
    split at he
    · cases he
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
      rw [← he.2]
      exact .block rfl

/-- The state a call starts in. -/
theorem sim_call {D : Nat} {r s : State} (hs : Sim D r s) : Sim (Nat.lor D CALL) r.callEntry s := by
  have cb : ∀ k, CALL.testBit k = (decide (k = 16) || decide (k = 17) || decide (k = 28) || decide (k = 29)) := fun k => by
    rw [show CALL = 2 ^ 16 ||| 2 ^ 17 ||| 2 ^ 28 ||| 2 ^ 29 from rfl]
    simp only [Nat.testBit_or, Nat.testBit_two_pow, eq_comm]
  have hor : ∀ k, (Nat.lor D CALL).testBit k = false → D.testBit k = false ∧ CALL.testBit k = false := fun k hk => by
    rw [show Nat.lor D CALL = D ||| CALL from rfl, Nat.testBit_or, Bool.or_eq_false_iff] at hk; exact hk
  refine { hs with gpr := fun q hq => ?_, v := fun w l hl hw => hs.v w l hl (hor _ hw).1, fl := fun hf => ?_ }
  · obtain ⟨a, b⟩ := hor _ hq
    have h1 : q ≠ .x30 := by rintro rfl; rw [cb] at b; revert b; decide
    have h2 : q ≠ .x16 := by rintro rfl; rw [cb] at b; revert b; decide
    have h3 : q ≠ .x17 := by rintro rfl; rw [cb] at b; revert b; decide
    simp only [State.callEntry, h1, h2, h3, ite_false]
    exact hs.gpr q a
  · have := (hor _ hf).2
    rw [cb] at this; exact absurd this (by decide)

theorem call_trace (t : List Leak) (r r' : State) :
    (isa.callAddrs r).map Leak.addr ++ t ++ (isa.retAddrs r').map Leak.addr = t := by
  show [] ++ t ++ [] = t
  simp

theorem runs_call {n : String} {b : Prog isa} {σ a : T} (h0 : σ.lk ≠ 0)
    (hb : Runs b ⟨Nat.lor σ.D CALL, 0, σ.free, σ.L⟩ a) (hz : a.lk = 0) : Runs (.call n b) σ (σ.withD a.D) := by
  have entry : ∀ {x s r}, Sim σ.D r s → Ok x σ r → Sim (Nat.lor σ.D CALL) r.callEntry s ∧
      Ok (r.callEntry.gpr .x30) ⟨Nat.lor σ.D CALL, 0, σ.free, σ.L⟩ r.callEntry := fun hs hok =>
    ⟨sim_call hs, lor_l hok.bad, fun w l hw => lor_l (hok.lane w l hw), hok.free, fun _ => rfl,
      fun v _ hv => absurd hv.symm (lb_ne v)⟩
  refine ⟨fun x s t s' r he hs hok => ?_, fun x s t r r' he hs hok => ?_⟩
  · obtain ⟨hs₁, hok₁⟩ := entry hs hok
    obtain ⟨r₂, e, o⟩ := hb.out _ s t s' _ he hs₁ hok₁
    have hret : isa.ret r.callEntry r₂ = some r₂ := by
      show ret r.callEntry r₂ = some r₂
      rw [ret, ite_eq_left_of_eq_true _ _ (eq_true (o.ok.inReg hz))]
    have e' := Exec.call (name := n) (show isa.call r = some r.callEntry from rfl) e hret
    rw [call_trace] at e'
    refine ⟨r₂, e', o.sim, ⟨o.ok.bad, fun w l hw => o.ok.lane w l (by rw [o.L]; exact hw), hok.free,
      fun h => absurd h h0, fun v hl hv => ?_⟩, o.kept, fun _ _ h => h, rfl⟩
    obtain ⟨a', b', c'⟩ := hok.inVec v hl hv
    exact ⟨(o.kept _ _ hl b' c').trans a', b', c'⟩
  · obtain ⟨hs₁, hok₁⟩ := entry hs hok
    cases he with
    | call h₁ hb' hr =>
      cases h₁
      rw [call_trace]
      exact hb.back _ s _ _ _ hb' hs₁ hok₁

theorem chk_runs : ∀ (c : Prog isa) {σ σ' : T}, chk c σ = some σ' → Runs c σ σ'
  | .block l, σ, σ', h => by
    rw [chk] at h
    cases hl : link l with
    | none =>
      rw [hl] at h
      exact runs_blk hl h
    | some p =>
      rw [hl] at h
      obtain ⟨b, v⟩ := p
      cases b
      · obtain ⟨rfl, hl2⟩ := link_some.2 hl
        simp only [force_eq] at h
        cases hc : Nat.beq σ.lk (lb v)
        · rw [hc] at h; cases h
        rw [hc, Bool.cond_true, Option.some.injEq] at h
        subst h
        exact runs_restore hl2 (Nat.eq_of_beq_eq_true hc)
      · obtain ⟨rfl, hl2⟩ := link_some.1 hl
        simp only at h
        cases hc : (Nat.beq σ.lk 0 && sub (lb v) σ.free)
        · rw [hc] at h; cases h
        rw [hc, Bool.cond_true, Option.some.injEq] at h
        subst h
        simp only [Bool.and_eq_true] at hc
        exact runs_keep hl2 (Nat.eq_of_beq_eq_true hc.1) hc.2
  | .seq a b, σ, σ', h => by
    rw [chk, Option.bind_eq_some_iff] at h
    obtain ⟨σ₁, ha, hb⟩ := h
    have ra := chk_runs a ha
    have rb := chk_runs b hb
    refine ⟨fun x s t s' r he hs hok => ?_, fun x s t r r' he hs hok => ?_⟩
    · cases he with | seq h₁ h₂ =>
      obtain ⟨r₁, e₁, o₁⟩ := ra.out _ _ _ _ _ h₁ hs hok
      obtain ⟨r₂, e₂, o₂⟩ := rb.out _ _ _ _ _ h₂ o₁.sim o₁.ok
      exact ⟨r₂, .seq e₁ e₂, o₁.trans o₂⟩
    · cases he with | seq h₁ h₂ =>
      obtain ⟨s₁, e₁, o₁⟩ := ra.both h₁ hs hok
      obtain ⟨s₂, e₂⟩ := rb.back _ _ _ _ _ h₂ o₁.sim o₁.ok
      exact ⟨s₂, .seq e₁ e₂⟩
  | .ite c t e, σ, σ', h => by
    rw [chk] at h
    cases hc : Nat.beq (Nat.land σ.D (creg c)) 0
    · rw [hc] at h; cases h
    rw [hc, Bool.cond_true, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, h⟩ := h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨b, hb, h⟩ := h
    simp only [join, force_eq] at h
    cases hj : (Nat.beq a.lk b.lk && (Nat.beq a.free b.free && Nat.beq a.L b.L))
    · rw [hj] at h; cases h
    rw [hj, Bool.cond_true, Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true] at hj
    have h2 := Nat.eq_of_beq_eq_true hj.1
    have h3 := Nat.eq_of_beq_eq_true hj.2.1
    have h4 := Nat.eq_of_beq_eq_true hj.2.2
    have rt := chk_runs t ha
    have re := chk_runs e hb
    refine ⟨fun x s t' s' r he hs hok => ?_, fun x s t' r r' he hs hok => ?_⟩
    · cases he with
      | iteT hc' he =>
        obtain ⟨r', e', o⟩ := rt.out _ _ _ _ _ he hs hok
        exact ⟨r', .iteT ((eval_sim hs hc).trans hc') e', o.sim.mono fun _ => lor_l, o.ok.mono fun _ => lor_l,
          o.kept, o.free, o.L⟩
      | iteF hc' he =>
        obtain ⟨r', e', o⟩ := re.out _ _ _ _ _ he hs hok
        have e0 : a.withD (Nat.lor a.D b.D) = b.withD (Nat.lor a.D b.D) := by rw [T.withD, T.withD, h2, h3, h4]
        rw [e0]
        exact ⟨r', .iteF ((eval_sim hs hc).trans hc') e', o.sim.mono fun _ => lor_r, o.ok.mono fun _ => lor_r,
          o.kept, o.free, o.L⟩
    · cases he with
      | iteT hc' he =>
        obtain ⟨s', e'⟩ := rt.back _ _ _ _ _ he hs hok
        exact ⟨s', .iteT ((eval_sim hs hc).symm.trans hc') e'⟩
      | iteF hc' he =>
        obtain ⟨s', e'⟩ := re.back _ _ _ _ _ he hs hok
        exact ⟨s', .iteF ((eval_sim hs hc).symm.trans hc') e'⟩
  | .loop b c, σ, σ', h => by
    rw [chk, Option.bind_eq_some_iff] at h
    obtain ⟨a, _, h⟩ := h
    cases hs : sub a.D σ.D
    · rw [hs, Bool.cond_false, force_eq] at h
      exact (runs_loop (fun _ _ h => chk_runs b h) h).widen fun _ => lor_l
    · rw [hs, Bool.cond_true] at h
      exact runs_loop (fun _ _ h => chk_runs b h) h
  | .call n b, σ, σ', h => by
    rw [chk] at h
    cases h0 : Nat.beq σ.lk 0
    case true => rw [h0] at h; cases h
    rw [h0, Bool.cond_false, force_eq, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, h⟩ := h
    cases hz : Nat.beq a.lk 0
    · rw [hz] at h; cases h
    rw [hz, Bool.cond_true, Option.some.injEq] at h
    subst h
    exact runs_call (Nat.ne_of_beq_eq_false h0) (chk_runs b ha) (Nat.eq_of_beq_eq_true hz)
  | .frame .., _, _, h => by rw [chk] at h; cases h
  | .icall .., _, _, h => by rw [chk] at h; cases h

/-! ## Whole functions -/

/-- The bits of the halves `vs`. -/
def lanes (vs : List Lane) : Nat := vs.foldr (fun v m => Nat.lor (lb v) m) 0

theorem lanes_bit (vs : List Lane) (k : Nat) :
    (lanes vs).testBit k = vs.any fun v => decide (32 + 2 * v.1.ctorIdx + v.2 = k) := by
  unfold lanes
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.foldr_cons, show ∀ a b, Nat.lor a b = a ||| b from fun _ _ => rfl, Nat.testBit_or, ih, lb, testBit_hb,
      List.any_cons]

/-- The state on entry: the link register in `x30`, and the halves `vs` free to keep it. -/
def init (vs : List Lane) : T := ⟨Nat.lor (Nat.lor BAD X30) (lanes vs), 0, lanes vs, lanes vs⟩

/-- The state before code inside a function, where `x30` is what it is in the code with its calls in place. -/
def initK (vs : List Lane) : T := ⟨Nat.lor BAD (lanes vs), 0, lanes vs, lanes vs⟩

/-- `c` may be run as its inlined form: the analysis succeeds, and leaves dirty only what a call does and
the halves `vs`, not preserved ones. -/
noncomputable def ok (vs : List Lane) (c : Prog isa) : Bool :=
  vs.all (fun v => Nat.blt v.2 2) && Nat.beq (Nat.land (lanes vs) (lanes (preservedV.map fun v => (v, 0)))) 0 &&
  ((chk c (init vs)).any fun a => Nat.beq a.lk 0 && sub a.D (Nat.lor (Nat.lor BAD CALL) (lanes vs)))

/-- `ok` for code inside a function. -/
noncomputable def okK (vs : List Lane) (c : Prog isa) : Bool :=
  vs.all (fun v => Nat.blt v.2 2) &&
  ((chk c (initK vs)).any fun a => Nat.beq a.lk 0 && sub a.D (Nat.lor (Nat.lor BAD CALL) (lanes vs)))

/-- `r` is `s` but for what calls leave unknown, and the halves `vs` of vector registers. -/
structure End (vs : List Lane) (r s : State) : Prop where
  gpr : ∀ q, q ≠ .x16 → q ≠ .x17 → q ≠ .x30 → r.gpr q = s.gpr q
  v : ∀ w l, l < 2 → (w, l) ∉ vs → half r w l = half s w l
  sp : r.sp = s.sp
  dit : r.dit = s.dit
  mem : r.mem = s.mem
  rd : r.rd = s.rd
  wr : r.wr = s.wr

theorem end_of {vs : List Lane} (hvs : ∀ v ∈ vs, v.2 < 2) {D : Nat} {r s : State} (hs : Sim D r s)
    (h : sub D (Nat.lor (Nat.lor BAD CALL) (lanes vs)) = true) : End vs r s := by
  generalize hM : Nat.lor BAD CALL = M at h
  have cl : ∀ k, D.testBit k = true → M.testBit k = true ∨ (lanes vs).testBit k = true := fun k hk => by
    have := sub_bit h hk
    rwa [show ∀ a b, Nat.lor a b = a ||| b from fun _ _ => rfl, Nat.testBit_or, Bool.or_eq_true] at this
  refine ⟨fun q h1 h2 h3 => hs.gpr q ?_, fun w l hl hw => hs.v w l hl ?_, hs.sp, hs.dit, hs.mem, hs.rd, hs.wr⟩
  · rw [Bool.eq_false_iff]
    intro hq
    rcases cl _ hq with hq | hq
    · subst hM; revert hq; cases q <;> simp at h1 h2 h3 <;> decide
    · rw [lanes_bit, List.any_eq_true] at hq
      obtain ⟨v, _, hv⟩ := hq
      have : q.ctorIdx < 32 := by cases q <;> decide
      simp at hv; omega
  · rw [Bool.eq_false_iff]
    intro hq
    rcases cl _ hq with hq | hq
    · have hlt : ∀ k, 32 ≤ k → M.testBit k = false := fun k hk =>
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show M < 2 ^ 32 by subst hM; decide)
          (Nat.pow_le_pow_right (by decide) hk))
      rw [hlt _ (by omega)] at hq
      cases hq
    · rw [lanes_bit, List.any_eq_true] at hq
      obtain ⟨v, hv, he⟩ := hq
      simp only [decide_eq_true_eq] at he
      -- A lane's number may not be below 2: `hvs`.
      have h2 := hvs v hv
      exact hw (by
        rw [show (w, l) = v from Prod.ext (vreg_inj (show w.ctorIdx = v.1.ctorIdx by omega)) (show l = v.2 by omega)]
        exact hv)

/-- A run of the code with its calls in place gives one of the code, which leaks the same and ends in the same
state, but for what calls leave unknown. -/
theorem _root_.VG.AArch64.Exec.of_inl {vs : List Lane} {c : Prog isa} (h : ok vs c = true) {s s' : State}
    {t : List Leak} (he : Exec isa c.inl s t s') :
    ∃ r, Exec isa c s t r ∧ End vs r s' ∧ r.gpr .x30 = s.gpr .x30 := by
  simp only [ok, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨hvs, -⟩, h⟩ := h
  cases hc : chk c (init vs) with
  | none => rw [hc] at h; cases h
  | some a =>
    rw [hc, Option.any_some, Bool.and_eq_true] at h
    obtain ⟨r, e, o⟩ := (chk_runs c hc).out (s.gpr .x30) s t s' s he (Sim.refl _ _)
      ⟨lor_l (by rfl), fun w l hw => lor_r hw, fun _ _ h => h, fun _ => rfl, fun v _ hv => absurd hv.symm (lb_ne v)⟩
    exact ⟨r, e, end_of hvs o.sim h.2, o.ok.inReg (Nat.eq_of_beq_eq_true h.1)⟩

theorem ok_initK {vs : List Lane} (s : State) : Ok (s.gpr .x30) (initK vs) s :=
  ⟨lor_l (by rfl), fun w l hw => lor_r hw, fun _ _ h => h, fun _ => rfl, fun v _ hv => absurd hv.symm (lb_ne v)⟩

/-- `Exec.of_inl` for code inside a function. -/
theorem _root_.VG.AArch64.Exec.of_inlK {vs : List Lane} {c : Prog isa} (h : okK vs c = true) {s s' : State}
    {t : List Leak} (he : Exec isa c.inl s t s') :
    ∃ r, Exec isa c s t r ∧ End vs r s' ∧ r.gpr .x30 = s.gpr .x30 := by
  simp only [okK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at h
  obtain ⟨hvs, h⟩ := h
  cases hc : chk c (initK vs) with
  | none => rw [hc] at h; cases h
  | some a =>
    rw [hc, Option.any_some, Bool.and_eq_true] at h
    obtain ⟨r, e, o⟩ := (chk_runs c hc).out (s.gpr .x30) s t s' s he (Sim.refl _ _) (ok_initK s)
    exact ⟨r, e, end_of hvs o.sim h.2, o.ok.inReg (Nat.eq_of_beq_eq_true h.1)⟩

/-- A run of the code gives one of the code with its calls in place, which leaks the same. -/
theorem _root_.VG.AArch64.Exec.to_inlK {vs : List Lane} {c : Prog isa} (h : okK vs c = true) {s s' : State}
    {t : List Leak} (he : Exec isa c s t s') : ∃ r, Exec isa c.inl s t r := by
  simp only [okK, Bool.and_eq_true] at h
  replace h := h.2
  cases hc : chk c (initK vs) with
  | none => rw [hc] at h; cases h
  | some a => exact (chk_runs c hc).back _ _ _ _ _ he (Sim.refl _ _) (ok_initK s)

theorem End.abi {vs : List Lane} {r s s₀ : State} (h : End vs r s) (hx : r.gpr .x30 = s₀.gpr .x30)
    (hv : ∀ w ∈ preservedV, (w, 0) ∉ vs) (ha : abiPreserved s₀ s) : abiPreserved s₀ r := by
  refine ⟨fun q hq => ?_, h.sp.trans ha.2.1, fun w hw => (h.v w 0 (by decide) (hv w hw)).trans (ha.2.2 w hw)⟩
  by_cases h30 : q = .x30
  · rw [h30]; exact hx
  · rw [h.gpr q (by rintro rfl; revert hq; decide) (by rintro rfl; revert hq; decide) h30]; exact ha.1 q hq

/-- The postcondition does not tell apart two ends that differ only in what calls leave unknown. -/
def PostOk (vs : List Lane) (k : Contract isa) : Prop := ∀ s s' r, End vs r s' → k.post s s' → k.post s r

theorem postOk_sig {vs : List Lane} {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))} :
    PostOk vs (sig.contract abi pre post wa stack leak) := by
  intro s s' r he h
  simp only [Sig.contract] at h ⊢
  split at h
  · exact h
  · rename_i vals hv
    have e1 : abi.ret r = abi.ret s' := he.gpr _ (by decide) (by decide) (by decide)
    have e2 : abi.mem r = abi.mem s' := he.mem
    have e3 : abi.mode r = abi.mode s' := by
      show (if r.dit then 1 else 0) = (if s'.dit then 1 else 0); rw [he.dit]
    simpa only [e1, e2, e3] using h

end VG.AArch64.Dirty

namespace VG.AArch64

/-- Code is verified if the code with its calls in place, which `b` is, is. -/
theorem Verified.of_inl {c b : Prog isa} {k : Contract isa} (vs : List Dirty.Lane) (hv : Verified target b k)
    (hb : c.inl.nrm = b.nrm) (hc : Dirty.ok vs c = true) (hp : Dirty.PostOk vs k) : Verified target c k := by
  obtain ⟨hcor, hct, hsat⟩ := hv
  have run : ∀ {s t s'}, Exec isa b s t s' → ∃ r, Exec isa c s t r ∧ Dirty.End vs r s' ∧ r.gpr .x30 = s.gpr .x30 :=
    fun he => Exec.of_inl hc ((Exec.nrm _).mp (hb ▸ (Exec.nrm _).mpr he))
  have hpv : ∀ w ∈ preservedV, (w, 0) ∉ vs := fun w hw hm => by
    simp only [Dirty.ok, Bool.and_eq_true] at hc
    have h1 : (Dirty.lanes vs).testBit (32 + 2 * w.ctorIdx) = true := by
      rw [Dirty.lanes_bit, List.any_eq_true]; exact ⟨_, hm, by simp⟩
    have h2 : (Dirty.lanes (preservedV.map fun v => (v, 0))).testBit (32 + 2 * w.ctorIdx) = true := by
      rw [Dirty.lanes_bit, List.any_eq_true]; exact ⟨_, List.mem_map_of_mem hw, by simp⟩
    rw [Dirty.Clean.bit (D := Dirty.lanes vs) (Nat.eq_of_beq_eq_true hc.1.2) h2] at h1
    cases h1
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpb e₁ e₂ => ?_, hsat⟩
  · obtain ⟨t, s', he, ha, hpo⟩ := hcor s hs
    obtain ⟨r, er, hend, hx⟩ := run he
    exact ⟨t, r, er, hend.abi hx hpv ha, hp s s' r hend hpo⟩
  · obtain ⟨u₁, s₁'', f₁, -⟩ := hcor s₁ h₁
    obtain ⟨u₂, s₂'', f₂, -⟩ := hcor s₂ h₂
    obtain ⟨r₁, g₁, -⟩ := run f₁
    obtain ⟨r₂, g₂, -⟩ := run f₂
    obtain ⟨rfl, -⟩ := VG.Exec.det e₁ g₁
    obtain ⟨rfl, -⟩ := VG.Exec.det e₂ g₂
    exact hct s₁ s₂ _ _ _ _ h₁ h₂ hpb f₁ f₂

/-- What code inside a function does, from what it does with its calls in place. -/
theorem WP.of_inlK {c b : Prog isa} (vs : List Dirty.Lane) (hb : c.inl.nrm = b.nrm) (hc : Dirty.okK vs c = true)
    {s : State} {Q : State → Prop} (h : WP isa b s Q) :
    WP isa c s fun r => ∃ s', Q s' ∧ Dirty.End vs r s' ∧ r.gpr .x30 = s.gpr .x30 := by
  obtain ⟨t, s', he, hq⟩ := h
  obtain ⟨r, er, hend, hx⟩ := Exec.of_inlK hc ((Exec.nrm _).mp (hb ▸ (Exec.nrm _).mpr he))
  exact ⟨t, r, er, s', hq, hend, hx⟩

/-- Two runs of code inside a function leak the same, if two of the code with its calls in place do. -/
theorem RelCT.of_inlK {c b : Prog isa} (vs : List Dirty.Lane) (hb : c.inl.nrm = b.nrm) (hc : Dirty.okK vs c = true)
    {P : State → State → Prop} (h : RelCT isa P b fun _ _ => True) : RelCT isa P c fun _ _ => True := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  obtain ⟨r₁, g₁⟩ := Exec.to_inlK hc e₁
  obtain ⟨r₂, g₂⟩ := Exec.to_inlK hc e₂
  exact ⟨(h _ _ _ _ _ _ hp ((Exec.nrm _).mp (hb ▸ (Exec.nrm _).mpr g₁))
    ((Exec.nrm _).mp (hb ▸ (Exec.nrm _).mpr g₂))).1, trivial⟩

end VG.AArch64
