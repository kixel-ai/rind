module

public import VerifiedGarbage.Proof.Fe58.AArch64.Model
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Data
import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.FastEnv
import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Certificate
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Kernel
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Omega

/-!
# Straight-line code on the area, compared through a certificate

Two blocks of scalar code on the area (`M`, `ex`), one a rescheduling of the
other with its registers allocated again, compute the same words if a run of
each over names of values gives each word the same name. A name is a node of a
certificate (`Tree Node`): a word of the area as it was (`Node.inp`), or an
operation of others named before it (`Node.app`). The certificate, and which
node each operation of each block makes (its witnesses), are untrusted: `build`
makes them, and `check` checks them while it runs both blocks (`eval`), which
the kernel evaluates. A register holds a node, or an address in the area
(`AV.p`, from `x0` and immediates), through which the code loads and stores.

`check_ok` says what `check` gives: both blocks run, and the second ends with
the words `obs` as the first does, the registers `keep` and the words from `nw`
on as they were. `T.transfer` takes a property of the first block's end to one
of the second's.
-/

@[expose] public section

namespace VG.Proof.Fe58.AArch64.Sym

open VG VG.AArch64 VG.Proof.Fe58.AArch64
open VG.Proof.Weierstrass.AArch64.Forward (Tree regKey balanced)

/-! ## Operations -/

/-- A scalar operation of `ex`. -/
inductive Op where
  | add | sub | adds | adcs | subs | sbcs | adc | sbc | csel
  | and | orr | eor | mul | umulh
  | extr (l : Nat) | lsr (s : Nat) | lsl (s : Nat)
  | movz (i : BitVec 16) | movn (i : BitVec 16)
  deriving DecidableEq, Repr

/-- The instruction of the operation, its result in `d`. -/
def Op.instr : Op → Reg → Reg → Reg → Instr
  | .add, d, n, k => .add .x d n k
  | .sub, d, n, k => .sub .x d n k
  | .adds, d, n, k => .adds .x d n k
  | .adcs, d, n, k => .adcs .x d n k
  | .subs, d, n, k => .subs .x d n k
  | .sbcs, d, n, k => .sbcs .x d n k
  | .adc, d, n, k => .adc .x d n k
  | .sbc, d, n, k => .sbc .x d n k
  | .csel, d, n, k => .csel .x d n k
  | .and, d, n, k => .logic .and .x d n k
  | .orr, d, n, k => .logic .orr .x d n k
  | .eor, d, n, k => .logic .eor .x d n k
  | .mul, d, n, k => .mul .x d n k
  | .umulh, d, n, k => .umulh d n k
  | .extr l, d, n, k => .extr .x d n k l
  | .lsr s, d, n, _ => .lsr .x d n s
  | .lsl s, d, n, _ => .lsl .x d n s
  | .movz i, d, _, _ => .movz .x d i 0
  | .movn i, d, _, _ => .movn .x d i 0

def Op.valid : Op → Bool
  | .extr l => decide (l < 64)
  | .lsr s | .lsl s => decide (s < 64)
  | _ => true

/-- Whether it sets the carry. -/
def Op.flags : Op → Bool
  | .adds | .adcs | .subs | .sbcs => true
  | _ => false

def Op.useA : Op → Bool
  | .movz _ | .movn _ => false
  | _ => true

def Op.useB : Op → Bool
  | .lsr _ | .lsl _ | .movz _ | .movn _ => false
  | _ => true

def Op.useC : Op → Bool
  | .adcs | .sbcs | .adc | .sbc | .csel => true
  | _ => false

/-- `M.awc`'s sum and carry. -/
def awc (x y : BitVec 64) (c : Bool) : BitVec 64 × Bool :=
  (x + y + BitVec.ofNat 64 c.toNat, decide (2 ^ 64 ≤ x.toNat + y.toNat + c.toNat))

/-- The result, and the carry it sets. -/
def Op.eval : Op → BitVec 64 → BitVec 64 → Bool → BitVec 64 × Bool
  | .add, x, y, _ => (x + y, false)
  | .sub, x, y, _ => (x - y, false)
  | .adds, x, y, _ => awc x y false
  | .adcs, x, y, c => awc x y c
  | .subs, x, y, _ => awc x (~~~y) true
  | .sbcs, x, y, c => awc x (~~~y) c
  | .adc, x, y, c => (x + y + BitVec.ofNat 64 c.toNat, false)
  | .sbc, x, y, c => (x + ~~~y + BitVec.ofNat 64 c.toNat, false)
  | .csel, x, y, c => (if c then x else y, false)
  | .and, x, y, _ => (x &&& y, false)
  | .orr, x, y, _ => (x ||| y, false)
  | .eor, x, y, _ => (x ^^^ y, false)
  | .mul, x, y, _ => (x * y, false)
  | .umulh, x, y, _ => (BitVec.ofNat 64 (x.toNat * y.toNat / 2 ^ 64), false)
  | .extr l, x, y, _ => ((x ++ y).extractLsb' l 64, false)
  | .lsr s, x, _, _ => (x >>> s, false)
  | .lsl s, x, _, _ => (x <<< s, false)
  | .movz i, _, _, _ => (i.setWidth 64, false)
  | .movn i, _, _, _ => (~~~i.setWidth 64, false)

/-- The state after the operation's instruction, of result `r`. -/
def Op.res (op : Op) (d : Reg) (m : M) (r : BitVec 64 × Bool) : M :=
  if op.flags then { m.set d r.1 with c := r.2 } else m.set d r.1

theorem ex_alu (b : Area) {op : Op} (hv : op.valid = true) (d n k : Reg) (m : M) :
    ex b (op.instr d n k) m = some (op.res d m (op.eval (m.g n) (m.g k) m.c)) := by
  cases op <;> simp only [Op.valid, decide_eq_true_eq] at hv <;>
    simp [ex, Op.instr, Op.res, Op.eval, Op.flags, awc, M.awc, hv]

theorem Op.eval_congr (op : Op) {x x' y y' : BitVec 64} {c c' : Bool} (hx : op.useA = true → x = x')
    (hy : op.useB = true → y = y') (hc : op.useC = true → c = c') : op.eval x y c = op.eval x' y' c' := by
  cases op <;> simp only [Op.useA, Op.useB, Op.useC, forall_const, Bool.false_eq_true, false_implies] at hx hy hc <;>
    simp only [Op.eval, hx, hy, hc]

/-- An injective number of an operation. -/
def Op.code : Op → Nat
  | .add => 0 | .sub => 1 | .adds => 2 | .adcs => 3 | .subs => 4 | .sbcs => 5 | .adc => 6 | .sbc => 7
  | .csel => 8 | .and => 9 | .orr => 10 | .eor => 11 | .mul => 12 | .umulh => 13
  | .extr l => 14 + 32 * l | .lsr s => 15 + 32 * s | .lsl s => 16 + 32 * s
  | .movz i => 17 + 32 * i.toNat | .movn i => 18 + 32 * i.toNat

def Op.ofCode (c : Nat) : Op :=
  match c % 32 with
  | 0 => .add | 1 => .sub | 2 => .adds | 3 => .adcs | 4 => .subs | 5 => .sbcs | 6 => .adc | 7 => .sbc
  | 8 => .csel | 9 => .and | 10 => .orr | 11 => .eor | 12 => .mul | 13 => .umulh
  | 14 => .extr (c / 32) | 15 => .lsr (c / 32) | 16 => .lsl (c / 32)
  | 17 => .movz (BitVec.ofNat 16 (c / 32)) | _ => .movn (BitVec.ofNat 16 (c / 32))

theorem Op.ofCode_code (op : Op) : Op.ofCode op.code = op := by
  cases op with
  | extr l | lsr l | lsl l =>
    simp only [Op.code, Op.ofCode]
    rw [show (_ + 32 * l) % 32 = _ from Nat.add_mul_mod_self_left _ 32 l]
    simp only []
    rw [show (_ + 32 * l) / 32 = l by omega_using []]
  | movz i | movn i =>
    simp only [Op.code, Op.ofCode]
    rw [show (_ + 32 * i.toNat) % 32 = _ from Nat.add_mul_mod_self_left _ 32 _]
    simp only []
    rw [show (_ + 32 * i.toNat) / 32 = i.toNat by omega_using [], BitVec.ofNat_toNat, BitVec.setWidth_eq]
  | _ => rfl

theorem Op.code_inj {a b : Op} (h : a.code = b.code) : a = b := by
  rw [← Op.ofCode_code a, h, Op.ofCode_code]

/-! ## Certificates -/

/-- A value: word `k` of the area as it was, or an operation of values named before. -/
inductive Node where
  | inp (k : Nat)
  | app (op : Op) (a b f : Nat)
  deriving DecidableEq, Repr

def Node.isApp (op : Op) (a b f : Nat) : Node → Bool
  | .app o x y z => Nat.beq o.code op.code && Nat.beq x a && Nat.beq y b && Nat.beq z f
  | .inp _ => false

theorem Node.isApp_eq {n : Node} {op : Op} {a b f : Nat} (h : n.isApp op a b f = true) : n = .app op a b f := by
  cases n with
  | inp _ => cases h
  | app o x y z =>
    simp only [Node.isApp, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨⟨h1, rfl⟩, rfl⟩, rfl⟩ := h
    rw [Op.code_inj h1]

/-- Node `i` names only nodes before it. -/
def Node.ok (i : Nat) : Node → Bool
  | .app _ a b f => Nat.blt a i && Nat.blt b i && Nat.blt f i
  | .inp _ => true

/-- The value of node `i`, from the area's words `inp`. -/
def val (C : Tree Node) (inp : Nat → BitVec 64) (i : Nat) : BitVec 64 × Bool :=
  match C.lookup i with
  | some (.inp k) => (inp k, false)
  | some (.app op a b f) =>
    if _hb : a < i ∧ b < i ∧ f < i then
      op.eval (val C inp a).1 (val C inp b).1 (val C inp f).2
    else (0, false)
  | none => (0, false)
termination_by i

theorem val_app {C : Tree Node} (hC : C.all (fun i n => n.ok i) = true) (inp : Nat → BitVec 64) {i : Nat} {op : Op}
    {a b f : Nat} (h : C.lookup i = some (.app op a b f)) :
    val C inp i = op.eval (val C inp a).1 (val C inp b).1 (val C inp f).2 := by
  have hb := Tree.lookup_all hC h
  simp only [Node.ok, Bool.and_eq_true, Nat.blt_eq] at hb
  rw [val]; simp [h, hb]

theorem val_inp {C : Tree Node} (inp : Nat → BitVec 64) {i k : Nat} (h : C.lookup i = some (.inp k)) :
    val C inp i = (inp k, false) := by
  rw [val]; simp [h]

/-! ## Runs over names -/

/-- What a register holds: a node, or the area's address and `k`. -/
inductive AV where
  | n (i : Nat)
  | p (k : Nat)
  deriving DecidableEq, Repr

structure Env where
  regs : Tree AV
  carry : Option Nat
  slots : Tree Nat

def Env.reg (e : Env) (r : Reg) : Option AV := e.regs.lookup (regKey r)
/-- The node of word `k`: unless it was stored, `k + 1`, its value at the start. -/
def Env.slot (e : Env) (k : Nat) : Nat := (e.slots.lookup k).getD (k + 1)
def Env.setReg (e : Env) (r : Reg) (v : AV) : Env := { e with regs := e.regs.insert (regKey r) v }
def Env.setSlot (e : Env) (k i : Nat) : Env := { e with slots := e.slots.insert k i }

private def regOfKey : Nat → Reg
  | 16 => .x1 | 8 => .x2 | 24 => .x3 | 4 => .x4 | 20 => .x5 | 12 => .x6 | 28 => .x7
  | 2 => .x8 | 18 => .x9 | 10 => .x10 | 26 => .x11 | 6 => .x12 | 22 => .x13 | 14 => .x14
  | 30 => .x15 | 1 => .x16 | 17 => .x17 | 9 => .x19 | 25 => .x20 | 5 => .x21 | 21 => .x22
  | 13 => .x23 | 29 => .x24 | 3 => .x25 | 19 => .x26 | 11 => .x27 | 27 => .x28 | 7 => .x30
  | _ => .x0

private theorem regOfKey_key (r : Reg) : regOfKey (regKey r) = r := by cases r <;> rfl

theorem Env.reg_setReg (e : Env) (d : Reg) (v : AV) (r : Reg) :
    (e.setReg d v).reg r = if r = d then some v else e.reg r := by
  simp only [Env.reg, Env.setReg, Tree.lookup_insert]
  by_cases h : r = d
  · subst h; simp
  · rw [ite_eq_right fun e => h (by rw [← regOfKey_key r, e, regOfKey_key]), ite_eq_right h]

theorem Env.slot_setSlot (e : Env) (k i j : Nat) : (e.setSlot k i).slot j = if j = k then i else e.slot j := by
  simp only [Env.slot, Env.setSlot, Tree.lookup_insert]
  split <;> rfl

/-- An instruction the runs know. -/
inductive Dec where
  | alu (op : Op) (d n k : Reg)
  | ptr (d n : Reg) (i : Nat)
  | ldr (t n : Reg) (o : Nat)
  | str (t n : Reg) (o : Nat)
  | ldp (t t' n : Reg) (o : Nat)
  | stp (t t' n : Reg) (o : Nat)

def Dec.instr : Dec → Instr
  | .alu op d n k => op.instr d n k
  | .ptr d n i => .addImm .x d n i
  | .ldr t n o => .ldr .x t n o
  | .str t n o => .str .x t n o
  | .ldp t t' n o => .ldp t t' n o
  | .stp t t' n o => .stp t t' n o

def decode : Instr → Option Dec
  | .add .x d n k => some (.alu .add d n k)
  | .sub .x d n k => some (.alu .sub d n k)
  | .adds .x d n k => some (.alu .adds d n k)
  | .adcs .x d n k => some (.alu .adcs d n k)
  | .subs .x d n k => some (.alu .subs d n k)
  | .sbcs .x d n k => some (.alu .sbcs d n k)
  | .adc .x d n k => some (.alu .adc d n k)
  | .sbc .x d n k => some (.alu .sbc d n k)
  | .csel .x d n k => some (.alu .csel d n k)
  | .logic .and .x d n k => some (.alu .and d n k)
  | .logic .orr .x d n k => some (.alu .orr d n k)
  | .logic .eor .x d n k => some (.alu .eor d n k)
  | .mul .x d n k => some (.alu .mul d n k)
  | .umulh d n k => some (.alu .umulh d n k)
  | .extr .x d n k l => some (.alu (.extr l) d n k)
  | .lsr .x d n s => some (.alu (.lsr s) d n .x0)
  | .lsl .x d n s => some (.alu (.lsl s) d n .x0)
  | .movz .x d i 0 => some (.alu (.movz i) d .x0 .x0)
  | .movn .x d i 0 => some (.alu (.movn i) d .x0 .x0)
  | .addImm .x d n i => some (.ptr d n i)
  | .ldr .x t n o => some (.ldr t n o)
  | .str .x t n o => some (.str t n o)
  | .ldp t t' n o => some (.ldp t t' n o)
  | .stp t t' n o => some (.stp t t' n o)
  | _ => none

theorem decode_instr {i : Instr} {x : Dec} (h : decode i = some x) : x.instr = i := by
  unfold decode at h
  split at h <;> first | (cases h; rfl) | cases h

/-- The node in register `r`, if `use`. -/
def arg (e : Env) (use : Bool) (r : Reg) : Option Nat :=
  if use then (match e.reg r with | some (.n i) => some i | _ => none) else some 0

def carg (e : Env) (use : Bool) : Option Nat := if use then e.carry else some 0

/-- The word at `[n, #o]`, of the first `nw`. -/
def addr (e : Env) (nw : Nat) (n : Reg) (o : Nat) : Option Nat :=
  match e.reg n with
  | some (.p k) => if o % 8 = 0 ∧ k % 8 = 0 ∧ k + o < 8 * nw then some ((k + o) / 8) else none
  | _ => none

/-- An instruction, which takes the node of an operation from the witnesses `ws`. -/
def dstep (C : Tree Node) (nw : Nat) (e : Env) (ws : List Nat) : Dec → Option (Env × List Nat)
  | .alu op d n k =>
    match op.valid, arg e op.useA n, arg e op.useB k, carg e op.useC, ws with
    | true, some a, some c, some f, x :: ws =>
      match C.lookup x with
      | some nd => if nd.isApp op a c f then
          some ({ e.setReg d (.n x) with carry := if op.flags then some x else e.carry }, ws) else none
      | none => none
    | _, _, _, _, _ => none
  | .ptr d n i =>
    match e.reg n with
    | some (.p k) => if i < 4096 then some (e.setReg d (.p (k + i)), ws) else none
    | _ => none
  | .ldr t n o =>
    match addr e nw n o with
    | some j => some (e.setReg t (.n (e.slot j)), ws)
    | none => none
  | .str t n o =>
    match addr e nw n o, arg e true t with
    | some j, some x => some (e.setSlot j x, ws)
    | _, _ => none
  | .ldp t t' n o =>
    if t ≠ t' ∧ o ≤ 504 then
      match addr e nw n o, addr e nw n (o + 8) with
      | some i, some j => some ((e.setReg t (.n (e.slot i))).setReg t' (.n (e.slot j)), ws)
      | _, _ => none
    else none
  | .stp t t' n o =>
    if o ≤ 504 then
      match addr e nw n o, addr e nw n (o + 8), arg e true t, arg e true t' with
      | some i, some j, some x, some y => some ((e.setSlot i x).setSlot j y, ws)
      | _, _, _, _ => none
    else none

def eval (C : Tree Node) (nw : Nat) : List Instr → Env → List Nat → Option (Env × List Nat)
  | [], e, ws => some (e, ws)
  | i :: is, e, ws =>
    match decode i with
    | some x =>
      match dstep C nw e ws x with
      | some (e', ws') => eval C nw is e' ws'
      | none => none
    | none => none

/-! ## Soundness -/

section
variable {b : Area} {C : Tree Node} {inp : Nat → BitVec 64} {nw : Nat} {m0 : M}

def AV.v (b : Area) (C : Tree Node) (inp : Nat → BitVec 64) : AV → BitVec 64
  | .n i => (val C inp i).1
  | .p k => b.base + BitVec.ofNat 64 k

/-- `m` is what the names `e` say, from `m0`. -/
structure Rel (b : Area) (C : Tree Node) (inp : Nat → BitVec 64) (nw : Nat) (m0 : M) (e : Env) (m : M) : Prop where
  g : ∀ r, m.g r = ((e.reg r).map (AV.v b C inp)).getD (m0.g r)
  c : m.c = (e.carry.map fun i => (val C inp i).2).getD m0.c
  w : ∀ k < nw, m.w k = (val C inp (e.slot k)).1
  out : ∀ k, nw ≤ k → m.w k = m0.w k
  v : m.v = m0.v
  e : m.e = m0.e

theorem Rel.arg {e : Env} {m : M} (h : Rel b C inp nw m0 e m) {use : Bool} {r : Reg} {a : Nat}
    (ha : arg e use r = some a) (hu : use = true) : m.g r = (val C inp a).1 := by
  subst hu
  simp only [Sym.arg, ite_true] at ha
  rw [h.g r]
  split at ha
  · rename_i i hr; cases ha; rw [hr]; rfl
  · cases ha

theorem Rel.setReg {e : Env} {m : M} (h : Rel b C inp nw m0 e m) (d : Reg) (v : AV) :
    Rel b C inp nw m0 (e.setReg d v) (m.set d (v.v b C inp)) := by
  refine ⟨fun r => ?_, h.c, h.w, h.out, h.v, h.e⟩
  rw [Env.reg_setReg]
  simp only [M.set]
  split
  · rfl
  · exact h.g r

theorem Rel.setSlot {e : Env} {m : M} (h : Rel b C inp nw m0 e m) {j : Nat} (hj : j < nw) (x : Nat) :
    Rel b C inp nw m0 (e.setSlot j x) (m.put j (val C inp x).1) := by
  refine ⟨h.g, h.c, fun k hk => ?_, fun k hk => ?_, h.v, h.e⟩
  · rw [Env.slot_setSlot]; simp only [M.put]; split
    · rfl
    · exact h.w k hk
  · simp only [M.put]; rw [ite_eq_right (by omega_using [hj, hk])]; exact h.out k hk

theorem Rel.addr {e : Env} {m : M} (h : Rel b C inp nw m0 e m) (hw : nw ≤ b.n) {n : Reg} {o j : Nat}
    (ha : addr e nw n o = some j) : m.ix b n o = some j ∧ j < nw := by
  unfold Sym.addr at ha
  split at ha
  · rename_i k hk
    split at ha
    · rename_i hc
      cases ha
      obtain ⟨h1, h2, h3⟩ := hc
      have hb := b.hi
      have e1 : m.g n = b.base + BitVec.ofNat 64 k := by rw [h.g n, hk]; rfl
      have e2 : (m.g n - b.base).toNat = k := by
        rw [e1, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by omega_using [h3, hw, hb])
      refine ⟨?_, by omega_using [h3]⟩
      unfold M.ix
      rw [e2, ite_eq_left ⟨h1, h2, by omega_using [h3, hw]⟩]
    · cases ha
  · cases ha

theorem dstep_ok (hC : C.all (fun i n => n.ok i) = true) (hw : nw ≤ b.n) {e e' : Env} {ws ws' : List Nat} {m : M}
    (h : Rel b C inp nw m0 e m) {x : Dec} (hx : dstep C nw e ws x = some (e', ws')) :
    ∃ m', ex b x.instr m = some m' ∧ Rel b C inp nw m0 e' m' := by
  cases x with
  | alu op d n k =>
    simp only [dstep] at hx
    split at hx
    · rename_i a c f x ws hv ha hc hf
      split at hx
      · rename_i nd hl
        split at hx
        · rename_i hn
          cases hx
          rw [Node.isApp_eq hn] at hl
          have ev : op.eval (m.g n) (m.g k) m.c = op.eval (val C inp a).1 (val C inp c).1 (val C inp f).2 :=
            op.eval_congr (fun hu => h.arg ha hu) (fun hu => h.arg hc hu) fun hu => by
              simp only [carg, hu, ite_true] at hf
              rw [h.c, hf]; rfl
          refine ⟨_, ex_alu b hv d n k m, ?_⟩
          rw [ev, ← val_app hC inp hl]
          have r1 := h.setReg d (.n x)
          simp only [Op.res]
          split
          · rename_i hfl
            refine ⟨r1.g, ?_, r1.w, r1.out, r1.v, r1.e⟩
            rfl
          · rename_i hfl
            refine ⟨r1.g, ?_, r1.w, r1.out, r1.v, r1.e⟩
            exact h.c
        · cases hx
      · cases hx
    · cases hx
  | ptr d n i =>
    simp only [dstep] at hx
    split at hx
    · rename_i k hk
      split at hx
      · rename_i hi
        cases hx
        refine ⟨_, by simp only [Dec.instr, ex, hi, ite_true] <;> rfl, ?_⟩
        have e1 : m.g n = b.base + BitVec.ofNat 64 k := by rw [h.g n, hk]; rfl
        have := h.setReg d (.p (k + i))
        rwa [AV.v, BitVec.ofNat_add, ← BitVec.add_assoc, ← e1] at this
      · cases hx
    · cases hx
  | ldr t n o =>
    simp only [dstep] at hx
    split at hx
    · rename_i j hj
      cases hx
      obtain ⟨hi, hjn⟩ := h.addr hw hj
      refine ⟨_, by simp only [Dec.instr, ex, hi, Option.map_some] <;> rfl, ?_⟩
      have := h.setReg t (.n (e.slot j))
      rwa [AV.v, ← h.w j hjn] at this
    · cases hx
  | str t n o =>
    simp only [dstep] at hx
    split at hx
    · rename_i j x hj hx'
      cases hx
      obtain ⟨hi, hjn⟩ := h.addr hw hj
      refine ⟨_, by simp only [Dec.instr, ex, hi, Option.map_some] <;> rfl, ?_⟩
      rw [h.arg hx' rfl]
      exact h.setSlot hjn x
    · cases hx
  | ldp t t' n o =>
    simp only [dstep] at hx
    split at hx
    · rename_i hc
      split at hx
      · rename_i i j hi hj
        cases hx
        obtain ⟨hi', hin⟩ := h.addr hw hi
        obtain ⟨hj', hjn⟩ := h.addr hw hj
        refine ⟨_, by simp only [Dec.instr, ex, hc.1, hc.2, ne_eq, not_false_eq_true, and_self, ite_true, hi', hj'] <;> rfl, ?_⟩
        have := (h.setReg t (.n (e.slot i))).setReg t' (.n (e.slot j))
        rw [AV.v, AV.v, ← h.w i hin] at this
        have ej : (m.set t (m.w i)).w j = m.w j := rfl
        rwa [← h.w j hjn, ← ej] at this
      · cases hx
    · cases hx
  | stp t t' n o =>
    simp only [dstep] at hx
    split at hx
    · rename_i hc
      split at hx
      · rename_i i j x y hi hj hx' hy'
        cases hx
        obtain ⟨hi', hin⟩ := h.addr hw hi
        obtain ⟨hj', hjn⟩ := h.addr hw hj
        refine ⟨_, by simp only [Dec.instr, ex, hc, ite_true, hi', hj'] <;> rfl, ?_⟩
        have := (h.setSlot hin x).setSlot hjn y
        have ey : (m.put i (m.g t)).g t' = m.g t' := rfl
        rwa [← h.arg hx' rfl, ← h.arg hy' rfl, ← ey] at this
      · cases hx
    · cases hx

theorem eval_ok (hC : C.all (fun i n => n.ok i) = true) (hw : nw ≤ b.n) :
    ∀ {is : List Instr} {e e' : Env} {ws ws' : List Nat} {m : M}, Rel b C inp nw m0 e m → eval C nw is e ws = some (e', ws') →
      ∃ m', run b is m = some m' ∧ Rel b C inp nw m0 e' m'
  | [], _, _, _, _, m, h, hx => by cases hx; exact ⟨m, rfl, h⟩
  | i :: is, e, e', ws, ws', m, h, hx => by
    simp only [eval] at hx
    split at hx
    · rename_i x hd
      split at hx
      · rename_i e1 ws1 h1
        obtain ⟨m1, ex1, r1⟩ := dstep_ok hC hw h h1
        obtain ⟨m2, ex2, r2⟩ := eval_ok hC hw r1 hx
        refine ⟨m2, ?_, r2⟩
        rw [← decode_instr hd] at *
        simp only [run, ex1, Option.bind_some]; exact ex2
      · cases hx
    · cases hx

end

/-! ## The check -/

/-- The names at the start: `x0` is the area's address. -/
def e0 : Env := ⟨Tree.empty.insert (regKey .x0) (.p 0), none, .empty⟩

/-- The nodes name only nodes before them, and node `k + 1` is word `k` as it was. -/
def certOk (C : Tree Node) (nw : Nat) : Bool :=
  C.all (fun i n => n.ok i) && (List.range nw).all fun k =>
    match C.lookup (k + 1) with
    | some (.inp j) => Nat.beq j k
    | _ => false

theorem rel0 {b : Area} {C : Tree Node} {nw : Nat} (hC : certOk C nw = true) {m : M} (h0 : m.g .x0 = b.base) :
    Rel b C m.w nw m e0 m := by
  simp only [certOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hC
  refine ⟨fun r => ?_, rfl, fun k hk => ?_, fun _ _ => rfl, rfl, rfl⟩
  · simp only [Env.reg, e0, Tree.lookup_insert]
    by_cases hr : regKey r = regKey .x0
    · rw [ite_eq_left hr, show r = .x0 by rw [← regOfKey_key r, hr]; rfl, h0]
      simp [AV.v]
    · rw [ite_eq_right hr]; rfl
  · have hl := hC.2 k hk
    split at hl
    · rename_i j hj
      rw [Nat.beq_eq] at hl
      subst hl
      rw [show e0.slot j = j + 1 from rfl, val_inp _ hj]
    · cases hl

/-- Both blocks run, and the second ends with the words `obs` as the first does, and with the registers `keep` as they were. -/
def check (C : Tree Node) (nw : Nat) (A B : List Instr) (wa wb obs : List Nat) (keep : List Reg) : Bool :=
  certOk C nw &&
    match eval C nw A e0 wa, eval C nw B e0 wb with
    | some (e1, []), some (e2, []) =>
      obs.all (fun k => Nat.blt k nw && Nat.beq (e1.slot k) (e2.slot k)) && keep.all (fun r => (e2.reg r).isNone) &&
        match e2.reg .x0 with
        | some (.p k) => Nat.beq k 0
        | _ => false
    | _, _ => false

theorem check_ok {b : Area} {C : Tree Node} {nw : Nat} (hw : nw ≤ b.n) {A B : List Instr} {wa wb obs : List Nat} {keep : List Reg}
    (h : check C nw A B wa wb obs keep = true) {m : M} (h0 : m.g .x0 = b.base) :
    ∃ m1 m2, run b A m = some m1 ∧ run b B m = some m2 ∧ (∀ k ∈ obs, m2.w k = m1.w k) ∧ (∀ r ∈ keep, m2.g r = m.g r) ∧
      m2.g .x0 = m.g .x0 ∧ (∀ k, nw ≤ k → m2.w k = m.w k) ∧ m2.v = m.v ∧ m2.e = m.e := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨hc, h⟩ := h
  have hC : C.all (fun i n => n.ok i) = true := ((Bool.and_eq_true _ _).mp hc).1
  split at h
  · rename_i e1 e2 h1 h2
    simp only [Bool.and_eq_true, List.all_eq_true, Nat.blt_eq, Nat.beq_eq, Option.isNone_iff_eq_none] at h
    obtain ⟨m1, r1, q1⟩ := eval_ok hC hw (rel0 hc h0) h1
    obtain ⟨m2, r2, q2⟩ := eval_ok hC hw (rel0 hc h0) h2
    obtain ⟨⟨ho, hk⟩, h0'⟩ := h
    refine ⟨m1, m2, r1, r2, fun k hk' => ?_, fun r hr => ?_, ?_, q2.out, q2.v, q2.e⟩
    · obtain ⟨hk1, hk2⟩ := ho k hk'
      rw [q2.w k hk1, q1.w k hk1, hk2]
    · rw [q2.g r, hk r hr]; rfl
    · split at h0'
      · rename_i k hx
        rw [Nat.beq_eq] at h0'
        subst h0'
        rw [q2.g, hx, h0]
        simp [AV.v]
      · cases h0'
  · cases h

/-! ## The check as the kernel evaluates it

`checkK` is `check` with the trees' lookups and insertions, and the run over
the instructions, by their recursors (`Forward.Tree.lookupK`), which the
kernel evaluates several times faster than structural recursion. -/

section Kernel
open VG.Proof.Weierstrass.AArch64.Forward (Tree.lookupK Tree.insertK Tree.allK regKeyK
  Tree.lookupK_eq Tree.insertK_eq Tree.allK_eq regKeyK_eq)

noncomputable def Env.regK (e : Env) (r : Reg) : Option AV := e.regs.lookupK (regKeyK r)
noncomputable def Env.slotK (e : Env) (k : Nat) : Nat := (e.slots.lookupK k).getD (k + 1)
noncomputable def Env.setRegK (e : Env) (r : Reg) (v : AV) : Env := { e with regs := e.regs.insertK (regKeyK r) v }
noncomputable def Env.setSlotK (e : Env) (k i : Nat) : Env := { e with slots := e.slots.insertK k i }

theorem Env.regK_eq (e : Env) (r : Reg) : e.regK r = e.reg r := by
  rw [Env.regK, Env.reg, Tree.lookupK_eq, regKeyK_eq]
theorem Env.slotK_eq (e : Env) (k : Nat) : e.slotK k = e.slot k := by
  rw [Env.slotK, Env.slot, Tree.lookupK_eq]
theorem Env.setRegK_eq (e : Env) (r : Reg) (v : AV) : e.setRegK r v = e.setReg r v := by
  rw [Env.setRegK, Env.setReg, Tree.insertK_eq, regKeyK_eq]
theorem Env.setSlotK_eq (e : Env) (k i : Nat) : e.setSlotK k i = e.setSlot k i := by
  rw [Env.setSlotK, Env.setSlot, Tree.insertK_eq]

noncomputable def argK (e : Env) (use : Bool) (r : Reg) : Option Nat :=
  if use then (match e.regK r with | some (.n i) => some i | _ => none) else some 0

theorem argK_eq (e : Env) (use : Bool) (r : Reg) : argK e use r = arg e use r := by
  rw [argK, arg, Env.regK_eq]

noncomputable def addrK (e : Env) (nw : Nat) (n : Reg) (o : Nat) : Option Nat :=
  match e.regK n with
  | some (.p k) => if o % 8 = 0 ∧ k % 8 = 0 ∧ k + o < 8 * nw then some ((k + o) / 8) else none
  | _ => none

theorem addrK_eq (e : Env) (nw : Nat) (n : Reg) (o : Nat) : addrK e nw n o = addr e nw n o := by
  rw [addrK, addr, Env.regK_eq]

noncomputable def dstepK (C : Tree Node) (nw : Nat) (e : Env) (ws : List Nat) : Dec → Option (Env × List Nat)
  | .alu op d n k =>
    match op.valid, argK e op.useA n, argK e op.useB k, carg e op.useC, ws with
    | true, some a, some c, some f, x :: ws =>
      match C.lookupK x with
      | some nd => if nd.isApp op a c f then
          some ({ e.setRegK d (.n x) with carry := if op.flags then some x else e.carry }, ws) else none
      | none => none
    | _, _, _, _, _ => none
  | .ptr d n i =>
    match e.regK n with
    | some (.p k) => if i < 4096 then some (e.setRegK d (.p (k + i)), ws) else none
    | _ => none
  | .ldr t n o =>
    match addrK e nw n o with
    | some j => some (e.setRegK t (.n (e.slotK j)), ws)
    | none => none
  | .str t n o =>
    match addrK e nw n o, argK e true t with
    | some j, some x => some (e.setSlotK j x, ws)
    | _, _ => none
  | .ldp t t' n o =>
    if t ≠ t' ∧ o ≤ 504 then
      match addrK e nw n o, addrK e nw n (o + 8) with
      | some i, some j => some ((e.setRegK t (.n (e.slotK i))).setRegK t' (.n (e.slotK j)), ws)
      | _, _ => none
    else none
  | .stp t t' n o =>
    if o ≤ 504 then
      match addrK e nw n o, addrK e nw n (o + 8), argK e true t, argK e true t' with
      | some i, some j, some x, some y => some ((e.setSlotK i x).setSlotK j y, ws)
      | _, _, _, _ => none
    else none

theorem dstepK_eq (C : Tree Node) (nw : Nat) (e : Env) (ws : List Nat) (x : Dec) :
    dstepK C nw e ws x = dstep C nw e ws x := by
  have hl : ∀ k, C.lookupK k = C.lookup k := fun k => Tree.lookupK_eq k C
  have hs : ∀ (e : Env) r v, e.setRegK r v = e.setReg r v := Env.setRegK_eq
  have ht : ∀ (e : Env) k i, e.setSlotK k i = e.setSlot k i := Env.setSlotK_eq
  cases x <;> simp only [dstepK, dstep, argK_eq, addrK_eq, Env.regK_eq, Env.slotK_eq, hs, ht, hl]

noncomputable def evalK (C : Tree Node) (nw : Nat) (l : List Instr) : Env → List Nat → Option (Env × List Nat) :=
  List.rec (motive := fun _ => Env → List Nat → Option (Env × List Nat)) (fun e ws => some (e, ws))
    (fun i _ ih e ws => match decode i with
      | some x => match dstepK C nw e ws x with
        | some (e', ws') => ih e' ws'
        | none => none
      | none => none) l

theorem evalK_eq (C : Tree Node) (nw : Nat) :
    ∀ (l : List Instr) (e : Env) (ws : List Nat), evalK C nw l e ws = eval C nw l e ws
  | [], _, _ => rfl
  | i :: is, e, ws => by
    rw [eval]
    dsimp only [evalK]
    cases decode i with
    | none => rfl
    | some x =>
      dsimp only
      rw [dstepK_eq]
      cases dstep C nw e ws x with
      | none => rfl
      | some p => exact evalK_eq C nw is p.1 p.2

noncomputable def checkK (C : Tree Node) (nw : Nat) (A B : List Instr) (wa wb obs : List Nat) (keep : List Reg) : Bool :=
  Tree.allK (fun i n => n.ok i) C && (List.range nw).all (fun k =>
    match C.lookupK (k + 1) with
    | some (.inp j) => Nat.beq j k
    | _ => false) &&
    match evalK C nw A e0 wa, evalK C nw B e0 wb with
    | some (e1, []), some (e2, []) =>
      obs.all (fun k => Nat.blt k nw && Nat.beq (e1.slotK k) (e2.slotK k)) && keep.all (fun r => (e2.regK r).isNone) &&
        match e2.regK .x0 with
        | some (.p k) => Nat.beq k 0
        | _ => false
    | _, _ => false

theorem checkK_eq (C : Tree Node) (nw : Nat) (A B : List Instr) (wa wb obs : List Nat) (keep : List Reg) :
    checkK C nw A B wa wb obs keep = check C nw A B wa wb obs keep := by
  have hl : ∀ k, C.lookupK k = C.lookup k := fun k => Tree.lookupK_eq k C
  simp only [checkK, check, certOk, Tree.allK_eq, hl, evalK_eq, Env.slotK_eq, Env.regK_eq, Bool.and_assoc]

/-- `check_ok` from `checkK`, which the kernel evaluates. -/
theorem checkK_ok {b : Area} {C : Tree Node} {nw : Nat} (hw : nw ≤ b.n) {A B : List Instr} {wa wb obs : List Nat}
    {keep : List Reg} (h : checkK C nw A B wa wb obs keep = true) {m : M} (h0 : m.g .x0 = b.base) :
    ∃ m1 m2, run b A m = some m1 ∧ run b B m = some m2 ∧ (∀ k ∈ obs, m2.w k = m1.w k) ∧ (∀ r ∈ keep, m2.g r = m.g r) ∧
      m2.g .x0 = m.g .x0 ∧ (∀ k, nw ≤ k → m2.w k = m.w k) ∧ m2.v = m.v ∧ m2.e = m.e :=
  check_ok hw (by rw [← checkK_eq]; exact h) h0

end Kernel

/-! ## From one block to the other -/

theorem run_exec {b : Area} {P : State → Prop} : ∀ {is : List Instr} {s : State} {m' : M}, Ar b s →
    WP isa (.block is) s P → run b is (look b s) = some m' → ∃ t, P t ∧ look b t = m'
  | [], s, m', _, hw, hr => by cases hr; exact ⟨s, WP.block_nil_iff.mp hw, rfl⟩
  | i :: is, s, m', hs, hw, hr => by
    obtain ⟨s', hs', hq⟩ := WP.block_cons_iff.mp hw
    change exec i s = some s' at hs'
    simp only [run, Option.bind_eq_some_iff] at hr
    obtain ⟨m1, h1, h2⟩ := hr
    obtain ⟨t, ht, hl, hf⟩ := ex_ok hs h1
    rw [hs'] at ht
    cases ht
    rw [← hl] at h2
    exact run_exec (hs.of hf) hq h2

/-- What holds at the end of one block from `m` holds at the end of the other, as their ends say. -/
theorem T.transfer {b : Area} {A B : List Instr} {m m1 m2 : M} {Q Q' : M → Prop} (hA : T b (.block A) m Q)
    (h1 : run b A m = some m1) (h2 : run b B m = some m2) (hq : Q m1 → Q' m2) : T b (.block B) m Q' := fun s hs hm => by
  subst hm
  obtain ⟨t, ⟨ht, _⟩, hl⟩ := run_exec hs (hA s hs rfl) h1
  exact T.run h2 (hq (hl ▸ ht)) s hs rfl

/-! ## Building a certificate (untrusted) -/

structure Built where
  nodes : Tree Node
  wa : List Nat
  wb : List Nat

structure BState where
  nodes : Array Node
  idx : Tree Nat
  e : Env
  ws : Array Nat

def bstep (nw : Nat) (st : BState) : Dec → Option BState
  | .alu op d n k =>
    match op.valid, arg st.e op.useA n, arg st.e op.useB k, carg st.e op.useC with
    | true, some a, some c, some f =>
      let key := f + 2 ^ 20 * (c + 2 ^ 20 * (a + 2 ^ 20 * op.code))
      let (st, i) := match st.idx.lookup key with
        | some i => (st, i)
        | none => ({ st with nodes := st.nodes.push (.app op a c f), idx := st.idx.insert key st.nodes.size }, st.nodes.size)
      some { st with e := { st.e.setReg d (.n i) with carry := if op.flags then some i else st.e.carry }, ws := st.ws.push i }
    | _, _, _, _ => none
  | x => (dstep .empty nw st.e [] x).map fun p => { st with e := p.1 }

def beval (nw : Nat) : List Instr → BState → Option BState
  | [], st => some st
  | i :: is, st => do
    let x ← decode i
    let st ← bstep nw st x
    beval nw is st

/-- The certificate and the witnesses of `A` and `B`. -/
def build (nw : Nat) (A B : List Instr) : Option Built := do
  let st0 : BState := ⟨#[.inp 0] ++ ((List.range nw).map Node.inp).toArray, .empty, e0, #[]⟩
  let sa ← beval nw A st0
  let sb ← beval nw B { sa with e := e0, ws := #[] }
  let xs := sb.nodes.toList.zipIdx.map fun (n, i) => (i, n)
  some ⟨balanced xs.length xs, sa.ws.toList, sb.ws.toList⟩

end VG.Proof.Fe58.AArch64.Sym
