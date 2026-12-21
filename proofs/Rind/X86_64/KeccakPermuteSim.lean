module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.KeccakPermuteLanes
public import Rind.X86_64.Asm
public import VerifiedGarbage.Proof.Framework.Mem
@[expose] public section

/-!
# Running the rounds' vector code on terms

`arun` runs a block of the rounds' vector instructions on what is known of
the registers and of the state the block writes, as `T` terms; it fails on
any instruction or operand the rounds do not use. `arun_sound` proves that
where it succeeds, the machine runs the block, and each register and written
lane holds its term's value in each of the four states. So the kernel can
check a whole round by evaluating `arun`.
-/

open VG VG.X86_64 rind.x86_64.asm

namespace rind.x86_64.keccakPermute

/-- A YMM register holds elements `f 0` to `f 3`. -/
def Holds (g : VG.X86_64.State) (r : XReg) (f : Nat → BitVec 64) : Prop :=
  g.xmm r = f 1 ++ f 0 ∧ g.ymmHi r = f 3 ++ f 2

theorem Holds.ymm {g : VG.X86_64.State} {r : XReg} {f : Nat → BitVec 64} (h : Holds g r f) :
    g.ymm r = pack f := by
  rw [State.ymm, h.1, h.2]; rfl

/-! ## The interpreter -/

/-- What a block knows of the vector registers and of the lanes it wrote. -/
structure Abs where
  regs : XReg → Option T
  out : Nat → Option T

def Abs.set (a : Abs) (r : XReg) (t : T) : Abs :=
  ⟨fun q => if q = r then some t else a.regs q, a.out⟩

def Abs.store (a : Abs) (k : Nat) (t : T) : Abs :=
  ⟨a.regs, fun j => if j = k then some t else a.out j⟩

/-- The lane of a 25-vector state at `base` that `m` addresses. -/
def slot (base : Reg) (m : MemOp) : Option Nat :=
  match m with
  | ⟨b, none, _, .ofNat d⟩ => if b = base ∧ d < 800 ∧ d % 32 = 0 then some (d / 32) else none
  | _ => none

def vbinT : VBinOp → T → T → Option T
  | .vpxor, x, y => some (.xor x y)
  | .vpandn, x, y => some (.andn x y)
  | .vpor, x, y => some (T.or' x y)
  | .vpaddq, x, y => some (.add x y)
  | _, _, _ => none

/-- An operation with a memory operand: XOR with a lane of the state at RDI
or the round constant at RDX, or the byte shuffles at R8 that rotate by 8
and 56. -/
def loadT (op : VBinOp) (x : T) (m : MemOp) : Option T :=
  match op with
  | .vpxor =>
    match slot .rdi m with
    | some k => some (.xor x (.lane k))
    | none => if m.base = .rdx ∧ m.index = none ∧ m.disp = 0 then some (.xor x .rc) else none
  | .vpshufb =>
    if m.base = .r8 ∧ m.index = none ∧ m.disp = 0 then some (.rotl x 8)
    else if m.base = .r8 ∧ m.index = none ∧ m.disp = 32 then some (.rotl x 56)
    else none
  | _ => none

def astep (a : Abs) : Rind.X86_64.Instr → Option Abs
  | .vg (.vop (.vbin op .l256 d x y)) =>
    (a.regs x).bind fun tx => (a.regs y).bind fun ty => (vbinT op tx ty).map (a.set d)
  | .vg (.vop (.vshift .psllq .l256 d x n)) =>
    (a.regs x).bind fun tx => if n.toNat < 64 then some (a.set d (.shl tx n.toNat)) else none
  | .vg (.vop (.vshift .psrlq .l256 d x n)) =>
    (a.regs x).bind fun tx => if n.toNat < 64 then some (a.set d (.shr tx n.toNat)) else none
  | .vg (.vbinLoad op .l256 d x m) => (a.regs x).bind fun tx => (loadT op tx m).map (a.set d)
  | .vg (.vmovdquLoad .l256 d m) => (slot .rdi m).map fun k => a.set d (.lane k)
  | .vg (.vmovdquStore .l256 m r) =>
    (a.regs r).bind fun t => (slot .rsi m).map fun k => a.store k t
  | _ => none

def arun (a : Abs) : List Rind.X86_64.Instr → Option Abs
  | [] => some a
  | i :: is => (astep a i).bind fun a' => arun a' is

/-! ## Soundness -/

/-- Lane `k`'s address in the state at `base`. -/
def at_ (s : S) (base : Reg) (k : Nat) : Addr := s.vg.gpr base + BitVec.ofNat 64 (32 * k)

/-- The state a block writes. -/
def dst (s : S) : Region := ⟨s.vg.gpr .rsi, 800⟩

/-- What a block reads, fixed when it starts: four states' lanes `L i k`
at RDI, round constant `c` at RDX, and the shuffles at R8, all readable and
apart from the state it writes at RSI. -/
structure Ctx (L : Nat → Nat → BitVec 64) (c : BitVec 64) (s : S) : Prop where
  lanes : ∀ k < 25, s.vg.mem.readW (at_ s .rdi k) 256 = pack fun i => L i k
  rc : s.vg.mem.readW (s.vg.gpr .rdx) 256 = pack fun _ => c
  rot8 : s.vg.mem.readW (s.vg.gpr .r8) 256 = rho8Hi ++ rho8Lo
  rot56 : s.vg.mem.readW (s.vg.gpr .r8 + 32) 256 = rho56Hi ++ rho56Lo
  srcIn : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rdi) 800
  dstIn : InRegions s.vg.wr (s.vg.gpr .rsi) 800
  rcIn : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rdx) 32
  tableIn : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .r8) 64
  srcApart : Region.Disjoint ⟨s.vg.gpr .rdi, 800⟩ (dst s)
  rcApart : Region.Disjoint ⟨s.vg.gpr .rdx, 32⟩ (dst s)
  tableApart : Region.Disjoint ⟨s.vg.gpr .r8, 64⟩ (dst s)

/-- `t` differs from `s` at most in vector registers and memory. -/
structure Same (s t : S) : Prop where
  vg : t.vg = { s.vg with xmm := t.vg.xmm, ymmHi := t.vg.ymmHi, zmmHi := t.vg.zmmHi, mem := t.vg.mem }
  lo : t.lo = s.lo
  k : t.k = s.k

theorem Same.refl (s : S) : Same s s := ⟨rfl, rfl, rfl⟩

theorem Same.trans {s t u : S} (h : Same s t) (h' : Same t u) : Same s u := by
  refine ⟨?_, h'.lo.trans h.lo, h'.k.trans h.k⟩
  rw [h'.vg, h.vg]

theorem Same.gpr {s t : S} (h : Same s t) : t.vg.gpr = s.vg.gpr := by rw [h.vg]
theorem Same.rd {s t : S} (h : Same s t) : t.vg.rd = s.vg.rd := by rw [h.vg]
theorem Same.wr {s t : S} (h : Same s t) : t.vg.wr = s.vg.wr := by rw [h.vg]

/-- A term's value in each of the four states. -/
def val (L : Nat → Nat → BitVec 64) (c : BitVec 64) (t : T) (i : Nat) : BitVec 64 := t.eval (L i) c

/-- The machine state `s` matches `a`, `s₀` being where the block started. -/
structure Rel (L : Nat → Nat → BitVec 64) (c : BitVec 64) (s₀ : S) (a : Abs) (s : S) : Prop where
  same : Same s₀ s
  mem : ∀ x, ¬ (dst s₀).Contains x 1 → s.vg.mem x = s₀.vg.mem x
  regs : ∀ r t, a.regs r = some t → Holds s.vg r (val L c t)
  out : ∀ k t, a.out k = some t → k < 25 ∧ s.vg.mem.readW (at_ s₀ .rsi k) 256 = pack (val L c t)

theorem slot_spec {b : Reg} {m : MemOp} {k : Nat} (h : slot b m = some k) (g : VG.X86_64.State) :
    k < 25 ∧ g.ea m = g.gpr b + BitVec.ofNat 64 (32 * k) := by
  unfold slot at h
  split at h
  · rename_i b' sc d
    split at h
    · rename_i hm
      obtain ⟨rfl, h8, h32⟩ := hm
      cases h
      refine ⟨by omega, ?_⟩
      simp only [State.ea, Int.ofNat_eq_natCast, BitVec.ofInt_natCast]
      congr 2
      omega
    · cases h
  · cases h

theorem slot_in {rs : List Region} {base : Addr} {k : Nat} (h : InRegions rs base 800) (hk : k < 25) :
    InRegions rs (base + BitVec.ofNat 64 (32 * k)) 32 :=
  inRegions_sub h (by omega)

theorem slot_contains (base : Addr) {k : Nat} (hk : k < 25) :
    Region.Contains ⟨base, 800⟩ (base + BitVec.ofNat 64 (32 * k)) 32 := by
  simp only [Region.Contains, rind.asm.add_sub_left, BitVec.toNat_ofNat]
  omega

/-- A read the block's writes cannot reach. -/
theorem read_apart {s₀ : S} {g : VG.X86_64.State} {r : Region} {a : Addr} {n : Nat}
    (hr : r.Contains a n) (hd : r.Disjoint (dst s₀))
    (hm : ∀ x, ¬ (dst s₀).Contains x 1 → g.mem x = s₀.vg.mem x) :
    g.mem.readW a (8 * n) = s₀.vg.mem.readW a (8 * n) := by
  unfold Mem.readW
  rw [show 8 * n / 8 = n by omega]
  congr 1
  exact rind.asm.read_in hr fun x hx => hm x (hd x hx)

theorem halves (v : BitVec 256) (f : Nat → BitVec 64) (h : v = pack f) :
    v.extractLsb' 0 128 = f 1 ++ f 0 ∧ v.extractLsb' 128 128 = f 3 ++ f 2 := by
  subst h; exact ⟨pack_lo f, pack_hi f⟩

/-- Writing `d` keeps every other register's contents. -/
theorem holds_set {g : VG.X86_64.State} {d r : XReg} {lo hi : BitVec 128} {f : Nat → BitVec 64}
    (h : Holds g r f) (hr : r ≠ d) : Holds (g.setV .l256 d lo hi) r f := by
  simp only [Holds, State.setV, hr, ↓reduceIte]; exact h

theorem holds_new {g : VG.X86_64.State} {d : XReg} {f : Nat → BitVec 64} :
    Holds (g.setV .l256 d (f 1 ++ f 0) (f 3 ++ f 2)) d f := by
  simp [Holds, State.setV]

theorem same_setV (s : S) (d : XReg) (lo hi : BitVec 128) :
    Same s { s with vg := s.vg.setV .l256 d lo hi } := ⟨rfl, rfl, rfl⟩

theorem rel_set {L : Nat → Nat → BitVec 64} {c : BitVec 64} {s₀ s : S} {a : Abs}
    (h : Rel L c s₀ a s) (d : XReg) (t : T) :
    Rel L c s₀ (a.set d t)
      { s with vg := s.vg.setV .l256 d (val L c t 1 ++ val L c t 0) (val L c t 3 ++ val L c t 2) } := by
  refine ⟨h.same.trans (same_setV _ _ _ _), h.mem, ?_, h.out⟩
  intro r u hu
  simp only [Abs.set] at hu
  by_cases hr : r = d
  · subst hr
    simp only [↓reduceIte, Option.some.injEq] at hu
    cases hu
    exact holds_new
  · simp only [hr, ↓reduceIte] at hu
    exact holds_set (h.regs r u hu) hr

variable {L : Nat → Nat → BitVec 64} {c : BitVec 64}

theorem vbinT_val {op : VBinOp} {x y t : T} (h : vbinT op x y = some t) (i j : Nat) :
    op.sse.eval (val L c x i ++ val L c x j) (val L c y i ++ val L c y j) = val L c t i ++ val L c t j := by
  unfold vbinT at h
  split at h <;> cases h
  · exact pxor_pair ..
  · exact pandn_pair ..
  · show XBinOp.eval .por (_ ++ _) (_ ++ _) = _
    rw [por_pair]; simp only [val, T.eval_or', T.eval]
  · exact paddq_pair ..

theorem exec_vop (s : S) (op : VOp) :
    Rind.X86_64.exec (.vg (.vop op)) s = some { s with vg := op.exec s.vg } := rfl

theorem astep_vbin {s₀ s : S} {a a' : Abs} {op : VBinOp} {d x y : XReg}
    (h : Rel L c s₀ a s) (e : astep a (.vg (.vop (.vbin op .l256 d x y))) = some a') :
    ∃ s', Rind.X86_64.exec (.vg (.vop (.vbin op .l256 d x y))) s = some s' ∧ Rel L c s₀ a' s' := by
  simp only [astep, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
  obtain ⟨tx, hx, ty, hy, t, ht, rfl⟩ := e
  have Hx := h.regs x tx hx
  have Hy := h.regs y ty hy
  refine ⟨_, exec_vop s _, ?_⟩
  have := rel_set h d t
  simp only [VOp.exec, State.lane, ↓reduceIte, Nat.one_ne_zero, Hx.1, Hx.2, Hy.1, Hy.2,
    vbinT_val ht]
  exact this

theorem astep_shl {s₀ s : S} {a a' : Abs} {d x : XReg} {n : BitVec 8}
    (h : Rel L c s₀ a s) (e : astep a (.vg (.vop (.vshift .psllq .l256 d x n))) = some a') :
    ∃ s', Rind.X86_64.exec (.vg (.vop (.vshift .psllq .l256 d x n))) s = some s' ∧ Rel L c s₀ a' s' := by
  refine ⟨_, exec_vop s _, ?_⟩
  simp only [astep, Option.bind_eq_some_iff] at e
  obtain ⟨tx, hx, e⟩ := e
  split at e
  · rename_i hn
    cases e
    have Hx := h.regs x tx hx
    have := rel_set h d (.shl tx n.toNat)
    simp only [VOp.exec, State.lane, ↓reduceIte, Nat.one_ne_zero, Hx.1, Hx.2, psllq_pair _ _ _ hn]
    exact this
  · cases e

theorem astep_shr {s₀ s : S} {a a' : Abs} {d x : XReg} {n : BitVec 8}
    (h : Rel L c s₀ a s) (e : astep a (.vg (.vop (.vshift .psrlq .l256 d x n))) = some a') :
    ∃ s', Rind.X86_64.exec (.vg (.vop (.vshift .psrlq .l256 d x n))) s = some s' ∧ Rel L c s₀ a' s' := by
  refine ⟨_, exec_vop s _, ?_⟩
  simp only [astep, Option.bind_eq_some_iff] at e
  obtain ⟨tx, hx, e⟩ := e
  split at e
  · rename_i hn
    cases e
    have Hx := h.regs x tx hx
    have := rel_set h d (.shr tx n.toNat)
    simp only [VOp.exec, State.lane, ↓reduceIte, Nat.one_ne_zero, Hx.1, Hx.2, psrlq_pair _ _ _ hn]
    exact this
  · cases e

theorem exec_load {s : S} {op : VBinOp} {d x : XReg} {m : MemOp} {v : BitVec 256}
    (hv : s.vg.load256 (s.vg.ea m) = some v) :
    Rind.X86_64.exec (.vg (.vbinLoad op .l256 d x m)) s = some { s with vg := (s.vg.setV .l256 d
        (op.sse.eval (s.vg.lane x 0) (v.extractLsb' 0 128)) (op.sse.eval (s.vg.lane x 1) (v.extractLsb' 128 128))) } := by
  change ((s.vg.load256 (s.vg.ea m)).map _).map _ = _
  rw [hv]; rfl

theorem exec_movLoad {s : S} {d : XReg} {m : MemOp} {v : BitVec 256}
    (hv : s.vg.load256 (s.vg.ea m) = some v) :
    Rind.X86_64.exec (.vg (.vmovdquLoad .l256 d m)) s =
      some { s with vg := s.vg.setV .l256 d (v.extractLsb' 0 128) (v.extractLsb' 128 128) } := by
  change ((s.vg.load256 (s.vg.ea m)).map _).map _ = _
  rw [hv]; rfl

theorem load_ok {s₀ s : S} {a : Abs} (h : Rel L c s₀ a s) {m : MemOp} {p : Addr} {r : Region} {v : BitVec 256}
    (hp : s.vg.ea m = p) (hin : InRegions (s₀.vg.rd ++ s₀.vg.wr) p 32) (hr : r.Contains p 32)
    (hd : r.Disjoint (dst s₀)) (hv : s₀.vg.mem.readW p 256 = v) :
    s.vg.load256 (s.vg.ea m) = some v := by
  simp only [hp, State.load256, h.same.rd, h.same.wr, hin, ↓reduceIte, ← hv]
  exact congrArg some (read_apart (n := 32) hr hd h.mem)

theorem ea_base {m : MemOp} (g : VG.X86_64.State) (hi : m.index = none) (hd : m.disp = 0) :
    g.ea m = g.gpr m.base := by
  simp only [State.ea, hi, hd]
  rw [show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
  exact BitVec.add_zero _

theorem ea_base32 {m : MemOp} (g : VG.X86_64.State) (hi : m.index = none) (hd : m.disp = 32) :
    g.ea m = g.gpr m.base + 32 := by
  simp only [State.ea, hi, hd]; rfl

theorem astep_load {s₀ s : S} {a a' : Abs} {op : VBinOp} {d x : XReg} {m : MemOp}
    (ctx : Ctx L c s₀) (h : Rel L c s₀ a s) (e : astep a (.vg (.vbinLoad op .l256 d x m)) = some a') :
    ∃ s', Rind.X86_64.exec (.vg (.vbinLoad op .l256 d x m)) s = some s' ∧ Rel L c s₀ a' s' := by
  simp only [astep, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
  obtain ⟨tx, hx, t, ht, rfl⟩ := e
  have Hx := h.regs x tx hx
  suffices ∃ v, s.vg.load256 (s.vg.ea m) = some v ∧
      op.sse.eval (val L c tx 1 ++ val L c tx 0) (v.extractLsb' 0 128) = val L c t 1 ++ val L c t 0 ∧
      op.sse.eval (val L c tx 3 ++ val L c tx 2) (v.extractLsb' 128 128) = val L c t 3 ++ val L c t 2 by
    obtain ⟨v, hv, lo, hi⟩ := this
    refine ⟨_, exec_load hv, ?_⟩
    have := rel_set h d t
    simp only [State.lane, ↓reduceIte, Nat.one_ne_zero, Hx.1, Hx.2, lo, hi]
    exact this
  have g := h.same.gpr
  unfold loadT at ht
  split at ht
  · split at ht
    · rename_i k hk
      cases ht
      obtain ⟨hk25, hea⟩ := slot_spec hk s.vg
      have hv := load_ok h (hea.trans (by rw [g])) (slot_in ctx.srcIn hk25) (slot_contains _ hk25)
        ctx.srcApart (ctx.lanes k hk25)
      obtain ⟨lo, hi⟩ := halves _ (fun i => L i k) rfl
      refine ⟨_, hv, ?_, ?_⟩
      · rw [lo]; exact pxor_pair ..
      · rw [hi]; exact pxor_pair ..
    · split at ht
      · rename_i hm
        cases ht
        obtain ⟨hb, hi, hd⟩ := hm
        have hea : s.vg.ea m = s₀.vg.gpr .rdx := by rw [ea_base _ hi hd, hb, g]
        have hv := load_ok h hea ctx.rcIn (by simp [Region.Contains]) ctx.rcApart ctx.rc
        obtain ⟨lo, hi⟩ := halves _ (fun _ => c) rfl
        refine ⟨_, hv, ?_, ?_⟩
        · rw [lo]; exact pxor_pair ..
        · rw [hi]; exact pxor_pair ..
      · cases ht
  · split at ht
    · rename_i hm
      cases ht
      obtain ⟨hb, hi, hd⟩ := hm
      have hea : s.vg.ea m = s₀.vg.gpr .r8 := by rw [ea_base _ hi hd, hb, g]
      have hv := load_ok h hea (inRegions_sub (o := 0) (n := 32) ctx.tableIn (by omega) |>.imp
        fun r hr => by simpa using hr) (r := ⟨s₀.vg.gpr .r8, 64⟩) (by simp [Region.Contains])
        ctx.tableApart ctx.rot8
      refine ⟨_, hv, ?_, ?_⟩
      · rw [BitVec.extractLsb'_append_eq_right]; exact pshufb8_lo ..
      · rw [BitVec.extractLsb'_append_eq_left]; exact pshufb8_hi ..
    · split at ht
      · rename_i _ hm
        cases ht
        obtain ⟨hb, hi, hd⟩ := hm
        have hea : s.vg.ea m = s₀.vg.gpr .r8 + 32 := by rw [ea_base32 _ hi hd, hb, g]
        have hv := load_ok h hea (inRegions_sub (o := 32) (n := 32) ctx.tableIn (by omega))
          (r := ⟨s₀.vg.gpr .r8, 64⟩) (by simp [Region.Contains]) ctx.tableApart ctx.rot56
        refine ⟨_, hv, ?_, ?_⟩
        · rw [BitVec.extractLsb'_append_eq_right]; exact pshufb56_lo ..
        · rw [BitVec.extractLsb'_append_eq_left]; exact pshufb56_hi ..
      · cases ht
  · cases ht

theorem astep_movLoad {s₀ s : S} {a a' : Abs} {d : XReg} {m : MemOp}
    (ctx : Ctx L c s₀) (h : Rel L c s₀ a s) (e : astep a (.vg (.vmovdquLoad .l256 d m)) = some a') :
    ∃ s', Rind.X86_64.exec (.vg (.vmovdquLoad .l256 d m)) s = some s' ∧ Rel L c s₀ a' s' := by
  simp only [astep, Option.map_eq_some_iff] at e
  obtain ⟨k, hk, rfl⟩ := e
  obtain ⟨hk25, hea⟩ := slot_spec hk s.vg
  have hv := load_ok h (hea.trans (by rw [h.same.gpr])) (slot_in ctx.srcIn hk25) (slot_contains _ hk25)
    ctx.srcApart (ctx.lanes k hk25)
  obtain ⟨lo, hi⟩ := halves _ (fun i => L i k) rfl
  refine ⟨_, exec_movLoad hv, ?_⟩
  rw [lo, hi]
  exact rel_set h d (.lane k)

theorem apart_slot {base x : Addr} {k : Nat} (hk : k < 25) (hx : 800 ≤ (x - base).toNat) :
    32 ≤ (x - (base + BitVec.ofNat 64 (32 * k))).toNat := by
  have : (BitVec.ofNat 64 (32 * k)).toNat = 32 * k := by simp; omega
  bv_omega

theorem astep_store {s₀ s : S} {a a' : Abs} {r : XReg} {m : MemOp}
    (ctx : Ctx L c s₀) (h : Rel L c s₀ a s) (e : astep a (.vg (.vmovdquStore .l256 m r)) = some a') :
    ∃ s', Rind.X86_64.exec (.vg (.vmovdquStore .l256 m r)) s = some s' ∧ Rel L c s₀ a' s' := by
  simp only [astep, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
  obtain ⟨t, ht, k, hk, rfl⟩ := e
  obtain ⟨hk25, hea⟩ := slot_spec hk s.vg
  have Ht := h.regs r t ht
  have hp : s.vg.ea m = at_ s₀ .rsi k := by rw [hea, h.same.gpr]; rfl
  have hin : InRegions s.vg.wr (at_ s₀ .rsi k) 32 := by rw [h.same.wr]; exact slot_in ctx.dstIn hk25
  refine ⟨{ s with vg := { s.vg with mem := s.vg.mem.writeW (at_ s₀ .rsi k) (s.vg.ymm r) } }, ?_, ?_⟩
  · change ((s.vg.store256 (s.vg.ea m) (s.vg.ymm r)).map _) = _
    simp only [State.store256, hp, hin, ↓reduceIte, Option.map_some]
  · refine ⟨h.same.trans ⟨rfl, rfl, rfl⟩, ?_, h.regs, ?_⟩
    · intro x hx
      exact (write_other _ _ _ _ _ (apart_slot hk25 (rind.asm.outside hx))).trans (h.mem x hx)
    · intro j u hu
      simp only [Abs.store] at hu
      by_cases hj : j = k
      · subst hj
        simp only [↓reduceIte, Option.some.injEq] at hu
        cases hu
        refine ⟨hk25, ?_⟩
        change (s.vg.mem.writeW (at_ s₀ .rsi j) (s.vg.ymm r)).readW (at_ s₀ .rsi j) (8 * 32) = _
        rw [Mem.readW_writeW_self _ _ 32 _ (by decide)]
        exact Ht.ymm
      · simp only [hj, ↓reduceIte] at hu
        obtain ⟨hj25, hv⟩ := h.out j u hu
        refine ⟨hj25, ?_⟩
        change (s.vg.mem.writeW (at_ s₀ .rsi k) (s.vg.ymm r)).readW (at_ s₀ .rsi j) 256 = _
        rw [at_, at_, readW_writeW_apart _ _ _ _ _ _ (by omega) (by decide) (by decide) (by omega)
          (by omega)]
        exact hv

theorem astep_sound {s₀ s : S} {a a' : Abs} {i : Rind.X86_64.Instr}
    (ctx : Ctx L c s₀) (h : Rel L c s₀ a s) (e : astep a i = some a') :
    ∃ s', Rind.X86_64.exec i s = some s' ∧ Rel L c s₀ a' s' := by
  unfold astep at e
  split at e
  · exact astep_vbin h e
  · exact astep_shl h e
  · exact astep_shr h e
  · exact astep_load ctx h e
  · exact astep_movLoad ctx h e
  · exact astep_store ctx h e
  · cases e

theorem arun_sound {s₀ : S} (ctx : Ctx L c s₀) :
    ∀ (is : List Rind.X86_64.Instr) (a a' : Abs) (s : S), Rel L c s₀ a s → arun a is = some a' →
      ∃ s' tr, execBlock I is s = some (s', tr) ∧ Rel L c s₀ a' s'
  | [], a, a', s, h, e => by cases e; exact ⟨s, [], rfl, h⟩
  | i :: is, a, a', s, h, e => by
    simp only [arun, Option.bind_eq_some_iff] at e
    obtain ⟨b, hb, e⟩ := e
    obtain ⟨s₁, hs₁, h₁⟩ := astep_sound ctx h hb
    obtain ⟨s', tr, hs', h'⟩ := arun_sound ctx is b a' s₁ h₁ e
    refine ⟨s', (Rind.X86_64.addrs i s).map Leak.addr ++ tr, ?_, h'⟩
    simp only [execBlock, hs₁, hs', Option.map_some]

end rind.x86_64.keccakPermute
