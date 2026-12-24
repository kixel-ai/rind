module
public import Rind.X86_64.Sha2Frame
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
@[expose] public section

/-! # From the System V arguments to the first block -/

open VG VG.X86_64 Rind.X86_64.Sha2 rind.x86_64.asm

namespace rind.x86_64.sha2asm

def stores (p : Path) := ((prologue p).drop 11).take 4
def initial (p : Path) := (prologue p).drop 15

theorem entry_split (p : Path) : prologue p = pushes ++ reserve p ++ stores p ++ initial p := by
  cases p <;> rfl

def entryEnv (s : S) (fp : Addr) (n : Nat) (rest : List Region) :=
  (fp, s.vg.rd, claimed n (s.vg.gpr .rsp) fp :: rest, s.vg.syms, s.lo)

structure Prepared (p : Path) (s u : S) (fp : Addr) (n : Nat) (rest : List Region) : Prop where
  env : fixed u = entryEnv s fp n rest
  di : u.vg.gpr .rdi = s.vg.gpr .rdi
  si : u.vg.gpr .rsi = s.vg.gpr .rsi
  mem : u.vg.mem = setup p s fp

set_option linter.unusedSimpArgs false

variable {p : Path} {s u : S} {n : Nat} {rest : List Region}

theorem stores_run (h : Reserved p s u n rest)
    (hs : Space p s.lo (s.vg.gpr .rsp) (bottom p (s.vg.gpr .rsp))) :
    ∃ v, Runs (stores p) u v ∧ Prepared p s v (bottom p (s.vg.gpr .rsp)) n rest := by
  have wr (k : Nat) (hk : k ≤ 24) :
      InRegions u.vg.wr (metadata p (bottom p (s.vg.gpr .rsp)) k) 8 := by
    rw [h.wr]
    exact ⟨_, List.mem_cons_self, writable (hs.meta hk)⟩
  have w0 := wr 0 (by decide)
  simp only [metadata, Nat.add_zero] at wr w0
  apply runs_of_eq
  · rw [execBlock_acc]
    simp -implicitDefEqProofs (disch := no_recover first | (apply wr; decide) |
      (simp only [wr_setMem]; apply wr; decide)) only
      [stores, prologue, List.cons_append, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
       List.take_zero, execAcc_cons, execAcc_nil, Rind.X86_64.exec, VG.X86_64.exec, State.ea, m,
       BitVec.ofInt_natCast, h.sp, store64_of u.vg w0, store64_of, gpr_setMem, mem_setMem, Option.map_some]
    rfl
  · refine ⟨?_, h.di, h.si, ?_⟩
    · simp only [fixed, entryEnv, gpr_setMem, rd_setMem, wr_setMem, syms_mem, h.sp, h.rd, h.wr, h.sym, h.lo]
    · simp only [setup, metadata, mem_setMem, h.ax, h.dx, h.di, h.si, h.mem, Nat.add_zero]

def entryMasks (p : Path) (g : State) : Prop :=
  p = .avx →
    (g.syms p.name + 544).toNat % 16 = 0 ∧ (g.syms p.name + 576).toNat % 16 = 0 ∧
    g.load128 (g.syms p.name + 544) = some loMask ∧ g.load128 (g.syms p.name + 576) = some hiMask

private theorem eight : List.range 8 = [0,1,2,3,4,5,6,7] := rfl
private theorem load_reg (g : State) (d : Reg) (a : Addr) : (g.setReg d a).load128 = g.load128 := rfl
private theorem load_v (g : State) (d : XReg) (x y : BitVec 128) :
    (g.setV .l128 d x y).load128 = g.load128 := rfl
private theorem syms_v (g : State) (d : XReg) (x y : BitVec 128) :
    (g.setV .l128 d x y).syms = g.syms := rfl
private theorem zero_load (g : State) :
    ({g with ymmHi := fun _ => 0, zmmHi := fun _ => 0} : State).load128 = g.load128 := rfl

theorem initial_run (p : Path) (s : S) (hr : stateRegion (s.vg.gpr .rdi) (8*p.bytes) ∈ s.vg.wr)
    (hm : entryMasks p s.vg) :
    ∃ u, Runs (initial p) s u ∧ fixed u = fixed s ∧ u.vg.mem = s.vg.mem ∧ u.vg.gpr .rsi = s.vg.gpr .rsi ∧
      working (8*p.bytes) u 0 = snapshot (8*p.bytes) s.vg.mem (s.vg.gpr .rdi) ∧ MaskRegs p u := by
  have read (i : Nat) (hi : i < 8) :
      InRegions (s.vg.rd ++ s.vg.wr) (atWord (s.vg.gpr .rdi) (8*p.bytes) i) (8*p.bytes/8) :=
    ⟨_, List.mem_append_right _ hr, state_in (width p) _ i hi⟩
  cases p <;> (
    simp only [entryMasks, reduceCtorEq, true_implies, false_implies] at hm
    simp only [atWord, Path.bytes, reduceCtorEq, ↓reduceIte, Nat.reduceMul, Nat.reduceDiv] at read
    apply runs_of_eq
    · rw [execBlock_acc]
      simp -implicitDefEqProofs (disch := no_recover first | decide |
          ((try simp only [rd_setReg, wr_setReg]); apply read; decide)) only
        [initial, prologue, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero,
         eight, List.map_cons, List.map_nil, mov, Path.bytes, reduceCtorEq, ↓reduceIte, execAcc_cons,
         execAcc_nil, Rind.X86_64.exec, VG.X86_64.exec, readSrc32, readSrc, State.ea, m, State.setReg32,
         load32_of, load64_of, mem_setReg, written, different, Option.map_some, Option.bind_some,
         BitVec.ofInt_natCast, VOp.exec, Rind.X86_64.Mem.ea, load_reg, load_v, zero_load, syms_reg, syms_v,
         show BitVec.ofInt 64 544 = 544 from rfl, show BitVec.ofInt 64 576 = 576 from rfl, hm]
      rfl
    · refine ⟨rfl, rfl, rfl, ?_, ?_⟩
      · simp -implicitDefEqProofs (disch := decide) only [working, word, snapshot, eight, List.map_cons,
          List.map_nil, atWord, show 8*Path.scalar256.bytes = 32 from rfl,
          show 8*Path.ssse3.bytes = 32 from rfl, show 8*Path.avx.bytes = 32 from rfl,
          show 8*Path.scalar512.bytes = 64 from rfl, Nat.reduceMul, Nat.reduceDiv,
          written, different, RegUpd.gpr_setV, BitVec.setWidth_eq, low_extend]
        simp only [List.cons.injEq, and_true]
        repeat' first | constructor | exact low_extend _
      · simp -implicitDefEqProofs only [MaskRegs, RegUpd.xmm_setV, reduceCtorEq, ↓reduceIte,
          true_implies, false_implies, and_self])

structure Entry (p : Path) (s u : S) (fp : Addr) (n : Nat) (rest : List Region) : Prop where
  env : fixed u = entryEnv s fp n rest
  si : u.vg.gpr .rsi = s.vg.gpr .rsi
  mem : u.vg.mem = setup p s fp
  regs : working (8*p.bytes) u 0 = snapshot (8*p.bytes) u.vg.mem (s.vg.gpr .rdi)
  masks : MaskRegs p u

theorem entry_run (hw : s.vg.wr = ⟨s.vg.gpr .rsp, n⟩ :: rest)
    (hr : stateRegion (s.vg.gpr .rdi) (8*p.bytes) ∈ rest)
    (hs : Space p s.lo (s.vg.gpr .rsp) (bottom p (s.vg.gpr .rsp)))
    (hm : ∀ v, Prepared p s v (bottom p (s.vg.gpr .rsp)) n rest → entryMasks p v.vg) :
    ∃ u, Runs (prologue p) s u ∧ Entry p s u (bottom p (s.vg.gpr .rsp)) n rest := by
  have := hs.size
  have := hs.low
  obtain ⟨x, ex, hx⟩ := pushes_run hw (by omega)
  obtain ⟨y, ey, hy⟩ := reserve_run hx hs
  obtain ⟨z, ez, hz⟩ := stores_run hy hs
  have env := hz.env
  simp only [fixed, entryEnv, Prod.mk.injEq] at env
  obtain ⟨u, eu, cu, mu, si, regs, masks⟩ := initial_run p z
    (by rw [hz.di, env.2.2.1]; exact List.mem_cons_of_mem _ hr) (hm z hz)
  rw [entry_split]
  exact ⟨u, ((ex.append ey).append ez).append eu, cu.trans hz.env, si.trans hz.si, mu.trans hz.mem,
    by rw [mu, ← hz.di]; exact regs, masks⟩

end rind.x86_64.sha2asm
