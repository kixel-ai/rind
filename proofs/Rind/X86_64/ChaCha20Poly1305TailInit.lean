module
public import Rind.X86_64.ChaCha20Poly1305SmallLoops
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.spec
open rind.spec.chacha20stream (bump bump_get)
open Rind.X86_64.ChaCha20Poly1305

/-!
# Loading the smaller tails' initial rows

Seal and open share the vector setup. The last saved SSE4.1 counter
advances by one at a time. AVX2 keeps the last two counters together
and adds two to both lanes, with the lower lane first in the stream.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave.Small.Init

open WideFeed (Block)

def setup : Width → List Ins
  | .s64 => SealSse.tail64
  | .s128 => SealSse.tail128
  | .s192 => SealSse.tail192
  | .a128 => SealAvx2.tail128
  | .a256 => SealAvx2.tail256
  | .a384 => SealAvx2.tail384

def load (d : Width) := (setup d).take ((setup d).length - (groups d).length)

def save (d : Width) := (setup d).drop ((setup d).length - (groups d).length)

theorem split (d : Width) : setup d = load d ++ save d := (List.take_append_drop _ _).symm

structure Sse (g : State) (st : Block) (i : Nat) : Prop where
  sigma : g.load128 (kAt g.syms 0) = some (row st 0)
  inc : g.load128 (kAt g.syms 112) = some (ofDwords 1 0 0 0)
  key0 : g.load128 (spillAt g 48) = some (row st 1)
  key1 : g.load128 (spillAt g 64) = some (row st 2)
  ctr : g.load128 (spillAt g 96) = some (row (bump st i) 3)
  aligned : (kAt g.syms 0).toNat % 16 = 0
  step : (kAt g.syms 112).toNat % 16 = 0
  align : ∀ o ∈ ([48, 64, 96] : List Int), (spillAt g o).toNat % 16 = 0

structure Avx (g : State) (st : Block) (i : Nat) : Prop where
  prev : 0 < i
  sigma : g.load256 (kAt g.syms 0) = some (row st 0 ++ row st 0)
  inc : g.load256 (kAt g.syms 128) = some (ofDwords 2 0 0 0 ++ ofDwords 2 0 0 0)
  key0 : g.load256 (spillAt g 64) = some (row st 1 ++ row st 1)
  key1 : g.load256 (spillAt g 96) = some (row st 2 ++ row st 2)
  ctr : g.load256 (spillAt g 160) = some (row (bump st i) 3 ++ row (bump st (i - 1)) 3)
  aligned : (kAt g.syms 0).toNat % 32 = 0
  step : (kAt g.syms 128).toNat % 32 = 0
  align : ∀ o ∈ ([64, 96] : List Int), (spillAt g o).toNat % 32 = 0

def Source (d : Width) (g : State) (st : Block) (i : Nat) : Prop :=
  if paired d then Avx g st i else Sse g st i

variable {st : Block} {i : Nat} {s : S}

private theorem advance (h : st.length = 16) (i n : Nat) :
    XBinOp.eval .paddd (row (bump st i) 3) (ofDwords (BitVec.ofNat 32 n) 0 0 0) =
      row (bump st (i + n)) 3 := by
  simp only [row, Nat.reduceMul, Nat.reduceAdd, paddd_W, bump_get st h,
    show (13 : Nat) ≠ 12 by decide, show (14 : Nat) ≠ 12 by decide, show (15 : Nat) ≠ 12 by decide,
    ↓reduceIte, show ∀ x : BitVec 32, x + 0 = x from BitVec.add_zero, BitVec.add_assoc, BitVec.ofNat_add]

private theorem next (h : st.length = 16) (i : Nat) :
    XBinOp.eval .paddd (row (bump st i) 3) (ofDwords 1 0 0 0) =
      row (bump st (i + 1)) 3 := advance h i 1

private theorem pair (h : st.length = 16) (i : Nat) :
    XBinOp.eval .paddd (ofDwords 2 0 0 0) (row (bump st i) 3) =
      row (bump st (i + 2)) 3 := by rw [paddd_comm]; exact advance h i 2

private theorem fixed (h : st.length = 16) (n j : Nat) (hj : j < 3) : row (bump st n) j = row st j := by
  simp only [row, bump_get st h]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The load and counter arithmetic prefix populates every live lane. -/
theorem loaded (d : Width) (h : st.length = 16) (source : Source d s.vg st i) :
    ∃ t w, execBlock I (load d) s = some (t, w) ∧ Blocks d t.vg st i id ∧
      novec t.vg = novec s.vg ∧ t.lo = s.lo ∧ t.k = s.k := by
  have low (p : paired d = false) : Sse s.vg st i := by simpa [Source, p] using source
  have high (p : paired d = true) : Avx s.vg st i := by simpa [Source, p] using source
  rw [execBlock_acc]
  cases d
  all_goals
    first
    | obtain ⟨sigma, inc, k0, k1, ctr, al, step, align⟩ := low rfl
      vec_run [load, setup, groups, SealSse.tail64, SealSse.tail128, SealSse.tail192,
        List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.take_succ_cons, List.take_zero,
        ea_rbp, ea_op_rbp, gpr_setXmm, spillAt_fold, sigma, inc, k0, k1, ctr, al, step,
        align 48 (by decide), align 64 (by decide), align 96 (by decide), reduceCtorEq, next h]
      refine ⟨_, _, rfl, ?_, ?nv, rfl, rfl⟩
      case nv => simp only [novec_setXmm]
    | obtain ⟨prev, sigma, inc, k0, k1, ctr, al, step, align⟩ := high rfl
      vec_run [load, setup, groups, SealAvx2.tail128, SealAvx2.tail256, SealAvx2.tail384,
        List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.take_succ_cons, List.take_zero,
        ea_rbp, ea_op_rbp, gpr_setV, spillAt_fold, sigma, inc, k0, k1, ctr, al, step,
        align 64 (by decide), align 96 (by decide), reduceCtorEq, append_lo, append_hi, pair h,
        show i - 1 + 2 = i + 1 by omega]
      refine ⟨_, _, rfl, ?_, ?nv, rfl, rfl⟩
      case nv => simp only [novec_setV]
  all_goals
    intro r live hi valid
    cases hi <;> cases r <;> simp [paired, groups] at live valid
  all_goals
    simp only [get, lane, Group.apply, words, id_eq, Bool.false_eq_true, ↓reduceIte,
      xmm_setXmm, xmm_setV, ymmHi_setV256, reduceCtorEq,
      fun n => fixed h n 0 (by decide), fun n => fixed h n 1 (by decide), fun n => fixed h n 2 (by decide)]
    rfl

/-- Full batches and the widest tails load all four register groups
before writing any counter slot, so the previous counter is still live. -/
def wideLoad (p : Bool) :=
  if p then SealAvx2.tail512.take 17 else SealSse.mainLoop.take 20

theorem load_sse (h : st.length = 16) (source : Sse s.vg st i) :
    ∃ t w, execBlock I (wideLoad false) s = some (t,w) ∧ WideFeed.four t.vg st i id ∧
      novec t.vg = novec s.vg ∧ t.lo = s.lo ∧ t.k = s.k := by
  obtain ⟨sigma, inc, k0, k1, ctr, al, step, align⟩ := source
  rw [execBlock_acc]
  vec_run [wideLoad, SealSse.mainLoop, List.take_succ_cons, List.take_zero,
    ea_rbp, ea_op_rbp, gpr_setXmm, spillAt_fold, sigma, inc, k0, k1, ctr, al, step,
    align 48 (by decide), align 64 (by decide), align 96 (by decide), reduceCtorEq, next h,
    Bool.false_eq_true]
  refine ⟨_, _, rfl, ?_, by simp only [novec_setXmm], rfl, rfl⟩
  simp only [WideFeed.four, Rows4, Rows, id_eq, xmm_setXmm, reduceCtorEq, ↓reduceIte,
    fun n => fixed h n 0 (by decide), fun n => fixed h n 1 (by decide), fun n => fixed h n 2 (by decide),
    and_self]

theorem load_avx (h : st.length = 16) (source : Avx s.vg st i) :
    ∃ t w, execBlock I (wideLoad true) s = some (t,w) ∧ WideFeed.eight t.vg st i id ∧
      novec t.vg = novec s.vg ∧ t.lo = s.lo ∧ t.k = s.k := by
  obtain ⟨prev, sigma, inc, k0, k1, ctr, al, step, align⟩ := source
  rw [execBlock_acc]
  vec_run [wideLoad, SealAvx2.tail512, List.take_succ_cons, List.take_zero,
    ea_rbp, ea_op_rbp, gpr_setV, spillAt_fold, sigma, inc, k0, k1, ctr, al, step,
    align 64 (by decide), align 96 (by decide), reduceCtorEq, append_lo, append_hi, pair h,
    show i - 1 + 2 = i + 1 by omega]
  refine ⟨_, _, rfl, ?_, by simp only [novec_setV], rfl, rfl⟩
  simp only [WideFeed.eight, Rows8, Rows2, Rows, id_eq, xmm_setV, ymmHi_setV256, reduceCtorEq,
    ↓reduceIte, fun n => fixed h n 0 (by decide), fun n => fixed h n 1 (by decide),
    fun n => fixed h n 2 (by decide), and_self]

end rind.x86_64.chacha20poly1305asm.Interleave.Small.Init

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.Small.Init.loaded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.Small.Init.loaded
