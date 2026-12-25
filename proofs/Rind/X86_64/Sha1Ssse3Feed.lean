module
public import Rind.X86_64.Sha1Loop
public import Rind.X86_64.Sha1Ssse3Block
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.AddrArith
@[expose] public section

/-! # Between blocks: preparing a block's first words, and the feed-forward -/

namespace rind.x86_64.sha1ssse3

open VG.X86_64 hiding word
open VG Rind.X86_64.Sha1Ssse3 rind.x86_64.asm rind.spec.holSha1
open rind.spec (words)
open rind.x86_64.sha1 (word at4 at4_apart slots stateAt digest within readable message_word stored)
open rind.x86_64.sha2asm (swapMask swap_words)

variable {M H : List (BitVec 32)} {s u : S}

/-- Once `n` of a block's first three groups are ready: it is loaded, its groups up to `n` are
swapped, and those below `n` are stored with their constant. -/
structure Fresh (M : List (BitVec 32)) (u : S) (n : Nat) : Prop where
  swapped : ∀ q ≤ n, u.vg.xmm (w q) = quad M q
  raw : ∀ q, n < q → q < 4 → XBinOp.eval .pshufb (u.vg.xmm (w q)) swapMask = quad M q
  mask : u.vg.xmm .xmm6 = swapMask
  key : u.vg.xmm .xmm9 = constant 0
  ring : ∀ q < n, u.vg.mem.readW (quadAt (u.vg.gpr .rsp) q) 128 = keyed M q

/-- The machine before a block's first round, at `main`. -/
structure Start (M H : List (BitVec 32)) (u : S) : Prop where
  a : word u .rax = H[0]!
  b : word u .rbx = H[1]!
  c : word u .rcx = H[2]!
  d : word u .rdx = H[3]!
  e : word u .rbp = H[4]!
  t : word u .rsi = H[1]! &&& (H[2]! ^^^ H[3]!)
  fresh : Fresh M u 3

theorem keyed_comm (M : List (BitVec 32)) {q : Nat} (h : q < 5) :
    XBinOp.eval .paddd (quad M q) (constant 0) = keyed M q := by
  have e : constant 0 = constant q := by interval_cases q <;> decide +kernel
  rw [e, keyed, quad, constant, sha2asm.paddd_Q, sha2asm.paddd_Q]
  congr 1 <;> exact BitVec.add_comm _ _

theorem unkey (a b : BitVec 128) : XBinOp.eval .psubd (XBinOp.eval .paddd a b) b = a := by
  rw [← ofDwords_dword a, ← ofDwords_dword b, sha2asm.paddd_Q]
  change ofDwords _ _ _ _ = _
  simp only [dword_ofDwords_0, dword_ofDwords_1, dword_ofDwords_2, dword_ofDwords_3, BitVec.add_sub_cancel]

/-- The byte swap makes the block's words of its bytes. -/
theorem swapped (g : Mem) (a : Addr) {q : Nat} (h : q < 4) :
    XBinOp.eval .pshufb (g.readW (a + BitVec.ofNat 64 (16 * q)) 128) swapMask =
      quad (words (memoryBytes g a 64)) q := by
  have lane {l : Nat} (hl : l < 4) : bswap32 (dword (g.readW (a + BitVec.ofNat 64 (16 * q)) 128) l) =
      msgSchedule (words (memoryBytes g a 64)) (4 * q + l) := by
    rw [dword_readW _ _ hl, BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * q + 4 * l = 4 * (4 * q + l) by omega]
    exact message_word g a (by omega)
  rw [← ofDwords_dword (g.readW _ 128), swap_words, lane (by decide), lane (by decide), lane (by decide),
    lane (by decide)]
  rfl

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

/-- What the vector instructions between blocks run on. -/
structure Fetch (s : S) : Prop where
  table : Table s
  stack : Stack s
  input : ∀ q < 4, InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .r9 + BitVec.ofNat 64 (16 * q)) 16

/-- The same machine, `r9` past the block just loaded. -/
structure Loaded (s u : S) : Prop where
  next : u.vg.gpr .r9 = s.vg.gpr .r9 + BitVec.ofNat 64 64
  gpr : ∀ r, r ≠ .r9 → u.vg.gpr r = s.vg.gpr r
  other : (u.vg.rd, u.vg.wr, u.lo, u.k, u.vg.syms, upper u.vg) =
    (s.vg.rd, s.vg.wr, s.lo, s.k, s.vg.syms, upper s.vg)

section
variable (g : State) (d : XReg) (v : BitVec 128)
theorem setXmm_setReg (r : Reg) (a : BitVec 64) : (g.setReg r a).xmm = g.xmm := rfl
theorem upper_setReg (r : Reg) (a : BitVec 64) : upper (g.setReg r a) = upper g := rfl
theorem upper_arithFlags {n} (a : BitVec n) (c o : Bool) : upper (arithFlags g a c o) = upper g := rfl
theorem syms_setReg (r : Reg) (a : BitVec 64) : (g.setReg r a).syms = g.syms := rfl
theorem syms_arithFlags {n} (a : BitVec n) (c o : Bool) : (arithFlags g a c o).syms = g.syms := rfl
end

local macro "xmm_simp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp (disch := no_recover first
    | assumption
    | decide
    | (simp only [rd_setXmm, rd_setMem, rd_setReg, rd_arithFlags, wr_setXmm, wr_setMem, wr_setReg,
        wr_arithFlags]; assumption)) only
    [$xs,*, Rind.X86_64.Sha1Ssse3.key, save, bin, shift, x, m, next, List.cons_append, List.nil_append,
     execAcc_cons, execAcc_nil, Rind.X86_64.exec, VG.X86_64.exec, execAlu, readSrc, XOp.exec, State.ea, eval_movdqa,
     gpr_setXmm, mem_setXmm, gpr_setMem, mem_setMem, gpr_setReg, mem_setReg, gpr_arithFlags, mem_arithFlags,
     xmm_setMem, xmm_setReg, xmm_arithFlags, xmm_other, xmm_self, BitVec.ofInt_natCast, load128_of, store128_of,
     Option.map_some, Option.bind_some, reduceCtorEq, ↓reduceIte])

theorem four : List.range 4 = [0, 1, 2, 3] := rfl
theorem five : List.range 5 = [0, 1, 2, 3, 4] := rfl

/-- Load a block, and swap its first group. -/
theorem fetch_run (h : Fetch s) : ∃ u, Runs (fetch ++ [bin .pshufb .xmm0 .xmm6, next]) s u ∧
    Fresh (words (memoryBytes s.vg.mem (s.vg.gpr .r9) 64)) u 0 ∧ Loaded s u ∧ u.vg.mem = s.vg.mem := by
  obtain ⟨tb, st, input⟩ := h
  have a4 := tb.align 4 (by decide)
  have r4 := tb.read 4 (by decide)
  have a0 := tb.align 0 (by decide)
  have r0 := tb.read 0 (by decide)
  have v4 := tb.swap
  have v0 := tb.key 0 (by decide)
  have i0 := input 0 (by decide)
  have i1 := input 1 (by decide)
  have i2 := input 2 (by decide)
  have i3 := input 3 (by decide)
  simp only [keyAt, show (32 * ((4 : Nat) : Int) - 64) = 64 from rfl,
    show (32 * ((0 : Nat) : Int) - 64) = -64 from rfl] at a4 r4 a0 r0 v4 v0
  have sw := fun {q} hq => swapped s.vg.mem (s.vg.gpr .r9) (q := q) hq
  apply runs_of_eq
  · rw [execBlock_acc]
    xmm_simp [fetch, four, List.map_cons, List.map_nil, w, a4, a0, v4, v0, Nat.reduceMod, List.getD_cons_zero,
      List.getD_cons_succ]
    rfl
  · have w0 : w 0 = .xmm0 := rfl
    have w1 : w 1 = .xmm1 := rfl
    have w2 : w 2 = .xmm2 := rfl
    have w3 : w 3 = .xmm3 := rfl
    refine ⟨⟨?_, ?_, ?_, ?_, fun q hq => absurd hq (Nat.not_lt_zero q)⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro q hq
      obtain rfl : q = 0 := by omega
      rw [← sw (by decide)]
      xmm_simp [w0]
    · intro q lo hi
      rw [← sw hi]
      interval_cases q <;> xmm_simp [w1, w2, w3]
    · xmm_simp [w0]
    · xmm_simp [w0]
    · xmm_simp [show (64 : BitVec 32).signExtend 64 = BitVec.ofNat 64 64 by decide]
    · intro r hr
      xmm_simp [hr]
    · xmm_simp [rd_setXmm, wr_setXmm, syms_setXmm, upper_setXmm, rd_setReg, wr_setReg, syms_setReg, upper_setReg,
        rd_arithFlags, wr_arithFlags, syms_arithFlags, upper_arithFlags]
    · xmm_simp [mem_setXmm]

/-- Load the first block, and prepare its first three groups. -/
theorem prepare_run (h : Fetch s) : ∃ u, Runs prepare s u ∧
    Fresh (words (memoryBytes s.vg.mem (s.vg.gpr .r9) 64)) u 3 ∧ Loaded s u ∧
    VG.Frame [slots (s.vg.gpr .rsp)] s.vg.mem u.vg.mem := by
  obtain ⟨tb, st, input⟩ := h
  have a4 := tb.align 4 (by decide)
  have r4 := tb.read 4 (by decide)
  have a0 := tb.align 0 (by decide)
  have r0 := tb.read 0 (by decide)
  have v4 := tb.swap
  have v0 := tb.key 0 (by decide)
  have i0 := input 0 (by decide)
  have i1 := input 1 (by decide)
  have i2 := input 2 (by decide)
  have i3 := input 3 (by decide)
  have b0 := st.align 0
  have b1 := st.align 1
  have b2 := st.align 2
  have w0 := st.write 0
  have w1 := st.write 1
  have w2 := st.write 2
  simp only [quadAt, Nat.reduceMod] at b0 b1 b2 w0 w1 w2
  simp only [keyAt, show (32 * ((4 : Nat) : Int) - 64) = 64 from rfl,
    show (32 * ((0 : Nat) : Int) - 64) = -64 from rfl] at a4 r4 a0 r0 v4 v0
  have sw := fun {q} hq => swapped s.vg.mem (s.vg.gpr .r9) (q := q) hq
  generalize words (memoryBytes s.vg.mem (s.vg.gpr .r9) 64) = N at sw ⊢
  have s0 := sw (q := 0) (by decide)
  have s1 := sw (q := 1) (by decide)
  have s2 := sw (q := 2) (by decide)
  have s3 := sw (q := 3) (by decide)
  have k0 := keyed_comm N (q := 0) (by decide)
  have k1 := keyed_comm N (q := 1) (by decide)
  have k2 := keyed_comm N (q := 2) (by decide)
  have u0 : XBinOp.eval .psubd (keyed N 0) (constant 0) = quad N 0 := by rw [← k0, unkey]
  have u1 : XBinOp.eval .psubd (keyed N 1) (constant 0) = quad N 1 := by rw [← k1, unkey]
  have u2 : XBinOp.eval .psubd (keyed N 2) (constant 0) = quad N 2 := by rw [← k2, unkey]
  let g₁ := s.vg.mem.writeW (quadAt (s.vg.gpr .rsp) 0) (keyed N 0)
  let g₂ := g₁.writeW (quadAt (s.vg.gpr .rsp) 1) (keyed N 1)
  let g₃ := g₂.writeW (quadAt (s.vg.gpr .rsp) 2) (keyed N 2)
  have mem : ∀ u : S, u.vg.mem = g₃ → u.vg.gpr .rsp = s.vg.gpr .rsp →
      (∀ q < 3, u.vg.mem.readW (quadAt (u.vg.gpr .rsp) q) 128 = keyed N q) ∧
      VG.Frame [slots (s.vg.gpr .rsp)] s.vg.mem u.vg.mem := by
    intro u hu sp
    rw [hu, sp]
    constructor
    · intro q hq
      by_cases e₂ : q = 2
      · subst e₂; exact readW_writeW_128 ..
      refine (readW_writeW_disj _ _ _ _ _ (quad_apart (s.vg.gpr .rsp) (p := 2) (q := q) (by omega))).trans ?_
      by_cases e₁ : q = 1
      · subst e₁; exact readW_writeW_128 ..
      refine (readW_writeW_disj _ _ _ _ _ (quad_apart (s.vg.gpr .rsp) (p := 1) (q := q) (by omega))).trans ?_
      obtain rfl : q = 0 := by omega
      exact readW_writeW_128 ..
    · iterate 3 refine VG.Frame.writeW ?_ (List.mem_singleton_self _) _ (quad_in _ _)
      exact .refl _ _
  apply runs_of_eq
  · rw [execBlock_acc]
    xmm_simp [prepare, fetch, four, List.map_cons, List.map_nil, w, a4, a0, v4, v0, Nat.reduceMod,
      List.getD_cons_zero, List.getD_cons_succ, s0, s1, s2, s3, k0, k1, k2, u0, u1, u2, b0, b1, b2]
    rfl
  · have x0 : w 0 = .xmm0 := rfl
    have x1 : w 1 = .xmm1 := rfl
    have x2 : w 2 = .xmm2 := rfl
    have x3 : w 3 = .xmm3 := rfl
    refine ⟨⟨?_, fun q lo hi => absurd hi (by omega), ?_, ?_, (mem _ ?_ ?_).1⟩, ⟨?_, ?_, ?_⟩, (mem _ ?_ ?_).2⟩
    · intro q hq
      interval_cases q <;> xmm_simp [x0, x1, x2, x3]
    · xmm_simp [x0]
    · xmm_simp [x0]
    · xmm_simp [mem_setXmm]; rfl
    · xmm_simp [mem_setXmm]
    · xmm_simp [show (64 : BitVec 32).signExtend 64 = BitVec.ofNat 64 64 by decide]
    · intro r hr
      xmm_simp [hr]
    · xmm_simp [rd_setXmm, wr_setXmm, syms_setXmm, upper_setXmm, rd_setReg, wr_setReg, syms_setReg, upper_setReg,
        rd_arithFlags, wr_arithFlags, syms_arithFlags, upper_arithFlags, rd_setMem, wr_setMem, syms_setMem, upper_setMem]
    · xmm_simp [mem_setXmm]; rfl
    · xmm_simp [mem_setXmm]

/-- The vector instructions of the last three groups each finish one group of the next block. -/
theorem Fresh.step {n : Nat} (hn : n < 3) (h : Fresh M s n) (st : Stack s) :
    ∃ u, Runs (schedule (17 + n)) s u ∧ Fresh M u (n + 1) ∧ still u = still s ∧
      u.vg.mem = s.vg.mem.writeW (quadAt (s.vg.gpr .rsp) n) (keyed M n) := by
  have sa := st.align n
  have sw := st.write n
  simp only [quadAt] at sa sw
  have hr := h.raw (n + 1) (by omega) (by omega)
  have hs := h.swapped n (Nat.le_refl _)
  have hk := h.key
  have hm := h.mask
  have hc := keyed_comm M (q := n) (by omega)
  have code : schedule (17 + n) = [x (.bin .pshufb (w (n + 1)) .xmm6), x (.bin .paddd (w n) .xmm9),
      .movdqaStore (m .rsp ↑(16 * (n % 4))) (w n), x (.bin .psubd (w n) .xmm9)] := by
    interval_cases n <;> rfl
  have ne : w n ≠ w (n + 1) ∧ w (n + 1) ≠ w n ∧ .xmm6 ≠ w (n + 1) ∧ .xmm9 ≠ w (n + 1) ∧ .xmm6 ≠ w n ∧
      .xmm9 ≠ w n := by interval_cases n <;> decide
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆⟩ := ne
  have regs : ∀ q < 4, q ≠ n → q ≠ n + 1 → w q ≠ w n ∧ w q ≠ w (n + 1) := by
    intro q hq h₁ h₂; interval_cases n <;> interval_cases q <;> first | omega | decide
  rw [code]
  apply runs_of_eq
  · rw [execBlock_acc]
    xmm_simp [hs, hk, hm, hc, sa]
    rfl
  · have back : XBinOp.eval .psubd (keyed M n) (constant 0) = quad M n := by rw [← hc, unkey]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
    · intro q hq
      by_cases e : q = n
      · subst e; xmm_simp [back]
      by_cases e' : q = n + 1
      · subst e'; xmm_simp [hr]
      obtain ⟨r₁, r₂⟩ := regs q (by omega) e e'
      xmm_simp [mem_setXmm]
      exact h.swapped q (by omega)
    · intro q lo hi
      obtain ⟨r₁, r₂⟩ := regs q hi (by omega) (by omega)
      xmm_simp [mem_setXmm]
      exact h.raw q (by omega) hi
    · xmm_simp [hm]
    · xmm_simp [hk]
    · intro q hq
      xmm_simp [mem_setXmm]
      by_cases e : q = n
      · subst e; exact readW_writeW_128 ..
      · refine (readW_writeW_disj _ _ _ _ _ (quad_apart (s.vg.gpr .rsp) (p := n) (q := q) (by omega))).trans ?_
        exact h.ring q (by omega)

/-! ## The feed-forward -/

/-- The new state words, given the working variables after the last round. -/
def fed (r H : List (BitVec 32)) : List (BitVec 32) :=
  [r[0]! + H[0]!, r[1]! + H[1]!, r[2]! + H[2]!, r[3]! + H[3]!, r[4]! + H[4]!]

/-- `again`'s feed-forward, which also moves b and prepares round 0's Ch. -/
def feedAgain : List Ins :=
  [addState .rax 0, addState .rsi 1, addState .rcx 2, addState .rdx 3, saveState .rax 0,
   addState .rbp 4, saveState .rsi 1, mov .rbx (.reg .rsi), saveState .rcx 2, mov .rdi (.reg .rcx),
   saveState .rdx 3, alu .xor .rdi .rdx, saveState .rbp 4, alu .and .rsi .rdi]

def feedLast : List Ins :=
  [addState .rax 0, addState .rsi 1, addState .rcx 2, saveState .rax 0, addState .rdx 3,
   saveState .rsi 1, addState .rbp 4, saveState .rcx 2, saveState .rdx 3, saveState .rbp 4]

/-- The registers a feed-forward leaves alone. -/
def Fed (s u : S) (ws : List (BitVec 32)) : Prop :=
  u.vg.mem = stored s.vg.mem (s.vg.gpr .r8) ws 5 ∧ u.vg.xmm = s.vg.xmm ∧ env u = env s

local macro "feed_simp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp (disch := no_recover first
    | assumption
    | decide
    | (simp only [rd_setReg, rd_arithFlags, rd_setMem, wr_setReg, wr_arithFlags, wr_setMem]; assumption)) only
    [$xs,*, addState, saveState, store, mov, alu, m, execAcc_cons, execAcc_nil, Rind.X86_64.exec, VG.X86_64.exec,
     execAlu32, readSrc32, State.ea, State.setReg32, load32_of, store32_of, Option.map_some, Option.bind_some,
     low_extend, written, different, gpr_arithFlags, gpr_setMem, mem_setReg, mem_arithFlags, mem_setMem,
     BitVec.ofInt_natCast, reduceCtorEq, ↓reduceIte])

theorem Work.done (h : Work M H s 80) :
    word s .rax = (compressRounds M H 80)[0]! ∧ word s .rsi = (compressRounds M H 80)[1]! ∧
    word s .rcx = (compressRounds M H 80)[2]! ∧ word s .rdx = (compressRounds M H 80)[3]! ∧
    word s .rbp = (compressRounds M H 80)[4]! :=
  ⟨h.ha, h.ht, h.hc, h.hd, h.he⟩

section
variable (hw : ∃ r ∈ s.vg.wr, r.Contains (s.vg.gpr .r8) 20)
  {r : List (BitVec 32)} (ha : word s .rax = r[0]!) (hb : word s .rsi = r[1]!) (hc : word s .rcx = r[2]!)
  (hd : word s .rdx = r[3]!) (he : word s .rbp = r[4]!)
include hw ha hb hc hd he

theorem feedLast_run : ∃ u, Runs feedLast s u ∧ Fed s u (fed r (digest s.vg.mem (s.vg.gpr .r8))) := by
  obtain ⟨q, hq, hh⟩ := hw
  have write (j : Nat) (hj : j < 5) : InRegions s.vg.wr (s.vg.gpr .r8 + BitVec.ofNat 64 (4 * j)) 4 :=
    ⟨q, hq, within (n := 5) hh hj⟩
  have w0 := write 0 (by decide)
  have w1 := write 1 (by decide)
  have w2 := write 2 (by decide)
  have w3 := write 3 (by decide)
  have w4 := write 4 (by decide)
  have r0 := readable w0
  have r1 := readable w1
  have r2 := readable w2
  have r3 := readable w3
  have r4 := readable w4
  have sep (i j : Nat) (hi : i < 5) (hj : j < 5) (h : i ≠ j) (g : Mem) (x : BitVec 32) :
      (g.writeW (s.vg.gpr .r8 + BitVec.ofNat 64 (4 * i)) x).readW (s.vg.gpr .r8 + BitVec.ofNat 64 (4 * j)) 32 =
        g.readW (s.vg.gpr .r8 + BitVec.ofNat 64 (4 * j)) 32 :=
    readW_writeW_disj _ _ _ _ _ (at4_apart (by omega) (by omega) h)
  simp only [word] at ha hb hc hd he
  apply runs_of_eq
  · rw [execBlock_acc]
    feed_simp [feedLast, ha, hb, hc, hd, he, sep 0 3, sep 0 4, sep 1 4]
    rfl
  · refine ⟨?_, rfl, rfl⟩
    simp only [stored, fed, digest, five, List.map_cons, List.map_nil, at4, List.getElem!_cons_zero,
      List.getElem!_cons_succ]
    rfl

theorem feedAgain_run : ∃ u, Runs feedAgain s u ∧ Fed s u (fed r (digest s.vg.mem (s.vg.gpr .r8))) ∧
    (let H := fed r (digest s.vg.mem (s.vg.gpr .r8))
     word u .rax = H[0]! ∧ word u .rbx = H[1]! ∧ word u .rcx = H[2]! ∧ word u .rdx = H[3]! ∧ word u .rbp = H[4]! ∧
     word u .rsi = H[1]! &&& (H[2]! ^^^ H[3]!)) := by
  obtain ⟨q, hq, hh⟩ := hw
  have write (j : Nat) (hj : j < 5) : InRegions s.vg.wr (s.vg.gpr .r8 + BitVec.ofNat 64 (4 * j)) 4 :=
    ⟨q, hq, within (n := 5) hh hj⟩
  have w0 := write 0 (by decide)
  have w1 := write 1 (by decide)
  have w2 := write 2 (by decide)
  have w3 := write 3 (by decide)
  have w4 := write 4 (by decide)
  have r0 := readable w0
  have r1 := readable w1
  have r2 := readable w2
  have r3 := readable w3
  have r4 := readable w4
  have sep (i j : Nat) (hi : i < 5) (hj : j < 5) (h : i ≠ j) (g : Mem) (x : BitVec 32) :
      (g.writeW (s.vg.gpr .r8 + BitVec.ofNat 64 (4 * i)) x).readW (s.vg.gpr .r8 + BitVec.ofNat 64 (4 * j)) 32 =
        g.readW (s.vg.gpr .r8 + BitVec.ofNat 64 (4 * j)) 32 :=
    readW_writeW_disj _ _ _ _ _ (at4_apart (by omega) (by omega) h)
  simp only [word] at ha hb hc hd he
  apply runs_of_eq
  · rw [execBlock_acc]
    feed_simp [feedAgain, ha, hb, hc, hd, he, sep 0 4]
    rfl
  · refine ⟨⟨?_, rfl, rfl⟩, ?_⟩
    · simp only [stored, fed, digest, five, List.map_cons, List.map_nil, at4, List.getElem!_cons_zero,
        List.getElem!_cons_succ]
      rfl
    · simp only [fed, digest, five, List.map_cons, List.map_nil, at4, List.getElem!_cons_zero,
        List.getElem!_cons_succ, word]
      feed_simp [low_extend]
      repeat' apply And.intro
      all_goals first | trivial | rfl

end

end rind.x86_64.sha1ssse3
