module
public import Rind.X86_64.Sha2Pass
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.X86_64.Avx
@[expose] public section

/-! # Initializing the SIMD ring from big-endian message words -/

open VG VG.X86_64 Rind.X86_64.Sha2 rind.x86_64.asm rind.spec

namespace rind.x86_64.sha2asm

def seed (sp : Addr) (mem : Mem) (W : Words) : Nat → Mem
  | 0 => mem
  | i+1 => (seed sp mem W i).writeW (quadAddr sp i) (pack (wk W) (4*i))

theorem seed_ok (sp : Addr) (mem : Mem) (W : Words) (j : Nat) (hj : j ≤ 4) :
    VG.Frame [ringRegion sp] mem (seed sp mem W j) ∧
    ∀ k < j, (seed sp mem W j).readW (quadAddr sp k) 128 = pack (wk W) (4*k) := by
  induction j with
  | zero => exact ⟨VG.Frame.refl _ _, by simp⟩
  | succ j ih =>
    obtain ⟨frame, stored⟩ := ih (by omega)
    rw [seed]
    constructor
    · apply frame.writeW (List.mem_singleton_self _)
      simp only [ringRegion, Region.Contains, quadAddr, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
      omega
    intro k hk
    by_cases e : k = j
    · subst k; exact Mem.readW_writeW_self _ _ 16 _ (by decide)
    rw [readW_writeW_disj, stored k (by omega)]
    simp only [quadAddr, Offset.add_sub_add_left, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reduceDiv]
    omega

/-- Each unaligned input load supplies four words in FIPS order after the byte shuffle. -/
theorem input_swap {M : Words} {mem : Mem} {a : Addr} (hlen : M.length = 16)
    (words : ∀ i < 16, bswap32 (mem.readW (atWord a 32 i) 32) = M[i]!)
    (j : Nat) (hj : j < 4) :
    XBinOp.eval .pshufb (mem.readW (quadAddr a j) 128) swapMask =
      quad (sha256.schedule M) (4*j) := by
  have hd (d : Nat) (hd : d < 4) :
      bswap32 (dword (mem.readW (quadAddr a j) 128) d) =
        (sha256.schedule M)[4*j+d]! := by
    rw [sha256_rounds.schedule_lt M hlen _ (by omega), ← words (4*j+d) (by omega)]
    congr 1
    have lane := readW_extract mem (quadAddr a j) (w := 128) (k := 4*d) (n := 4) (by omega)
    rw [show 8 * (4*d) = 32*d by omega, quadAddr, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 16*j+4*d = 32/8*(4*j+d) by omega] at lane
    exact lane
  rw [show swapMask = 0x0c0d0e0f08090a0b0405060700010203#128 from rfl, pshufb_bswap,
    hd 0 (by decide), hd 1 (by decide), hd 2 (by decide), hd 3 (by decide)]
  rfl

theorem store128_of (g : State) {a : Addr} {x : BitVec 128} (h : InRegions g.wr a 16) :
    g.store128 a x = some (setMem g (g.mem.writeW a x)) := by simp [State.store128, h, setMem]

theorem seed_add (W : Words) (i : Nat) :
    XBinOp.eval .paddd (quad W i) (pack k256 i) = pack (wk W) i := by rw [quad, pack, paddd_Q]; rfl
theorem seed_add' (W : Words) (i : Nat) :
    XBinOp.eval .paddd (pack k256 i) (quad W i) = pack (wk W) i := by rw [add_comm, seed_add]

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

def loads (p : Path) := (vectorHead p).take (if p = .avx then 14 else 18)
def saves (p : Path) := (vectorHead p).drop (if p = .avx then 14 else 18)

structure Loaded (p : Path) (W H : Words) (s : S) : Prop where
  live : working 32 s 0 = H
  masks : MaskRegs p s
  quads : Quads W 0 0 s
  x4 : s.vg.xmm .xmm4 = pack (wk W) 0
  x5 : s.vg.xmm .xmm5 = pack (wk W) 4
  x6 : s.vg.xmm .xmm6 = pack (wk W) 8
  x7 : s.vg.xmm .xmm7 = pack (wk W) 12

theorem head_split (p : Path) : vectorHead p = loads p ++ saves p :=
  (List.take_append_drop _ _).symm

theorem save_head (p : Path) (hp : p = .avx ∨ p = .ssse3) {W H : Words} {s : S}
    (hs : Stack s) (h : Loaded p W H s) :
    ∃ u, Runs (saves p) s u ∧ context u = context s ∧ u.vg.gpr .rbp = s.vg.gpr .rbp ∧
      u.vg.mem = seed (s.vg.gpr .rsp) s.vg.mem W 4 ∧
      Live W H 0 0 u ∧ Quads W 0 0 u ∧ MaskRegs p u := by
  have stack := hs.aligned
  have store := hs.write
  simp only [quadAddr] at stack store
  rcases hp with rfl | rfl <;> (
    apply runs_of_eq
    · rw [execBlock_acc]
      simp only [saves, vectorHead, reduceCtorEq, ↓reduceIte, List.cons_append, List.nil_append,
        List.drop_succ_cons, List.drop_zero]
      simp (disch := no_recover first
        | decide
        | (simp only [wr_setReg, wr_setMem, wr_arithFlags]; apply store; decide)
        | (apply store; decide)) only
        [mov, alu, reduceCtorEq, ↓reduceIte, execAcc_cons, execAcc_nil, Rind.X86_64.exec,
         Rind.X86_64.addrs, VG.X86_64.exec, VG.X86_64.addrs, State.ea, m,
         readSrc32, execAlu32, srcAddrs, State.setReg32, gpr_setReg, xmm_setReg, xmm_setMem, xmm_arithFlags,
         mem_setMem, mem_setReg, mem_arithFlags, gpr_setMem, gpr_arithFlags,
         Option.map_some, Option.bind_some, List.map_nil, List.map_cons, List.append_nil,
         BitVec.ofInt_natCast, stack, store128_of, h.x4, h.x5, h.x6, h.x7]
      rfl)
  all_goals
    refine ⟨rfl, rfl, rfl, ⟨?_, ?_, ?_⟩, h.quads, h.masks⟩
    · rw [← h.live]
      simp [rounds, vectorWorking, working, word, r, tmp, gpr_setReg, gpr_setMem, gpr_arithFlags]
    all_goals simp [word, r, tmp, gpr_setReg, gpr_setMem, gpr_arithFlags]

/-- From the four shuffled message vectors and sums, establish the invariant
at the start of the three expanding passes. -/
theorem save_init {p : Path} (hp : p = .avx ∨ p = .ssse3) {M H : Words} {s : S}
    (hlen : M.length = 16) (hs : Stack s) (ht : Table (s.vg.gpr .rbp) s)
    (h : Loaded p (sha256.schedule M) H s) :
    ∃ u, Runs (saves p) s u ∧ VectorStart p M H u ∧ context u = context s ∧
      VG.Frame [ringRegion (s.vg.gpr .rsp)] s.vg.mem u.vg.mem := by
  obtain ⟨u, hu, ctx, bp, mem, live, quads, mask⟩ := save_head p hp hs h
  obtain ⟨frame, ring⟩ := seed_ok (s.vg.gpr .rsp) s.vg.mem (sha256.schedule M) 4 le_rfl
  rw [← mem] at frame ring
  refine ⟨u, hu, ⟨hlen, ⟨live, quads, ?_, mask⟩, hs.of_context ctx, ?_⟩, ctx, frame⟩
  · intro i hi
    rw [show u.vg.gpr .rsp = s.vg.gpr .rsp from congrArg Prod.fst ctx]
    simpa using ring i hi
  · rw [bp]; exact ht.keep ctx frame

/-- The memory operands of the SIMD prefix. Only the constant loads need alignment. -/
structure HeadData (p : Path) (M : Words) (s : S) : Prop where
  len : M.length = 16
  message : ∀ i < 16, bswap32 (s.vg.mem.readW (atWord (s.vg.gpr .rsi) 32 i) 32) = M[i]!
  read : ∀ i < 4, InRegions (s.vg.rd ++ s.vg.wr) (quadAddr (s.vg.gpr .rsi) i) 16
  swap : s.vg.load128 (s.vg.syms p.name + 512) = some swapMask
  aligned : (s.vg.syms p.name + 512).toNat % 16 = 0
  key : ∀ i < 4, s.vg.load128 (s.vg.syms p.name + BitVec.ofNat 64 (32*i)) = some (pack k256 (4*i))
  align : ∀ i < 4, (s.vg.syms p.name + BitVec.ofNat 64 (32*i)).toNat % 16 = 0

namespace Head
open RegUpd (gpr_setV gpr_setXmm rd_setV rd_setXmm wr_setV wr_setXmm mem_setV mem_setXmm
  xmm_setV xmm_setXmm_self xmm_setXmm_of_ne)

-- Keep projection proofs explicit (-implicitDefEqProofs). Otherwise the kernel
-- recomputes the packed shifts and table entries while comparing whole states.

private def fetch (p : Path) := (loads p).take 7
private def shuffle (p : Path) := ((loads p).drop 7).take (if p = .avx then 4 else 7)
private def finish (p : Path) := (loads p).drop (if p = .avx then 11 else 14)

private theorem split (p : Path) : loads p = fetch p ++ shuffle p ++ finish p := by
  cases p <;> rfl

private theorem load_v (g : State) (d : XReg) (x y : BitVec 128) :
    (g.setV .l128 d x y).load128 = g.load128 := rfl
private theorem load_x (g : State) (d : XReg) (x : BitVec 128) :
    (g.setXmm d x).load128 = g.load128 := rfl
private theorem ea_v (g : State) (d : XReg) (x y : BitVec 128) :
    (g.setV .l128 d x y).ea = g.ea := rfl
private theorem ea_x (g : State) (d : XReg) (x : BitVec 128) :
    (g.setXmm d x).ea = g.ea := rfl
private theorem syms_v (g : State) (d : XReg) (x y : BitVec 128) :
    (g.setV .l128 d x y).syms = g.syms := rfl
private theorem syms_x (g : State) (d : XReg) (x : BitVec 128) :
    (g.setXmm d x).syms = g.syms := rfl
private theorem lane (g : State) (d : XReg) : g.lane d 0 = g.xmm d := rfl
private theorem move (x y : BitVec 128) : XBinOp.eval .movdqa x y = y := rfl

/-- At the LEA, only xmm0 has already been shuffled. -/
private structure Fetched (W : Words) (s : S) : Prop where
  mask : s.vg.xmm .xmm7 = swapMask
  first : s.vg.xmm .xmm0 = quad W 0
  second : XBinOp.eval .pshufb (s.vg.xmm .xmm1) swapMask = quad W 4
  third : XBinOp.eval .pshufb (s.vg.xmm .xmm2) swapMask = quad W 8
  fourth : XBinOp.eval .pshufb (s.vg.xmm .xmm3) swapMask = quad W 12

private structure Kept (p : Path) (s u : S) : Prop where
  ctx : context u = context s
  mem : u.vg.mem = s.vg.mem
  live : working 32 u 0 = working 32 s 0
  masks : MaskRegs p s → MaskRegs p u

local macro "head_simp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp -implicitDefEqProofs (disch := decide) only [$xs,*, loads, vectorHead, List.cons_append,
    List.nil_append, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
    execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec, VG.X86_64.addrs,
    x, v, VOp.exec, XOp.exec, VBinOp.sse, lane, move, load_v, load_x, ea_v, ea_x, Rind.X86_64.Mem.ea,
    Option.map_some, List.map_cons, List.map_nil, List.append_nil, context, working, word, MaskRegs,
    xmm_setReg, gpr_setReg, mem_setReg, rd_setReg, wr_setReg, syms_reg, gpr_setV, gpr_setXmm, rd_setV,
    rd_setXmm, wr_setV, wr_setXmm, mem_setV, mem_setXmm, syms_v, syms_x, xmm_setV, xmm_setXmm_self,
    xmm_setXmm_of_ne, reduceCtorEq, ↓reduceIte, imp_self, implies_true, true_implies, false_implies,
    seed_add, seed_add'])

private theorem fetch_run {p : Path} (hp : p = .avx ∨ p = .ssse3) {M : Words} {s : S}
    (h : HeadData p M s) :
    ∃ u, Runs (fetch p) s u ∧ Kept p s u ∧ u.vg.gpr .rbp = s.vg.syms p.name ∧
      Fetched (sha256.schedule M) u := by
  have rd (i : Nat) (hi : i < 4) :
      s.vg.load128 (s.vg.ea (m .rsi (16*i))) =
        some (s.vg.mem.readW (quadAddr (s.vg.gpr .rsi) i) 128) := by
    rw [show s.vg.ea (m .rsi (16*i)) = quadAddr (s.vg.gpr .rsi) i by
      simp only [State.ea, m, BitVec.ofInt_natCast, quadAddr]]
    simp only [State.load128, h.read i hi, ↓reduceIte]
  have swap := input_swap h.len h.message
  rcases hp with rfl | rfl <;> (
    apply runs_of_eq
    · rw [execBlock_acc]
      head_simp [fetch, show BitVec.ofInt 64 512 = 512 from rfl, h.aligned, h.swap, rd]
      rfl
    · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
      all_goals head_simp [swap, show BitVec.ofInt 64 0 = 0 from rfl]
      all_goals first | exact BitVec.add_zero _ | rfl)

private structure Keys (s : S) : Prop where
  read : ∀ i < 4, s.vg.load128 (s.vg.ea (m .rbp (32*i))) = some (pack k256 (4*i))
  aligned : ∀ i < 4, (s.vg.ea (m .rbp (32*i))).toNat % 16 = 0

private theorem keys_of {p : Path} {M : Words} {s u : S} (h : HeadData p M s)
    (ctx : context u = context s) (mem : u.vg.mem = s.vg.mem) (bp : u.vg.gpr .rbp = s.vg.syms p.name) :
    Keys u := by
  simp only [context, Prod.mk.injEq] at ctx
  obtain ⟨_, _, rd, wr, _⟩ := ctx
  have load : u.vg.load128 = s.vg.load128 := by
    funext a
    simp only [State.load128, rd, wr, mem]
  constructor <;> intro i hi <;> simp only [State.ea, m, bp, load, BitVec.ofInt_natCast]
  · exact h.key i hi
  · exact h.align i hi

/-- At the last byte shuffle, SSSE3 has also fetched the next two constants. -/
private structure Shuffled (p : Path) (W : Words) (s : S) : Prop where
  x0 : s.vg.xmm .xmm0 = quad W 0
  x1 : s.vg.xmm .xmm1 = quad W 4
  x2 : s.vg.xmm .xmm2 = quad W 8
  x3 : s.vg.xmm .xmm3 = quad W 12
  x4 : s.vg.xmm .xmm4 = pack (wk W) 0
  keys : p = .ssse3 → s.vg.xmm .xmm5 = pack k256 4 ∧ s.vg.xmm .xmm6 = pack k256 8

private theorem shuffle_run {p : Path} (hp : p = .avx ∨ p = .ssse3) {W : Words} {s : S}
    (h : Fetched W s) (k : Keys s) :
    ∃ u, Runs (shuffle p) s u ∧ Kept p s u ∧ u.vg.gpr .rbp = s.vg.gpr .rbp ∧ Shuffled p W u := by
  rcases hp with rfl | rfl <;> (
    apply runs_of_eq
    · rw [execBlock_acc]
      head_simp [shuffle, k.aligned, k.read, h.mask, h.first, h.second, h.third, h.fourth]
      rfl
    · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      all_goals head_simp [h.first, Nat.mul_zero, and_self])

private theorem finish_run {p : Path} (hp : p = .avx ∨ p = .ssse3) {W : Words} {s : S}
    (h : Shuffled p W s) (k : Keys s) (hm : MaskRegs p s) :
    ∃ u, Runs (finish p) s u ∧ context u = context s ∧ u.vg.mem = s.vg.mem ∧
      u.vg.gpr .rbp = s.vg.gpr .rbp ∧ Loaded p W (working 32 s 0) u := by
  rcases hp with rfl | rfl <;> (
    have aux := h.keys
    simp only [MaskRegs, reduceCtorEq, true_implies, false_implies] at aux hm
    apply runs_of_eq
    · rw [execBlock_acc]
      head_simp [finish, k.aligned, k.read, h.x1, h.x2, h.x3, aux]
      rfl
    · refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      case refine_6 =>
        intro d hd
        interval_cases d <;> first | exact h.x0 | exact h.x1 | exact h.x2 | exact h.x3
      all_goals head_simp [h.x4, aux, hm, Nat.reduceMul, and_self])

theorem load_run {p : Path} (hp : p = .avx ∨ p = .ssse3) {M : Words} {s : S}
    (h : HeadData p M s) (hm : MaskRegs p s) :
    ∃ u, Runs (loads p) s u ∧ context u = context s ∧ u.vg.mem = s.vg.mem ∧
      u.vg.gpr .rbp = s.vg.syms p.name ∧ Loaded p (sha256.schedule M) (working 32 s 0) u := by
  obtain ⟨a, ea, ca, ba, ha⟩ := fetch_run hp h
  obtain ⟨b, eb, cb, bb, hb⟩ := shuffle_run hp ha (keys_of h ca.ctx ca.mem ba)
  have ctx := cb.ctx.trans ca.ctx
  have mem := cb.mem.trans ca.mem
  have bp := bb.trans ba
  obtain ⟨u, eu, cu, mu, bu, hu⟩ := finish_run hp hb (keys_of h ctx mem bp) (cb.masks (ca.masks hm))
  rw [cb.live, ca.live] at hu
  rw [split]
  exact ⟨u, (ea.append eb).append eu, cu.trans ctx, mu.trans mem, bu.trans bp, hu⟩

end Head

/-- The actual loads, shuffles, additions and ring stores establish the first pass. -/
theorem vector_head {p : Path} (hp : p = .avx ∨ p = .ssse3) {M : Words} {s : S}
    (h : HeadData p M s) (hm : MaskRegs p s) (hs : Stack s) (ht : Table (s.vg.syms p.name) s) :
    ∃ u, Runs (vectorHead p) s u ∧ VectorStart p M (working 32 s 0) u ∧ context u = context s ∧
      VG.Frame [ringRegion (s.vg.gpr .rsp)] s.vg.mem u.vg.mem := by
  obtain ⟨a, ea, ca, ma, ba, ha⟩ := Head.load_run hp h hm
  have tab := ht.keep ca (by rw [ma]; exact VG.Frame.refl _ _)
  rw [← ba] at tab
  obtain ⟨u, eu, hu, cu, fu⟩ := save_init hp h.len (hs.of_context ca) tab ha
  rw [show a.vg.gpr .rsp = s.vg.gpr .rsp from congrArg Prod.fst ca, ma] at fu
  rw [head_split]
  exact ⟨u, ea.append eu, hu, cu.trans ca, fu⟩

end rind.x86_64.sha2asm
