module
public import Rind.X86_64.Sha2Pass
import VerifiedGarbage.Proof.Framework.AddrArith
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

end rind.x86_64.sha2asm
