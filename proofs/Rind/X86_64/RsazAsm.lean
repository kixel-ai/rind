module
public import Rind.X86_64.Asm
@[expose] public section

/-!
# Running aws-lc's RSAZ AVX2 routines symbolically

What the proofs of `rsaz_1024_*_avx2` share: `Asm`'s folded updates with the
vector registers' too (`setV`), whose projections `simp` reads through the
lemmas below, and the 16- and 32-byte loads and stores.
-/

open VG VG.X86_64 rind.x86_64.asm

namespace rind.x86_64.rsaz

section
variable (g : VG.X86_64.State)

@[simp] theorem gpr_setV (len : VLen) (r : XReg) (x y : BitVec 128) : (g.setV len r x y).gpr = g.gpr := rfl
@[simp] theorem mem_setV (len : VLen) (r : XReg) (x y : BitVec 128) : (g.setV len r x y).mem = g.mem := rfl
@[simp] theorem rd_setV (len : VLen) (r : XReg) (x y : BitVec 128) : (g.setV len r x y).rd = g.rd := rfl
@[simp] theorem wr_setV (len : VLen) (r : XReg) (x y : BitVec 128) : (g.setV len r x y).wr = g.wr := rfl
@[simp] theorem zf_setV (len : VLen) (r : XReg) (x y : BitVec 128) : (g.setV len r x y).zf = g.zf := rfl
@[simp] theorem cf_setV (len : VLen) (r : XReg) (x y : BitVec 128) : (g.setV len r x y).cf = g.cf := rfl
@[simp] theorem xmm_setV (len : VLen) (r r' : XReg) (x y : BitVec 128) :
    (g.setV len r x y).xmm r' = if r' = r then x else g.xmm r' := rfl
@[simp] theorem ymmHi_setV_256 (r r' : XReg) (x y : BitVec 128) :
    (g.setV .l256 r x y).ymmHi r' = if r' = r then y else g.ymmHi r' := rfl
@[simp] theorem ymmHi_setV_128 (r r' : XReg) (x y : BitVec 128) :
    (g.setV .l128 r x y).ymmHi r' = if r' = r then 0 else g.ymmHi r' := rfl
@[simp] theorem ea_setV (len : VLen) (r : XReg) (x y : BitVec 128) (m : MemOp) :
    (g.setV len r x y).ea m = g.ea m := rfl

@[simp] theorem ymmHi_setReg (d : Reg) (v : BitVec 64) : (g.setReg d v).ymmHi = g.ymmHi := rfl
@[simp] theorem ymmHi_setFlags (a b c d : Option Bool) : (g.setFlags a b c d).ymmHi = g.ymmHi := rfl
@[simp] theorem xmm_setFlags' (a b c d : Option Bool) : (g.setFlags a b c d).xmm = g.xmm := rfl
@[simp] theorem ymmHi_arithFlags {w : Nat} (x : BitVec w) (c o : Bool) : (arithFlags g x c o).ymmHi = g.ymmHi := rfl
@[simp] theorem ymmHi_setMem (m : Mem) : (setMem g m).ymmHi = g.ymmHi := rfl
@[simp] theorem setReg32_eq (d : Reg) (v : BitVec 32) : g.setReg32 d v = g.setReg d (v.setWidth 64) := rfl

theorem ymm_eq (r : XReg) : g.ymm r = g.ymmHi r ++ g.xmm r := rfl

theorem load256_of {a : Addr} (h : InRegions (g.rd ++ g.wr) a 32) : g.load256 a = some (g.mem.readW a 256) := by
  simp [State.load256, h]

theorem load128_of {a : Addr} (h : InRegions (g.rd ++ g.wr) a 16) : g.load128 a = some (g.mem.readW a 128) := by
  simp [State.load128, h]

theorem store128_of {a : Addr} {v : BitVec 128} (h : InRegions g.wr a 16) :
    g.store128 a v = some (setMem g (g.mem.writeW a v)) := by
  simp [State.store128, h, setMem]

theorem store256_of {a : Addr} {v : BitVec 256} (h : InRegions g.wr a 32) :
    g.store256 a v = some (setMem g (g.mem.writeW a v)) := by
  simp [State.store256, h, setMem]
end

theorem extract_append_lanes (v : BitVec 256) : v.extractLsb' 128 128 ++ v.extractLsb' 0 128 = v :=
  BitVec.extractLsb'_append_extractLsb' (w := 128) (len := 128) (x := v)

theorem writeW_other (m : Mem) (a y : Addr) {w : Nat} (v : BitVec w) (h : w / 8 ≤ (y - a).toNat) :
    (m.writeW a v) y = m y := by
  unfold Mem.writeW; exact write_other _ _ _ _ _ h

/-- `j` bytes `k` into an `N`-byte write, read back. -/
theorem read_write_off (m : Mem) (a : Addr) (N : Nat) (v : BitVec (8 * N)) (hN : N < 2 ^ 64) :
    ∀ j k, k + j ≤ N → (m.write a N v).read (a + BitVec.ofNat 64 k) j = v.extractLsb' (8 * k) (8 * j) := by
  intro j
  induction j with
  | zero => intro k _; apply BitVec.eq_of_getLsbD_eq; intro i hi; omega
  | succ j ih =>
    intro k hk
    simp only [Mem.read]
    rw [show a + BitVec.ofNat 64 k + 1 = a + BitVec.ofNat 64 (k + 1) by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp, ih (k + 1) (by omega)]
    have hb : (a + BitVec.ofNat 64 k - a).toNat = k := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]; simp; omega
    simp only [Mem.write, hb, show k < N by omega, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    clear hb
    have e := BitVec.getLsbD_extractLsb' (x := v) (start := 8 * k) (len := 8 * (j + 1)) (i := i)
    refine Eq.trans ?_ e.symm
    split_ifs with h
    · simp [h, show i < 8 * (j + 1) by omega]
    · simp only [show i - 8 < 8 * j by omega, show i < 8 * (j + 1) by omega, decide_true, Bool.true_and]
      congr 1; omega

/-- A write of `w` bits, read back. -/
theorem readW_writeW_self' (m : Mem) (a : Addr) {w : Nat} (v : BitVec w) (hw : w % 8 = 0) (hn : w / 8 < 2 ^ 64) :
    (m.writeW a v).readW a w = v := by
  have h := read_write_off m a (w / 8) (v.setWidth (8 * (w / 8))) hn (w / 8) 0 (by omega)
  rw [show a + BitVec.ofNat 64 0 = a by simp, Nat.mul_zero] at h
  simp only [Mem.readW, Mem.writeW, h]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi, show i < 8 * (w / 8) by omega]

theorem readW_congr (m m' : Mem) (a : Addr) (w : Nat)
    (h : ∀ k < w / 8, m' (a + BitVec.ofNat 64 k) = m (a + BitVec.ofNat 64 k)) : m'.readW a w = m.readW a w := by
  simp only [Mem.readW]; rw [read_congr m m' a _ h]

end rind.x86_64.rsaz
