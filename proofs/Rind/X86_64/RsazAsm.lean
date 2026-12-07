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

/-- `g` with `v` written at `a`: a store's result, folded, so that a block of stores does not copy each
state into the next. -/
def storeW (g : VG.X86_64.State) (a : Addr) {w : Nat} (v : BitVec w) : VG.X86_64.State :=
  setMem g (g.mem.writeW a v)

section
variable (g : VG.X86_64.State) (a : Addr) {w : Nat} (v : BitVec w)
@[simp] theorem gpr_storeW : (storeW g a v).gpr = g.gpr := rfl
@[simp] theorem mem_storeW : (storeW g a v).mem = g.mem.writeW a v := rfl
@[simp] theorem rd_storeW : (storeW g a v).rd = g.rd := rfl
@[simp] theorem wr_storeW : (storeW g a v).wr = g.wr := rfl
@[simp] theorem xmm_storeW : (storeW g a v).xmm = g.xmm := rfl
@[simp] theorem ymmHi_storeW : (storeW g a v).ymmHi = g.ymmHi := rfl
@[simp] theorem syms_storeW : (storeW g a v).syms = g.syms := rfl
@[simp] theorem zf_storeW : (storeW g a v).zf = g.zf := rfl
@[simp] theorem ea_storeW (o : MemOp) : (storeW g a v).ea o = g.ea o := rfl
end

theorem store256W_of {g : VG.X86_64.State} {a : Addr} {v : BitVec 256} (h : InRegions g.wr a 32) :
    g.store256 a v = some (storeW g a v) :=
  store256_of g h

theorem extract_append_lanes (v : BitVec 256) : v.extractLsb' 128 128 ++ v.extractLsb' 0 128 = v :=
  BitVec.extractLsb'_append_extractLsb' (w := 128) (len := 128) (x := v)

theorem writeW_other (m : Mem) (a y : Addr) {w : Nat} (v : BitVec w) (h : w / 8 ≤ (y - a).toNat) :
    (m.writeW a v) y = m y := by
  unfold Mem.writeW; exact write_other _ _ _ _ _ h

theorem toNat_off (a : Addr) (k : Nat) (h : a.toNat + k < 2 ^ 64) : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem off_off (a : Addr) (j k : Nat) : a + BitVec.ofNat 64 j + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (j + k) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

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

/-- Bit `b` of `n` bytes read from `a`. -/
theorem getLsbD_read (m : Mem) (a : Addr) (n b : Nat) :
    (m.read a n).getLsbD b = (decide (b < 8 * n) && (m (a + BitVec.ofNat 64 (b / 8))).getLsbD (b % 8)) := by
  induction n generalizing a b with
  | zero => simp [Mem.read]
  | succ n ih =>
    simp only [Mem.read, BitVec.getLsbD_append]
    by_cases hb : b < 8
    · simp [hb, Nat.div_eq_of_lt hb, Nat.mod_eq_of_lt hb, show b < 8 * (n + 1) by omega]
    · simp only [hb, ↓reduceIte, ih]
      have e1 : a + 1 + BitVec.ofNat 64 ((b - 8) / 8) = a + BitVec.ofNat 64 (b / 8) := by
        rw [BitVec.add_assoc, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add_ofNat]
        rw [show 1 + (b - 8) / 8 = b / 8 by omega]
      rw [e1, show (b - 8) % 8 = b % 8 by omega]
      congr 1; simp only [decide_eq_decide]; omega

/-- Bytes `k` to `k + j` of a `w`-bit read, read alone. -/
theorem readW_extract (m : Mem) (a : Addr) (w k j : Nat) (hw : w % 8 = 0) (h : 8 * k + 8 * j ≤ w) :
    (m.readW a w).extractLsb' (8 * k) (8 * j) = m.readW (a + BitVec.ofNat 64 k) (8 * j) := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [Mem.readW, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, getLsbD_read, hb, decide_true,
    Bool.true_and]
  have e : a + BitVec.ofNat 64 ((8 * k + b) / 8) = a + BitVec.ofNat 64 k + BitVec.ofNat 64 (b / 8) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [e, show (8 * k + b) % 8 = b % 8 by omega]
  simp [show 8 * k + b < w by omega, show 8 * k + b < 8 * (w / 8) by omega, hb]

theorem readW_lane0 (m : Mem) (a : Addr) : (m.readW a 256).extractLsb' 0 128 = m.readW a 128 := by
  have h := readW_extract m a 256 0 16 (by norm_num) (by norm_num)
  simpa using h

theorem readW_lane1 (m : Mem) (a : Addr) : (m.readW a 256).extractLsb' 128 128 = m.readW (a + 16#64) 128 :=
  readW_extract m a 256 16 16 (by norm_num) (by norm_num)

/-- A 16-byte read is its two words, high first. -/
theorem readW128_words (m : Mem) (a : Addr) : m.readW a 128 = m.readW (a + 8#64) 64 ++ m.readW a 64 := by
  have h1 := readW_extract m a 128 0 8 (by norm_num) (by norm_num)
  have h2 := readW_extract m a 128 8 8 (by norm_num) (by norm_num)
  simp only [Nat.mul_zero, BitVec.add_zero] at h1 h2
  rw [← h1, ← h2]
  exact (BitVec.extractLsb'_append_extractLsb' (w := 64) (len := 64) (x := m.readW a 128)).symm

/-- `g` with the writable regions `w`, memory `m`, and unknowns `u`: what `moveSp` leaves, folded, so that
`simp` does not copy `g` into each field. -/
def setStack (g : VG.X86_64.State) (w : List Region) (m : Mem) (u : Nat → BitVec 64) : VG.X86_64.State :=
  { g with wr := w, mem := m, unknowns := u }

section
variable (g : VG.X86_64.State) (w : List Region) (m : Mem) (u : Nat → BitVec 64)
@[simp] theorem gpr_setStack : (setStack g w m u).gpr = g.gpr := rfl
@[simp] theorem mem_setStack : (setStack g w m u).mem = m := rfl
@[simp] theorem rd_setStack : (setStack g w m u).rd = g.rd := rfl
@[simp] theorem wr_setStack : (setStack g w m u).wr = w := rfl
@[simp] theorem xmm_setStack : (setStack g w m u).xmm = g.xmm := rfl
@[simp] theorem ymmHi_setStack : (setStack g w m u).ymmHi = g.ymmHi := rfl
@[simp] theorem syms_setStack : (setStack g w m u).syms = g.syms := rfl
@[simp] theorem zf_setStack : (setStack g w m u).zf = g.zf := rfl
@[simp] theorem ea_setStack (o : MemOp) : (setStack g w m u).ea o = g.ea o := rfl
end

/-- `moveSp` lowering `rsp` to `v`, at least `lo`. -/
theorem moveSp_down (s : S) (v : Addr) (n : Nat) (rest : List Region)
    (hwr : s.vg.wr = ⟨s.vg.gpr .rsp, n⟩ :: rest) (h1 : s.lo.toNat ≤ v.toNat) (h2 : v.toNat ≤ (s.vg.gpr .rsp).toNat) :
    Rind.X86_64.moveSp s v = some { s with vg := (setStack (s.vg.setReg .rsp v)
      (⟨v, n + ((s.vg.gpr .rsp).toNat - v.toNat)⟩ :: rest) s.vg.mem s.vg.unknowns) } := by
  have hc : Rind.X86_64.claimed s.vg = some n := by simp [Rind.X86_64.claimed, hwr]
  simp only [Rind.X86_64.moveSp, hc, Option.bind_some, hwr, List.tail_cons]
  simp only [h1, h2, and_self, ↓reduceIte]
  rfl

/-- `moveSp` raising `rsp` by at most what the function claimed. -/
theorem moveSp_up (s : S) (v : Addr) (n : Nat) (rest : List Region)
    (hwr : s.vg.wr = ⟨s.vg.gpr .rsp, n⟩ :: rest) (h1 : (s.vg.gpr .rsp).toNat < v.toNat)
    (h2 : v.toNat - (s.vg.gpr .rsp).toNat ≤ n) :
    Rind.X86_64.moveSp s v = some { s with vg := (setStack (s.vg.setReg .rsp v)
        (⟨v, n - (v.toNat - (s.vg.gpr .rsp).toNat)⟩ :: rest)
        (lose s.vg.mem (s.vg.gpr .rsp) (v.toNat - (s.vg.gpr .rsp).toNat) s.vg.unknowns)
        (fun i => s.vg.unknowns (i + 2 * ((v.toNat - (s.vg.gpr .rsp).toNat + 7) / 8)))) } := by
  have hc : Rind.X86_64.claimed s.vg = some n := by simp [Rind.X86_64.claimed, hwr]
  simp only [Rind.X86_64.moveSp, hc, Option.bind_some, hwr, List.tail_cons]
  simp only [Nat.not_le.mpr h1, and_false, ↓reduceIte, h1, h2, and_self]
  rfl

/-! ## Doublewords -/

theorem dword_ofDwords (a b c d : BitVec 32) :
    dword (ofDwords a b c d) 0 = a ∧ dword (ofDwords a b c d) 1 = b ∧ dword (ofDwords a b c d) 2 = c ∧
      dword (ofDwords a b c d) 3 = d := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [dword, ofDwords] <;>
    (repeat (rw [BitVec.extractLsb'_append_eq_of_le (by omega)])) <;>
    first | exact BitVec.extractLsb'_append_eq_right | exact BitVec.extractLsb'_eq_self

/-- Each doubleword `e`. -/
def ctr (e : Nat) : BitVec 128 := ofDwords (BitVec.ofNat 32 e) (BitVec.ofNat 32 e) (BitVec.ofNat 32 e) (BitVec.ofNat 32 e)

theorem paddd_ctr (a b : Nat) : XBinOp.eval .paddd (ctr a) (ctr b) = ctr (a + b) := by
  obtain ⟨h0, h1, h2, h3⟩ := dword_ofDwords (BitVec.ofNat 32 a) (BitVec.ofNat 32 a) (BitVec.ofNat 32 a)
    (BitVec.ofNat 32 a)
  obtain ⟨g0, g1, g2, g3⟩ := dword_ofDwords (BitVec.ofNat 32 b) (BitVec.ofNat 32 b) (BitVec.ofNat 32 b)
    (BitVec.ofNat 32 b)
  simp only [XBinOp.eval, ctr, h0, h1, h2, h3, g0, g1, g2, g3, BitVec.ofNat_add_ofNat]

/-- `vpcmpeqd` of a counter and a broadcast: all ones where they are equal, else zero. -/
theorem pcmpeqd_ctr (e : Nat) (x : BitVec 32) :
    XBinOp.eval .pcmpeqd (ctr e) (ofDwords x x x x) = if BitVec.ofNat 32 e = x then -1 else 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := dword_ofDwords (BitVec.ofNat 32 e) (BitVec.ofNat 32 e) (BitVec.ofNat 32 e)
    (BitVec.ofNat 32 e)
  obtain ⟨g0, g1, g2, g3⟩ := dword_ofDwords x x x x
  simp only [XBinOp.eval, ctr, h0, h1, h2, h3, g0, g1, g2, g3]
  split <;> decide

end rind.x86_64.rsaz
