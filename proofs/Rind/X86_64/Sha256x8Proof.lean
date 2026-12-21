module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Sha256x8Loop
public import Rind.X86_64.Sha256x8Ct
public import Rind.Abi
public import VerifiedGarbage.Proof.Framework.X86_64.Avx
@[expose] public section

/-!
# `sha256x8::compress`

The block takes the eight chaining values at RDI, the eight blocks at RSI
and `TABLE` at RDX. It reserves and aligns 2304 bytes of stack below RSP
(`prologue`), byte-swaps and transposes the blocks' words and the chaining
values into them (`gather`), runs the 64 rounds (`Sha256x8Loop`), adds the
chaining values, transposes back and stores them (`scatter`), and restores
RSP from R11. Each chaining value is then FIPS 180-4's compression of its
block into it.
-/

open VG VG.X86_64 Rind.X86_64.Sha256x8 rind.sha256_rounds rind.x86_64.asm rind.x86_64.block

namespace rind.x86_64.sha256x8

/-- Rust's entry: the chaining values writable, the blocks and `TABLE`
readable, the three apart, room below RSP apart from all of them, and
`TABLE` in place. -/
structure Pre (s : S) : Prop where
  rd : s.vg.rd = [bufB s, bufK s]
  wr : s.vg.wr = [⟨s.vg.gpr .rsp, 0⟩, bufD s]
  room : s.lo.toNat + 2336 ≤ (s.vg.gpr .rsp).toNat
  sepD : (tmp s).Disjoint (bufD s)
  sepB : (tmp s).Disjoint (bufB s)
  sepK : (tmp s).Disjoint (bufK s)
  sepBD : (bufB s).Disjoint (bufD s)
  sepKD : (bufK s).Disjoint (bufD s)
  table : tableAt s.vg.mem (s.vg.gpr .rdx) = table

/-- The declared clobbers, the stack restored, memory written only in the
chaining values and below RSP, and each chaining value FIPS 180-4's
compression of its block into it. -/
structure Post (s u : S) : Prop where
  gpr : ∀ r, r ∉ [.rax, .rcx, .r9, .r11] → u.vg.gpr r = s.vg.gpr r
  other : other u = other s
  rd : u.vg.rd = s.vg.rd
  wr : u.vg.wr = s.vg.wr
  mem : abi.Outside [tmp s, bufD s] s.vg.mem u.vg.mem
  out : states u.vg.mem (s.vg.gpr .rdi) = (List.range 8).map fun j =>
    rind.spec.sha256.compress (states s.vg.mem (s.vg.gpr .rdi))[j]! (blocksAt s.vg.mem (s.vg.gpr .rsi))[j]!

/-! ## Words -/

theorem extract_pack8 (f : Nat → BitVec 32) {l : Nat} (hl : l < 8) :
    (pack8 f).extractLsb' (32 * l) 32 = f l := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h4 : ∀ q < 4, ∀ (a b c d : BitVec 32), (ofDwords a b c d).getLsbD (32 * q + i) =
      if q = 0 then a.getLsbD i else if q = 1 then b.getLsbD i else if q = 2 then c.getLsbD i else d.getLsbD i :=
    fun q hq a b c d => getLsbD_ofDwords_block a b c d hq hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, pack8, BitVec.getLsbD_append]
  interval_cases l
  · simpa [show i < 128 by omega] using h4 0 (by decide) (f 0) (f 1) (f 2) (f 3)
  · simpa [show 32 + i < 128 by omega] using h4 1 (by decide) (f 0) (f 1) (f 2) (f 3)
  · simpa [show 64 + i < 128 by omega] using h4 2 (by decide) (f 0) (f 1) (f 2) (f 3)
  · simpa [show 96 + i < 128 by omega] using h4 3 (by decide) (f 0) (f 1) (f 2) (f 3)
  · simpa [show ¬ 128 + i < 128 by omega] using h4 0 (by decide) (f 4) (f 5) (f 6) (f 7)
  · simpa [show ¬ 160 + i < 128 by omega, show 160 + i - 128 = 32 + i by omega] using
      h4 1 (by decide) (f 4) (f 5) (f 6) (f 7)
  · simpa [show ¬ 192 + i < 128 by omega, show 192 + i - 128 = 64 + i by omega] using
      h4 2 (by decide) (f 4) (f 5) (f 6) (f 7)
  · simpa [show ¬ 224 + i < 128 by omega, show 224 + i - 128 = 96 + i by omega] using
      h4 3 (by decide) (f 4) (f 5) (f 6) (f 7)

theorem pack8_ext {x y : BitVec 256} (h : ∀ l < 8, x.extractLsb' (32 * l) 32 = y.extractLsb' (32 * l) 32) :
    x = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := congrArg (·.getLsbD (i % 32)) (h (i / 32) (by omega))
  simp only [BitVec.getLsbD_extractLsb', show i % 32 < 32 by omega, decide_true, Bool.true_and,
    show 32 * (i / 32) + i % 32 = i by omega] at this
  exact this

theorem read256 (mem : Mem) (a : Addr) :
    mem.readW a 256 = pack8 fun l => mem.readW (a + BitVec.ofNat 64 (4 * l)) 32 := by
  apply pack8_ext
  intro l hl
  rw [extract_pack8 _ hl]
  have := readW_extract mem a (w := 256) (k := 4 * l) (n := 4) (by omega)
  rw [show 8 * (4 * l) = 32 * l by omega] at this
  exact this

/-- Element `l` of the eight at `a`. -/
theorem read_elem (mem : Mem) (a : Addr) {f : Nat → BitVec 32} (h : mem.readW a 256 = pack8 f) {l : Nat}
    (hl : l < 8) : mem.readW (a + BitVec.ofNat 64 (4 * l)) 32 = f l := by
  rw [← extract_pack8 f hl, ← h]
  have := readW_extract mem a (w := 256) (k := 4 * l) (n := 4) (by omega)
  rw [show 8 * (4 * l) = 32 * l by omega] at this
  exact this.symm

private theorem getLsbD_fromLEBytes (m : List VG.Byte) (k : Nat) :
    (BitVec.fromLEBytes m).getLsbD k = (m[k / 8]!).getLsbD (k % 8) := by
  have := BitVec.fromLEBytes_getElem! m k
  rw [BitVec.getElem!_eq_testBit_toNat] at this
  rw [← BitVec.testBit_toNat, this]
  rfl

private theorem be32_eq (a b c d : VG.Byte) : rind.spec.be32 a b c d = (a ++ b ++ c ++ d : BitVec 32) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  show (BitVec.cast rfl (BitVec.fromLEBytes [d, c, b, a])).getLsbD i = _
  rw [BitVec.getLsbD_cast, getLsbD_fromLEBytes]
  obtain h | h | h | h : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 := by omega
  all_goals
    simp only [h, BitVec.getLsbD_append]
    simp
    split_ifs <;> first | omega | (congr 1; omega)

/-- `vpshufb` by the mask makes a little-endian word big-endian. -/
theorem bswap_readW (mem : Mem) (a : Addr) :
    bswap (mem.readW a 32) = rind.spec.be32 (mem a) (mem (a + BitVec.ofNat 64 1)) (mem (a + BitVec.ofNat 64 2))
      (mem (a + BitVec.ofNat 64 3)) := by
  rw [be32_eq]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_bswap _ hi, Mem.readW, BitVec.getLsbD_setWidth, getLsbD_read _ _ (by omega)]
  simp only [BitVec.getLsbD_append]
  interval_cases i <;> simp

theorem table_word {mem : Mem} {a : Addr} (h : tableAt mem a = table) {i : Nat} (hi : i < 520) :
    mem.readW (a + BitVec.ofNat 64 (4 * i)) 32 = table[i]! := by
  have := congrArg (·[i]!) h
  simp only [tableAt] at this
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi] at this
  exact this

theorem table_mask : ∀ l < 8, table[l]! = maskWord l := by decide +kernel

theorem table_k : ∀ t < 64, ∀ l < 8, table[8 + 8 * t + l]! = rind.spec.sha256.K[t]! := by decide +kernel

theorem range_map_get {α : Type} [Inhabited α] (f : Nat → α) {n i : Nat} (h : i < n) :
    ((List.range n).map f)[i]! = f i := by
  rw [List.getElem!_eq_getElem?_getD]; simp [h]

theorem states_get (mem : Mem) (a : Addr) {j i : Nat} (hj : j < 8) (hi : i < 8) :
    ((states mem a)[j]!)[i]! = mem.readW (a + BitVec.ofNat 64 (32 * j + 4 * i)) 32 := by
  rw [states, range_map_get _ hj, range_map_get _ hi]

theorem length_states (mem : Mem) (a : Addr) : (states mem a).length = 8 := by simp [states]

theorem length_state (mem : Mem) (a : Addr) {j : Nat} (hj : j < 8) : ((states mem a)[j]!).length = 8 := by
  rw [states, range_map_get _ hj]; simp

theorem blocks_get (mem : Mem) (a : Addr) {j k : Nat} (hj : j < 8) (hk : k < 64) :
    ((blocksAt mem a)[j]!)[k]! = mem (a + BitVec.ofNat 64 (64 * j + k)) := by
  rw [blocksAt, range_map_get _ hj, range_map_get _ hk]

theorem length_block (mem : Mem) (a : Addr) {j : Nat} (hj : j < 8) : ((blocksAt mem a)[j]!).length = 64 := by
  rw [blocksAt, range_map_get _ hj]; simp

theorem words_get (B : List VG.Byte) {j : Nat} (hj : j < B.length / 4) :
    (rind.spec.words B)[j]! = rind.spec.be32 B[4 * j]! B[4 * j + 1]! B[4 * j + 2]! B[4 * j + 3]! := by
  rw [rind.spec.words, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

theorem zipWith_get {a b : List (BitVec 32)} (ha : a.length = 8) (hb : b.length = 8) {i : Nat} (hi : i < 8) :
    (List.zipWith (· + ·) a b)[i]! = a[i]! + b[i]! := by
  rw [getElem!_pos _ i (by simp [ha, hb, hi]), List.getElem_zipWith, getElem!_pos a i (by omega),
    getElem!_pos b i (by omega)]

theorem ext8 {α : Type} [Inhabited α] {a b : List α} (ha : a.length = 8) (hb : b.length = 8)
    (h : ∀ i < 8, a[i]! = b[i]!) : a = b :=
  List.ext_getElem (ha.trans hb.symm) fun i hi _ => by
    have := h i (by omega)
    rwa [getElem!_pos a i hi, getElem!_pos b i (by omega)] at this

/-! ## The lanes -/

/-- Lane `l`'s chaining value. -/
def Hs (e : S) (l : Nat) : List (BitVec 32) := (states e.vg.mem (e.vg.gpr .rdi))[l]!
/-- Lane `l`'s block. -/
def Bs (e : S) (l : Nat) : List VG.Byte := (blocksAt e.vg.mem (e.vg.gpr .rsi))[l]!
/-- Lane `l`'s message words. -/
def Ms (e : S) (l : Nat) : List (BitVec 32) := rind.spec.words (Bs e l)

theorem length_Ms (e : S) {l : Nat} (hl : l < 8) : (Ms e l).length = 16 := by
  rw [Ms, rind.spec.words, List.length_map, List.length_range, Bs, length_block _ _ hl]

theorem Ms_get (e : S) {l j : Nat} (hl : l < 8) (hj : j < 16) :
    (Ms e l)[j]! = bswap (e.vg.mem.readW (e.vg.gpr .rsi + BitVec.ofNat 64 (64 * l + 4 * j)) 32) := by
  rw [Ms, words_get _ (by rw [Bs, length_block _ _ hl]; omega), bswap_readW, Bs,
    blocks_get _ _ hl (by omega), blocks_get _ _ hl (by omega), blocks_get _ _ hl (by omega),
    blocks_get _ _ hl (by omega)]
  simp only [add_ofNat, Nat.add_assoc]

theorem length_St {H : Nat → List (BitVec 32)} (M : Nat → List (BitVec 32)) {l : Nat} (hH : (H l).length = 8) :
    ∀ i, (St H M l i).length = 8
  | 0 => hH
  | i + 1 => by rw [St_succ]; rfl

/-! ## The stack -/

/-- The buffer `and rsp, -32; sub rsp, 2304` reserves. -/
theorem tBase_bounds {e : S} (h : Pre e) :
    (aligned e).toNat ≤ (e.vg.gpr .rsp).toNat ∧ (e.vg.gpr .rsp).toNat ≤ (aligned e).toNat + 31 ∧
      (tBase e).toNat + 2304 = (aligned e).toNat ∧ e.lo.toNat ≤ (tBase e).toNat := by
  have ha := and_mask (e.vg.gpr .rsp)
  have hr := h.room
  have hlt := (e.vg.gpr .rsp).isLt
  unfold tBase
  rw [show aligned e = e.vg.gpr .rsp &&& (0xffffffe0#32).signExtend 64 from rfl] at *
  rw [BitVec.toNat_sub, ha, show (2304 : BitVec 64).toNat = 2304 from rfl]
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem sub_tmp {e : S} (h : Pre e) : Region.Sub ⟨tBase e, (e.vg.gpr .rsp).toNat - (tBase e).toNat⟩ (tmp e) := by
  obtain ⟨ha, ha', hT, hlo⟩ := tBase_bounds h
  have hr := h.room
  intro a hx
  simp only [Region.Contains, tmp] at *
  bv_omega

theorem bufT_tmp {e : S} (h : Pre e) : Region.Sub (bufT e) (tmp e) := by
  obtain ⟨ha, ha', hT, hlo⟩ := tBase_bounds h
  exact fun a hx => sub_tmp h a (by simp only [Region.Contains, bufT] at *; omega)

/-- What the prologue leaves. -/
structure Prep (e s : S) : Prop where
  vg : s.vg = { e.vg with gpr := s.vg.gpr, cf := s.vg.cf, zf := s.vg.zf, sf := s.vg.sf, of := s.vg.of, wr := s.vg.wr }
  lo : s.lo = e.lo
  k : s.k = e.k
  gpr : ∀ r, r ≠ .r11 → r ≠ .rsp → s.vg.gpr r = e.vg.gpr r
  r11 : s.vg.gpr .r11 = e.vg.gpr .rsp
  rsp : s.vg.gpr .rsp = tBase e
  wr : s.vg.wr = [⟨tBase e, (e.vg.gpr .rsp).toNat - (tBase e).toNat⟩, bufD e]

theorem prologue_run {e : S} (h : Pre e) : ∃ s tr, execBlock I prologue e = some (s, tr) ∧ Prep e s := by
  obtain ⟨ha, ha', hT, hlo⟩ := tBase_bounds h
  let sp := e.vg.gpr .rsp
  let e1 : S := { e with vg := e.vg.setReg .r11 sp }
  let g2 := (arithFlags e1.vg (aligned e) false false).setReg .rsp (aligned e)
  let f2 : S := { e1 with vg := e1.vg.setFlags g2.cf g2.of g2.zf g2.sf }
  have x2 : Rind.X86_64.exec (.aluRsp .and 0xffffffe0) e1 = Rind.X86_64.moveSp f2 (aligned e) := rfl
  have m2 := moveSp_down (s := f2) (v := aligned e) (n := 0) (rest := [bufD e]) h.wr
    (by change e.lo.toNat ≤ _; omega) ha
  let e2 : S := { f2 with vg := { f2.vg.setReg .rsp (aligned e) with
    wr := ⟨aligned e, 0 + (sp.toNat - (aligned e).toNat)⟩ :: [bufD e] } }
  have b2304 : ((2304#32).signExtend 64 : BitVec 64) = 2304 := by decide
  let g3 := (arithFlags e2.vg (aligned e - (2304#32).signExtend 64)
    ((aligned e).toNat < ((2304#32).signExtend 64 : BitVec 64).toNat)
    (subOverflow (aligned e) ((2304#32).signExtend 64) (aligned e - (2304#32).signExtend 64))).setReg .rsp
    (aligned e - (2304#32).signExtend 64)
  let f3 : S := { e2 with vg := e2.vg.setFlags g3.cf g3.of g3.zf g3.sf }
  have x3 : Rind.X86_64.exec (.aluRsp .sub 2304) e2 =
      Rind.X86_64.moveSp f3 (aligned e - (2304#32).signExtend 64) := rfl
  rw [b2304] at x3
  change _ = Rind.X86_64.moveSp f3 (tBase e) at x3
  have m3 := moveSp_down (s := f3) (v := tBase e) (n := 0 + (sp.toNat - (aligned e).toNat)) (rest := [bufD e])
    rfl (by change e.lo.toNat ≤ _; omega) (by change _ ≤ (aligned e).toNat; omega)
  let e3 : S := { f3 with vg := { f3.vg.setReg .rsp (tBase e) with
    wr := ⟨tBase e, 0 + (sp.toNat - (aligned e).toNat) + ((aligned e).toNat - (tBase e).toNat)⟩ :: [bufD e] } }
  have run : ∃ tr, execBlock I prologue e = some (e3, tr) := ⟨_, by
    simp only [prologue, execBlock]
    rw [show Rind.X86_64.exec (.vg (.mov .r11 (.reg .rsp))) e = some e1 from rfl]
    simp only [x2, m2]
    rw [show ({ f2 with vg := { f2.vg.setReg .rsp (aligned e) with
      wr := ⟨aligned e, 0 + ((f2.vg.gpr .rsp).toNat - (aligned e).toNat)⟩ :: [bufD e] } } : S) = e2 from rfl, x3, m3]
    rfl⟩
  obtain ⟨tr, run⟩ := run
  refine ⟨e3, tr, run, rfl, rfl, rfl, fun r h₁ h₂ => ?_, ?_, ?_, ?_⟩
  · simp [e3, f3, e2, f2, e1, State.setReg, State.setFlags, h₁, h₂]
  · simp [e3, f3, e2, f2, e1, sp, State.setReg, State.setFlags]
  · simp [e3, State.setReg]
  · simp only [e3, sp, List.cons.injEq, Region.mk.injEq, and_true, true_and]
    omega

/-! ## Gathering the words -/

/-- No vectors known. -/
def blank : Abs := ⟨fun _ => none, fun _ => none⟩

/-- `gather`'s reads, the blocks, the chaining values and the mask; and its
stores, W₀ to W₁₅ and the chaining values. -/
def planS : Plan :=
  ⟨fun b j => (b == .rsi && j < 16) || (b == .rdi && j < 8) || (b == .rdx && j == 0), .rsp,
    fun k => k < 16 || (64 ≤ k && k < 72)⟩

/-- Whether `a` holds the blocks' words byte-swapped in slots 0 to 15, and
the chaining values in slots 64 to 71 and YMM8–YMM15, a word a slot. -/
def gathered (a : Abs) : Bool :=
  (List.range 16).all (fun k => a.out k == some (Y.of fun l => .bswap (.var (.mem .rsi (2 * l + k / 8) (k % 8))))) &&
    (List.range 8).all fun i => a.out (64 + i) == some (Y.of fun l => .var (.mem .rdi l i)) &&
      a.regs (y (8 + i)) == some (Y.of fun l => .var (.mem .rdi l i))

set_option maxRecDepth 100000 in
theorem gather_ok : (arun planS blank gather).map gathered = some true := by decide +kernel

/-- What the slots `gather` reads hold in `s`. -/
def memE (s : S) : V → BitVec 32
  | .reg _ _ => 0
  | .mem b j l => s.vg.mem.readW (at_ s b j + BitVec.ofNat 64 (4 * l)) 32

theorem map_some {o : Option Abs} {f : Abs → Bool} (h : o.map f = some true) : ∃ a, o = some a ∧ f a = true := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, Option.some.inj h⟩

theorem ctxS {e s : S} (h : Pre e) (hp : Prep e s) : Ctx planS (memE s) s := by
  obtain ⟨ha, ha', hT, hlo⟩ := tBase_bounds h
  have hrd : s.vg.rd = [bufB e, bufK e] := by rw [hp.vg]; exact h.rd
  have hsi : s.vg.gpr .rsi = e.vg.gpr .rsi := hp.gpr _ (by decide) (by decide)
  have hdi : s.vg.gpr .rdi = e.vg.gpr .rdi := hp.gpr _ (by decide) (by decide)
  have hdx : s.vg.gpr .rdx = e.vg.gpr .rdx := hp.gpr _ (by decide) (by decide)
  have hmem : s.vg.mem = e.vg.mem := by rw [hp.vg]
  have tB := h.sepB.sub_left (bufT_tmp h)
  have tD := h.sepD.sub_left (bufT_tmp h)
  have tK := h.sepK.sub_left (bufT_tmp h)
  have slotT : ∀ k, (k < 16 || (64 ≤ k && k < 72)) = true → Region.Sub (slotR s .rsp k) (bufT e) := by
    intro k hk
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hk
    simp only [slotR, at_, hp.rsp, bufT]
    exact sub_offset (by omega)
  refine ⟨fun b j hok => ?_, fun b j _ => ?_, fun b j k hok hb hw => ?_, fun k hw => ?_, fun _ l hl => ?_⟩
  · simp only [planS, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    rcases hok with (⟨rfl, hj⟩ | ⟨rfl, hj⟩) | ⟨rfl, rfl⟩
    · exact inRegions_left ⟨bufB e, by simp [hrd], by rw [at_, hsi]; exact contains_offset (by omega)⟩
    · exact inRegions_right ⟨bufD e, by simp [hp.wr], by rw [at_, hdi]; exact contains_offset (by omega)⟩
    · exact inRegions_left ⟨bufK e, by simp [hrd], by rw [at_, hdx]; exact contains_offset (by omega)⟩
  · rw [pack_fresh]; exact read256 _ _
  · have hT := slotT k hw
    change (slotR s b j).Disjoint (slotR s .rsp k)
    simp only [planS, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    rcases hok with (⟨rfl, hj⟩ | ⟨rfl, hj⟩) | ⟨rfl, rfl⟩
    · have hb : Region.Sub (slotR s .rsi j) (bufB e) := by
        simp only [slotR, at_, hsi]; exact sub_offset (by omega)
      exact (tB.symm.sub_left hb).sub_right hT
    · have hb : Region.Sub (slotR s .rdi j) (bufD e) := by
        simp only [slotR, at_, hdi]; exact sub_offset (by omega)
      exact (tD.symm.sub_left hb).sub_right hT
    · have hb : Region.Sub (slotR s .rdx 0) (bufK e) := by
        simp only [slotR, at_, hdx]; exact sub_offset (by omega)
      exact (tK.symm.sub_left hb).sub_right hT
  · simp only [planS, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hw
    show InRegions s.vg.wr (at_ s .rsp k) 32
    rw [hp.wr, at_, hp.rsp]
    exact ⟨_, List.mem_cons_self .., contains_offset (by omega)⟩
  · simp only [memE, at_, hdx, hmem, add_ofNat, Nat.mul_zero, Nat.zero_add]
    rw [table_word h.table (by omega), table_mask l hl]

theorem gathered_out {a : Abs} (h : gathered a = true) :
    ∀ k < 16, a.out k = some (Y.of fun l => .bswap (.var (.mem .rsi (2 * l + k / 8) (k % 8)))) := by
  simp only [gathered, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h.1

theorem gathered_init {a : Abs} (h : gathered a = true) :
    ∀ i < 8, a.out (64 + i) = some (Y.of fun l => .var (.mem .rdi l i)) := by
  simp only [gathered, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact fun i hi => (h.2 i hi).1

theorem gathered_regs {a : Abs} (h : gathered a = true) :
    ∀ i < 8, a.regs (y (8 + i)) = some (Y.of fun l => .var (.mem .rdi l i)) := by
  simp only [gathered, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact fun i hi => (h.2 i hi).2

/-! ## The setup -/

/-- What the setup leaves for the rounds. -/
structure Setup (e s₁ : S) : Prop where
  vg : s₁.vg = { e.vg with
    gpr := s₁.vg.gpr, cf := s₁.vg.cf, zf := s₁.vg.zf, sf := s₁.vg.sf, of := s₁.vg.of, wr := s₁.vg.wr,
    xmm := s₁.vg.xmm, ymmHi := s₁.vg.ymmHi, zmmHi := s₁.vg.zmmHi, mem := s₁.vg.mem }
  lo : s₁.lo = e.lo
  k : s₁.k = e.k
  gpr : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .r9 → g ≠ .r11 → g ≠ .rsp → s₁.vg.gpr g = e.vg.gpr g
  r11 : s₁.vg.gpr .r11 = e.vg.gpr .rsp
  rsp : s₁.vg.gpr .rsp = tBase e
  wr : s₁.vg.wr = [⟨tBase e, (e.vg.gpr .rsp).toNat - (tBase e).toNat⟩, bufD e]
  mem : ∀ x, ¬ (bufT e).Contains x 1 → s₁.vg.mem x = e.vg.mem x

theorem reg_zero {p : Nat} (hp : p < 8) : reg 0 p = y (8 + p) := by
  unfold reg; congr 2; omega

theorem setup_run {e : S} (h : Pre e) :
    ∃ s₁ tr, execBlock I setup e = some (s₁, tr) ∧ Setup e s₁ ∧ Layout e s₁ ∧ Inv e s₁ (Hs e) (Ms e) 6 0 0 s₁ := by
  obtain ⟨ha, ha', hT, hlo⟩ := tBase_bounds h
  obtain ⟨s₀, tr₀, x₀, hp⟩ := prologue_run h
  obtain ⟨a, ha, hg⟩ := map_some gather_ok
  have rel₀ : Rel planS (memE s₀) s₀ blank s₀ :=
    ⟨Same.refl s₀, fun _ _ => rfl, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  obtain ⟨sg, trg, xg, hr⟩ := arun_sound (ctxS h hp) gather blank a s₀ rel₀ ha
  let s₁ : S := { sg with vg := ((sg.vg.setReg .rcx (sg.vg.gpr .rsp)).setReg .r9
    ((sg.vg.setReg .rcx (sg.vg.gpr .rsp)).ea (m .rdx 32))).setReg32 .rax 6 }
  have x₁ : ∃ tr, execBlock I pointers sg = some (s₁, tr) := ⟨_, rfl⟩
  obtain ⟨tr₁, x₁⟩ := x₁
  have c₁ : Scal sg s₁ := ⟨rfl, rfl, rfl⟩
  have gg : sg.vg.gpr = s₀.vg.gpr := hr.same.gpr
  have hmem₀ : s₀.vg.mem = e.vg.mem := by rw [hp.vg]
  have hsi : s₀.vg.gpr .rsi = e.vg.gpr .rsi := hp.gpr _ (by decide) (by decide)
  have hdi : s₀.vg.gpr .rdi = e.vg.gpr .rdi := hp.gpr _ (by decide) (by decide)
  have hdx : s₀.vg.gpr .rdx = e.vg.gpr .rdx := hp.gpr _ (by decide) (by decide)
  have stored : ∀ k, (a.out k).isSome → Region.Sub (slotR s₀ .rsp k) (bufT e) := fun k hk => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hk
    have hw := (hr.out k y hy).1
    simp only [planS, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hw
    simp only [slotR, at_, hp.rsp, bufT]
    exact sub_offset (by omega)
  have mem₁ : ∀ x, ¬ (bufT e).Contains x 1 → s₁.vg.mem x = e.vg.mem x := fun x hx => by
    show sg.vg.mem x = _
    rw [hr.mem x fun k hk hc => hx (stored k hk x hc), hmem₀]
  have rsp₁ : s₁.vg.gpr .rsp = tBase e := by
    simp only [s₁, State.setReg32, State.setReg, reduceCtorEq, ↓reduceIte]; rw [gg]; exact hp.rsp
  have hl : Layout e s₁ := by
    have hrd : s₁.vg.rd = [bufB e, bufK e] := by
      show sg.vg.rd = _; rw [hr.same.rd, hp.vg]; exact h.rd
    have hwr : s₁.vg.wr = [⟨tBase e, (e.vg.gpr .rsp).toNat - (tBase e).toNat⟩, bufD e] := by
      show sg.vg.wr = _; rw [hr.same.wr]; exact hp.wr
    refine ⟨⟨⟨tBase e, (e.vg.gpr .rsp).toNat - (tBase e).toNat⟩, by simp [hwr], ?_⟩,
      ⟨bufD e, by simp [hwr], by simp [Region.Contains, bufD]⟩,
      ⟨bufB e, by simp [hrd], by simp [Region.Contains, bufB]⟩, ⟨bufK e, by simp [hrd], by simp [Region.Contains, bufK]⟩,
      h.sepD.sub_left (bufT_tmp h), h.sepB.sub_left (bufT_tmp h), h.sepK.sub_left (bufT_tmp h), fun t ht => ?_⟩
    · show (tBase e - tBase e).toNat + 2304 ≤ _
      rw [BitVec.sub_self]; simp; omega
    · have tK := h.sepK.sub_left (bufT_tmp h)
      rw [read256]
      apply pack8_congr
      intro l hl
      rw [add_ofNat]
      have hk : s₁.vg.mem.readW (e.vg.gpr .rdx + BitVec.ofNat 64 (32 + 32 * t + 4 * l)) 32 =
          e.vg.mem.readW (e.vg.gpr .rdx + BitVec.ofNat 64 (32 + 32 * t + 4 * l)) 32 := by
        unfold Mem.readW
        congr 1
        exact rind.asm.read_in (r := bufK e) (contains_offset (by omega)) fun x hc => mem₁ x (tK.symm x hc)
      rw [hk, show 32 + 32 * t + 4 * l = 4 * (8 + 8 * t + l) by omega, table_word h.table (by omega),
        table_k t ht l hl]
  refine ⟨s₁, tr₀ ++ (trg ++ tr₁), ?_, ⟨?_, hr.same.lo.trans hp.lo, hr.same.k.trans hp.k,
    fun g h₁ h₂ h₃ h₄ h₅ => ?_, ?_, rsp₁, ?_, mem₁⟩, hl, ?_⟩
  · rw [show setup = prologue ++ (gather ++ pointers) from List.append_assoc _ _ _, rind.asm.execBlock_append, x₀]
    simp only [Option.bind_some]
    rw [rind.asm.execBlock_append, xg]
    simp only [Option.bind_some, x₁, Option.map_some]
  · show s₁.vg = _
    simp only [s₁]
    rw [hr.same.vg, hp.vg]
    rfl
  · simp only [s₁, State.setReg32, State.setReg, h₁, h₂, h₃, ↓reduceIte]
    rw [gg]; exact hp.gpr g h₄ h₅
  · simp only [s₁, State.setReg32, State.setReg, reduceCtorEq, ↓reduceIte]; rw [gg]; exact hp.r11
  · show sg.vg.wr = _; rw [hr.same.wr]; exact hp.wr
  · refine ⟨fun _ _ _ _ => rfl, rfl, ?_, ?_, ?_, fun p hp' => ?_, fun j hj hj' => ?_, fun i hi => ?_, fun _ _ => rfl⟩
    · simp only [s₁, State.setReg32, State.setReg, reduceCtorEq, ↓reduceIte]
      rw [gg, hp.rsp]; simp
    · simp only [s₁, State.setReg32, State.setReg, reduceCtorEq, ↓reduceIte, State.ea, m]
      rw [gg, hdx]; rfl
    · simp only [s₁, State.setReg32, State.setReg, ↓reduceIte]; rfl
    · rw [reg_zero hp']
      have := (holds_of).mp (hr.regs _ _ (gathered_regs hg p hp'))
      refine holds8_congr (Scal.holds8 c₁ this) fun l hl => ?_
      simp only [St, Nat.mul_zero, Nat.add_zero, List.range_zero, List.foldl_nil, Hs, T.eval, memE, at_, hdi, hmem₀]
      rw [states_get _ _ hl hp', add_ofNat]
    · obtain ⟨-, -, hv⟩ := hr.out j _ (gathered_out hg j (by omega))
      simp only [at_, planS, hp.rsp] at hv
      show sg.vg.mem.readW _ 256 = _
      rw [hv, pack_of]
      apply pack8_congr
      intro l hl
      simp only [T.eval, memE, at_, hsi, hmem₀, Wl]
      rw [schedule_lt _ (length_Ms e hl) j (by omega), Ms_get e hl (by omega), add_ofNat,
        show 32 * (2 * l + j / 8) + 4 * (j % 8) = 64 * l + 4 * j by omega]
    · obtain ⟨-, -, hv⟩ := hr.out (64 + i) _ (gathered_init hg i hi)
      simp only [at_, planS, hp.rsp] at hv
      show sg.vg.mem.readW _ 256 = _
      rw [hv, pack_of]
      apply pack8_congr
      intro l hl
      simp only [T.eval, memE, at_, hdi, hmem₀, Hs]
      rw [states_get _ _ hl hi, add_ofNat]

/-! ## The finish -/

/-- `scatter`'s reads, the chaining values, and its stores, the caller's. -/
def planF : Plan := ⟨fun b j => b == .rsp && 64 ≤ j && j < 72, .rdi, fun k => k < 8⟩

/-- Whether `a` stores in slot `j` the sums of lane `j`'s working variables
and chaining value. -/
def scattered (a : Abs) : Bool :=
  (List.range 8).all fun j => a.out j == some (Y.of fun l => .add (.var (.reg l j)) (.var (.mem .rsp (64 + l) j)))

set_option maxRecDepth 100000 in
theorem scatter_ok : (arun planF (start 0) scatter).map scattered = some true := by decide +kernel

theorem scattered_out {a : Abs} (h : scattered a = true) :
    ∀ j < 8, a.out j = some (Y.of fun l => .add (.var (.reg l j)) (.var (.mem .rsp (64 + l) j))) := by
  simp only [scattered, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h

/-- Round 64's working variables and the chaining values, which `scatter` adds. -/
def finE (H M : Nat → List (BitVec 32)) : V → BitVec 32
  | .reg p l => (St H M l 64)[p]!
  | .mem _ j l => (H l)[j - 64]!

variable {H M : Nat → List (BitVec 32)}

theorem ctxF {e s₁ s : S} (hu : Setup e s₁) (hl : Layout e s₁) (h : Inv e s₁ H M 8 8 0 s) :
    Ctx planF (finE H M) s := by
  have hsp : s.vg.gpr .rsp = tBase e := (h.gpr .rsp (by decide) (by decide) (by decide)).trans hu.rsp
  have hdi : s.vg.gpr .rdi = e.vg.gpr .rdi :=
    (h.gpr .rdi (by decide) (by decide) (by decide)).trans
      (hu.gpr .rdi (by decide) (by decide) (by decide) (by decide) (by decide))
  refine ⟨fun b j hok => ?_, fun b j hok => ?_, fun b j k hok hb hw => ?_, fun k hw => ?_, fun hok => ?_⟩
  · simp only [planF, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    obtain ⟨⟨rfl, hj⟩, hj'⟩ := hok
    rw [at_, hsp, h.wr]
    exact inRegions_right (inRegions_sub hl.tIn (by omega))
  · simp only [planF, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    obtain ⟨⟨rfl, hj⟩, hj'⟩ := hok
    rw [pack_fresh, at_, hsp]
    have := h.init (j - 64) (by omega)
    rw [show 64 + (j - 64) = j by omega] at this
    exact this
  · simp only [planF, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok hw
    obtain ⟨⟨rfl, hj⟩, hj'⟩ := hok
    simp only [slotR, at_, hsp, hdi, planF]
    exact (hl.td.sub_left (slotT_sub e (by omega))).sub_right (sub_offset (by omega))
  · simp only [planF, decide_eq_true_eq] at hw
    simp only [planF, at_, hdi, h.wr]
    exact inRegions_sub hl.dIn (by omega)
  · simp [planF] at hok

theorem startF {e s₁ s : S} (h : Inv e s₁ H M 8 8 0 s) : Rel planF (finE H M) s (start 0) s := by
  refine ⟨Same.refl s, fun _ _ => rfl, fun q y hy => ?_, fun _ _ hy => by cases hy⟩
  obtain ⟨p, hp, rfl, rfl⟩ := regsOf_some (f := fun p => Y.of (wv p)) hy
  exact h.regs p hp

/-- `scatter` and the epilogue release the buffer, after which each
chaining value is its block's compression into it. -/
theorem finish_run {e s₁ s : S} (h : Pre e) (hu : Setup e s₁) (hl : Layout e s₁)
    (hi : Inv e s₁ (Hs e) (Ms e) 8 8 0 s) : ∃ u tr, execBlock I finish s = some (u, tr) ∧ Post e u := by
  obtain ⟨ha, ha', hT, hlo⟩ := tBase_bounds h
  obtain ⟨a, ha, hsc⟩ := map_some scatter_ok
  obtain ⟨s₅, tr₅, x₅, hr⟩ := arun_sound (ctxF hu hl hi) scatter (start 0) a s (startF hi) ha
  let s₆ : S := { s₅ with vg := VOp.vzeroupper.exec s₅.vg }
  have g (r : Reg) (h₁ : r ≠ .rax) (h₂ : r ≠ .rcx) (h₃ : r ≠ .r9) : s₆.vg.gpr r = s₁.vg.gpr r := by
    show s₅.vg.gpr r = _; rw [hr.same.gpr]; exact hi.gpr r h₁ h₂ h₃
  have hsp : s₆.vg.gpr .rsp = tBase e := (g .rsp (by decide) (by decide) (by decide)).trans hu.rsp
  have h11 : s₆.vg.gpr .r11 = e.vg.gpr .rsp := (g .r11 (by decide) (by decide) (by decide)).trans hu.r11
  have hdi : s.vg.gpr .rdi = e.vg.gpr .rdi :=
    (hi.gpr .rdi (by decide) (by decide) (by decide)).trans
      (hu.gpr .rdi (by decide) (by decide) (by decide) (by decide) (by decide))
  have hwr : s₆.vg.wr = ⟨s₆.vg.gpr .rsp, (e.vg.gpr .rsp).toNat - (tBase e).toNat⟩ :: [bufD e] := by
    show s₅.vg.wr = _; rw [hr.same.wr, hi.wr, hu.wr, hsp]
  have mv := moveSp_up (v := e.vg.gpr .rsp) hwr (by rw [hsp]; omega) (by rw [hsp])
  have hrest : restOf s₆ = restOf s₁ := (hr.same.rest.trans hi.rest :)
  simp only [restOf, Prod.mk.injEq] at hrest
  obtain ⟨hrd, -, hH, hZ, hmx, -, hsy, hlo', hk⟩ := hrest
  have hv := hu.vg
  have tD : (bufT e).Disjoint (bufD e) := hl.td
  have lost : ∀ x, ¬ (tmp e).Contains x 1 →
      ¬ (x - s₆.vg.gpr .rsp).toNat < (e.vg.gpr .rsp).toNat - (s₆.vg.gpr .rsp).toNat := fun x ht hlt => by
    rw [hsp] at hlt
    exact ht (sub_tmp h x (by simp only [Region.Contains]; omega))
  have x₆ : Rind.X86_64.exec (.vg (.vop .vzeroupper)) s₅ = some s₆ := rfl
  have x₇ : Rind.X86_64.exec (.movRsp .r11) s₆ = Rind.X86_64.moveSp s₆ (e.vg.gpr .rsp) := by
    show Rind.X86_64.moveSp s₆ (s₆.vg.gpr .r11) = _; rw [h11]
  refine ⟨_, _, by
    rw [show finish = scatter ++ epilogue from rfl, rind.asm.execBlock_append, x₅]
    simp only [Option.bind_some, epilogue, execBlock, x₆, x₇, mv, Option.map_some]
    rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hr'
    simp only [State.setReg]
    split
    · rename_i hr''; rw [hr'']
    · rename_i hr''
      rw [g r h₁ h₂ h₃]
      exact hu.gpr r h₁ h₂ h₃ h₄ hr''
  · simp only [other, Prod.mk.injEq, State.setReg, hH, hZ, hmx, hsy, hlo', hk, hu.lo, hu.k, and_true]
    rw [hv]; exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [State.setReg, hrd]; rw [hv]
  · simp only [hsp, Nat.sub_self, h.wr]
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx
    obtain ⟨ht, hD⟩ := hx
    simp only [lose, lost x ht, ↓reduceIte]
    show s₅.vg.mem x = _
    rw [hr.mem x fun k hk hc => ?_]
    · rw [hi.mem x fun hb => ht (bufT_tmp h x hb), hu.mem x fun hb => ht (bufT_tmp h x hb)]
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hk
      have hw := (hr.out k y hy).1
      simp only [planF, decide_eq_true_eq] at hw
      simp only [slotR, at_, planF, hdi] at hc
      exact hD (sub_offset (by omega) x hc)
  · apply ext8 (length_states _ _) (by simp)
    intro j hj
    rw [range_map_get _ hj]
    show _ = rind.spec.sha256.compress (Hs e j) (Bs e j)
    have hH : (Hs e j).length = 8 := length_state _ _ hj
    have hS : (St (Hs e) (Ms e) j 64).length = 8 := length_St (Ms e) hH 64
    have hc : rind.spec.sha256.compress (Hs e j) (Bs e j) =
        List.zipWith (· + ·) (St (Hs e) (Ms e) j 64) (Hs e j) := rind.sha256_rounds.compress_eq _ _
    rw [hc]
    apply ext8 (length_state _ _ hj) (by rw [List.length_zipWith, hS, hH, Nat.min_self])
    intro i hi'
    rw [states_get _ _ hj hi', ← add_ofNat, zipWith_get hS hH hi']
    obtain ⟨-, -, hv'⟩ := hr.out j _ (scattered_out hsc j hj)
    simp only [pack_of, at_, planF, hdi] at hv'
    have hread : (lose s₆.vg.mem (s₆.vg.gpr .rsp) ((e.vg.gpr .rsp).toNat - (s₆.vg.gpr .rsp).toNat)
        s₆.vg.unknowns).readW (e.vg.gpr .rdi + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 (4 * i)) 32 =
        s₅.vg.mem.readW (e.vg.gpr .rdi + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 (4 * i)) 32 := by
      unfold Mem.readW
      congr 1
      apply rind.asm.read_in (r := bufD e) (by rw [add_ofNat]; exact contains_offset (by omega))
      intro x hx
      simp only [lose, lost x fun ht => h.sepD x ht hx, ↓reduceIte]
      rfl
    refine hread.trans ?_
    rw [read_elem _ _ hv' hi']
    simp only [T.eval, finE, Nat.add_sub_cancel_left]

/-! ## The block -/

theorem compress_run {e : S} (h : Pre e) : ∃ tr u, Exec I prog e tr u ∧ Post e u := by
  obtain ⟨s₁, tr₁, x₁, hu, hl, hi⟩ := setup_run h
  have hM : ∀ l < 8, (Ms e l).length = 16 := fun l hl => length_Ms e hl
  obtain ⟨s₂, tr₂, x₂, h₂⟩ := expand_loop hl hM hi
  obtain ⟨s₃, tr₃, x₃, h₃⟩ := middle_step h₂
  obtain ⟨s₄, tr₄, x₄, h₄⟩ := consume_loop hl h₃
  obtain ⟨u, tr₅, x₅, hu'⟩ := finish_run h hu hl h₄
  exact ⟨_, u, .seq (.block x₁) (.seq x₂ (.seq (.block x₃) (.seq x₄ (.block x₅)))), hu'⟩

/-- `TABLE`'s bytes, least significant first. -/
def tableMem : Mem := fun a =>
  if a.toNat < 2080 then (table[a.toNat / 4]!).extractLsb' (8 * (a.toNat % 4)) 8 else 0

/-- An entry: `TABLE` at 0, the blocks at 3 MiB, the chaining values at
2 MiB, and RSP at 1 MiB. -/
def initial : S where
  vg := {
    gpr := fun r => if r = .rsp then 0x100000 else if r = .rdi then 0x200000 else if r = .rsi then 0x300000 else 0
    cf := none, zf := none, of := none, sf := none
    mem := tableMem
    rd := [⟨0x300000, 512⟩, ⟨0, 2080⟩]
    wr := [⟨0x100000, 0⟩, ⟨0x200000, 256⟩] }
  lo := 0

theorem witness : ∃ s, Pre s := by
  refine ⟨initial, rfl, rfl, by decide, ?_, ?_, ?_, ?_, ?_, by decide +kernel⟩
  · intro x hx hy
    change (x - (0x100000 - 2336)).toNat + 1 ≤ 2336 at hx
    change (x - 0x200000).toNat + 1 ≤ 256 at hy
    bv_omega
  · intro x hx hy
    change (x - (0x100000 - 2336)).toNat + 1 ≤ 2336 at hx
    change (x - 0x300000).toNat + 1 ≤ 512 at hy
    bv_omega
  · intro x hx hy
    change (x - (0x100000 - 2336)).toNat + 1 ≤ 2336 at hx
    change (x - 0).toNat + 1 ≤ 2080 at hy
    bv_omega
  · intro x hx hy
    change (x - 0x300000).toNat + 1 ≤ 512 at hx
    change (x - 0x200000).toNat + 1 ≤ 256 at hy
    bv_omega
  · intro x hx hy
    change (x - 0).toNat + 1 ≤ 2080 at hx
    change (x - 0x200000).toNat + 1 ≤ 256 at hy
    bv_omega

/-- The block compresses each block into its chaining value, leaks only the
addresses it is given, and has an entry. -/
theorem compress_correct :
    (∀ s, Pre s → ∃ tr u, Exec I prog s tr u ∧ Post s u) ∧ ConstantTime I Pre Public prog ∧ ∃ s, Pre s :=
  ⟨fun _ h => compress_run h, constant_time Pre, witness⟩

/-- info: 'rind.x86_64.sha256x8.compress_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compress_correct

end rind.x86_64.sha256x8
