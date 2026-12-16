module

import VerifiedGarbage.Proof.Ecdsa.X86_64.Stages
public import VerifiedGarbage.Proof.Weierstrass.X86_64.TComb
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Fixed
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith

/-!
# ECDSA on x86-64: the fixed-base comb's slots and constants

For a curve with a comb (`Cfg.comb = some d`): the comb's slots are numbered
slots, apart as `tcomb_ok` needs (`tcombLay`), its table of bits is the
first table (`bitsAt c.n 0`, and the word past it), its constants, the
curve's tables, are what `tcomb_ok` needs (`tcombVals`) if the tables are
right (`CombOk`), and the tables the calling convention gives are where the
comb reads them (`tbl_of`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass

variable {c : Cfg}

theorem combW_eq (c : Cfg) (d : CombData) : combW (c.combCfg d).toComb = slW c [RX, RY, RZ, TX, TY, TZ, PT,
    T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP] := rfl

theorem combSlots_eq (c : Cfg) (d : CombData) : combSlots (c.combCfg d).toComb = [EM, EM, ZERO, RX, RY,
    RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ].map c.sl := rfl

theorem tcombW_eq (c : Cfg) (d : CombData) : tcombW (c.combCfg d) = slW c [RX, RY, RZ, TX, TY, TZ, PT,
    T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP] ++ [(bitsAt c.n 0 + c.combBits, 8 * (c.combCfg d).zw)] := rfl

/-- The comb clears at most the word past the table of `k`'s bits. -/
theorem zw_le {d : CombData} (hd : CombOk c d) : 8 * (c.combCfg d).zw ≤ 8 := by
  have := hd.cover
  show 8 * ((d.w * c.combJ d.w - c.combBits + 7) / 8) ≤ 8
  omega_using [this]

theorem combJ_bounds {d : CombData} (hd : CombOk c d) :
    1 ≤ c.combJ d.w ∧ c.combJ d.w ≤ 64 * c.n + 8 := by
  have h0 := hd.bits
  have hc' := hd.cover
  have hw := hd.w
  have : c.combJ d.w ≤ d.w * c.combJ d.w := Nat.le_mul_of_pos_left _ (by omega_using [hw])
  refine ⟨Nat.pos_of_ne_zero fun h => ?_, by omega_using [h0, hc', this]⟩
  rw [h, Nat.mul_zero] at hc'; omega_using [h0, hc']

/-- The comb's bits end below the temporary area, or start above it. -/
theorem tmp_apart_comb {d : CombData} (hd : CombOk c d) :
    bitsAt c.n 0 + 4 * c.combJ d.w ≤ c.sl TMP ∨ c.sl TMP + 8 * c.n ≤ bitsAt c.n 0 := by
  rw [bitsAt_eq, sl_eq']
  by_cases h9 : c.n = 9
  · left
    have hw := Nat.mul_le_mul_right (c.combJ d.w) (hd.w9 h9)
    have := hd.cover
    have hb := hd.bits
    rw [ix_tmp c h9, h9] at *
    omega_using [hw, this, hb]
  · by_cases h6 : c.n = 6
    · left
      have hw := Nat.mul_le_mul_right (c.combJ d.w) hd.w.1
      have := hd.cover
      have hb := hd.bits
      rw [ix_tmp6 c h6, h6] at *
      omega_using [hw, this, hb]
    · right; rw [ix_of_ne c (.inr fun e => e.elim h9 h6)]; simp only [TMP]; omega_using []

theorem combLay {d : CombData} (hc : BaseCfgOk c) (hd : CombOk c d) : CombLay (c.combCfg d).toComb size := by
  have hn := hc.n0
  have h7 := hc.n10
  have hJ : (c.combCfg d).toComb.J = c.combJ d.w := by rw [TCombCfg.toComb_J]; rfl
  have hJb := combJ_bounds hd
  refine ⟨?_, rcbApart_of hn (lw := [T0, T1, T2, T3, T4, T5, DX, DY, DZ])
      (lr := [EM, EM, RX, RY, RZ, TX, TY, TZ]) rfl rfl (by decide) (by decide), ?_,
    map_sl_nodup hn (l := [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ])
      (by decide), ⟨by rw [hJ]; omega_using [hJb], by rw [hJ]; omega_using [h7, hJb]⟩, ?_, ?_, ?_⟩
  · exact lay_map hc rfl rfl rfl (l := [EM, EM, ZERO, RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3,
      T4, T5, DX, DY, DZ]) (by decide)
  · exact map_sl_disj hn (l₁ := [EM, EM, ZERO])
      (l₂ := [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ]) (by decide)
  · rw [hJ]; show bitsAt c.n 0 + 4 * c.combJ d.w ≤ 8192; rw [bitsAt_eq]; omega_using [h7, hJb]
  · show bitsAt c.n 0 + 3 < 4096; rw [bitsAt_eq]; omega_using [h7]
  · intro w hw
    rw [combW_eq] at hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    have hl : ∀ i ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP], i < 45 := by
      decide
    by_cases hT : i = TMP
    · subst hT; rw [hJ]; exact tmp_apart_comb hd
    · exact Or.inr (sl_below_bits c (hl i hi) 0 0 (.inl hT))

theorem tcombLay {d : CombData} (hc : BaseCfgOk c) (hd : CombOk c d) : TCombLay (c.combCfg d) size := by
  have hn := hc.n0
  have h7 := hc.n10
  have hb := bitsAt_le_pad c h7 (j := 0) (by decide)
  have hz := zw_le hd
  have hl : ∀ i ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP], i < 45 := by
    decide
  have hk : (c.combCfg d).kbytes = c.combBits := rfl
  have hbits : (c.combCfg d).bits = bitsAt c.n 0 := rfl
  have hw := hd.w
  have hcov := hd.cover
  have hB := hd.bits
  refine ⟨combLay hc hd, hw, hcov.1, ?_, ?_, ?_, ⟨hn, by show c.n ≤ 14; omega_using [h7]⟩, ?_, ?_⟩
  · rw [hbits, hk]; omega_using [hb, hz, hB]
  · intro w hw
    rw [combW_eq] at hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    rw [hbits, hk]
    by_cases hT : i = TMP
    · subst hT
      rcases tmp_apart_bits c (j := 0) (.inl (by decide)) (by decide) (c.combBits + 8 * (c.combCfg d).zw) (by omega_using [hz, hB]) with h | h
      · exact Or.inr (by dsimp only; omega_using [h])
      · exact Or.inl (by dsimp only; omega_using [h])
    · exact Or.inr (sl_below_bits c (hl i hi) 0 0 (.inl hT))
  · intro x hx
    rw [hbits, hk]
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Or.inr (sl_below_bits c (i := MP) (by decide) 0 _)
    · rw [combSlots_eq] at hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have : ∀ i ∈ [EM, EM, ZERO, RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ],
        i < 45 := by decide
      exact Or.inr (sl_below_bits c (this i hi) 0 _ (.inl fun h => by subst h; exact absurd hi (by decide)))
  · show c.sl 21 = c.sl 20 + 8 * c.n
    simp (disch := sl_ne) only [sl_eq]; rw [Nat.mul_succ]; omega_using []
  · show 16 * c.n * 2 ^ (d.w - 1) < 2 ^ 31
    have : 2 ^ (d.w - 1) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega_using [hw])
    have : 16 * c.n * 2 ^ (d.w - 1) ≤ 16 * 9 * 2 ^ 7 := Nat.mul_le_mul (by omega_using [h7]) this
    omega_using [this]

/-- The bits the comb reads of `k` are those of `k mod 2^combBits`. -/
theorem combBits_table {d : CombData} (hd : CombOk c d) {f : Nat → Byte} {k : Nat}
    (ht : ∀ t < 64 * c.n, f t = if k.testBit t then 1 else 0) :
    ∀ t < c.combBits, f t = if (k % 2 ^ c.combBits).testBit t then 1 else 0 := fun t h => by
  rw [ht t (Nat.lt_of_lt_of_le h hd.bits.2), Nat.testBit_mod_two_pow, decide_eq_true h, Bool.true_and]

theorem combBits_mod {d : CombData} (hd : CombOk c d) {k : Nat} (hk : k < c.C.n) : k % 2 ^ c.combBits = k :=
  Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hk hd.n_le)

theorem mont_lt (hc : BaseCfgOk c) (x : Nat) : c.mont x < c.C.p :=
  Nat.mod_lt _ (by have := hc.p_ge; omega_using [this])

/-- The comb's constants, from its tables' facts. -/
theorem tcombVals {d : CombData} (hc : BaseCfgOk c) (hC : Law c.C)
    (hd : CombOkW c.C d.w (c.combJ d.w) d.tbl d.start) : TCombVals (c.combCfg d) c.C d.tbl where
  len := hd.len
  lenH := hd.lenH
  unit := unitMod_pow_two hc.p_odd _
  one_lt := mont_lt hc 1
  one := by
    show toM c.C.p (2 ^ (64 * c.n)) (c.mont 1) = 1
    rw [toM_cmont hc]; rfl
  entry j hj m hm := by
    rw [combPtW, show (c.combCfg d).w = d.w from rfl, hd.entry j hj m hm]
    exact rep_affine' hC _ _
  start_lt := ⟨mont_lt hc _, mont_lt hc _⟩
  start := by
    show Rep c.C (toM c.C.p (2 ^ (64 * c.n)) (c.mont d.start.1))
      (toM c.C.p (2 ^ (64 * c.n)) (c.mont d.start.2)) 1 _
    rw [toM_cmont hc, toM_cmont hc, show (c.combCfg d).H = 2 ^ (d.w - 1) from rfl,
      show (c.combCfg d).w = d.w from rfl, show (c.combCfg d).J = c.combJ d.w from rfl, hd.start]
    exact rep_affine' hC _ _

theorem comb_mem_consts {d : CombData} (hcd : c.comb = some d) :
    (d.tsym, c.combWords d) ∈ c.combConsts := by
  unfold Cfg.combConsts
  rw [hcd]
  cases c.gtab <;> simp

theorem gtab_mem_consts {d : CombData} (hcd : c.gtab = some d) :
    (d.tsym, c.combWords d) ∈ c.combConsts := by
  unfold Cfg.combConsts
  rw [hcd]
  cases c.comb <;> simp

/-- A table of constants, from the facts the calling convention gives at `s₀`
(`TblsHeld`), at a state that may read their regions and whose memory changed
only in the working space at `base`, a writable region at `s₀`. -/
theorem tbl_of_held_mem {sym : String} {ws : List (BitVec 64)} (hm : (sym, ws) ∈ c.combConsts)
    {s₀ s : State} {base : Addr}
    (ht : TblsHeld c s₀ s₀.wr) (hsc : (⟨base, size⟩ : Region) ∈ s₀.wr)
    (hrd : ∀ r ∈ Abi.constRegions (fun n => s₀.syms n) c.combConsts, r ∈ s.rd)
    (hu : Unch base [(0, size)] s₀.mem s.mem) :
    TblMem s (s₀.syms sym) ws ∧ ∀ i < ws.length, ∀ b < 8,
      size ≤ ofs base (s₀.syms sym + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b) := by
  obtain ⟨held, fit⟩ := ht
  have hr : (⟨s₀.syms sym, 8 * ws.length⟩ : Region) ∈ Abi.constRegions (fun n => s₀.syms n) c.combConsts := by
    unfold Abi.constRegions
    exact List.mem_map.mpr ⟨_, hm, rfl⟩
  obtain ⟨hf, hdj⟩ := fit _ hr
  have hsc' : Region.Disjoint ⟨s₀.syms sym, 8 * ws.length⟩ ⟨base, size⟩ := hdj _ hsc
  dsimp only at hf
  have hout : ∀ i < ws.length, ∀ b < 8,
      size ≤ ofs base (s₀.syms sym + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b) :=
    fun i hi b hb => by
      have hc : (⟨s₀.syms sym, 8 * ws.length⟩ : Region).Contains
          (s₀.syms sym + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b) 1 := by
        rw [Offset.add_add]; exact Offset.contains_base _ (by omega_using [hi, hb]) (by omega_using [hf, hi, hb])
      have := hsc' _ hc
      simp only [Region.Contains] at this
      unfold ofs; omega_using [this]
  refine ⟨⟨⟨⟨s₀.syms sym, 8 * ws.length⟩,
    List.mem_append_left _ (hrd _ hr),
    by simp [Region.Contains]⟩, fun i hi => ?_⟩, hout⟩
  rw [← held _ hm i hi]
  refine Mem.readW_congr fun b hb => (hu _ fun w hw => ?_)
  rw [List.mem_singleton.mp hw]
  exact Or.inr (by have := hout i hi b (by omega_using [hb]); dsimp only; omega_using [this])

/-- The comb's tables, by `tbl_of_held_mem`. -/
theorem tbl_of_held {d : CombData} (hcd : c.comb = some d) {s₀ s : State} {base : Addr}
    (ht : TblsHeld c s₀ s₀.wr) (hsc : (⟨base, size⟩ : Region) ∈ s₀.wr)
    (hrd : ∀ r ∈ Abi.constRegions (fun n => s₀.syms n) c.combConsts, r ∈ s.rd)
    (hu : Unch base [(0, size)] s₀.mem s.mem) :
    TblMem s (s₀.syms d.tsym) (c.combWords d) ∧ ∀ i < (c.combWords d).length, ∀ b < 8,
      size ≤ ofs base (s₀.syms d.tsym + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b) :=
  tbl_of_held_mem (comb_mem_consts hcd) ht hsc hrd hu

/-- The tables, from the arguments' facts, at a state whose regions are the
arguments' and whose memory changed only in the working space. -/
theorem tbl_of {d : CombData} (hcd : c.comb = some d) {s₀ s : State} (hp : Pre c s₀) (hrd : s.rd = s₀.rd)
    (hu : Unch (s₀.gpr .r8) [(0, size)] s₀.mem s.mem) :
    TblMem s (s₀.syms d.tsym) (c.combWords d) ∧ ∀ i < (c.combWords d).length, ∀ b < 8,
      size ≤ ofs (s₀.gpr .r8) (s₀.syms d.tsym + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b) :=
  tbl_of_held hcd hp.tbls (by rw [hp.wr]; simp) (fun r hr => by rw [hrd, hp.rd]; simp [hr]) hu

end VG.Proof.Ecdsa.X86_64
