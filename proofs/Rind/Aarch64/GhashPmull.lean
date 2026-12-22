module
public import Rind.Aarch64.Aes.Funs
public import Rind.Aarch64.Abi
public import Rind.Aarch64.GhashPmullAsm
public import Rind.Aarch64.VpaesFfi
public import Rind.GhashSpec
public import Rind.GcmSpec
public import ArmPilot.Generated.Execute
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd Polynomial
open core.core_arch.arm_shared.neon.generated core.core_arch.aarch64.neon.generated

/-!
# rind's PMULL GHASH

`PmullTable::new` and `PmullTable::ghash` call the assembly
`Rind.Aarch64.GhashPmullAsm` proves: the table is s2n-bignum's `htable8` of
the twisted key, which its AES-GCM kernels also take, and GHASH is SP
800-38D's. Short AES-GCM multiplies by the same table with intrinsics, a
Karatsuba step (`mul!`) whose terms are `Rind.Gf128`'s `karaTerms` and a
`reduce!` that is `reduceModel`.
-/

local notation "P" => Polynomial (ZMod 2)
local notation "V" => core.core_arch.arm_shared.neon.uint64x2_t

set_option maxRecDepth 20000

namespace rind.aarch64.pmull
open rind.aarch64.aes

/-! ## The PMULL steps -/

theorem lane64_0 (x : BitVec 128) : lane64 x 0 = lo x := rfl
theorem lane64_1 (x : BitVec 128) : lane64 x 1 = hi x := rfl

/-- `vextq_u64::<1>(x, x)` swaps the halves. -/
theorem ext1_eq (x : V) : vextq_u64 1#i32 x x = ok (swap x) := by
  have : (I32.bv 1#i32).toNat = 1 := by decide
  simp only [vextq_u64, this]
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hk
  simp only [swap, lo, rind.vale.hi, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.one_mod, mul_one, hk, decide_true, Bool.true_and]
  by_cases h : i < 64
  · simp [h, Nat.add_comm]
  · simp [h, show ¬ 64 + i < 128 by omega, show i - 64 < 64 by omega, show 64 + i - 128 = i - 64 by omega]

/-- The Sail importer replaces ASL's loop by this fold. It scans the first
operand, whereas the shared GHASH product scans the second. -/
theorem polynomialMult_eq (x y : BitVec 64) : ArmPilot.PolynomialMult x y = clmul x y := by
  have fold (n : Nat) :
      (List.range n).foldl (fun (acc : BitVec 128) i =>
        if x.getLsbD i then acc ^^^ (y.setWidth 128 <<< i) else acc) 0 = clmulAux y x n := by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, clmulAux]
      by_cases h : x.getLsbD k <;> simp [h]
  calc
    _ = clmul y x := by rw [clmul]; exact fold 64
    _ = clmul x y := toPoly_inj (by rw [toPoly_clmul, toPoly_clmul, mul_comm])

/-- Agreement with the imported arithmetic, independent of register decoding. -/
theorem vmull_sail (x y : Std.U64) :
    vmull_p64 x y = ok ⟨ArmPilot.PolynomialMult x.bv y.bv⟩ := by
  rw [polynomialMult_eq, vmull_p64]

theorem p64_eq (a b : V) : low.aarch64.ghash.vmull_p64_fix a b = ok (clmul (lo a) (lo b)) := by
  simp [low.aarch64.ghash.vmull_p64_fix, vgetq_lane_u64, vmull_sail, polynomialMult_eq, lane64_0]

theorem high_p64_eq (a b : V) : low.aarch64.ghash.vmull_high_p64_fix a b = ok (clmul (hi a) (hi b)) := by
  simp [low.aarch64.ghash.vmull_high_p64_fix, vgetq_lane_u64, vmull_sail, polynomialMult_eq, lane64_1]

theorem lo_swap (x : BitVec 128) : lo (swap x) = hi x := by simp [swap, lo_append]
theorem hi_swap (x : BitVec 128) : hi (swap x) = lo x := by simp [swap, hi_append]

theorem hi_swap_xor (x : BitVec 128) : hi (swap x ^^^ x) = lo (swap x ^^^ x) := by
  rw [hi_xor, lo_xor, hi_swap, lo_swap, BitVec.xor_comm]

/-- `mul!` adds the Karatsuba terms of `x` times `h`, given `h` swapped and
the lane `mul_m` reads holding `h`'s halves XORed. -/
theorem mulStep_eq (lo' mi hi' x h m : V) (high : Bool)
    (hm : lane64 m (if high then 1 else 0) = lo (swap h ^^^ h)) :
    low.aarch64.ghash.mulStep lo' mi hi' x (swap h) m high =
      ok ((karaTerms x h).1 ^^^ lo', (karaTerms x h).2.1 ^^^ mi, (karaTerms x h).2.2 ^^^ hi') := by
  cases high
  · simp only [Bool.false_eq_true, ite_false, lane64_0] at hm
    simp only [low.aarch64.ghash.mulStep, ext1_eq, high_p64_eq, p64_eq, veorq_u64, bind_ok,
      Bool.false_eq_true, ite_false, hi_swap, lo_swap, karaTerms, hm]
  · simp only [ite_true, lane64_1] at hm
    simp only [low.aarch64.ghash.mulStep, ext1_eq, high_p64_eq, p64_eq, veorq_u64, bind_ok,
      ite_true, hi_swap_xor, hi_swap, lo_swap, karaTerms, hm]

theorem poly_hi_lo : lo 0xc2000000_00000000_c2000000_00000000#128 = c64 := by decide

theorem reduce_eq (lo' mi hi' : V) : low.aarch64.ghash.reduce lo' mi hi' = ok (reduceModel lo' mi hi') := by
  simp only [low.aarch64.ghash.reduce, low.aarch64.ghash.GF128_POLY_HI, ext1_eq, p64_eq, veorq_u64,
    bind_ok, poly_hi_lo, reduceModel]

theorem zero_eq : low.aarch64.ghash.zero = ok 0 := rfl

/-! ## The table `PmullTable::new` builds -/

open VG rind.s2n rind.aarch64.asm rind.aarch64.ghashPmull
open rind.aarch64.vpaes (Block frame_abi)
open rind.aarch64.ghashNeon (pair readBE read_write_self)

/-- A table for the GHASH key `H`: the twelve entries of s2n-bignum's
`htable8`, H to H^8 and their middle terms. -/
def TableFor (H : P) (t : low.aarch64.ghash.PmullTable) : Prop :=
  ∃ h, toPoly h = H ∧ t.htable.val.map pair = htable8 (ghashTwist h)

theorem pair_wordsOf (x : BitVec 128) : pair (wordsOf x) = x := by
  change hi x ++ lo x = x
  simp only [hi, lo]
  bv_decide

theorem wordsOf_pair (w : Std.Array U64 2#usize) : wordsOf (pair w) = w := by
  have hl : w.val.length = 2 := w.property
  obtain ⟨a, b, h⟩ := List.length_eq_two.mp hl
  apply Std.Array.ext
  change [(⟨lo (pair w)⟩ : U64), ⟨hi (pair w)⟩] = w.val
  simp only [pair, h, List.getElem!_cons_succ, List.getElem!_cons_zero, lo_append, hi_append]

/-- A table written out in Lean, for hypothesis witnesses. -/
theorem table_exists (h : BitVec 128) (tok : low.aarch64.cpu.HaveCryptoExt) : ∃ t, TableFor (toPoly h) t :=
  ⟨⟨Std.Array.make 12#usize ((htable8 (ghashTwist h)).map wordsOf) (by simp [htable8, htable4]), none, ⟨none, tok⟩⟩,
    h, rfl, by rw [Std.Array.make_val, List.map_map]; exact List.map_id'' pair_wordsOf _⟩

theorem init_spec (h : Block) :
    low.aarch64.ghash_pmull.init_asm (Std.Array.repeat 12#usize (Std.Array.repeat 2#usize 0#u64)) h
      ⦃ t => t.val.map pair = htable8 (ghashTwist (blockBE h.val)) ⦄ := by
  refine aapcs64_call.ghashpmull (.init h) _ ?_
  rintro s ⟨pre, key⟩
  obtain ⟨t, u, run, post⟩ := init_correct s pre
  refine ⟨t, u, run, ⟨frame_abi post.2 (by decide) (by decide), post.2.x29, fun x hx => ?_⟩, fun r hr => ?_⟩
  · rw [post.1]
    exact stores_other _ _ _ _ (rind.asm.outside (hx ⟨s.vg.gpr .x0, 192⟩ (by simp)))
  · apply List.ext_getElem (by simp [htable8, htable4])
    intro i hi hi'
    have hi : i < 12 := hi'
    have := hr i hi
    rw [post.powers i hi, readBE, key, getElem!_pos r.val i (by simpa using hi)] at this
    rw [List.getElem_map]
    exact this

theorem pmull_new_spec (h : Std.U128) (tok : low.aarch64.cpu.HaveCryptoExt)
    (o : Option low.aarch64.cpu.HaveSha3) (ho : low.aarch64.cpu.HaveSha3.check = ok o) :
    ∃ t, low.aarch64.ghash.PmullTable.new h tok = ok t ∧ TableFor (toPoly h.bv) t ∧ t.eight_way = o ∧
      t.vg = ⟨none, tok⟩ := by
  obtain ⟨t, ht, hv⟩ := vpaes.ok_of_spec (init_spec (core.num.U128.to_be_bytes h))
  rw [blockBE_to_be] at hv
  exact ⟨⟨t, o, ⟨none, tok⟩⟩, by simp [low.aarch64.ghash.PmullTable.new, lift, ht, ho,
    low.aarch64.aes_gcm_vg.LazyVgKey.new], ⟨_, rfl, hv⟩, rfl, rfl⟩

/-- `GhashTable::new` on a CPU with the crypto extension builds a PMULL table
of the key's powers, with `eight_way` what the SHA3 check found and the cell
`LazyVgKey::new` makes. -/
theorem ghash_table_new_spec (h : Std.U128) (tok : low.aarch64.cpu.HaveCryptoExt)
    (htok : low.aarch64.cpu.HaveCryptoExt.check = ok (some tok))
    (o : Option low.aarch64.cpu.HaveSha3) (ho : low.aarch64.cpu.HaveSha3.check = ok o) :
    ∃ t, low.aarch64.ghash.GhashTable.new h = ok (.Pmull t) ∧ TableFor (toPoly h.bv) t ∧ t.eight_way = o ∧
      t.vg = ⟨none, tok⟩ := by
  obtain ⟨t, ht, hf, he, hc⟩ := pmull_new_spec h tok o ho
  exact ⟨t, by simp [low.aarch64.ghash.GhashTable.new, htok, ht], hf, he, hc⟩

/-- The wrapper returns the hash of no blocks unchanged. -/
theorem ghash_spec (h : BitVec 128) (t : low.aarch64.ghash.PmullTable)
    (ht : t.htable.val.map pair = htable8 (ghashTwist h)) (xi : Block) (bs : Slice Block)
    (hn : 16 * bs.length < 2 ^ 63) :
    low.aarch64.ghash.PmullTable.ghash t xi bs ⦃ r =>
      blockBE r.val = nistGhash h (blockBE xi.val) (bs.val.map fun b => blockBE b.val) ⦄ := by
  unfold low.aarch64.ghash.PmullTable.ghash
  simp only [core.slice.Slice.is_empty, bind_ok]
  split
  · rename_i e
    have : bs.val = [] := List.eq_nil_of_length_eq_zero (by simpa [Slice.length] using e)
    simp [WP.spec_ok, this, nistGhash]
  · refine aapcs64_call.ghashpmull (.ghash xi t.htable bs hn) _ ?_
    intro s args
    have pre : Pre s h (bs.val.map fun b => blockBE b.val) :=
      { wr := args.wr, table := args.table, input := args.input,
        powers := fun i hi => by
          rw [args.powers i hi, getElem!_pos t.htable.val i (by simpa using hi)]
          simp only [← ht, List.getElem_map],
        count := by simpa [Slice.length] using args.count }
    obtain ⟨t', u, run, post, f⟩ := gcm_ghash_pmull_correct s h _ pre
    refine ⟨t', u, run, ⟨frame_abi f (by decide) (by decide), f.x29, fun x hx => ?_⟩, fun r hr => ?_⟩
    · rw [post]
      exact rind.asm.write_other _ _ _ _ _ (rind.asm.outside (hx ⟨s.vg.gpr .x0, 16⟩ (by simp)))
    · rw [blockBE, hr, post, read_write_self, reverseBytesQuad32_involutive, readBE, args.xi]
      rfl

/-! ## The table as `mul!` reads it -/

/-- Two powers' halves XORed: `a`'s in the low lane, `b`'s in the high. -/
def zipm (a b : BitVec 128) : BitVec 128 := lo (swap b ^^^ b) ++ lo (swap a ^^^ a)

/-- `htable` for the key powers `p`, H to H^8: each pair of powers swapped,
their halves XORed zipped between them. -/
def htableOf (p : List (BitVec 128)) : List (Std.Array U64 2#usize) :=
  [swap p[0]!, zipm p[0]! p[1]!, swap p[1]!, swap p[2]!, zipm p[2]! p[3]!, swap p[3]!,
    swap p[4]!, zipm p[4]! p[5]!, swap p[5]!, swap p[6]!, zipm p[6]! p[7]!, swap p[7]!].map wordsOf

theorem zipm_eq (a b : BitVec 128) : zipm a b = karatsubaMid b ++ karatsubaMid a := by
  have h : ∀ x : BitVec 128, lo (swap x ^^^ x) = karatsubaMid x := fun x => by
    rw [lo_xor, swap, lo_append, karatsubaMid, BitVec.xor_comm]; rfl
  rw [zipm, h, h]

/-- The table's words are the ones the kernels' theorems name. -/
theorem htable8_eq (h : BitVec 128) (t : low.aarch64.ghash.PmullTable) (ht : TableFor (toPoly h) t) :
    t.htable.val = (htable8 (ghashTwist h)).map wordsOf := by
  obtain ⟨h', e, ht⟩ := ht
  rw [← toPoly_inj e, ← ht, List.map_map]
  exact (List.map_id'' wordsOf_pair _).symm

/-- The powers in the table, each shifted as Vale's `shift_key_1` does. -/
theorem TableFor.powers {H : P} {t : low.aarch64.ghash.PmullTable} (ht : TableFor H t) :
    ∃ p : List (BitVec 128), (∀ i < 8, toPoly p[i]! = shiftKey1 128 gf128ModulusLowTerms (gPower H (i + 1))) ∧
      t.htable.val = htableOf p := by
  obtain ⟨h, rfl, -⟩ := id ht
  refine ⟨(List.range 8).map (hPower (ghashTwist h)), fun i hi => ?_, ?_⟩
  · rw [getElem!_pos _ i (by simpa using hi), List.getElem_map, List.getElem_range, toPoly_hPower]
  · rw [htable8_eq h t ht]
    simp only [htableOf, zipm_eq]
    rfl

end rind.aarch64.pmull
