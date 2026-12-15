module
public import Rind.Aarch64.NeonModel
public import Rind.Aarch64.VpaesModeWitness
public import Rind.Aarch64.VpaesSetKey
public import Rind.Aarch64.GhashNeon
public import Rind.GcmSpec
@[expose] public section

/-! Representation of the raw-pointer calls in `NeonModel`. The schedule
and table are indexed by their original keys. Relate every returned byte
to the corresponding assembly store, including CBC's chaining across the
pair loop. A zero count takes `empty_run`, or skips GHASH altogether. -/

open Aeneas Aeneas.Std Result rind.vale rind.simd rind.aarch64.symmetric
open rind.aarch64.symmetric.low.aarch64.vpaes_armv8
open rind.aarch64.asm VG Rind.AArch64.Vpaes

namespace rind.aarch64.vpaes

set_option maxRecDepth 10000

theorem blocks_length (bs : Slice Block) (f : Nat → Quad32) :
    (blocksOut bs f).length = bs.length := by simp [blocksOut, Slice.length]

theorem blocks_read (bs : Slice Block) (f : Nat → Quad32) (i : Nat) (hi : i < bs.length) :
    atBlock (blocksOut bs f) i = f i := by
  simp only [atBlock, blocksOut, Slice.from_val, getElem!_range_map _ hi, load_store]

/-- The public length selects the exact schedule and the assembly returns
the zero tested in both wrappers. -/
theorem expand_run (d : Bool) (a : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk a)
    (s : S) (pre : KeyPre a (seqNat8ToSeqNat32LE (key.val.map (·.bv))) s) :
    ∃ k t v, expand d key = ok k ∧ Exec I (setKey d) s t v ∧
      v.vg.gpr .x0 = 0 ∧ KeyPost d k.alg k.kw s v := by
  obtain ⟨t,v,e,h⟩ := setKey_run d pre
  refine ⟨⟨a,_⟩,t,v,?_,e,h.zero,h⟩
  cases a <;> simp [nk] at hk <;> simp only [expand,show key.length = _ from hk] <;> rfl

def crypt (d : Bool) (a : Algorithm) (kw : Words) (b : Block) :=
  if d then VpaesDecKey.decrypt_block ⟨a,kw⟩ b else VpaesKey.encrypt_block ⟨a,kw⟩ b

theorem crypt_run (d : Bool) (a : Algorithm) (kw : Words) (b : Block)
    (s : S) (h : BlockPre d a (keyToRoundKeys a kw) s)
    (input : s.vg.mem.read (src s) 16 = loadBytes b.val) :
    ∃ out t v, crypt d a kw b = ok out ∧ Exec I (blockCode d) s t v ∧
      v.vg.mem.read (dst s) 16 = loadBytes out.val := by
  obtain ⟨t,v,e,p⟩ := block_run h
  refine ⟨storeBytes (aes d a (keyToRoundKeys a kw) (loadBytes b.val)),t,v,?_,e,?_⟩
  · cases d <;> rfl
  · rw [p.result, input, load_store]

def applyMode (m : Mode) (a : Algorithm) (kw : Words) (iv : Block) (bs : Slice Block) :=
  match m with
  | .ctr => VpaesKey.ctr32 ⟨a,kw⟩ iv bs
  | .enc => VpaesKey.cbc_encrypt ⟨a,kw⟩ iv bs
  | .dec => VpaesDecKey.cbc_decrypt ⟨a,kw⟩ iv bs

theorem applyMode_run (j : Job) (h : ModePre j) (kw : Words) (iv : Block) (bs : Slice Block)
    (keys : j.ks = keyToRoundKeys j.alg kw) (start : j.iv0 = loadBytes iv.val)
    (len : j.n = bs.length) (input : ∀ i < j.n, j.block i = atBlock bs i) :
    ∃ out v, applyMode j.mode j.alg kw iv bs = ok out ∧
      Exec I (modeCode j.mode) j.start j.trace v ∧ out.length = bs.length ∧
      ∀ i < j.n, v.vg.mem.read (j.ptr i) 16 = atBlock out i := by
  obtain ⟨v,e,p⟩ := h.run
  cases m : j.mode <;> rw [m] at e <;>
    refine ⟨_,v,rfl,e,blocks_length _ _,fun i hi => ?_⟩ <;>
    rw [p.result i hi, blocks_read _ _ _ (len ▸ hi), Job.out, m]
  · simp only [Job.cipher, m, keys, input i hi, start]; rfl
  · change j.cipher (j.block i ^^^ j.chain i) = _
    have eq (n : Nat) (hn : n ≤ j.n) : j.chain n = chain ⟨j.alg,kw⟩ iv bs n := by
      induction n with
      | zero => exact start
      | succ n ih =>
        rw [Job.chain, m, ite_eq_left rfl, chain, ih (by omega), input n (by omega), Job.cipher, m, keys]
        rfl
    rw [chain, eq i (by omega), input i hi, Job.cipher, m, keys]; rfl
  · simp only [Job.cipher, m, keys, input i hi]
    cases i with
    | zero => rw [Job.chain, start]; rfl
    | succ i =>
      rw [Job.chain, m, ite_eq_right (by decide), input i (by omega), ite_eq_right (by omega)]
      rfl

end rind.aarch64.vpaes

namespace rind.aarch64.ghashNeon
open rind.aarch64.symmetric.low.aarch64.ghash_neon_armv8 Rind.AArch64.GhashNeon

theorem table_run (b : Block) (s : S) (h : InitPre s)
    (input : s.vg.mem.read (s.vg.gpr .x1) 16 = swap (blockBE b.val)) :
    ∃ table t v, NeonTable.new b = ok table ∧ Exec I init s t v ∧
      v.vg.mem = s.vg.mem.write (s.vg.gpr .x0) 16 (rind.s2n.ghashTwist table) := by
  obtain ⟨v,e,p,_⟩ := init_correct s h
  refine ⟨blockBE b.val,_,v,rfl,e,?_⟩
  rw [p,input,swap_swap]

theorem ghash_run (table xi : Quad32) (xs : List Quad32) (s : S) (h : Pre s table xs)
    (input : readBE s.vg.mem (s.vg.gpr .x0) = xi) :
    ∃ t v, Exec I prog s t v ∧ v.vg.mem = s.vg.mem.write (s.vg.gpr .x0) 16
      (reverseBytesQuad32 (ghash table xi xs)) := by
  obtain ⟨t,v,e,p,_⟩ := gcm_ghash_neon_correct s table xs h
  refine ⟨t,v,e,?_⟩
  rw [p,input]
  cases xs with
  | nil => exact (h.nonempty rfl).elim
  | cons => rfl

end rind.aarch64.ghashNeon

/-- info: 'rind.aarch64.vpaes.expand_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.expand_run

/-- info: 'rind.aarch64.vpaes.crypt_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.crypt_run

/-- info: 'rind.aarch64.vpaes.applyMode_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.applyMode_run

/-- info: 'rind.aarch64.ghashNeon.table_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.ghashNeon.table_run

/-- info: 'rind.aarch64.ghashNeon.ghash_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.ghashNeon.ghash_run
