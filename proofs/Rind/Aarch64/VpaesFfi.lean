module
public import Rind.Aarch64.Abi
public import Rind.Aarch64.Aes.Funs
public import Rind.Aarch64.GhashCall
public import Rind.Aarch64.VpaesCallsSail
public import Rind.Aarch64.VpaesKeyIs
public import Rind.ValeBytes
@[expose] public section

/-!
# vpaes and NEON GHASH through their AAPCS64 bindings

Each translated wrapper makes one assembly call, whose binding returns what
the routine's proof stores: the expanded schedule, one block, the CTR or CBC
blocks, the twisted GHASH key, or the folded accumulator. The CBC wrapper's
IV copy is local, so its final value is unobservable.
-/

open Aeneas Aeneas.Std Result rind.vale rind.simd rind.spec
open VG rind.aarch64.asm

namespace rind.aarch64.vpaes
open rind.aarch64.aes rind.aarch64.aes.low.aarch64.vpaes_armv8 Rind.AArch64.Vpaes

theorem frame_abi {s u : S} {vs gs} (f : Frame s u vs gs)
    (hv : ∀ r ∈ VG.AArch64.preservedV, r ∉ vs) (hg : ∀ r ∈ VG.AArch64.preserved, r ∉ gs) :
    VG.AArch64.abiPreserved s.vg u.vg :=
  ⟨fun r hr => f.gpr r (hg r hr), f.sp, fun r hr => by rw [f.v r (hv r hr)]⟩

theorem ok_of_spec {α : Type} {x : Result α} {p : α → Prop} (h : x ⦃ p ⦄) : ∃ y, x = ok y ∧ p y := by
  cases x with
  | ret y => exact ⟨y, rfl, (WP.spec_ok y).1 h⟩
  | vis e k => exact absurd h (by simp [WP.spec_vis])
  | div => exact absurd h (by simp [WP.spec_div])

theorem store_load (b : Block) : storeBytes (loadBytes b.val) = b := by
  apply Std.Array.ext
  simp only [storeBytes, loadBytes, Std.Array.from_val]
  rw [leQuad32ToBytes_leBytesToQuad32' _ (by simp), List.map_map]
  conv_rhs => rw [← List.map_id b.val]
  rfl

theorem eq_store {r : Block} {v : Quad32} (h : loadBytes r.val = v) : r = storeBytes v := by
  rw [← h, store_load]

/-- A proven return is an exit of the machine's own run from the loaded words. -/
private theorem calls_exit {im : ArmPilot.Routine.Image} {a : ArmPilot.Machine} {s : S} {c : Prog I} {P : S → Prop}
    (loaded : ArmPilot.Routine.LoadedCalls im c a.pc) (run : ArmPilot.Routine.Paired im.Runs a a P P) :
    ∃ u, ArmPilot.Routine.CallsRun c ⟨⟨im, a⟩, s⟩ [] u ∧ P u.state := by
  obtain ⟨pcs, _, x, _, v, _, runs, _, rel, _, post, _, ret, _⟩ := run
  exact ⟨⟨⟨im, x⟩, v⟩, ⟨loaded, ⟨pcs, runs⟩, rel, ret⟩, post⟩

/-! ## Key setup and single blocks -/

private theorem setup {K : Type} {rust : Result (I32 × K)} {view : K → View} {d : Bool}
    {a : Algorithm} {key : Slice U8} (link : VpaesLinked (keyCall rust view d a key)) :
    rust ⦃ r => r.1 = 0#i32 ∧ Holds (view r.2) d a (seqNat8ToSeqNat32LE (bvs key.val)) ⦄ := by
  refine aapcs64_call.vpaes link _ ?_
  rintro ⟨⟨im, z⟩, s⟩ ⟨loaded, rel, syms, pre⟩
  have pub : taint.Agree [consts] ⟨7, false⟩ s s := ⟨fun _ _ => rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩, rfl, fun _ _ => rfl⟩
  obtain ⟨u, run, (post : KeyPost d a _ s _)⟩ := calls_exit (s := s) loaded
    (ArmPilot.Routine.vpaesSetKeyDirect d loaded rfl pre pre pub rel rel syms syms)
  refine ⟨[], u, run, ⟨post.abi, post.fp, fun x hx => post.other x ?_ ?_⟩, ?_⟩
  · have := rind.asm.outside (hx ⟨stackKey s, 48⟩ (by simp)); omega
  · have := rind.asm.outside (hx ⟨baseKey s, 244⟩ (by simp)); omega
  · rintro r ⟨ret, count, rows⟩
    refine ⟨?_, count.trans post.rounds, fun i h => (rows i h).trans (post.key i h)⟩
    apply (IScalar.eq_equiv_bv_eq _ _).mpr
    exact ret.trans (by rw [post.zero]; rfl)

theorem key_bits_eq (a : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk a) :
    key_bits key = ok ⟨keyBits a⟩ := by
  simp only [key_bits, Slice.len_val, hk]
  cases a <;> rfl

/-- Key setup stores the schedule that the routines read. -/
theorem new_holds (a : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk a) :
    VpaesKey.new key ⦃ k => KeyHolds a (seqNat8ToSeqNat32LE (bvs key.val)) k ⦄ := by
  simp only [VpaesKey.new, key_bits_eq a key hk, bind_ok]
  apply WP.spec_bind (setup (.set_encrypt a key hk))
  rintro ⟨ret, k⟩ ⟨hr, hs⟩
  change ret = 0#i32 at hr
  apply WP.spec_bind (massert_spec _ hr)
  intro _ _
  exact (WP.spec_ok k).mpr hs

theorem dec_new_holds (a : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk a) :
    VpaesDecKey.new key ⦃ k => DecKeyHolds a (seqNat8ToSeqNat32LE (bvs key.val)) k ⦄ := by
  simp only [VpaesDecKey.new, key_bits_eq a key hk, bind_ok]
  apply WP.spec_bind (setup (.set_decrypt a key hk))
  rintro ⟨ret, k⟩ ⟨hr, hs⟩
  change ret = 0#i32 at hr
  apply WP.spec_bind (massert_spec _ hr)
  intro _ _
  exact (WP.spec_ok k).mpr hs

theorem KeyIs.holds {a kw k} : KeyIs a kw k → KeyHolds a kw k
  | ⟨key, len, words, made⟩ => words ▸ (WP.spec_ok k).mp (made ▸ new_holds a key len)

theorem DecKeyIs.holds {a kw k} : DecKeyIs a kw k → DecKeyHolds a kw k
  | ⟨key, len, words, made⟩ => words ▸ (WP.spec_ok k).mp (made ▸ dec_new_holds a key len)

theorem new_spec (a : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk a) :
    VpaesKey.new key ⦃ k => KeyIs a (seqNat8ToSeqNat32LE (bvs key.val)) k ⦄ := by
  obtain ⟨k, made, -⟩ := ok_of_spec (new_holds a key hk)
  exact made ▸ (WP.spec_ok k).mpr ⟨key, hk, rfl, made⟩

theorem dec_new_spec (a : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk a) :
    VpaesDecKey.new key ⦃ k => DecKeyIs a (seqNat8ToSeqNat32LE (bvs key.val)) k ⦄ := by
  obtain ⟨k, made, -⟩ := ok_of_spec (dec_new_holds a key hk)
  exact made ▸ (WP.spec_ok k).mpr ⟨key, hk, rfl, made⟩

/-- The bytes `key` as Rust passes them. -/
private theorem slice {a : Algorithm} {key : List (BitVec 8)} (hk : key.length = 4 * nk a) :
    ∃ s : Slice U8, s.length = 4 * nk a ∧ bvs s.val = key :=
  ⟨Slice.from (key.map (⟨·⟩)) (by rw [List.length_map, hk]; cases a <;> simp [nk] <;> scalar_tac),
    by simpa [Slice.length, Slice.from_val] using hk, by simp [bvs, Slice.from_val, Function.comp_def]⟩

/-- Every key of an AES length has a `VpaesKey`, so no theorem about one is vacuous. -/
theorem KeyIs.exists (a : Algorithm) (key : List (BitVec 8)) (hk : key.length = 4 * nk a) :
    ∃ k, KeyIs a (seqNat8ToSeqNat32LE key) k := by
  obtain ⟨s, len, rfl⟩ := slice hk
  exact WP.spec_exists (new_spec a s len)

theorem DecKeyIs.exists (a : Algorithm) (key : List (BitVec 8)) (hk : key.length = 4 * nk a) :
    ∃ k, DecKeyIs a (seqNat8ToSeqNat32LE key) k := by
  obtain ⟨s, len, rfl⟩ := slice hk
  exact WP.spec_exists (dec_new_spec a s len)

private theorem block_sound {rust : Result Block} {d a kw b}
    (link : VpaesLinked (blockCall rust d a kw b)) :
    rust ⦃ r => r = storeBytes (aes d a (keyToRoundKeys a kw) (loadBytes b.val)) ⦄ := by
  refine aapcs64_call.vpaes link _ ?_
  rintro ⟨⟨im, z⟩, s⟩ ⟨loaded, rel, syms, pre, input⟩
  obtain ⟨u, run, (post : BlockPost d a _ s _)⟩ := calls_exit (s := s) loaded
    (block_direct loaded rfl pre pre ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩ rel rel syms syms)
  refine ⟨[], u, run, ⟨post.abi, post.fp, fun x hx => post.mem x ?_ ?_⟩, fun r hr => eq_store ?_⟩
  · have := rind.asm.outside (hx ⟨dst s, 16⟩ (by simp)); omega
  · have := rind.asm.outside (hx ⟨frame s, 16⟩ (by simp)); omega
  · rw [hr, post.result, input]

theorem KeyIs.encrypt {a kw k} (h : KeyIs a kw k) (b : Block) :
    VpaesKey.encrypt_block k b ⦃ r => r = storeBytes (aesEncrypt a kw (loadBytes b.val)) ⦄ :=
  block_sound (.encrypt h.holds b)

theorem DecKeyIs.decrypt {a kw k} (h : DecKeyIs a kw k) (b : Block) :
    VpaesDecKey.decrypt_block k b ⦃ r => r = storeBytes (aesDecrypt a kw (loadBytes b.val)) ⦄ :=
  block_sound (.decrypt h.holds b)

theorem clone_spec (k : VpaesKey) : VpaesKey.Insts.CoreCloneClone.clone k ⦃ c => c = k ⦄ := by
  unfold VpaesKey.Insts.CoreCloneClone.clone
  apply WP.spec_bind (core.array.CloneArray.clone_spec core.clone.CloneU32 k.rd_key fun _ _ => rfl)
  rintro _ rfl
  simp [lift, core.clone.impls.CloneU32.clone, WP.spec_ok]

/-! ## CTR and CBC -/

/-- The chaining values of a run over the blocks `x` under the cipher `c`. -/
def chainOf (m : Mode) (c : Quad32 → Quad32) (iv : Quad32) (x : Nat → Quad32) : Nat → Quad32
  | 0 => iv
  | i+1 => if m = .enc then c (x i ^^^ chainOf m c iv x i) else x i

/-- The block a run stores at `i`. -/
def outOf (m : Mode) (c : Quad32 → Quad32) (iv : Quad32) (x : Nat → Quad32) (i : Nat) : Quad32 :=
  match m with
  | .ctr => x i ^^^ c (counter iv i)
  | .enc => c (x i ^^^ chainOf m c iv x i)
  | .dec => c (x i) ^^^ chainOf m c iv x i

theorem Job.chain_eq (j : Job) {iv : Quad32} {x : Nat → Quad32} (hiv : j.iv0 = iv)
    (hb : ∀ i < j.n, j.block i = x i) : ∀ i ≤ j.n, j.chain i = chainOf j.mode j.cipher iv x i
  | 0, _ => hiv
  | i+1, hi => by rw [Job.chain, chainOf, hb i (by omega), Job.chain_eq j hiv hb i (by omega)]

theorem Job.out_eq (j : Job) {iv : Quad32} {x : Nat → Quad32} (hiv : j.iv0 = iv)
    (hb : ∀ i < j.n, j.block i = x i) {i : Nat} (hi : i < j.n) :
    j.out i = outOf j.mode j.cipher iv x i := by
  unfold Job.out outOf
  rw [hb i hi, Job.chain_eq j hiv hb i hi.le, hiv]
  generalize j.mode = m
  cases m <;> rfl

private theorem mode_sound {α : Type} {rust : Result α} {blocksOf : α → Slice Block} {m a kw iv}
    {blocks : Slice Block} (link : VpaesLinked (modeCall rust blocksOf m a kw iv blocks)) (Q : α → Prop)
    (done : ∀ r, (blocksOf r).length = blocks.length →
      (∀ i < blocks.length, loadBytes (blocksOf r).val[i]!.val =
        outOf m (aes m.inverse a (keyToRoundKeys a kw)) (loadBytes iv.val)
          (fun i => loadBytes blocks.val[i]!.val) i) → Q r) :
    rust ⦃ Q ⦄ := by
  refine aapcs64_call.vpaes link _ ?_
  rintro ⟨⟨im, z⟩, s⟩ ⟨loaded, rel, syms, pre⟩
  simp only [modeCall, ArmPilot.Routine.callsCall] at loaded pre ⊢
  split at pre
  · next e =>
    obtain ⟨u, run, abi, fp, mem⟩ := calls_exit (s := s) loaded
      (ArmPilot.Routine.vpaesEmptyDirect loaded rfl pre pre (fun _ => rfl) rel rel syms syms)
    refine ⟨[], u, run, ⟨abi, fp, fun x hx => mem x fun hm => ?_⟩,
      fun r ⟨hl, _⟩ => done r hl fun i hi => by omega⟩
    subst hm
    have := rind.asm.outside (hx _ (List.mem_cons_self ..))
    simp only [Mode.depth, reduceCtorEq, ↓reduceIte] at this
    omega
  · next e =>
    obtain ⟨j, rfl, hm, ha, hks, hn, hiv, hb, hp⟩ := pre
    obtain ⟨u, run, (post : ModePost j _)⟩ := calls_exit (s := j.start) loaded
      (ArmPilot.Routine.vpaesModeDirect (l := j.toLayout) (hm ▸ loaded) rfl hp hp rel rel syms syms)
    refine ⟨[], u, run, ⟨post.abi, post.fp, fun x hx => post.mem x ?_ ?_ ?_⟩,
      fun r ⟨hl, hr⟩ => done r hl fun i hi => ?_⟩
    · have := rind.asm.outside (hx _ (List.mem_cons_self ..))
      rw [← hp.sp, hm]
      omega
    · have := rind.asm.outside (hx _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      rw [hp.src, ← hn] at this
      omega
    · intro hc
      rw [hm] at hc
      have := rind.asm.outside (hx ⟨j.start.vg.gpr .x4, 16⟩ (by simp [hc]))
      rw [hp.iv] at this
      omega
    · rw [hr i hi, hp.src, show rowAddr j.data i = j.ptr i from rfl, post.result i (hn ▸ hi),
        Job.out_eq j hiv hb (hn ▸ hi), Job.cipher, hm, ha, hks]

theorem KeyIs.ctr32 {a kw k} (h : KeyIs a kw k) (iv : Block) (blocks : Slice Block)
    (hn : 16 * blocks.length < 2 ^ 63) :
    VpaesKey.ctr32 k iv blocks ⦃ r =>
      r.length = blocks.length ∧ ∀ i < blocks.length, loadBytes r.val[i]!.val =
        loadBytes blocks.val[i]!.val ^^^ aesEncrypt a kw (counter (loadBytes iv.val) i) ⦄ :=
  mode_sound (.ctr h.holds iv blocks hn) _ fun _ hl hr => ⟨hl, hr⟩

private theorem cbc_run {a kw K} {key : K} {m} (h : CbcSchedule a kw key m) (iv : Block)
    (blocks : Slice Block) (hn : 16 * blocks.length ≤ Usize.max / 2) (Q : Slice Block → Prop)
    (done : ∀ r : Slice Block, r.length = blocks.length →
      (∀ i < blocks.length, loadBytes r.val[i]!.val =
        outOf m (aes m.inverse a (keyToRoundKeys a kw)) (loadBytes iv.val)
          (fun i => loadBytes blocks.val[i]!.val) i) → Q r) :
    low.aarch64.vpaes_armv8.cbc blocks key iv (if m = .dec then 0#i32 else 1#i32) ⦃ Q ⦄ := by
  unfold low.aarch64.vpaes_armv8.cbc
  apply WP.spec_bind (UScalar.mul_spec (x := 16#usize) (y := blocks.len)
    (by simp only [Slice.len_val, UScalar.max_USize_eq]; scalar_tac))
  intro bytes hbytes
  have len : bytes.val = 16 * blocks.length := by simpa using hbytes
  have hu : Usize.max < 2 ^ 64 := by
    rcases Usize.bounds_eq with e | e <;> rw [e] <;> simp [U32.max_eq, U64.max_eq]
  apply WP.spec_bind (mode_sound (.cbc h iv blocks bytes len (by omega)) (fun r => Q r.1)
    fun r hl hr => done r.1 hl hr)
  rintro ⟨r, _⟩ hr
  exact (WP.spec_ok r).mpr hr

theorem KeyIs.cbc_encrypt {a kw k} (h : KeyIs a kw k) (iv : Block) (blocks : Slice Block)
    (hn : 16 * blocks.length ≤ Usize.max / 2) :
    VpaesKey.cbc_encrypt k iv blocks ⦃ r =>
      r.length = blocks.length ∧ ∀ i < blocks.length, loadBytes r.val[i]!.val =
        aesEncrypt a kw (loadBytes blocks.val[i]!.val ^^^
          if i = 0 then loadBytes iv.val else loadBytes r.val[i-1]!.val) ⦄ := by
  apply cbc_run (.enc h.holds) iv blocks hn
  intro r hl hr
  refine ⟨hl, fun i hi => ?_⟩
  rw [hr i hi]
  cases i with
  | zero => rfl
  | succ i =>
    rw [ite_eq_right (by omega), Nat.add_sub_cancel, hr i (by omega)]
    rfl

theorem DecKeyIs.cbc_decrypt {a kw k} (h : DecKeyIs a kw k) (iv : Block) (blocks : Slice Block)
    (hn : 16 * blocks.length ≤ Usize.max / 2) :
    VpaesDecKey.cbc_decrypt k iv blocks ⦃ r =>
      r.length = blocks.length ∧ ∀ i < blocks.length, loadBytes r.val[i]!.val =
        aesDecrypt a kw (loadBytes blocks.val[i]!.val) ^^^
          if i = 0 then loadBytes iv.val else loadBytes blocks.val[i-1]!.val ⦄ := by
  apply cbc_run (.dec h.holds) iv blocks hn
  intro r hl hr
  refine ⟨hl, fun i hi => ?_⟩
  rw [hr i hi]
  cases i <;> rfl

end rind.aarch64.vpaes

/-! ## NEON GHASH -/

namespace rind.aarch64.ghashNeon
open rind.aarch64.aes.low.aarch64.ghash_neon_armv8 Rind.AArch64.GhashNeon rind.s2n
open rind.abi rind.aarch64.aesFfi

theorem init_released : object release.ghash_neon_armv8.gcm_init_neon.body = ⟨Rind.AArch64.function init⟩ := by
  release_words

theorem ghash_released : object release.ghash_neon_armv8.gcm_ghash_neon.body = ⟨Rind.AArch64.function prog⟩ := by
  release_words

theorem masks_released : release.ghash_neon_armv8.gcm_ghash_neon.statics.map (fun t => (t.symbol, t.bytes)) =
    [(masksName, (mask34 ++ mask12 : BitVec 256).toLEBytes)] := by decide +kernel

theorem init_spec (out w : Std.Array U64 2#usize) : init_asm out w ⦃ t => pair t = ghashTwist (swap (pair w)) ⦄ := by
  refine Writes.reads (dst := .x0) (n := 1) (by shape)
    ((aapcs64_call.ghashneon (.ghashNeonInit out w)).sail init_released) (fun _ _ => ghashTwist (swap (pair w)))
    (fun s h => ?_) fun _ _ r _ hr => by rw [← block_pair, hr 0 (by decide)]
  have key := Points.held (r := .x1) (bs := bytes w) (by shape) h
  have load := read_block (i := 0) key.1 (by simp)
  rw [Nat.mul_zero, BitVec.add_zero, block_pair] at load
  obtain ⟨t, u, run, post, f⟩ := init_sail.1 () s ⟨⟨_, key.2, by simp [Region.Contains]⟩,
    by simpa using Writes.out (dst := .x0) (n := 1) (by shape) h (i := 0) (by decide)⟩
  rw [load] at post
  refine ⟨t, u, run, fun i hi => ?_, fun x hx => ?_, f.mono (by decide) (by decide)⟩
  · obtain rfl : i = 0 := by omega
    rw [post, Nat.mul_zero, BitVec.add_zero, read_write_self]
  · rw [post, rind.asm.write_other _ _ _ _ _ (by simpa using hx)]

/-- `NeonTable::new` twists the key H, which it reads as a big-endian block. -/
theorem new_spec (h : Block) : NeonTable.new h ⦃ t => pair t = ghashTwist (blockBE h.val) ⦄ := by
  unfold NeonTable.new
  simp only [HShiftRight.hShiftRight, UScalar.shiftRight_IScalar, show (64#i32).val ≥ 0 by decide,
    show (64#i32).toNat = 64 by decide, UScalar.shiftRight, show 64 < UScalarTy.U128.numBits by decide,
    ↓reduceIte, lift, bind_ok]
  refine WP.spec_mono (init_spec _ _) fun t ht => ht.trans (congrArg ghashTwist ?_)
  rw [← from_be_blockBE]
  generalize core.num.U128.from_be_bytes h = x
  simp only [pair, Std.Array.make, swap, lo, hi]
  simp
  bv_decide

theorem clone_spec (t : NeonTable) : NeonTable.Insts.CoreCloneClone.clone t ⦃ c => c = t ⦄ := by
  unfold NeonTable.Insts.CoreCloneClone.clone
  apply WP.spec_bind (core.array.CloneArray.clone_spec core.clone.CloneU64 t fun _ _ => rfl)
  rintro _ rfl
  exact (WP.spec_ok _).mpr rfl

/-- The routine folds nonempty input; the wrapper returns empty input unchanged. -/
theorem ghash_spec (H : BitVec 128) (t : NeonTable) (ht : pair t = ghashTwist H) (xi : Block)
    (bs : Slice Block) (hn : 16 * bs.length < 2 ^ 63) :
    NeonTable.ghash t xi bs ⦃ r =>
      blockBE r.val = nistGhash H (blockBE xi.val) (bs.val.map fun b => blockBE b.val) ⦄ := by
  unfold NeonTable.ghash
  simp only [core.slice.Slice.is_empty, bind_ok]
  split
  · rename_i e
    have : bs.val = [] := List.eq_nil_of_length_eq_zero (by simpa [Slice.length] using e)
    simp [WP.spec_ok, this, nistGhash]
  · rename_i e
    have hne : 0 < bs.length := by
      have : ¬bs.length = 0 := by simpa using e
      omega
    refine folds ((aapcs64_call.ghashneon (.ghashNeon xi t bs hn hne)).sail ghash_released) (by shape) (by shape) H _ fun s h => ?_
    have table := Points.held (r := .x1) (bs := bytes t) (by shape) h
    have load := read_block (i := 0) table.1 (by simp)
    rw [Nat.mul_zero, BitVec.add_zero, block_pair] at load
    have masks := static_held (masks_released ▸ List.mem_singleton_self _) h
    obtain ⟨t', u, run, mem, frame⟩ := ghash_sail.1 (H, _) s
      { wr := by simpa using Writes.out (dst := .x0) (n := 1) (by shape) h (i := 0) (by decide)
        table := ⟨_, table.2, by simp [Region.Contains]⟩
        key := load.trans ht
        static := ⟨_, List.mem_append_left _ masks.2, by simp [Region.Contains]⟩
        m1 := by simpa using (read_block (i := 0) masks.1 (by decide +kernel)).trans (by decide +kernel)
        m2 := (read_block (i := 1) masks.1 (by decide +kernel)).trans (by decide +kernel)
        input := input_held (bs := bs) (by shape) h
        nonempty := by simpa [Slice.length] using Nat.pos_iff_ne_zero.mp hne
        count := by
          rw [h.args (.x3, .imm (BitVec.ofNat 64 (16 * bs.length))) (by simp [aapcs64.CallDesc.model, taint.regOf]),
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), List.length_map] }
    exact ⟨t', u, run, mem, frame.mono (by decide) (by decide)⟩

end rind.aarch64.ghashNeon
