module
public import Rind.Aarch64.Abi
public import Rind.Aarch64.Blockwise
public import Rind.Aarch64.RindPlacement
public import Rind.Aarch64.SailRun
public import Rind.Aarch64.Sha1Bounds
public import Rind.Aarch64.ShaCall
public import Rind.S2nSha256
@[expose] public section

/-!
# SHA-1's block function on AArch64

`contract` in `Sha1HwRoutine` and `Sha1NohwRoutine` proves both aws-lc
routines on Arm's Sail model. Here the loaded words supply their placement,
`aapcs64_call.sha1` carries both results to the Rust wrappers, and the
translated dispatch computes FIPS 180-4's block function for either CPU check
result. `hw_constant_time` and `nohw_constant_time` state each routine's
leakage.
-/

open Aeneas Aeneas.Std Result VG ArmPilot ArmPilot.Routine rind.spec rind.abi rind.aarch64.model

namespace rind.aarch64.sha1
open rind.aarch64.sha1Nohw (digest expected)

/-! ## Loaded words -/

theorem LoadedCode.fetch {im : ArmPilot.Routine.Image} {ws : List (BitVec 32)} {rs p} (h : LoadedCode im ⟨some (ws.map (·.toNat), rs)⟩ p)
    {i : Nat} (hi : i < ws.length) (plain : rs.find? (·.off == 4 * i) = none) :
    im.fetch (p + BitVec.ofNat 64 (4 * i)) = ws[i]? := by
  have := h.plain i ws[i].toNat (by simp [site, List.getElem?_eq_getElem hi, plain])
  rw [pc_eq] at this
  rw [this, List.getElem?_eq_getElem hi, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem nohw_placed {im : ArmPilot.Routine.Image} {p : Addr} (h : LoadedCode im nohwObject p) : sha1Nohw.Placed im.direct p :=
  fun _ hi => LoadedCode.fetch h hi rfl

theorem hw_placed {im : ArmPilot.Routine.Image} {p : Addr} (h : LoadedCode im hwObject p) :
    sha1Hw.Placed im.direct p (im.symbols tableName) := by
  obtain ⟨hi, lo, pair, fetchHi, fetchLo⟩ := h.address 2 .x4 tableName 0 (by constructor <;> rfl)
  rw [show im.symbols tableName + BitVec.ofNat 64 0 = im.symbols tableName from BitVec.add_zero _,
    show wordPc p 2 = p + 8 by rw [pc_eq]; rfl] at pair
  rw [pc_eq] at fetchHi fetchLo
  refine ⟨hi, lo, pair, fun i hi' => ?_⟩
  by_cases h2 : i = 2
  · subst h2
    rw [sha1Hw.linked, List.getElem?_set_ne (by decide), List.getElem?_set_self (by decide)]
    exact fetchHi
  by_cases h3 : i = 3
  · subst h3
    rw [sha1Hw.linked, List.getElem?_set_self (by rw [List.length_set]; decide)]
    exact fetchLo
  rw [sha1Hw.linked, List.getElem?_set_ne (Ne.symm h3), List.getElem?_set_ne (Ne.symm h2)]
  refine LoadedCode.fetch h hi' ?_
  have : ¬ 8 = 4 * i ∧ ¬ 12 = 4 * i := by omega
  simp [sha1Hw.relocs, this]

theorem nohw_released : object release.sha1.sha1_block_data_order_nohw.body = nohwObject := by release_words
theorem hw_released : object release.sha1.sha1_block_data_order_hw.body = hwObject := by release_words
theorem hw_statics : release.sha1.sha1_block_data_order_hw.statics.map (fun t => (t.symbol, t.bytes)) =
    [(tableName, le sha1Hw.constants)] := by decide +kernel

/-! ## The arguments -/

/-- The call rule's arguments, on the Sail machine. -/
abbrev Args (state : Std.Array U32 5#usize) (bs : Slice U8) (a : Machine) (stack : Nat) : Prop :=
  shaCall.Args (a.x ·.index) a.sp a.mem state bs stack

theorem digest_eq (a : Machine) (p : Addr) :
    digest a p = (List.range 5).map fun i => Mem.read a.mem (p + BitVec.ofNat 64 (4 * i)) 4 := by
  simp only [digest, elements, List.map_map, Function.comp_def, sha1Nohw.readLE_read]

theorem expected_eq {state : Std.Array U32 5#usize} {bs : Slice U8} {a : Machine} {stack : Nat}
    (h : Args state bs a stack) (hm : bs.length % 64 = 0) :
    expected a = (blocks 64 (bv bs.val)).foldl spec.sha1.compress (words state.val) := by
  have len : (bv bs.val).length = bs.length := by simp [bv]
  have count : (a.x 2).toNat = bs.length / 64 := h.count
  have input : memoryBytes a.mem (a.x 1) (bv bs.val).length = bv bs.val := h.input
  have start : (List.range 5).map (fun i => Mem.read a.mem (a.x 0 + BitVec.ofNat 64 (4 * i)) 4) = words state.val := h.state
  rw [expected, digest_eq, start, count, s2n.blocks_eq, len, List.foldl_map, elements,
    List.foldl_map]
  refine List.foldl_ext _ _ _ fun H i hi => ?_
  have lt := List.mem_range.mp hi
  congr 1
  rw [← input, len]
  apply List.ext_getElem?
  intro j
  by_cases hj : j < 64
  · simp only [memoryBytes, elements, List.map_map, List.getElem?_map, List.getElem?_take, List.getElem?_drop, hj,
      ite_true, List.getElem?_range hj, List.getElem?_range (show 64 * i + j < bs.length by omega), Option.map_some,
      Function.comp_apply, Nat.one_mul, BitVec.ofNat_add, BitVec.add_assoc]
  · rw [List.getElem?_eq_none (by simp [elements]; omega), List.getElem?_eq_none (by simp; omega)]

theorem nohw_pre {state : Std.Array U32 5#usize} {bs : Slice U8} {a : Machine} (h : Args state bs a 96)
    (hn : 0 < bs.length) (hm : bs.length % 64 = 0) (hs : bs.length < 2 ^ 63) : sha1Nohw.Pre a := by
  have count : (a.x 2).toNat = bs.length / 64 := h.count
  exact ⟨by omega, by omega, h.align, h.stateFrame, h.dataFrame, h.dataState⟩

theorem hw_pre {state : Std.Array U32 5#usize} {bs : Slice U8} {a : Machine} {table : Addr}
    (h : Args state bs a 16) (hn : 0 < bs.length) (hm : bs.length % 64 = 0) (hs : bs.length < 2 ^ 63)
    (words : ∀ j < 16, Mem.read a.mem (table + BitVec.ofNat 64 (4 * j)) 4 = sha1Hw.constants[j]!)
    (apart : Region.Disjoint ⟨table, 64⟩ ⟨a.sp - 16, 16⟩) : sha1Hw.Pre a table := by
  have count : (a.x 2).toNat = bs.length / 64 := h.count
  refine ⟨by omega, by omega, h.align, h.stateFrame, h.dataFrame, apart, ?_⟩
  apply List.ext_getElem (by simp [elements]; rfl)
  intro j h1 h2
  have hj : j < 16 := h2
  simp only [elements, List.getElem_map, List.getElem_range, sha1Nohw.readLE_read, words j hj]
  exact getElem!_pos sha1Hw.constants j h2

/-! ## The Rust wrappers -/

/-- A digest right on Arm's model is the result's, and the routine writes only what the call owns. -/
theorem exit {state : Std.Array U32 5#usize} {bs : Slice U8} {d : CallDesc (Std.Array U32 5#usize)}
    (shape : shaCall.Shape d state bs) {a b : Machine} (args : Args state bs a d.stack) (hm : bs.length % 64 = 0)
    (keeps : Preserves (fun x => (x - a.x 0).toNat < 20 || (x - (a.sp - BitVec.ofNat 64 d.stack)).toNat < d.stack) a b)
    (hash : digest b (a.x 0) = expected a) :
    Preserves (fun x => InRegions (d.owned (a.x ·.index) a.sp) x 1) a b ∧ ∀ r, d.Returned (a.x ·.index) b.mem r →
      words r.val = (blocks 64 (bv bs.val)).foldl spec.sha1.compress (words state.val) := by
  refine ⟨{ keeps with mem := fun x out => keeps.mem x ?_ }, fun r out => ?_⟩
  · rw [decide_eq_false_iff_not, shaCall.owned shape] at out
    refine Bool.eq_false_iff.mpr fun h => out ?_
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact ⟨_, .tail _ (.head _), of_decide_eq_true h⟩
    · exact ⟨_, .head _, of_decide_eq_true h⟩
  · exact (shaCall.returned shape out).symm.trans ((digest_eq b _).symm.trans (hash.trans (expected_eq args hm)))

theorem nohw_preserves {a b : Machine} (h : sha1Nohw.Post a b) : Preserves (sha1Nohw.writable a) a b :=
  ⟨h.frame, h.stack, h.saved, fun _ _ _ => by rw [h.vectors], h.dit⟩

theorem hw_preserves {a b : Machine} {table : Addr} (h : sha1Hw.Post a table b) :
    Preserves (sha1Hw.writable a) a b :=
  ⟨h.frame, h.stack, h.saved, fun i lo hi => by rw [h.vectors i (.inl ⟨lo, hi⟩)], h.dit⟩

/-- A process that may use a list of regions may use each of them whole. -/
theorem within {S : Addr → Prop} {rs : List Region} (all : ∀ p, InRegions rs p 1 → S p) {p : Addr} {n : Nat}
    (mem : (⟨p, n⟩ : Region) ∈ rs) (small : n ≤ 2 ^ 64) : Trial.Within S p n := fun i hi =>
  all _ ⟨_, mem, by
    change (p + BitVec.ofNat 64 i - p).toNat + 1 ≤ n
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hi⟩

/-- The process may use what the call's rule grants, which is all that a routine uses besides its table. -/
theorem memory {state : Std.Array U32 5#usize} {bs : Slice U8} {d : CallDesc (Std.Array U32 5#usize)}
    (shape : shaCall.Shape d state bs) {s : Routine.Running} (args : Args state bs s.cpu d.stack)
    (hm : bs.length % 64 = 0) (fits : bs.length < 2 ^ 64) (small : d.stack ≤ 2 ^ 64) (allowed : Allowed d s) :
    Sha1Bounds.Memory s.image.loads s.image.stores s.cpu d.stack := by
  obtain ⟨loads, stores⟩ := allowed
  rw [shaCall.owned shape] at loads stores
  rw [shaCall.readable shape args hm] at loads
  have count : 64 * (s.cpu.x 2).toNat ≤ 2 ^ 64 := by
    rw [show (s.cpu.x 2).toNat = bs.length / 64 from args.count]
    exact Nat.le_trans (Nat.mul_div_le _ _) (Nat.le_of_lt fits)
  exact ⟨within loads (by simp [AArch64.Reg.index]) (by decide), within stores (by simp [AArch64.Reg.index]) (by decide),
    within loads (by simp [AArch64.Reg.index]) count, within loads (by simp) small, within stores (by simp) small⟩

theorem nohw_spec (state : Std.Array U32 5#usize) (bs : Slice U8) (hm : bs.length % 64 = 0) (hn : 0 < bs.length)
    (hs : bs.length < 2 ^ 63) :
    low.aarch64.sha1.compress_nohw state bs ⦃ r =>
      words r.val = (blocks 64 (bv bs.val)).foldl spec.sha1.compress (words state.val) ⦄ := by
  refine ((aapcs64_call.sha1 (.sha1Nohw state bs hs (by omega))).words nohw_released) _ ?_
  rintro s ⟨loaded, held, allowed⟩
  have args := shaCall.Args.of (h := held) rfl hm hs
  have pre := nohw_pre args hn hm hs
  obtain ⟨b, run, post⟩ := sha1Nohw.contract (nohw_placed loaded) s.cpu rfl pre
  have stays := Sha1Bounds.nohw_stays (im := s.image) (nohw_placed loaded) pre (memory rfl args hm (by omega) (Nat.le_of_ble_eq_true rfl) allowed)
  exact ⟨[], ⟨s.image, b⟩, ⟨loaded, ⟨_, run.onSail stays⟩, post.ret⟩, exit rfl args hm (nohw_preserves post) post.hash⟩

theorem hw_spec (c : low.aarch64.cpu.HaveCryptoExt) (state : Std.Array U32 5#usize) (bs : Slice U8)
    (hm : bs.length % 64 = 0) (hn : 0 < bs.length) (hs : bs.length < 2 ^ 63) :
    low.aarch64.sha1.compress_hw c state bs ⦃ r =>
      words r.val = (blocks 64 (bv bs.val)).foldl spec.sha1.compress (words state.val) ⦄ := by
  refine ((aapcs64_call.sha1 (.sha1Hw c state bs hs (by omega))).words hw_released) _ ?_
  rintro s ⟨loaded, held, allowed⟩
  have args := shaCall.Args.of (h := held) rfl hm hs
  obtain ⟨table, constants, apart⟩ := shaCall.table_held (sym := tableName) (ws := sha1Hw.constants) hw_statics held
  rw [shaCall.owned (state := state) (blocks := bs) rfl] at apart
  have pre := hw_pre args hn hm hs constants (apart _ (.head _))
  obtain ⟨b, run, post⟩ := sha1Hw.contract (hw_placed loaded) s.cpu rfl pre
  have stays := Sha1Bounds.hw_stays (im := s.image) (hw_placed loaded) pre (memory rfl args hm (by omega) (Nat.le_of_ble_eq_true rfl) allowed)
    (within allowed.loads (by rw [table]; simp [sha1Hw.constants]) (by decide))
  exact ⟨[], ⟨s.image, b⟩, ⟨loaded, ⟨_, run.onSail stays⟩, post.ret⟩, exit rfl args hm (hw_preserves post) post.hash⟩

/-- Either CPU check result selects a proven routine. Empty input leaves the
state unchanged before the check. -/
theorem compress_blocks_spec (hc : ∃ c, low.aarch64.cpu.HaveCryptoExt.check = ok c)
    (h : Std.Array U32 5#usize) (s : Slice U8) (hl : s.length % 64 = 0) (hs : s.length < 2 ^ 63) :
    low.aarch64.sha1.sha1_compress_blocks h s ⦃ h' =>
      words h'.val = (blocks 64 (bv s.val)).foldl spec.sha1.compress (words h.val) ⦄ := by
  obtain ⟨c, hc⟩ := hc
  unfold low.aarch64.sha1.sha1_compress_blocks
  step*
  · have empty : s.val = [] := by
      rw [← List.length_eq_zero_iff]; simp_all
    rw [empty, show bv ([] : List U8) = [] from rfl, blocks]
    simp
  · have hn : 0 < s.length := by simp_all [List.length_pos_iff]
    rw [hc, bind_ok]
    cases c
    · exact nohw_spec h s hl hn hs
    · exact hw_spec _ h s hl hn hs

/-! ## Leakage -/

/-- The public arguments of a call. -/
structure Public (a b : Machine) : Prop where
  state : b.x 0 = a.x 0
  input : b.x 1 = a.x 1
  count : b.x 2 = a.x 2
  sp : b.sp = a.sp

/-- Calls that agree on the pointers and block count fetch the same PCs and
append the same data addresses, whatever digest and input they hold. -/
theorem nohw_constant_time : MachineCT nohwObject
    (fun s => sha1Nohw.Pre s.cpu ∧ Sha1Bounds.Memory s.image.loads s.image.stores s.cpu 96) Public := by
  intro im a b loaded pc ⟨pre, uses⟩ ⟨pre', uses'⟩ pub
  obtain ⟨x, run, post⟩ := sha1Nohw.contract (nohw_placed loaded) a rfl pre
  obtain ⟨y, run', post'⟩ := sha1Nohw.contract (nohw_placed loaded) b pc pre'
  have pcs : sha1Nohw.fetches b = sha1Nohw.fetches a := by simp only [sha1Nohw.fetches, pc, pub.count]
  have data : sha1Nohw.addresses b = sha1Nohw.addresses a := by
    simp only [sha1Nohw.addresses, pub.state, pub.input, pub.count, pub.sp]
  have stays := Sha1Bounds.nohw_stays (im := im) (nohw_placed loaded) pre uses
  have stays' := Sha1Bounds.nohw_stays (im := im) (pc ▸ nohw_placed loaded) pre' uses'
  exact ⟨_, _, x, y, run.onSail stays, pcs ▸ run'.onSail stays', post.ret, post'.ret, post.trace, data ▸ post'.trace⟩

/-- `nohw_constant_time` for the crypto-extension routine, whose table is public too. -/
theorem hw_constant_time : MachineCT hwObject (fun s => sha1Hw.Pre s.cpu (s.image.symbols tableName) ∧
    Sha1Bounds.Memory s.image.loads s.image.stores s.cpu 16 ∧ Trial.Within s.image.loads (s.image.symbols tableName) 64) Public := by
  intro im a b loaded pc ⟨pre, uses, table⟩ ⟨pre', uses', _⟩ pub
  obtain ⟨x, run, post⟩ := sha1Hw.contract (hw_placed loaded) a rfl pre
  obtain ⟨y, run', post'⟩ := sha1Hw.contract (hw_placed loaded) b pc pre'
  have pcs : sha1Hw.fetches b = sha1Hw.fetches a := by simp only [sha1Hw.fetches, pc, pub.count]
  have data : sha1Hw.addresses b (im.symbols tableName) = sha1Hw.addresses a (im.symbols tableName) := by
    simp only [sha1Hw.addresses, pub.state, pub.input, pub.count, pub.sp]
  have stays := Sha1Bounds.hw_stays (im := im) (hw_placed loaded) pre uses table
  have stays' := Sha1Bounds.hw_stays (im := im) (pc ▸ hw_placed loaded) pre' uses' table
  exact ⟨_, _, x, y, run.onSail stays, pcs ▸ run'.onSail stays', post.ret, post'.ret, post.trace, data ▸ post'.trace⟩

end rind.aarch64.sha1
