module
public import Rind.Aarch64.Abi
public import Rind.Aarch64.AesGcm8x192Witness
public import Rind.Aarch64.AesGcmBytes
public import Rind.Aarch64.VpaesModeWitness
public import Rind.Aarch64.VpaesPlacement
public import Rind.Aarch64.VpaesSetKey
@[expose] public section

/-!
# Entry states of the VPAES calls

`Sound` transfers a postcondition shown from every entry state and for every
readback, and `CallsRun` starts only from a machine whose image holds the
routine and every helper it reaches. A call short of either would transfer
every postcondition, even `False`. Every call `VpaesLinked` admits has both,
in one image that holds the six callers and their thirteen helpers.
-/

open Aeneas Aeneas.Std VG ArmPilot ArmPilot.Routine rind.vale rind.simd rind.aarch64.asm
open Rind.AArch64 (function Reloc)
open Rind.AArch64.Vpaes hiding transform smear

namespace rind.aarch64.vpaes

/-! ## The linked image -/

/-- The six callers and every helper they reach. -/
def routines : List (String × Prog I) := [
  (helperName "set_encrypt_key", setKey false), (helperName "set_decrypt_key", setKey true),
  (helperName "encrypt", encrypt), (helperName "decrypt", decrypt),
  (helperName "ctr32_encrypt_blocks", ctr), (helperName "cbc_encrypt", cbc),
  (helperName "schedule_core", scheduleCore),
  (helperName "key_preheat", .block keyPreheat),
  (helperName "schedule_transform", .block Rind.AArch64.Vpaes.transform),
  (helperName "schedule_192_smear", .block Rind.AArch64.Vpaes.smear),
  (helperName "schedule_low_round", .block lowRound), (helperName "schedule_round", .block scheduleRound),
  (helperName "schedule_mangle", scheduleMangle),
  (helperName "encrypt_preheat", .block encryptPreheat), (helperName "encrypt_core", encryptOne),
  (helperName "encrypt_2x", encryptPair),
  (helperName "decrypt_preheat", .block decryptPreheat), (helperName "decrypt_core", decryptOne),
  (helperName "decrypt_2x", decryptPair)]

/-- Routine `k` has page `k` to itself. -/
def page (k : Nat) : Addr := BitVec.ofNat 64 (4096 * k)

/-- The tables are at 1024, where the entry states below have them. -/
def symbol (f : String) : Addr := (routines.findIdx? (·.1 == f)).elim 1024 page

/-- The word a linker leaves at `q`. -/
def resolve (q : Addr) : Nat × Option Reloc → BitVec 32
  | (w, none) => .ofNat 32 w
  | (w, some r) =>
    let target := symbol r.sym + BitVec.ofNat 64 r.addend
    if r.type = "R_AARCH64_CALL26" then 0b100101#6 ++ ((target - q) >>> 2).setWidth 26
    else if r.type = "R_AARCH64_ADR_PREL_PG_HI21" then
      let field := (delta q target).setWidth 21
      .ofNat 32 w ||| (field.setWidth 32 <<< 29) ||| ((field.setWidth 32 >>> 2) <<< 5)
    else .ofNat 32 w ||| ((target.setWidth 12).setWidth 32 <<< 10)

def linked : Image where
  symbols := symbol
  fetch q := (routines[q.toNat / 4096]?).bind fun x => (site x.2 (q.toNat % 4096 / 4)).map (resolve q)
  veneerAt _ := none
  ip0 _ := 0
  ip1 _ := 0
  nzcv _ := 0

theorem routines_fit : routines.all fun x => (function x.2).any fun (ws, rs) =>
    decide (ws.length ≤ 1024) && rs.all (·.addend < 4096) := by decide +kernel

theorem site_fits {x : String × Prog I} (hx : x ∈ routines) {i w r} (h : site x.2 i = some (w, r)) :
    i < 1024 ∧ ∀ rel, r = some rel → rel.addend < 4096 := by
  have ok := List.all_eq_true.mp routines_fit x hx
  obtain ⟨⟨ws, rs⟩, code⟩ : ∃ e, function x.2 = some e := by
    cases code : function x.2 with
    | none => simp [code] at ok
    | some e => exact ⟨e, rfl⟩
  simp only [code, Option.any_some, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  simp only [site, code, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
  obtain ⟨v, at', eq⟩ := h
  refine ⟨Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp at').1 ok.1, fun rel hr => ?_⟩
  exact ok.2 rel (List.mem_of_find?_eq_some ((congrArg Prod.snd (Option.some.inj eq)).trans hr))

variable {k : Nat} {x : String × Prog I}

theorem index_lt (at' : routines[k]? = some x) : k < 19 := (List.getElem?_eq_some_iff.mp at').1

theorem pc_nat (hk : k < 19) {i : Nat} (hi : i ≤ 1024) : (wordPc (page k) i).toNat = 4096 * k + 4 * i := by
  rw [pc_eq, page, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
  omega

theorem symbol_nat (f : String) : (symbol f).toNat ≤ 4096 * 18 ∧ (symbol f).toNat % 4 = 0 := by
  unfold symbol
  cases h : routines.findIdx? (·.1 == f) with
  | none => decide
  | some k =>
    have lt : k < 19 := (List.findIdx?_eq_some_iff_getElem.mp h).1
    simp only [Option.elim_some, page, BitVec.toNat_ofNat]
    omega

theorem linked_fetch (at' : routines[k]? = some x) {i w r} (h : site x.2 i = some (w, r)) :
    linked.fetch (wordPc (page k) i) = some (resolve (wordPc (page k) i) (w, r)) := by
  have hi := (site_fits (List.mem_of_getElem? at') h).1
  have nat := pc_nat (index_lt at') hi.le
  change (routines[(wordPc (page k) i).toNat / 4096]?).bind _ = _
  rw [nat, show (4096 * k + 4 * i) / 4096 = k by omega, at', Option.bind_some]
  rw [show (4096 * k + 4 * i) % 4096 / 4 = i by omega, h, Option.map_some]

theorem extend_eq {x : BitVec 64} {m : Nat} {y : BitVec m} (h : y.toInt = x.toInt) : y.signExtend 64 = x := by
  rw [BitVec.signExtend, h, BitVec.ofInt_toInt]

theorem linked_code (at' : routines[k]? = some x) : LinkedCode linked x.2 (page k) where
  plain i w h := linked_fetch at' h
  address i d f off h := by
    have fit := (site_fits (List.mem_of_getElem? at') h.1).2 _ rfl
    have hi := (site_fits (List.mem_of_getElem? at') h.2).1
    have pc := pc_nat (index_lt at') (i := i) (by omega)
    have sym := (symbol_nat f).1
    have hk := index_lt at'
    refine ⟨_, _, .relocated ?_, linked_fetch at' h.1, linked_fetch at' h.2⟩
    apply extend_eq
    change ((delta (wordPc (page k) i) (symbol f + BitVec.ofNat 64 off)).setWidth 21).toInt =
      (delta (wordPc (page k) i) (symbol f + BitVec.ofNat 64 off)).toInt
    generalize e : delta (wordPc (page k) i) (symbol f + BitVec.ofNat 64 off) = z
    have hz : z.toNat < 2^20 ∨ 2^64 - 2^20 ≤ z.toNat := by
      rw [← e, delta]
      dsimp only at fit
      bv_omega
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth]
    split <;> split <;> omega
  call i f h := by
    have pc := pc_nat (index_lt at') (site_fits (List.mem_of_getElem? at') h).1.le
    have sym := symbol_nat f
    have hk := index_lt at'
    have hi := (site_fits (List.mem_of_getElem? at') h).1
    refine ⟨_, linked_fetch at' h, ?_⟩
    change _ + (((symbol f + 0 - wordPc (page k) i) >>> 2).setWidth 26 ++ 0#2).signExtend 64 = symbol f
    rw [show symbol f + 0 = symbol f from BitVec.add_zero _]
    generalize wordPc (page k) i = q at *
    generalize symbol f = t at *
    have gap : (((t - q) >>> 2).setWidth 26 ++ 0#2).signExtend 64 = t - q := by
      apply extend_eq
      generalize e : t - q = z
      have hz : z.toNat % 4 = 0 ∧ (z.toNat < 2^20 ∨ 2^64 - 2^20 ≤ z.toNat) := by bv_omega
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
      simp only [BitVec.toNat_append, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
        Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.zero_mod, Nat.or_zero]
      split <;> split <;> omega
    rw [gap]
    bv_omega

theorem linked_calls {c : Prog I} {f : String} (at' : routines[k]? = some (f, c))
    (calls : (c.calls.map fun x => (routines.findIdx? (·.1 == x.1)).bind (routines[·]?)) = c.calls.map some) :
    LoadedCalls linked c (page k) where
  toLinkedCode := linked_code at'
  callee x hx := by
    have found := (List.map_inj_left.mp calls) x hx
    obtain ⟨j, index, at'⟩ := Option.bind_eq_some_iff.mp found
    have : linked.symbols x.1 = page j := by change symbol x.1 = _; rw [symbol, index]; rfl
    rw [this]
    exact linked_code at'

theorem linked_key (d : Bool) : ∃ k, LoadedCalls linked (setKey d) (page k) := by
  cases d
  · exact ⟨0, linked_calls (f := helperName "set_encrypt_key") rfl rfl⟩
  · exact ⟨1, linked_calls (f := helperName "set_decrypt_key") rfl rfl⟩

theorem linked_block (d : Bool) : ∃ k, LoadedCalls linked (blockCode d) (page k) := by
  cases d
  · exact ⟨2, linked_calls (f := helperName "encrypt") rfl rfl⟩
  · exact ⟨3, linked_calls (f := helperName "decrypt") rfl rfl⟩

theorem linked_mode (m : Mode) : ∃ k, LoadedCalls linked (modeCode m) (page k) := by
  cases m
  · exact ⟨4, linked_calls (f := helperName "ctr32_encrypt_blocks") rfl rfl⟩
  all_goals exact ⟨5, linked_calls (f := helperName "cbc_encrypt") rfl rfl⟩

/-! ## Entry states -/

theorem tables : symbol consts = 1024 := by decide +kernel

/-- `s` with the linked image's symbols. -/
def relink (s : S) : S := { s with vg := { s.vg with syms := symbol } }

/-- A machine at routine `k` in the state `s`. -/
def machineAt (k : Nat) (s : S) : Machine := { gcm8x192.machineOf s with pc := page k }

theorem machineAt_related (k : Nat) (s : S) : RindRelated s (machineAt k s) :=
  have h := gcm8x192.machineOf_related s
  ⟨⟨h.gpr, h.sp, h.nzcv, h.dit, h.low, h.mem⟩, h.fp⟩

theorem KeyPre.relink {a kw s} (h : KeyPre a kw s) (at' : s.vg.syms consts = 1024) :
    KeyPre a kw (relink s) := by
  have eq : symbol consts = s.vg.syms consts := tables.trans at'.symm
  refine ⟨⟨?_, ?_⟩, ?_, h.stack, h.writable, h.bits, h.read, h.data, h.write, h.inputSafe, h.inputKey, ?_, ?_,
    h.keySafe⟩
  all_goals simp only [vpaes.relink, eq]
  exacts [h.constants.readable, h.constants.row, h.aligned, h.tablesSafe, h.tablesKey]

theorem BlockPre.relink {d a ks s} (h : BlockPre d a ks s) (at' : s.vg.syms consts = 1024) :
    BlockPre d a ks (relink s) := by
  have eq : symbol consts = s.vg.syms consts := tables.trans at'.symm
  have k := h.schedule
  refine ⟨⟨?_, ?_⟩, ?_, ⟨k.size, k.region, k.rounds, k.key⟩, h.stack, h.writable, h.read, h.write, h.inputSafe,
    h.outputSafe, ?_, h.keySafe⟩
  all_goals simp only [vpaes.relink, eq]
  exacts [h.constants.readable, h.constants.row, h.aligned, h.tablesSafe]

theorem ModePre.relink {j} (h : ModePre j) (at' : j.start.vg.syms consts = 1024) :
    ModePre { j with start := relink j.start } :=
  ⟨⟨h.bound, h.write, h.safeKey, h.safeTable, h.aligned, h.table, h.row, h.key, h.rounds, h.word⟩,
    h.pos, h.src, h.dst, h.len, h.schedule, h.iv, h.dir, (tables.trans at'.symm).trans h.syms, h.sp, h.stack,
    h.writable, h.read, h.update, h.ivSafe, h.ivKey, h.ivTable, h.dataStack, h.ivStack, h.keyStack, h.tableStack⟩

theorem empty_witness (m : Mode) : ∃ s, EmptyPre m s ∧ s.vg.syms = symbol := by
  refine ⟨⟨{ gpr := fun _ => 0, sp := 4096, mem := fun _ => 0, syms := symbol, rd := [], wr := [⟨4016, 80⟩] }, 0⟩,
    ⟨rfl, fun _ => ⟨by decide, ⟨4016, 80⟩, by simp, ?_⟩⟩, rfl⟩
  simp only [bottom]
  decide

theorem calls_entry {α : Type} {rust : Result α} {code : Prog I} {entry frame output}
    (loaded : ∃ k, LoadedCalls linked code (page k)) (pre : ∃ s, entry s ∧ s.vg.syms = symbol) :
    ∃ s, (callsCall rust code entry frame output).entry s := by
  obtain ⟨k, loaded⟩ := loaded
  obtain ⟨s, pre, syms⟩ := pre
  exact ⟨⟨⟨linked, machineAt k s⟩, s⟩, loaded, machineAt_related k s, syms, pre⟩

private theorem mode_entry {α : Type} {rust : Result α} {blocksOf : α → Slice Block} (m a kw iv)
    (blocks : Slice Block) (hn : 16 * blocks.length < 2 ^ 63) :
    ∃ s, (modeCall rust blocksOf m a kw iv blocks).entry s := by
  refine calls_entry (linked_mode m) ?_
  by_cases e : blocks.length = 0
  · simp only [e, ite_true]
    exact empty_witness m
  · simp only [e, ite_false]
    obtain ⟨j, pre, alg, mode, ks, n, iv0, data, syms⟩ := mode_witness a m (keyToRoundKeys a kw) (loadBytes iv.val)
      (fun i => loadBytes blocks.val[i]!.val) blocks.length (by omega) hn
    exact ⟨relink j.start, ⟨{ j with start := relink j.start }, rfl, mode, alg, ks, n, iv0,
      fun i hi => data i (n ▸ hi), pre.relink syms⟩, rfl⟩

/-- `aapcs64_call.vpaes` covers no call without an entry state: a machine at
the routine, in an image that holds it and every helper it reaches. -/
theorem linked_entry {α : Type} {c : CallsCall α} (h : VpaesLinked c) : ∃ s, c.entry s := by
  have key (a kw) : ∃ s, KeyPre a kw s ∧ s.vg.syms = symbol := by
    obtain ⟨s, pre, syms⟩ := key_witness a kw
    exact ⟨relink s, pre.relink syms, rfl⟩
  have block (d a ks x) : ∃ s, (BlockPre d a ks s ∧ s.vg.mem.read (src s) 16 = x) ∧ s.vg.syms = symbol := by
    obtain ⟨s, pre, input, syms⟩ := block_witness d a ks x
    exact ⟨relink s, ⟨pre.relink syms, input⟩, rfl⟩
  cases h with
  | set_encrypt a k hk => exact calls_entry (linked_key false) (key a _)
  | set_decrypt a k hk => exact calls_entry (linked_key true) (key a _)
  | encrypt h b => exact calls_entry (linked_block false) (block false _ _ _)
  | decrypt h b => exact calls_entry (linked_block true) (block true _ _ _)
  | ctr h iv blocks hn => exact mode_entry _ _ _ _ blocks hn
  | cbc h iv blocks bytes len hn => exact mode_entry _ _ _ _ blocks (len ▸ hn)

/-! ## Results -/

/-- The 60 schedule words at `p`. -/
def wordsAt (m : Mem) (p : Addr) : Std.Array U32 60#usize :=
  Std.Array.make 60#usize ((List.range 60).map fun i => ⟨(m.read (rowAddr p (i / 4)) 16).extractLsb' (32 * (i % 4)) 32⟩)
    (by simp)

theorem mkfour_lanes (x : Quad32) : mkfour (x.extractLsb' 0 32) (x.extractLsb' 32 32) (x.extractLsb' 64 32)
    (x.extractLsb' 96 32) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [mkfour, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split_ifs <;> (rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega)

theorem wordsAt_row (m : Mem) (p : Addr) {i : Nat} (hi : i ≤ 14) :
    groupWords ((wordsAt m p).val.map (·.bv)) (4 * i) = m.read (rowAddr p i) 16 := by
  have word (k : Nat) (hk : k < 4) : ((wordsAt m p).val.map (·.bv))[4 * i + k]! =
      (m.read (rowAddr p i) 16).extractLsb' (32 * k) 32 := by
    rw [getElem!_pos _ _ (by simp [wordsAt]; omega)]
    simp only [wordsAt, Std.Array.make_val, List.getElem_map, List.getElem_range,
      show (4 * i + k) / 4 = i by omega, show (4 * i + k) % 4 = k by omega]
  rw [groupWords, word 1 (by decide), word 2 (by decide), word 3 (by decide)]
  exact (congrArg (mkfour · _ _ _) (word 0 (by decide))).trans (mkfour_lanes _)

/-- `n` blocks from `p`. -/
theorem blocks_read (m : Mem) (p : Addr) (blocks : Slice Block) : ∃ r : Slice Block, r.length = blocks.length ∧
    ∀ i < blocks.length, loadBytes r.val[i]!.val = m.read (rowAddr p i) 16 := by
  let out := (List.range blocks.length).map fun i => aes.bytesOf (m.read (rowAddr p i) 16)
  have len : out.length = blocks.length := by simp [out]
  refine ⟨Slice.from out (by rw [len]; exact blocks.property), by simp [Slice.length, Slice.from_val, len],
    fun i hi => ?_⟩
  simp only [Slice.from_val]
  rw [getElem!_pos out i (by omega)]
  simp [out]

/-- Every exit state reads back as some Rust result. -/
theorem linked_output {α : Type} {c : CallsCall α} (h : VpaesLinked c) (s u : Described) : ∃ r, c.output s u r := by
  cases h with
  | set_encrypt a k hk =>
    exact ⟨(⟨(u.state.vg.gpr .x0).setWidth 32⟩, ⟨wordsAt u.state.vg.mem (baseKey s.state),
      ⟨u.state.vg.mem.read (baseKey s.state + 240) 4⟩⟩), rfl, rfl,
      fun i hi => wordsAt_row _ _ (hi.trans (by cases a <;> decide))⟩
  | set_decrypt a k hk =>
    exact ⟨(⟨(u.state.vg.gpr .x0).setWidth 32⟩, ⟨wordsAt u.state.vg.mem (baseKey s.state),
      ⟨u.state.vg.mem.read (baseKey s.state + 240) 4⟩⟩), rfl, rfl,
      fun i hi => wordsAt_row _ _ (hi.trans (by cases a <;> decide))⟩
  | encrypt h b => exact ⟨_, aes.loadBytes_bytesOf _⟩
  | decrypt h b => exact ⟨_, aes.loadBytes_bytesOf _⟩
  | ctr h iv blocks hn => exact blocks_read _ _ blocks
  | cbc h iv blocks bytes len hn =>
    obtain ⟨r, out⟩ := blocks_read u.state.vg.mem (s.state.vg.gpr .x0) blocks
    exact ⟨(r, iv), out⟩

end rind.aarch64.vpaes
