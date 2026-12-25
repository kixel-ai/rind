module
public import Rind.Aarch64.Aapcs64CallsProof
public import Rind.Aarch64.Abi
public import Rind.Aarch64.Aes.Funs
public import Rind.Aarch64.GhashCall
public import Rind.Aarch64.VpaesCallsSail
public import Rind.Aarch64.VpaesKeyIs
public import Rind.BytesLayout
public import Rind.ValeBytes
@[expose] public section

/-!
# vpaes and NEON GHASH through their Rust calls

Each translated wrapper makes one assembly call, which the generic call rule
describes over the release's words. The routine's proof gives what it stores:
the expanded schedule, one block, the CTR or CBC blocks, the twisted GHASH
key, or the folded accumulator. CBC drops the last chaining value.
-/

open Aeneas Aeneas.Std Result rind.vale rind.simd rind.spec
open VG rind.aarch64.asm

namespace rind.aarch64.vpaes
open rind.aarch64.aes rind.aarch64.aes.low.aarch64.vpaes_armv8 Rind.AArch64.Vpaes rind.abi
open rind.aarch64.aesFfi (Points static_held read_block held_byte block block_flat block_one)

abbrev Block := Std.Array U8 16#usize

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

/-! ## Keys in memory -/

/-- The 16 bytes from word `i` of those that memory holds. -/
private theorem read_group {m : Mem} {p : Addr} {ws : Words} {i : Nat}
    (word : ∀ j < 4, ∀ b < 4, m (p + BitVec.ofNat 64 (4 * (i + j) + b)) = wbyte ws[i + j]! b) :
    m.read (p + BitVec.ofNat 64 (4 * i)) 16 = groupWords ws i := by
  refine Mem.read_eq_of_bytes fun k hk => ?_
  have := word (k / 4) (by omega) (k % 4) (by omega)
  rw [show 4 * (i + k / 4) + k % 4 = 4 * i + k by omega] at this
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, this]
  refine Eq.trans ?_ (byte_mkfour _ _ _ _ hk).symm
  congr 1
  split_ifs
  · simp [show k / 4 = 0 by omega]
  · simp [show k / 4 = 1 by omega]
  · simp [show k / 4 = 2 by omega]
  · simp [show k / 4 = 3 by omega]

/-- The round count and the 16-byte schedule rows the assembly loads. -/
structure View where
  rounds : BitVec 32
  row : Nat → Quad32

/-- A key's `rounds` and consecutive four-word rows of its `rd_key`. -/
def view (rd_key : Std.Array U32 60#usize) (rounds : U32) : View :=
  ⟨rounds.bv, fun i => groupWords (rd_key.val.map (·.bv)) (4 * i)⟩

/-- The view holds the schedule the assembly expands for `kw` in direction `d`. -/
def Holds (v : View) (d : Bool) (a : Algorithm) (kw : Words) :=
  v.rounds = BitVec.ofNat 32 (nr a - 1) ∧ ∀ i ≤ nr a, v.row i = expanded d a (keyToRoundKeys a kw) i

def KeyHolds (a : Algorithm) (kw : Words) (k : VpaesKey) := Holds (view k.rd_key k.rounds) false a kw

def DecKeyHolds (a : Algorithm) (kw : Words) (k : VpaesDecKey) := Holds (view k.rd_key k.rounds) true a kw

/-- Memory that holds a key's bytes holds its view. -/
private theorem view_read {m : Mem} {p : Addr} {n : Nat} {rd : Std.Array U32 60#usize} {rounds : U32}
    (h : memoryBytes m p n = bytes rd ++ bytes rounds) : m.read (p + 240) 4 = (view rd rounds).rounds ∧
      ∀ i ≤ 14, m.read (rowAddr p i) 16 = (view rd rounds).row i := by
  have words : memoryBytes m p n = le (w := 8 * 4) (rd.val.map (·.bv) ++ [rounds.bv]) := h.trans (by
    rw [le, List.flatMap_append, ← le, ← flatMap_le]; simp [bytes])
  have read := read_le (k := 4) (by decide) words
  have len : (rd.val.map (·.bv)).length = 60 := by simp
  refine ⟨?_, fun i hi => ?_⟩
  · have := read 60 (by simp)
    rw [List.getElem_append_right (by simp)] at this
    simpa [view] using this
  · rw [rowAddr, show 16 * i = 4 * (4 * i) by omega]
    refine read_group fun j hj b hb => ?_
    have := read (4 * i + j) (by simp; omega)
    rw [List.getElem_append_left (by omega)] at this
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← Mem.extractLsb'_read m (p + BitVec.ofNat 64 (4 * (4 * i + j))) hb, this,
      wbyte, getElem!_pos _ _ (by omega)]

/-! ## What the calling rule gives every call -/

section
variable {α : Type} [abi.Layout α] {d : model.CallDesc α} {s : S} {n : Nat} {r : VG.AArch64.Reg} {bs : List (BitVec 8)}

/-- A call with `n` bytes of stack. -/
private structure Shape (d : model.CallDesc α) (n : Nat) : Prop where
  stack : d.stack = n
  clobbers : d.clobbers = model.volatile
  vectors : d.vectors = model.volatileV
  statics : d.statics = [(consts, release.vpaes_armv8.VPAES_CONSTS.bytes)]

private theorem consts_length : release.vpaes_armv8.VPAES_CONSTS.bytes.length = 752 := by decide +kernel

private theorem consts_rows : ∀ i < 47, block release.vpaes_armv8.VPAES_CONSTS.bytes i = rows[i]! := by decide +kernel

private theorem Shape.constants (c : Shape d n) (h : model.Entry d s) : Constants s := by
  have held := static_held (sym := consts) (d := d) (by rw [c.statics]; exact .head _) h
  refine ⟨⟨_, List.mem_append_left _ held.2, by simp [Region.Contains, consts_length]⟩, fun i hi => ?_⟩
  rw [read_block held.1 (by rw [consts_length]; omega), consts_rows i hi]

private theorem ofDisjoint {r w : Region} (h : r.Disjoint w) : Apart r.base r.len w.base w.len := h

/-- No memory of the call's own overlaps the constants. -/
private theorem Shape.apart (c : Shape d n) (h : model.Entry d s) {w : Region} (hw : w ∈ d.owned s.vg.gpr s.vg.sp) :
    Apart (s.vg.syms consts) 752 w.base w.len :=
  ofDisjoint (h.constant ⟨s.vg.syms consts, 752⟩ (by simp [model.CallDesc.tables, c.statics, refs, consts_length]) w hw)

/-- Its stack overlaps none of its arguments. -/
private theorem Shape.stack_apart (c : Shape d n) (h : model.Entry d s) (p : Points d r bs) :
    Apart (s.vg.gpr r) bs.length (s.vg.sp - BitVec.ofNat 64 n) n := by
  have own : d.owned s.vg.gpr s.vg.sp = ⟨s.vg.sp - BitVec.ofNat 64 n, n⟩ :: refMuts d.args s.vg.gpr := by
    rw [Operands.owned, c.stack]
  obtain ⟨_, m | m⟩ := p
  · exact ofDisjoint (h.shared ⟨_, bs.length⟩ (List.mem_filterMap.mpr ⟨_, m, rfl⟩) _ (own ▸ List.mem_cons_self ..))
  · have pairs := h.owned
    rw [own, List.pairwise_cons] at pairs
    exact ofDisjoint (pairs.1 ⟨_, bs.length⟩ (List.mem_filterMap.mpr ⟨_, m, rfl⟩)).symm

private theorem Shape.room (c : Shape d n) (h : model.Entry d s) :
    InRegions s.vg.wr (s.vg.sp - BitVec.ofNat 64 n) n :=
  ⟨⟨_, n⟩, by rw [h.wr, Operands.owned, c.stack]; exact .head _, by simp [Region.Contains]⟩

/-- The bytes of a key that holds the schedule of `kw`. -/
private def Stored (bs : List (BitVec 8)) (dec : Bool) (a : Algorithm) (kw : Words) : Prop :=
  ∃ rd rounds, bs = bytes rd ++ bytes rounds ∧ Holds (view rd rounds) dec a kw

variable {dec : Bool} {a : Algorithm} {kw : Words}

private theorem Stored.length : Stored bs dec a kw → bs.length = 244
  | ⟨rd, rounds, e, _⟩ => by simp [e]

private theorem Stored.read (k : Stored bs dec a kw) (p : Points d r bs) (h : model.Entry d s) :
    s.vg.mem.read (s.vg.gpr r + 240) 4 = BitVec.ofNat 32 (nr a - 1) ∧
      ∀ i ≤ nr a, s.vg.mem.read (rowAddr (s.vg.gpr r) i) 16 = expanded dec a (keyToRoundKeys a kw) i := by
  obtain ⟨rd, rounds, rfl, count, rows⟩ := k
  obtain ⟨count', rows'⟩ := view_read (p.held h).1
  exact ⟨count'.trans count, fun i hi => (rows' i (hi.trans (by cases a <;> decide))).trans (rows i hi)⟩

/-! ## Key setup and single blocks -/

private theorem setup {key : Slice U8} {bits : U32} {out : α} (c : Shape d 48)
    (args : d.args = [(.x0, .ref (bytes key)), (.x1, .imm32 bits.bv), (.x2, .refMut (bytes out) 16)])
    (size : (bytes out).length = 244) (hk : key.length = 4 * nk a) (hbits : bits.bv = keyBits a) :
    aapcs64.Returning d (setKey dec) [(consts, 128)] [] fun k (r : I32) => r = 0#i32 ∧
      ∀ rd rounds, bytes k = bytes rd ++ bytes rounds →
        Holds (view rd rounds) dec a (seqNat8ToSeqNat32LE (bvs key.val)) := by
  intro im z s loaded rel syms h _ aligned
  have muts : refMuts d.args s.vg.gpr = [⟨baseKey s, 244⟩] := by simp [args, refMuts, size, baseKey]
  have own : d.owned s.vg.gpr s.vg.sp = [⟨stackKey s, 48⟩, ⟨baseKey s, 244⟩] := by
    rw [Operands.owned, muts, c.stack]; rfl
  have len : (bytes key).length = 4 * nk a := by simpa using hk
  have input : Points d .x0 (bytes key) := ⟨1, .inl (by simp [args])⟩
  have output : Points d .x2 (bytes out) := ⟨16, .inr (by simp [args])⟩
  have held := (input.held h).1
  have words : (bvs key.val).length = 4 * nk a := by simpa using hk
  have pre : KeyPre a (seqNat8ToSeqNat32LE (bvs key.val)) s :=
    { constants := c.constants h
      aligned := aligned _ (.head _)
      stack := h.align
      writable := c.room h
      bits := (h.args (.x1, .imm32 bits.bv) (by simp [args])).trans hbits
      read := by simpa [src] using input.readable h (i := 0) (k := 4 * nk a) (by omega)
      data := fun i hi => read_group fun j hj b hb => by
        rw [src, held_byte held (by omega), wbyte_seqNat8ToSeqNat32LE _ (by omega) hb]
        exact congrArg (·[_]!) (flatMap_u8 key.val)
      write := ⟨⟨baseKey s, 244⟩, by rw [h.wr, own]; simp, by simp [Region.Contains]⟩
      inputSafe := by rw [← len]; exact c.stack_apart h input
      inputKey := by
        rw [← len]
        exact ofDisjoint (h.shared ⟨src s, (bytes key).length⟩ (by simp [args, refs, src]) ⟨baseKey s, 244⟩
          (by simp [own]))
      tablesSafe := c.apart h (w := ⟨stackKey s, 48⟩) (by simp [own])
      tablesKey := c.apart h (w := ⟨baseKey s, 244⟩) (by simp [own])
      keySafe := by rw [← size]; exact c.stack_apart h output }
  have pub : taint.Agree [consts] ⟨7, false⟩ s s := ⟨fun _ _ => rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩, rfl, fun _ _ => rfl⟩
  refine ⟨_, ArmPilot.Routine.vpaesSetKeyDirect dec loaded rfl pre pre pub rel rel syms syms, fun u ⟨post, dit⟩ => ?_⟩
  refine ⟨.of_abi c.clobbers c.vectors post.abi post.fp dit fun x hx => post.other x ?_ ?_, fun k back =>
    ⟨aapcs64.returned_i32.mpr (by rw [post.zero]; rfl), fun rd rounds e => ?_⟩⟩
  · exact hx ⟨stackKey s, 48⟩ (by simp [own])
  · exact hx ⟨baseKey s, 244⟩ (by simp [own])
  · rw [Operands.Returned, muts, contents, List.flatMap_singleton, e] at back
    obtain ⟨count, rows⟩ := view_read back.symm
    exact ⟨count.symm.trans post.rounds, fun i hi =>
      (rows i (hi.trans (by cases a <;> decide))).symm.trans (post.key i hi)⟩

private theorem one_block {d : model.CallDesc Block} {copies : List (VG.AArch64.Reg × VG.AArch64.Reg)} {b : Block}
    (c : Shape d 16) (input : Points d .x0 (bytes b)) (key : (.x2, .ref bs 16) ∈ d.args) (stored : Stored bs dec a kw)
    (muts : ∀ s : S, (∀ c ∈ copies, s.vg.gpr c.1 = s.vg.gpr c.2) → refMuts d.args s.vg.gpr = [⟨dst s, 16⟩]) :
    aapcs64.Returning d (blockCode dec) [(consts, 128)] copies fun r (_ : Unit) =>
      r = storeBytes (aes dec a (keyToRoundKeys a kw) (loadBytes b.val)) := by
  intro im z s loaded rel syms h same aligned
  have muts := muts s same
  have own : d.owned s.vg.gpr s.vg.sp = [⟨frame s, 16⟩, ⟨dst s, 16⟩] := by rw [Operands.owned, muts, c.stack]; rfl
  have keyP : Points d .x2 bs := ⟨16, .inl key⟩
  obtain ⟨count, rows⟩ := stored.read keyP h
  have pairs := own ▸ h.owned
  have pre : BlockPre dec a (keyToRoundKeys a kw) s :=
    { constants := c.constants h
      aligned := aligned _ (.head _)
      schedule :=
        { size := by cases a <;> simp [sizeOk, nr]
          region := by simpa using keyP.readable h (i := 0) (k := 244) (by rw [stored.length])
          rounds := count
          key := fun j hj => rows j (by cases a <;> simp [nr] at hj ⊢ <;> omega) }
      stack := h.align
      writable := c.room h
      read := by simpa [src] using input.readable h (i := 0) (k := 16) (by simp)
      write := ⟨⟨dst s, 16⟩, by rw [h.wr, own]; simp, by simp [Region.Contains]⟩
      inputSafe := by simpa [src, frame] using c.stack_apart h input
      outputSafe := ofDisjoint ((List.pairwise_cons.mp pairs).1 ⟨dst s, 16⟩ (List.mem_cons_self ..)).symm
      tablesSafe := c.apart h (w := ⟨frame s, 16⟩) (by simp [own])
      keySafe := by rw [← stored.length]; exact c.stack_apart h keyP }
  refine ⟨_, block_direct loaded rfl pre pre ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩ rel rel syms syms,
    fun u ⟨post, dit⟩ => ?_⟩
  refine ⟨.of_abi c.clobbers c.vectors post.abi post.fp dit fun x hx => post.mem x ?_ ?_, fun r back => eq_store ?_⟩
  · exact hx ⟨dst s, 16⟩ (by simp [own])
  · exact hx ⟨frame s, 16⟩ (by simp [own])
  · rw [Operands.Returned, muts, contents, List.flatMap_singleton] at back
    have out := read_block (i := 0) back.symm (by simp)
    have start := read_block (i := 0) (input.held h).1 (by simp)
    rw [Nat.mul_zero, BitVec.add_zero, block_one] at out start
    rw [← out, post.result, ← start]; rfl

end

theorem key_bits_eq (a : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk a) :
    key_bits key = ok ⟨keyBits a⟩ := by
  simp only [key_bits, Slice.len_val, hk]
  cases a <;> rfl

private theorem size_mem {a : Algorithm} {key : Slice U8} (hk : key.length = 4 * nk a) :
    key.length ∈ [16, 24, 32] ∧ (⟨keyBits a⟩ : U32).val = 8 * key.length := by
  rw [hk]; cases a <;> decide

private theorem call_new {K : Type} [abi.Layout K] {rust : Result (I32 × K)} {out : K} {key : Slice U8} {bits : U32}
    {a : Algorithm} {code : rind.aarch64.Code} {d : aapcs64.CallDesc K} {link copied} (dec : Bool)
    (sound : abi.Sound (d.callWith rust code (fun out (r : I32) => (r, out)) [] link copied))
    (built : aapcs64.Built code (setKey dec) = true) (named : d.Named) (fn : code.inline = false)
    (c : Shape (d.model named) 48) (align : d.statics.map (fun t => (t.symbol, (t.align : Nat))) = [(consts, 128)])
    (args : (d.model named).args = [(.x0, .ref (bytes key)), (.x1, .imm32 bits.bv), (.x2, .refMut (bytes out) 16)])
    (size : (bytes out).length = 244) (hk : key.length = 4 * nk a) (hbits : bits.bv = keyBits a) :
    rust ⦃ r => r.1 = 0#i32 ∧ ∀ rd rounds, bytes r.2 = bytes rd ++ bytes rounds →
      Holds (view rd rounds) dec a (seqNat8ToSeqNat32LE (bvs key.val)) ⦄ :=
  sound.sailCalls built named fn (run := fun loaded rel syms h same t =>
    setup c args size hk hbits loaded rel syms h same (align ▸ t))

/-- Key setup stores the schedule that the routines read. -/
theorem new_holds (a : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk a) :
    VpaesKey.new key ⦃ k => KeyHolds a (seqNat8ToSeqNat32LE (bvs key.val)) k ⦄ := by
  obtain ⟨size, bits⟩ := size_mem hk
  have small : key.length < 2 ^ 63 := by rw [hk]; cases a <;> decide
  simp only [VpaesKey.new, key_bits_eq a key hk, bind_ok]
  apply WP.spec_bind (call_new false (aapcs64_call.vpaes (.vpaesSetEncryptKey key _ _ small size bits))
    (by decide +kernel) rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl (by simp) hk rfl)
  rintro ⟨ret, k⟩ ⟨hr, hs⟩
  change ret = 0#i32 at hr
  apply WP.spec_bind (massert_spec _ hr)
  intro _ _
  exact (WP.spec_ok k).mpr (hs _ _ rfl)

theorem dec_new_holds (a : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk a) :
    VpaesDecKey.new key ⦃ k => DecKeyHolds a (seqNat8ToSeqNat32LE (bvs key.val)) k ⦄ := by
  obtain ⟨size, bits⟩ := size_mem hk
  have small : key.length < 2 ^ 63 := by rw [hk]; cases a <;> decide
  simp only [VpaesDecKey.new, key_bits_eq a key hk, bind_ok]
  apply WP.spec_bind (call_new true (aapcs64_call.vpaes (.vpaesSetDecryptKey key _ _ small size bits))
    (by decide +kernel) rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl (by simp) hk rfl)
  rintro ⟨ret, k⟩ ⟨hr, hs⟩
  change ret = 0#i32 at hr
  apply WP.spec_bind (massert_spec _ hr)
  intro _ _
  exact (WP.spec_ok k).mpr (hs _ _ rfl)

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

private theorem rounds_mem {a : Algorithm} {rounds : U32} (h : rounds.bv = BitVec.ofNat 32 (nr a - 1)) :
    rounds.val ∈ [9, 11, 13] := by
  rw [show rounds.val = rounds.bv.toNat from rfl, h]; cases a <;> decide

theorem KeyIs.encrypt {a kw k} (h : KeyIs a kw k) (b : Block) :
    VpaesKey.encrypt_block k b ⦃ r => r = storeBytes (aesEncrypt a kw (loadBytes b.val)) ⦄ :=
  (aapcs64.callWith_call (ok := rfl).mpr (aapcs64_call.vpaes (.vpaesEncrypt k b _ (rounds_mem h.holds.1)))).sailCalls
    (by decide +kernel) (run := one_block (b := b) (bs := bytes k) ⟨rfl, rfl, rfl, rfl⟩ ⟨1, .inl (.head _)⟩
      (.tail _ (.tail _ (.head _))) ⟨_, _, rfl, h.holds⟩ fun _ _ => by
        simp [aapcs64.CallDesc.model, taint.regOf, refMuts, dst])

theorem DecKeyIs.decrypt {a kw k} (h : DecKeyIs a kw k) (b : Block) :
    VpaesDecKey.decrypt_block k b ⦃ r => r = storeBytes (aesDecrypt a kw (loadBytes b.val)) ⦄ :=
  (aapcs64_call.vpaes (.vpaesDecrypt k b (rounds_mem h.holds.1))).sailCalls
    (by decide +kernel) (run := one_block (b := b) (bs := bytes k) ⟨rfl, rfl, rfl, rfl⟩ ⟨1, .inr (.head _)⟩
      (.tail _ (.head _)) ⟨_, _, rfl, h.holds⟩ fun s same => by
        have : s.vg.gpr .x1 = s.vg.gpr .x0 := same _ (.head _)
        simp [aapcs64.CallDesc.model, taint.regOf, refMuts, dst, this])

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

/-- What a mode passes: the blocks, their count or size, the key, the IV and, for CBC, the direction. -/
private def modeArgs (m : Mode) (blocks : Slice Block) (key : List (BitVec 8)) (iv : Block) :
    List (VG.AArch64.Reg × Arg) :=
  [(.x0, .refMut (bytes blocks)), (.x2, .imm (BitVec.ofNat 64 (m.scale * blocks.length))), (.x3, .ref key 16)] ++
    if m = .ctr then [(.x4, .ref (bytes iv))]
    else [(.x4, .refMut (bytes iv)), (.x5, .imm32 (if m = .enc then 1 else 0))]

private theorem in_place {α : Type} [abi.Layout α] {d : model.CallDesc α} {m : Mode} {a : Algorithm} {kw : Words}
    {iv : Block} {blocks : Slice Block} {bs : List (BitVec 8)} {out : α → Slice Block} (c : Shape d m.depth)
    (args : d.args = modeArgs m blocks bs iv) (stored : Stored bs m.inverse a kw) (hn : 16 * blocks.length < 2 ^ 63)
    (split : ∀ g mem b, d.Returned g mem b → memoryBytes mem (g .x0) (16 * blocks.length) = bytes (out b))
    {Q : Slice Block → Prop} (done : ∀ r : Slice Block, r.length = blocks.length →
      (∀ i < blocks.length, loadBytes r.val[i]!.val = outOf m (aes m.inverse a (keyToRoundKeys a kw))
        (loadBytes iv.val) (fun i => loadBytes blocks.val[i]!.val) i) → Q r) :
    aapcs64.Returning d (modeCode m) [(consts, 128)] [(.x1, .x0)] fun b (_ : Unit) => Q (out b) := by
  intro im z s loaded rel syms h same aligned
  have same : s.vg.gpr .x1 = s.vg.gpr .x0 := same _ (.head _)
  have size : (bytes blocks).length = 16 * blocks.length := by simp
  have one : (bytes iv).length = 16 := by simp
  have own : d.owned s.vg.gpr s.vg.sp = ⟨bottom m s, m.depth⟩ :: ⟨s.vg.gpr .x0, 16 * blocks.length⟩ ::
      if m = .ctr then [] else [⟨s.vg.gpr .x4, 16⟩] := by
    rw [Operands.owned, c.stack, args]
    cases m <;> simp [modeArgs, refMuts, bottom]
  have count : s.vg.gpr .x2 = BitVec.ofNat 64 (m.scale * blocks.length) :=
    h.args (.x2, .imm _) (by simp [args, modeArgs])
  have returned (u : S) (b : α) (back : d.Returned s.vg.gpr u.vg.mem b) : (out b).length = blocks.length ∧
      ∀ i < blocks.length, loadBytes (out b).val[i]!.val = u.vg.mem.read (rowAddr (s.vg.gpr .x0) i) 16 := by
    have held := split _ _ _ back
    have len : (out b).length = blocks.length := by simpa [memoryBytes] using (congrArg List.length held).symm
    exact ⟨len, fun i hi => ((read_block held (by omega)).trans (block_flat _ (hi.trans_eq len.symm))).symm⟩
  by_cases e : blocks.length = 0
  · have pre : EmptyPre m s := ⟨by rw [count, e]; rfl, fun hm => ⟨h.align, by subst hm; exact c.room h⟩⟩
    refine ⟨_, ArmPilot.Routine.vpaesEmptyDirect loaded rfl pre pre (fun _ => rfl) rel rel syms syms,
      fun u ⟨⟨abi, fp, mem⟩, dit⟩ => ⟨.of_abi c.clobbers c.vectors abi fp dit fun x hx => mem x fun hm => ?_,
        fun b back => done _ (returned u b back).1 fun i hi => by omega⟩⟩
    subst hm
    exact hx ⟨bottom .ctr s, 80⟩ (by simp [own, Mode.depth])
  let j : Job := ⟨⟨m, a, blocks.length, s.vg.gpr .x0, s.vg.gpr .x3, s.vg.gpr .x4, s.vg.syms consts, bottom m s⟩,
    keyToRoundKeys a kw, s⟩
  have dataP : Points d .x0 (bytes blocks) := ⟨1, .inr (by simp [args, modeArgs])⟩
  have keyP : Points d .x3 bs := ⟨16, .inl (by simp [args, modeArgs])⟩
  have ivP : Points d .x4 (bytes iv) := ⟨1, by cases m <;> simp [args, modeArgs]⟩
  have key : (⟨s.vg.gpr .x3, 244⟩ : Region) ∈ refs d.args s.vg.gpr := by simp [args, modeArgs, refs, stored.length]
  have data : (⟨s.vg.gpr .x0, 16 * blocks.length⟩ : Region) ∈ d.owned s.vg.gpr s.vg.sp := by simp [own]
  have stack : (⟨bottom m s, m.depth⟩ : Region) ∈ d.owned s.vg.gpr s.vg.sp := by simp [own]
  have chain (hm : m ≠ .ctr) : (⟨s.vg.gpr .x4, 16⟩ : Region) ∈ d.owned s.vg.gpr s.vg.sp := by simp [own, hm]
  have whole {r : Region} (hr : r ∈ d.owned s.vg.gpr s.vg.sp) : InRegions s.vg.wr r.base r.len :=
    ⟨r, h.wr ▸ hr, by simp [Region.Contains]⟩
  have pre : ModePre j :=
    { bound := show 16 * blocks.length < 2 ^ 64 by omega
      write := whole data
      safeKey := ofDisjoint (h.shared _ key _ data)
      safeTable := c.apart h data
      aligned := aligned _ (.head _)
      table := (c.constants h).readable
      row := (c.constants h).row
      key := by simpa using keyP.readable h (i := 0) (k := 244) (by rw [stored.length])
      rounds := (stored.read keyP h).1
      word := (stored.read keyP h).2
      pos := Nat.pos_of_ne_zero e
      src := rfl
      dst := same
      len := count
      schedule := rfl
      iv := rfl
      dir := fun hm => h.args (.x5, .imm32 (if m = .enc then 1 else 0))
        (by simp [args, modeArgs, show m ≠ .ctr from hm])
      syms := rfl
      sp := rfl
      stack := h.align
      writable := c.room h
      read := by simpa using ivP.readable h (i := 0) (k := 16) (by simp)
      update := fun hm => whole (chain hm)
      ivSafe := by
        by_cases hm : m = .ctr
        · exact ofDisjoint (h.shared ⟨s.vg.gpr .x4, 16⟩ (by simp [args, modeArgs, refs, hm]) _ data)
        · have := h.owned
          rw [own, ite_eq_right hm] at this
          exact ofDisjoint ((List.pairwise_cons.mp (List.pairwise_cons.mp this).2).1 _ (.head _)).symm
      ivKey := fun hm => ofDisjoint (h.shared _ key _ (chain hm)).symm
      ivTable := fun hm x hx ht => c.apart h (chain hm) x ht hx
      dataStack := by have := c.stack_apart h dataP; rw [size] at this; exact this
      ivStack := by have := c.stack_apart h ivP; rw [one] at this; exact this
      keyStack := by rw [← stored.length]; exact c.stack_apart h keyP
      tableStack := c.apart h stack }
  have first : j.iv0 = loadBytes iv.val := by
    have := read_block (i := 0) (ivP.held h).1 (by simp)
    rw [Nat.mul_zero, BitVec.add_zero, block_one] at this
    exact this
  have input : ∀ i < j.n, j.block i = loadBytes blocks.val[i]!.val := fun i hi =>
    (read_block (dataP.held h).1 (by rw [size]; change i < blocks.length at hi; omega)).trans (block_flat _ hi)
  refine ⟨_, ArmPilot.Routine.vpaesModeDirect (l := j.toLayout) loaded rfl pre pre rel rel syms syms,
    fun u ⟨post, dit⟩ => ⟨.of_abi c.clobbers c.vectors post.abi post.fp dit fun x hx =>
      post.mem x (hx _ stack) (hx _ data) fun hm => hx _ (chain hm),
      fun b back => done _ (returned u b back).1 fun i hi => ?_⟩⟩
  exact ((returned u b back).2 i hi).trans ((post.result i hi).trans (Job.out_eq j first input hi))

private theorem call_mode {α : Type} [abi.Layout α] {rust : Result α} {code : rind.aarch64.Code}
    {d : aapcs64.CallDesc α} {link copied} {m : Mode} {a : Algorithm} {kw : Words} {iv : Block} {blocks : Slice Block}
    {bs : List (BitVec 8)} (out : α → Slice Block)
    (sound : abi.Sound (d.callWith rust code (fun out (_ : Unit) => out) [(1, 0)] link copied))
    (built : aapcs64.Built code (modeCode m) = true) (named : d.Named) (fn : code.inline = false)
    (c : Shape (d.model named) m.depth) (align : d.statics.map (fun t => (t.symbol, (t.align : Nat))) = [(consts, 128)])
    (args : (d.model named).args = modeArgs m blocks bs iv) (stored : Stored bs m.inverse a kw)
    (hn : 16 * blocks.length < 2 ^ 63)
    (split : ∀ g mem b, (d.model named).Returned g mem b →
      memoryBytes mem (g .x0) (16 * blocks.length) = bytes (out b))
    {Q : Slice Block → Prop} (done : ∀ r : Slice Block, r.length = blocks.length →
      (∀ i < blocks.length, loadBytes r.val[i]!.val = outOf m (aes m.inverse a (keyToRoundKeys a kw))
        (loadBytes iv.val) (fun i => loadBytes blocks.val[i]!.val) i) → Q r) : rust ⦃ r => Q (out r) ⦄ :=
  sound.sailCalls built named fn (run := fun loaded rel syms h same t =>
    in_place c args stored hn split done loaded rel syms h same (align ▸ t))

theorem KeyIs.ctr32 {a kw k} (h : KeyIs a kw k) (iv : Block) (blocks : Slice Block)
    (hn : 16 * blocks.length < 2 ^ 63) :
    VpaesKey.ctr32 k iv blocks ⦃ r =>
      r.length = blocks.length ∧ ∀ i < blocks.length, loadBytes r.val[i]!.val =
        loadBytes blocks.val[i]!.val ^^^ aesEncrypt a kw (counter (loadBytes iv.val) i) ⦄ := by
  refine call_mode (m := .ctr) (bs := bytes k) id
    (aapcs64_call.vpaes (.vpaesCtr32 k iv blocks hn (rounds_mem h.holds.1))) (by decide +kernel) rfl rfl
    ⟨rfl, rfl, rfl, rfl⟩ rfl ?_ ⟨_, _, rfl, h.holds⟩ hn (fun g mem b back => ?_) fun _ => And.intro
  · simp [modeArgs, Mode.scale, aapcs64.CallDesc.model, taint.regOf]
  · simpa [Operands.Returned, aapcs64.CallDesc.model, taint.regOf, refMuts, contents] using back.symm

private theorem small {n : Nat} (h : n ≤ Usize.max / 2) : n < 2 ^ 63 := by
  have : Usize.max < 2 ^ 64 := by rcases Usize.bounds_eq with e | e <;> rw [e] <;> simp [U32.max_eq, U64.max_eq]
  omega

/-- A CBC call leaves its blocks at x0 and the last chaining value at x4, which Rust drops. -/
private theorem call_cbc {rust : Result (Slice Block × Block)} {code : rind.aarch64.Code}
    {d : aapcs64.CallDesc (Slice Block × Block)} {link copied} {m : Mode} {a : Algorithm} {kw : Words} {iv : Block}
    {blocks : Slice Block} {bs : List (BitVec 8)} (cbc : m ≠ .ctr)
    (sound : abi.Sound (d.callWith rust code (fun out (_ : Unit) => out) [(1, 0)] link copied))
    (built : aapcs64.Built code (modeCode m) = true) (named : d.Named) (fn : code.inline = false)
    (c : Shape (d.model named) m.depth) (align : d.statics.map (fun t => (t.symbol, (t.align : Nat))) = [(consts, 128)])
    (args : (d.model named).args = modeArgs m blocks bs iv) (stored : Stored bs m.inverse a kw)
    (hn : 16 * blocks.length ≤ Usize.max / 2) {Q : Slice Block → Prop}
    (done : ∀ r : Slice Block, r.length = blocks.length →
      (∀ i < blocks.length, loadBytes r.val[i]!.val = outOf m (aes m.inverse a (keyToRoundKeys a kw))
        (loadBytes iv.val) (fun i => loadBytes blocks.val[i]!.val) i) → Q r) :
    (do let (r, _) ← rust; ok r) ⦃ Q ⦄ := by
  refine WP.spec_bind (call_mode Prod.fst sound built named fn c align args stored (small hn) (fun g mem b back => ?_)
    done) fun r => (WP.spec_ok r.1).mpr
  rw [Operands.Returned, args] at back
  have back : bytes b.1 ++ bytes b.2 =
      memoryBytes mem (g .x0) (16 * blocks.length) ++ memoryBytes mem (g .x4) 16 :=
    back.trans (by simp [modeArgs, cbc, refMuts, contents])
  exact (List.append_inj_left' back (by simp [memoryBytes])).symm

theorem KeyIs.cbc_encrypt {a kw k} (h : KeyIs a kw k) (iv : Block) (blocks : Slice Block)
    (hn : 16 * blocks.length ≤ Usize.max / 2) :
    VpaesKey.cbc_encrypt k iv blocks ⦃ r =>
      r.length = blocks.length ∧ ∀ i < blocks.length, loadBytes r.val[i]!.val =
        aesEncrypt a kw (loadBytes blocks.val[i]!.val ^^^
          if i = 0 then loadBytes iv.val else loadBytes r.val[i-1]!.val) ⦄ := by
  refine call_cbc (m := .enc) (bs := bytes k) (by decide)
    (aapcs64_call.vpaes (.vpaesCbcEncrypt blocks k iv (small hn) (rounds_mem h.holds.1))) (by decide +kernel) rfl rfl
    ⟨rfl, rfl, rfl, rfl⟩ rfl rfl ⟨_, _, rfl, h.holds⟩ hn fun r hl hr => ⟨hl, fun i hi => ?_⟩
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
  refine call_cbc (m := .dec) (bs := bytes k) (by decide)
    (aapcs64_call.vpaes (.vpaesCbcDecrypt blocks k iv (small hn) (rounds_mem h.holds.1))) (by decide +kernel) rfl rfl
    ⟨rfl, rfl, rfl, rfl⟩ rfl rfl ⟨_, _, rfl, h.holds⟩ hn fun r hl hr => ⟨hl, fun i hi => ?_⟩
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
