module
public import Rind.X86_64.Abi.VaesUpdate
public import Rind.X86_64.VaesCipher
import Rind.PanicFree
import Rind.X86_64.AesGcmAvx2Update
import Rind.X86_64.AesGcmAvx512Update
import Rind.X86_64.SysVProof
@[expose] public section

open Aeneas Aeneas.Std Result VG rind.vale rind.simd
open VG.X86_64 (Reg)

/-!
# rind's VAES update kernels, called from Rust

`VaesUpdateLinked` lists the four calls as the Rust wrappers make them, and
`sysv_x86_64_call.vaesupdate` trusts that Rust makes them so. `avx2_update_spec`
and `avx512_update_spec` prove each pair's result from the instruction-level
theorems `aesgcmavx2asm.update` and `aesgcmavx512asm.update`.

Those need every buffer past the end of the one the kernels cipher, modulo
`2 ^ 64`. No Rust object wraps the address space, and `inout` is a `&mut`
borrow, so that follows from the call.
-/

namespace rind.x86_64
open rind.x86_64.aes

open low.x86_64.aes_gcm_vaes

/-- The `k`th 16 bytes of `bytes`, as a vector load reads them. -/
def blockAt (bytes : List U8) (k : Nat) : BitVec 128 := loadBytes ((bytes.drop (16 * k)).take 16)

theorem byte_blockAt (l : List U8) (k : Nat) {i : Nat} (hi : i < 16) :
    byte (blockAt l k) i = (bvs l)[16 * k + i]! := by
  rw [blockAt, loadBytes, List.map_take, List.map_drop, byte_leBytesToQuad32 _ hi,
    getElem!_take_drop _ _ _ _ hi]

/-- `out` and `xi'` are what the AVX2 kernels leave of a whole number of
blocks: over each block its AES-CTR output from the counter block, each later
block's counter incremented modulo `2 ^ 32`, and the GHASH, under the key `h`,
of the ciphertext blocks from the accumulator's old value `xi`. `counter`, `xi`
and `xi'` are as memory holds them, so their byte-reversed forms are GHASH's
and the counter's arithmetic order. -/
def BlocksUpdated (ENC : Bool) (h : BitVec 128) (alg : Algorithm) (kw : List (BitVec 32)) (counter xi : BitVec 128)
    (bulk : List U8) (xi' : BitVec 128) (out : List U8) : Prop :=
  out.length = bulk.length ∧
  (∀ k < bulk.length / 16, blockAt out k =
    aesEncrypt alg kw (reverseBytesQuad32 (inc32 (reverseBytesQuad32 counter) k)) ^^^ blockAt bulk k) ∧
  toPoly (reverseBytesQuad32 xi') = ghashPoly (toPoly h) (toPoly (reverseBytesQuad32 xi))
    ((List.range (bulk.length / 16)).map fun k =>
      toPoly (reverseBytesQuad32 (blockAt (if ENC then out else bulk) k)))

/-- `BlocksUpdated` for the AVX-512 kernels, which take any length: each byte
XORed with the same keystream, and the last hashed block zero-padded. -/
def BytesUpdated (ENC : Bool) (h : BitVec 128) (alg : Algorithm) (kw : List (BitVec 32)) (counter xi : BitVec 128)
    (bulk : List U8) (xi' : BitVec 128) (out : List U8) : Prop :=
  out.length = bulk.length ∧
  (∀ k < bulk.length, (bvs out)[k]! = (bvs bulk)[k]! ^^^
    byte (aesEncrypt alg kw (reverseBytesQuad32 (inc32 (reverseBytesQuad32 counter) (k / 16)))) (k % 16)) ∧
  toPoly (reverseBytesQuad32 xi') = ghashPoly (toPoly h) (toPoly (reverseBytesQuad32 xi))
    ((List.range ((bulk.length + 15) / 16)).map fun k =>
      toPoly (reverseBytesQuad32 (blockAt (if ENC then out else bulk) k)))

namespace vaesUpdate

/-- A vector load of a block that memory holds. -/
private theorem read_blockAt {m : Mem} {p : Addr} {n : Nat} {l : List U8} (h : memoryBytes m p n = bvs l)
    {k : Nat} (hk : 16 * k + 16 ≤ n) : m.readW (p + BitVec.ofNat 64 (16 * k)) 128 = blockAt l k := by
  have part := abi.range_held h hk
  rw [readW_load, part, blockAt, loadBytes, List.map_take, List.map_drop, bvs]

private theorem read_byte {m : Mem} {p : Addr} {n : Nat} {l : List U8} (h : memoryBytes m p n = bvs l)
    {k : Nat} (hk : k < n) : m (p + BitVec.ofNat 64 k) = (bvs l)[k]! := by
  rw [← h, getElem!_pos _ k (by simpa [memoryBytes] using hk)]
  simp [memoryBytes]

/-- A buffer clear of `buf`'s lies past its end, modulo `2 ^ 64`. -/
private theorem past {buf p : Addr} {len n : Nat} (clear : buf.toNat + len ≤ p.toNat ∨ p.toNat + n ≤ buf.toNat)
    (hn : 0 < n) (hb : buf.toNat + len < 2 ^ 64) (hp : p.toNat + n < 2 ^ 64) :
    ∃ o, p = buf + BitVec.ofNat 64 o ∧ len ≤ o ∧ o + n ≤ 2 ^ 64 := by
  refine ⟨(p - buf).toNat, ?_, ?_, ?_⟩
  · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact (add_sub_cancel ..).symm
  all_goals rw [BitVec.toNat_sub]; omega

private theorem apart_of {a b : Addr} {n m : Nat} (clear : a.toNat + n ≤ b.toNat ∨ b.toNat + m ≤ a.toNat)
    (hn : 0 < n) (hm : 0 < m) (ha : a.toNat + n ≤ 2 ^ 64) (hb : b.toNat + m ≤ 2 ^ 64) : aesgcmavx2asm.Apart a n b m := by
  constructor <;> rw [BitVec.toNat_sub] <;> omega

/-- The two blocks the kernels keep their state in. -/
def stateOf (counter xi : BitVec 128) : State :=
  Std.Array.make 2#usize [storeBytes counter, storeBytes xi]

variable {alg : Algorithm} {kw : List (BitVec 32)} {hk : low.x86_64.aes.HwKey} {inout : Slice U8}
  {counter xi : BitVec 128} {htable : Htable} {s : Rind.X86_64.State}

private theorem state_eq {state : State} (h0 : counter = decodeKeyBlock state.val[0]!)
    (h1 : xi = decodeKeyBlock state.val[1]!) : state = stateOf counter xi := by
  subst h0 h1
  have size : state.val.length = 2 := state.property
  apply Std.Array.ext
  rw [stateOf, Std.Array.make_val, store_decode, store_decode]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hi : i < 2 := by omega
  interval_cases i <;> simp [size]

/-- What either width's theorem needs of a call's entry state `s`. -/
private structure Entered (s : Rind.X86_64.State) (inout : Slice U8) (alg : Algorithm) (kw : List (BitVec 32))
    (counter xi : BitVec 128) (htable : Htable) : Prop where
  rsi : s.vg.gpr .rsi = BitVec.ofNat 64 (4 * nk alg)
  rdx : s.vg.gpr .rdx = BitVec.ofNat 64 inout.val.length
  wr : s.vg.wr = [⟨s.vg.gpr .rsp, 8⟩, ⟨s.vg.gpr .rdi, inout.val.length⟩, ⟨s.vg.gpr .r8, 32⟩]
  key : ⟨s.vg.gpr .rcx, 244⟩ ∈ s.vg.rd
  table : ⟨s.vg.gpr .r9, 256⟩ ∈ s.vg.rd
  rsp : 8 ≤ (s.vg.gpr .rsp).toNat ∧ s.lo.toNat + 8 ≤ (s.vg.gpr .rsp).toNat
  inoutAt : memoryBytes s.vg.mem (s.vg.gpr .rdi) inout.val.length = bvs inout.val
  keyAt : ∀ k ≤ nr alg, s.vg.mem.readW (s.vg.gpr .rcx + BitVec.ofNat 64 (16 * k)) 128 = (keyToRoundKeys alg kw)[k]!
  counterAt : s.vg.mem.readW (s.vg.gpr .r8) 128 = counter
  xiAt : s.vg.mem.readW (s.vg.gpr .r8 + 16) 128 = xi
  tableAt : ∀ i (hi : i < 16), s.vg.mem.readW (s.vg.gpr .r9 + BitVec.ofNat 64 (16 * i)) 128 =
    decodeKeyBlock (htable.val[i]'(by rw [htable.property]; exact hi))
  /-- Each buffer ends below `2 ^ 64`, clear of the saved register and of `inout`. -/
  inoutClear : (s.vg.gpr .rdi).toNat + inout.val.length < 2 ^ 64 ∧
    ((s.vg.gpr .rdi).toNat + inout.val.length ≤ (s.vg.gpr .rsp).toNat - 8 ∨
      (s.vg.gpr .rsp).toNat ≤ (s.vg.gpr .rdi).toNat)
  clear : ∀ r : Reg × Nat, r ∈ [(.rcx, 244), (.r9, 256), (.r8, 32)] → (s.vg.gpr r.1).toNat + r.2 < 2 ^ 64 ∧
    ((s.vg.gpr r.1).toNat + r.2 ≤ (s.vg.gpr .rsp).toNat - 8 ∨ (s.vg.gpr .rsp).toNat ≤ (s.vg.gpr r.1).toNat) ∧
    ((s.vg.gpr .rdi).toNat + inout.val.length ≤ (s.vg.gpr r.1).toNat ∨
      (s.vg.gpr r.1).toNat + r.2 ≤ (s.vg.gpr .rdi).toNat)

private theorem key_facts (hkey : HwKeyIs alg kw hk) : hwKeyLen hk = 4 * nk alg ∧ vgCtrRounds hk = nr alg ∧
    hwRoundKeys hk = keyToRoundKeys alg kw ∧ (hwRoundKeys hk).length = nr alg + 1 := by
  cases hk <;> obtain ⟨rfl, h⟩ := hkey <;> exact ⟨rfl, rfl, h, by simp [hwRoundKeys, nr]⟩

/-- Every update call describes its buffers alike. -/
abbrev Described (d : sysv.CallDesc (Slice U8 × State)) (inout : Slice U8) (hk : low.x86_64.aes.HwKey)
    (state : State) (htable : Htable) : Prop :=
  d.args = [(.rdi, .refMut (abi.bytes inout)), (.rsi, .imm (BitVec.ofNat 64 (hwKeyLen hk))),
    (.rdx, .imm (BitVec.ofNat 64 inout.length)), (.rcx, .ref (hwKeyBytes hk) 16),
    (.r8, .refMut (abi.bytes state)), (.r9, .ref (abi.bytes htable) 64)] ∧
  d.stack = 8 ∧ d.ret = true ∧ d.limit = some (2 ^ 64) ∧ d.clobbers = sysv.volatile ∧
  d.low = true ∧ d.high = true ∧ d.masks = true

private theorem entered {d : sysv.CallDesc (Slice U8 × State)}
    (desc : Described d inout hk (stateOf counter xi) htable) (hkey : HwKeyIs alg kw hk)
    (pos : 0 < inout.val.length) (e : sysv.Entry d s) : Entered s inout alg kw counter xi htable := by
  obtain ⟨hargs, hstack, hret, hlimit, -⟩ := desc
  obtain ⟨klen, rounds, keys, count⟩ := key_facts hkey
  have size_inout : (abi.bytes inout).length = inout.val.length := by simp
  have size_key : (hwKeyBytes hk).length = 244 := by simp
  have size_state : (abi.bytes (stateOf counter xi)).length = 32 := by simp
  have size_table : (abi.bytes htable).length = 256 := by simp
  have muts : abi.refMuts d.args s.vg.gpr = [⟨s.vg.gpr .rdi, inout.val.length⟩, ⟨s.vg.gpr .r8, 32⟩] := by
    rw [hargs]; simp only [abi.refMuts, List.filterMap_cons, List.filterMap_nil, size_inout, size_state]
  have key := e.ref (r := .rcx) (b := hwKeyBytes hk) (align := 16) (by rw [hargs]; simp)
  have table := e.ref (r := .r9) (b := abi.bytes htable) (align := 64) (by rw [hargs]; simp)
  have inoutHeld := (e.args (.rdi, .refMut (abi.bytes inout)) (by rw [hargs]; simp)).1
  have stateHeld := (e.args (.r8, .refMut (abi.bytes (stateOf counter xi))) (by rw [hargs]; simp)).1
  rw [size_key] at key
  rw [size_table] at table
  dsimp only at inoutHeld stateHeld
  rw [size_inout] at inoutHeld
  rw [size_state] at stateHeld
  have off := e.off hlimit (by omega)
  have room := e.stack
  rw [hstack] at off room
  have hwr : s.vg.wr = _ := e.wr
  rw [hret, ite_eq_left rfl, muts] at hwr
  have block (i : Nat) (hi : i < 2) : s.vg.mem.readW (s.vg.gpr .r8 + BitVec.ofNat 64 (16 * i)) 128 =
      decodeKeyBlock (stateOf counter xi).val[i]! :=
    readW_block_eq (abi.part_held (k := 16) (fun x => by simp) stateHeld (by simpa [stateOf] using hi))
  refine
    { rsi := klen ▸ e.args (.rsi, .imm (BitVec.ofNat 64 (hwKeyLen hk))) (by rw [hargs]; simp)
      rdx := e.args (.rdx, .imm (BitVec.ofNat 64 inout.length)) (by rw [hargs]; simp)
      wr := hwr
      key := key.2.2
      table := table.2.2
      rsp := ⟨by omega, room⟩
      inoutAt := inoutHeld.trans (abi.flatMap_u8 _)
      keyAt := fun k hk' => ?_
      counterAt := by simpa [stateOf, decode_store] using block 0 (by decide)
      xiAt := (block 1 (by decide)).trans (by simp [stateOf, decode_store])
      tableAt := fun i hi => ?_
      inoutClear := off ⟨s.vg.gpr .rdi, inout.val.length⟩ (List.mem_append_right _ (by rw [muts]; simp)) pos
      clear := fun r hr => ?_ }
  · have held : memoryBytes s.vg.mem (s.vg.gpr .rcx) (16 * (nr alg + 1)) =
        (keyToRoundKeys alg kw).flatMap leQuad32ToBytes := by
      have := abi.range_held (o := 0) (k := 16 * (nr alg + 1)) key.1 (by cases alg <;> decide)
      rw [BitVec.add_zero, List.drop_zero, ← rounds, hwKeyBytes_schedule, keys, rounds] at this
      exact this
    have part := abi.part_held (k := 16) (fun q => by simp [leQuad32ToBytes]) held
      (by rw [← keys, count]; omega : k < (keyToRoundKeys alg kw).length)
    rw [readW_load, part, leBytesToQuad32_leQuad32ToBytes]
  · rw [readW_block_eq (abi.part_held (k := 16) (fun x => by simp) table.1 (by rw [htable.property]; exact hi)),
      getElem!_pos]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    have data : ⟨s.vg.gpr .rdi, inout.val.length⟩ ∈ abi.refMuts d.args s.vg.gpr := by rw [muts]; simp
    have state : ⟨s.vg.gpr .r8, 32⟩ ∈ abi.refMuts d.args s.vg.gpr := by rw [muts]; simp
    have shared (r : Region) (hr : r ∈ s.vg.rd) (n : 0 < r.len) :=
      And.intro (off r (List.mem_append_left _ hr) n) (e.sep hr data n pos)
    rcases hr with rfl | rfl | rfl
    · have := shared _ key.2.2 (Nat.succ_pos 243)
      exact ⟨this.1.1, this.1.2, this.2⟩
    · have := shared _ table.2.2 (Nat.succ_pos 255)
      exact ⟨this.1.1, this.1.2, this.2⟩
    · have o := off _ (List.mem_append_right _ state) (Nat.succ_pos 31)
      have owned := (List.pairwise_cons.mp e.owned).2
      rw [muts] at owned
      exact ⟨o.1, o.2, sysv.apart ((List.pairwise_cons.mp owned).1 _ (List.mem_singleton_self _)) pos (Nat.succ_pos 31)⟩

/-- Every offset, separation and permission that both widths' theorems name. -/
private theorem Entered.layout (E : Entered s inout alg kw counter xi htable) :
    (s.lo.toNat ≤ (s.vg.gpr .rsp - 8).toNat ∧
      InRegions s.vg.wr (s.vg.gpr .rdi) inout.val.length ∧
      InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .r8) 16 ∧ InRegions s.vg.wr (s.vg.gpr .r8 + 16) 16) ∧
    (∀ k ≤ nr alg, InRegions (s.vg.rd ++ s.vg.wr) (aesgcmavx2asm.roundAddr (s.vg.gpr .rcx) k) 16 ∧
      (∃ o, aesgcmavx2asm.roundAddr (s.vg.gpr .rcx) k = s.vg.gpr .rdi + BitVec.ofNat 64 o ∧
        inout.val.length ≤ o ∧ o + 16 ≤ 2 ^ 64) ∧
      aesgcmavx2asm.Apart (s.vg.gpr .rsp - 8) 8 (aesgcmavx2asm.roundAddr (s.vg.gpr .rcx) k) 16) ∧
    (∀ n, 0 < n → n ≤ 256 → InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .r9) n ∧
      (∃ o, s.vg.gpr .r9 = s.vg.gpr .rdi + BitVec.ofNat 64 o ∧ inout.val.length ≤ o ∧ o + n ≤ 2 ^ 64) ∧
      aesgcmavx2asm.Apart (s.vg.gpr .rsp - 8) 8 (s.vg.gpr .r9) n) ∧
    (∃ o, s.vg.gpr .r8 + 16 = s.vg.gpr .rdi + BitVec.ofNat 64 o ∧ inout.val.length ≤ o ∧ o + 16 ≤ 2 ^ 64) ∧
    (∃ o, s.vg.gpr .rsp - 8 = s.vg.gpr .rdi + BitVec.ofNat 64 o ∧ inout.val.length ≤ o ∧ o + 8 ≤ 2 ^ 64) ∧
    aesgcmavx2asm.Apart (s.vg.gpr .rsp - 8) 8 (s.vg.gpr .r8) 32 := by
  have slot : (s.vg.gpr .rsp - 8).toNat = (s.vg.gpr .rsp).toNat - 8 := by
    have := E.rsp.1
    rw [BitVec.toNat_sub_of_le (by exact this)]; rfl
  have sp := (s.vg.gpr .rsp).isLt
  obtain ⟨ib, is⟩ := E.inoutClear
  have rsp := E.rsp
  have kc := E.clear (.rcx, 244) (by simp)
  have tc := E.clear (.r9, 256) (by simp)
  have sc := E.clear (.r8, 32) (by simp)
  dsimp only at kc tc sc
  have within (r : Region) (n : Nat) (h : n ≤ r.len) : r.Contains r.base n := by simpa [Region.Contains] using h
  have xi : (s.vg.gpr .r8 + 16).toNat = (s.vg.gpr .r8).toNat + 16 := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by change _ + 16 < _; omega)
  refine ⟨⟨by omega, ⟨_, by rw [E.wr]; simp, within ⟨_, _⟩ _ le_rfl⟩,
    ⟨⟨s.vg.gpr .r8, 32⟩, by rw [E.wr]; simp, within ⟨_, _⟩ _ (show 16 ≤ 32 by decide)⟩,
    ⟨⟨s.vg.gpr .r8, 32⟩, by rw [E.wr]; simp, by simp [Region.Contains]⟩⟩, fun k hk => ?_, fun n hn hn' => ?_,
    past (by omega) (by omega) ib (by omega), past (by omega) (by omega) ib (by omega), apart_of (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  · have small : 16 * k + 16 ≤ 244 := by
      have : nr alg ≤ 14 := by cases alg <;> decide
      omega
    have at_ : (aesgcmavx2asm.roundAddr (s.vg.gpr .rcx) k).toNat = (s.vg.gpr .rcx).toNat + 16 * k := by
      rw [aesgcmavx2asm.roundAddr, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine ⟨⟨_, List.mem_append_left _ E.key, ?_⟩, past (by omega) (by omega) ib (by omega),
      apart_of (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    simp only [Region.Contains, aesgcmavx2asm.roundAddr, add_sub_cancel_left, BitVec.toNat_ofNat]
    omega
  · exact ⟨⟨_, List.mem_append_left _ E.table, within ⟨_, _⟩ _ hn'⟩, past (by omega) (by omega) ib (by omega),
      apart_of (by omega) (by omega) (by omega) (by omega) (by omega)⟩

private theorem avx2_call {h : BitVec 128} (E : Entered s inout alg kw counter xi (htableOf (avx2Block h)))
    (whole : inout.val.length % 16 = 0) :
    aesgcmavx2asm.Call s (s.vg.gpr .rdi) inout.val.length alg kw h 8
      [⟨s.vg.gpr .rdi, inout.val.length⟩, ⟨s.vg.gpr .r8, 32⟩] := by
  obtain ⟨⟨lo, region, ctrRegion, xiRegion⟩, key, table, xiOff, slotOff, slotCtr⟩ := E.layout
  have table := table 192 (by decide) (by decide)
  have read (i : Nat) (hi : i < 16) := (E.tableAt i hi).trans (table_block (avx2Block h) ⟨i, hi⟩)
  exact
    { len_lt := by have := E.inoutClear.1; omega
      whole, rdi := rfl, rsi := E.rsi, rdx := E.rdx, stack := E.wr, sp := E.rsp.1, lo, region
      keyRegion := fun k hk => (key k hk).1
      keyAt := E.keyAt
      ctrRegion, xiRegion, table := table.1
      powers := fun j hj => (read j (by omega)).trans (by rw [avx2Block, ite_eq_left (show j < 8 from hj)])
      kara := fun k hk => by
        have := read (8 + k) (by omega)
        rw [avx2Block, ite_eq_right (show ¬ 8 + k < 8 by omega), ite_eq_left (show 8 + k < 12 by omega)] at this
        rw [show 128 + 16 * k = 16 * (8 + k) by omega, this]
        simp only [Nat.add_sub_cancel_left]
      keyOff := fun k _ hk => (key k hk.le).2.1
      tableOff := table.2.1
      xiOff, slotOff
      slotKey := fun k hk => (key k hk).2.2
      slotTable := table.2.2
      slotCtr }

private theorem avx512_call {h : BitVec 128} (E : Entered s inout alg kw counter xi (htableOf (avx512Block h))) :
    aesgcmavx512asm.Call s (s.vg.gpr .rdi) inout.val.length alg kw h 8
      [⟨s.vg.gpr .rdi, inout.val.length⟩, ⟨s.vg.gpr .r8, 32⟩] := by
  obtain ⟨⟨lo, region, ctrRegion, xiRegion⟩, key, table, xiOff, slotOff, slotCtr⟩ := E.layout
  have table := table 256 (by decide) (by decide)
  exact
    { rdi := rfl, rsi := E.rsi, rdx := E.rdx, stack := E.wr, sp := E.rsp.1, lo, region
      keyRegion := fun k hk => (key k hk).1
      keyAt := E.keyAt
      ctrRegion, xiRegion, table := table.1
      powers := fun b hb => (E.tableAt b hb).trans (table_block (avx512Block h) ⟨b, hb⟩)
      keyOff := fun k _ hk => (key k hk.le).2.1
      tableOff := table.2.1
      xiOff, slotOff
      slotKey := fun k hk => (key k hk).2.2
      slotTable := table.2.2
      slotCtr }

/-- What the kernels' frame leaves: the state Rust relies on, and results it reads back. -/
private theorem left {d : sysv.CallDesc (Slice U8 × State)}
    (desc : Described d inout hk (stateOf counter xi) htable) (E : Entered s inout alg kw counter xi htable)
    {u : Rind.X86_64.State}
    (gpr : ∀ r, r ∉ [Reg.rdi, .rsi, .rdx, .r8, .rax, .r10, .r11] → u.vg.gpr r = s.vg.gpr r)
    (mxcsr : u.vg.mxcsr = s.vg.mxcsr)
    (mem : VG.Frame [⟨s.vg.gpr .rdi, inout.val.length⟩, ⟨s.vg.gpr .r8 + 16, 16⟩, ⟨s.vg.gpr .rsp - 8, 8⟩]
      s.vg.mem u.vg.mem) :
    sysv.Frame d s u ∧ ∀ r : Slice U8 × State, d.Returned s.vg.gpr u.vg.mem r →
      r.1.val.length = inout.val.length ∧
      memoryBytes u.vg.mem (s.vg.gpr .rdi) inout.val.length = bvs r.1.val ∧
      r.2 = stateOf counter (u.vg.mem.readW (s.vg.gpr .r8 + 16) 128) := by
  obtain ⟨hargs, hstack, hret, hlimit, hclob, hvec⟩ := desc
  have size_inout : (abi.bytes inout).length = inout.val.length := by simp
  have size_state : (abi.bytes (stateOf counter xi)).length = 32 := by simp
  have muts : abi.refMuts d.args s.vg.gpr = [⟨s.vg.gpr .rdi, inout.val.length⟩, ⟨s.vg.gpr .r8, 32⟩] := by
    rw [hargs]; simp only [abi.refMuts, List.filterMap_cons, List.filterMap_nil, size_inout, size_state]
  have sc := E.clear (.r8, 32) (by simp)
  dsimp only at sc
  have rsp := E.rsp.1
  constructor
  · refine sysv.Frame.of hclob hvec gpr mxcsr fun y hy => mem y fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hy _ (List.mem_cons_of_mem _ (by rw [muts]; simp))
    · have := hy ⟨s.vg.gpr .r8, 32⟩ (List.mem_cons_of_mem _ (by rw [muts]; simp))
      simp only [Region.Contains] at this ⊢
      bv_omega
    · have := hy _ List.mem_cons_self
      rw [hstack] at this
      exact this
  · intro r hr
    rw [abi.Operands.Returned, muts] at hr
    obtain ⟨data, state⟩ := abi.contents_pair hr (.inr (by simp))
    have state := abi.contents_one state
    have len : r.1.val.length = inout.val.length := by
      simpa [abi.memoryBytes_length] using congrArg List.length data
    refine ⟨len, data.symm.trans (abi.flatMap_u8 _), ?_⟩
    have block (i : Nat) (hi : i < 2) : u.vg.mem.readW (s.vg.gpr .r8 + BitVec.ofNat 64 (16 * i)) 128 =
        decodeKeyBlock r.2.val[i]! :=
      readW_block_eq (abi.part_held (k := 16) (fun x => by simp) state.symm (by simpa using hi))
    have kept : u.vg.mem.readW (s.vg.gpr .r8) 128 = counter := by
      rw [← E.counterAt]
      unfold Mem.readW
      refine congrArg (BitVec.setWidth 128) (asm.read_congr _ _ (s.vg.gpr .r8) (128 / 8) fun i hi => mem _ fun r hr => ?_)
      have slot : (s.vg.gpr .rsp - 8).toNat = (s.vg.gpr .rsp).toNat - 8 := by
        rw [BitVec.toNat_sub_of_le (by exact rsp)]; rfl
      have sp := (s.vg.gpr .rsp).isLt
      have place : (s.vg.gpr .r8 + BitVec.ofNat 64 i).toNat = (s.vg.gpr .r8).toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have next : (s.vg.gpr .r8 + 16).toNat = (s.vg.gpr .r8).toNat + 16 := by
        rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by change _ + 16 < _; omega)
      have ib := E.inoutClear.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> simp only [Region.Contains, BitVec.toNat_sub, place, next, slot] <;> omega
    have b0 := block 0 (by decide)
    have b1 := block 1 (by decide)
    rw [Nat.mul_zero, BitVec.add_zero, kept] at b0
    exact state_eq b0 b1

/-- `VaesKernel::cipher` reads both blocks of the state back. -/
private theorem updated_eq {call : Result (Slice U8 × State)} {r : Slice U8 × State} {xi' : BitVec 128}
    (run : call = ok r) (state : r.2 = stateOf counter xi') :
    (do
      let (out, state) ← call
      ok (loadBytes state.val[0]!.val, loadBytes state.val[1]!.val, out.val)) = ok (counter, xi', r.1.val) := by
  obtain ⟨out, back⟩ := r
  subst run state
  simp [stateOf, load_store]

end vaesUpdate

open vaesUpdate

private theorem avx2_result (ENC : Bool) (h : BitVec 128) (hk : low.x86_64.aes.HwKey) (alg : Algorithm)
    (kw : List (BitVec 32)) (hkey : HwKeyIs alg kw hk) (counter xi : BitVec 128) (inout : Slice U8)
    (pos : 0 < inout.val.length) (whole : inout.val.length % 16 = 0)
    {d : sysv.CallDesc (Slice U8 × State)} (desc : Described d inout hk (stateOf counter xi) (htableOf (avx2Block h)))
    (s : Rind.X86_64.State) (e : sysv.Entry d s) :
    ∃ t u, Exec Rind.X86_64.isa (if ENC then Rind.X86_64.AesGcmAvx2.encUpdate else Rind.X86_64.AesGcmAvx2.decUpdate) s t u ∧
      sysv.Frame d s u ∧ ∀ r : Slice U8 × State, d.Returned s.vg.gpr u.vg.mem r →
        ∃ xi', r.2 = stateOf counter xi' ∧ BlocksUpdated ENC h alg kw counter xi inout.val xi' r.1.val := by
  have E := entered desc hkey pos e
  obtain ⟨t, u, exec, post⟩ := aesgcmavx2asm.update ENC s _ _ alg kw h 8 _ (avx2_call E whole)
  obtain ⟨frame, back⟩ := left desc E post.gpr post.mxcsr post.frame
  refine ⟨t, u, exec, frame, fun r hr => ?_⟩
  obtain ⟨len, held, state⟩ := back r hr
  have icb : aesgcmavx2asm.ctrOf s = reverseBytesQuad32 counter := by rw [aesgcmavx2asm.ctrOf, E.counterAt]
  have input (k : Nat) (hk : k < inout.val.length / 16) :
      aesgcmavx2asm.inBlock s.vg.mem (s.vg.gpr .rdi) k = blockAt inout.val k := by
    rw [aesgcmavx2asm.inBlock_eq, read_blockAt E.inoutAt (by omega)]
  have output (k : Nat) (hk : k < inout.val.length / 16) :
      blockAt r.1.val k = aesgcmavx2asm.outBlock alg kw (reverseBytesQuad32 counter) s.vg.mem (s.vg.gpr .rdi) k := by
    rw [← read_blockAt held (by omega), ← icb]
    exact post.blocks k hk
  refine ⟨_, state, len, fun k hk => ?_, ?_⟩
  · rw [output k hk, aesgcmavx2asm.outBlock, input k hk]
  · rw [post.acc, E.xiAt, icb]
    refine congrArg (ghashPoly _ _) (List.map_congr_left fun k hk => ?_)
    have hk := List.mem_range.mp hk
    cases ENC <;> simp only [aesgcmavx2asm.hashBlock, Bool.false_eq_true, ↓reduceIte, input k hk, output k hk]

private theorem avx512_result (ENC : Bool) (h : BitVec 128) (hk : low.x86_64.aes.HwKey) (alg : Algorithm)
    (kw : List (BitVec 32)) (hkey : HwKeyIs alg kw hk) (counter xi : BitVec 128) (inout : Slice U8)
    (pos : 0 < inout.val.length)
    {d : sysv.CallDesc (Slice U8 × State)} (desc : Described d inout hk (stateOf counter xi) (htableOf (avx512Block h)))
    (s : Rind.X86_64.State) (e : sysv.Entry d s) :
    ∃ t u, Exec Rind.X86_64.isa (if ENC then Rind.X86_64.AesGcmAvx512.encUpdate else Rind.X86_64.AesGcmAvx512.decUpdate) s t u ∧
      sysv.Frame d s u ∧ ∀ r : Slice U8 × State, d.Returned s.vg.gpr u.vg.mem r →
        ∃ xi', r.2 = stateOf counter xi' ∧ BytesUpdated ENC h alg kw counter xi inout.val xi' r.1.val := by
  have E := entered desc hkey pos e
  have C := avx512_call E
  have fits := C.len_lt
  obtain ⟨t, u, exec, post⟩ := aesgcmavx512asm.update ENC s _ _ alg kw h 8 _ C
  obtain ⟨frame, back⟩ := left desc E post.gpr post.mxcsr post.frame
  refine ⟨t, u, exec, frame, fun r hr => ?_⟩
  obtain ⟨len, held, state⟩ := back r hr
  have icb : aesgcmavx2asm.ctrOf s = reverseBytesQuad32 counter := by rw [aesgcmavx2asm.ctrOf, E.counterAt]
  have bytes (k : Nat) (hk : k < inout.val.length) : (bvs r.1.val)[k]! = (bvs inout.val)[k]! ^^^
      byte (aesEncrypt alg kw (reverseBytesQuad32 (inc32 (reverseBytesQuad32 counter) (k / 16)))) (k % 16) := by
    rw [← read_byte held hk, ← read_byte E.inoutAt hk, ← icb]
    exact post.bytes k hk
  refine ⟨_, state, len, bytes, ?_⟩
  rw [post.acc, E.xiAt, icb]
  refine congrArg (ghashPoly _ _) (List.map_congr_left fun k hk => ?_)
  have hk := List.mem_range.mp hk
  refine congrArg (toPoly <| reverseBytesQuad32 ·) (eq_of_byte_eq fun i hi => ?_)
  rw [aesgcmavx512asm.byte_padBlock _ _ _ _ _ hi (by omega), byte_blockAt _ _ hi]
  have size (l : List U8) (hl : l.length = inout.val.length) (past : ¬ 16 * k + i < inout.val.length) :
      (bvs l)[16 * k + i]! = 0 := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by simp [bvs]; omega)]; rfl
  split
  · rename_i hx
    cases ENC
    · exact read_byte E.inoutAt hx
    · have place : (s.vg.gpr .rdi + BitVec.ofNat 64 (16 * k + i) - s.vg.gpr .rdi).toNat = 16 * k + i :=
        VG.Mem.sub_ofNat_toNat _ (by omega)
      simp only [aesgcmavx512asm.ctMem, ↓reduceIte, aesgcmavx512asm.cipherMem, place, ite_eq_left hx, Nat.zero_add]
      rw [read_byte E.inoutAt hx, bytes _ hx]
  · rename_i hx
    cases ENC
    · exact (size _ rfl hx).symm
    · exact (size _ len hx).symm

/-- `VaesKernel::update` with an AVX2 table made from the hash key `h`. -/
theorem avx2_update_spec (ENC : Bool) (h : U128) (t : low.x86_64.cpu.HaveVaesAvx2ForAesGcm)
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32)) (hkey : HwKeyIs alg kw hk)
    (counter xi : BitVec 128) (bulk : List U8) (some : bulk ≠ []) (h16 : bulk.length % 16 = 0)
    (hbig : bulk.length < 2 ^ 63) (fits : bulk.length ≤ Usize.max) :
    ∃ xi' out, VaesKernel.update ENC (initialized h (.Avx2 t)) hk counter xi bulk = ok (counter, xi', out) ∧
      BlocksUpdated ENC h.bv alg kw counter xi bulk xi' out := by
  let inout : Slice U8 := .from bulk fits
  have same : inout.val = bulk := Slice.from_val bulk fits
  have result {d} := avx2_result (d := d) ENC h.bv hk alg kw hkey counter xi inout
    (by rw [same]; exact List.length_pos_iff.mpr some) (by rw [same]; exact h16)
  have small : inout.length < 2 ^ 63 := by change inout.val.length < _; rwa [same]
  rw [same] at result
  suffices spec : (if ENC then update_enc_avx2 else update_dec_avx2) inout hk (stateOf counter xi)
      (htableOf (avx2Block h.bv)) ⦃ r =>
        ∃ xi', r.2 = stateOf counter xi' ∧ BlocksUpdated ENC h.bv alg kw counter xi bulk xi' r.1.val ⦄ by
    obtain ⟨r, run, xi', state, post⟩ := spec_eq_ok spec
    refine ⟨xi', r.1.val, ?_, post⟩
    cases ENC <;> simp only [Bool.false_eq_true, ↓reduceIte] at run <;>
      simp only [VaesKernel.update, initialized, fits, ↓reduceDIte] <;>
      exact updated_eq run state
  cases ENC
  · exact sysv_x86_64_call.vaesupdate (.vaesUpdateDecAvx2 inout hk _ _ small) _ fun s e =>
      result ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ s e
  · exact sysv_x86_64_call.vaesupdate (.vaesUpdateEncAvx2 inout hk _ _ small) _ fun s e =>
      result ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ s e

/-- `VaesKernel::update` with an AVX-512 table made from the hash key `h`. -/
theorem avx512_update_spec (ENC : Bool) (h : U128) (t : low.x86_64.cpu.HaveAvx512ForAesGcm)
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32)) (hkey : HwKeyIs alg kw hk)
    (counter xi : BitVec 128) (bulk : List U8) (some : bulk ≠ []) (hbig : bulk.length < 2 ^ 63)
    (fits : bulk.length ≤ Usize.max) :
    ∃ xi' out, VaesKernel.update ENC (initialized h (.Avx512 t)) hk counter xi bulk = ok (counter, xi', out) ∧
      BytesUpdated ENC h.bv alg kw counter xi bulk xi' out := by
  let inout : Slice U8 := .from bulk fits
  have same : inout.val = bulk := Slice.from_val bulk fits
  have result {d} := avx512_result (d := d) ENC h.bv hk alg kw hkey counter xi inout
    (by rw [same]; exact List.length_pos_iff.mpr some)
  have small : inout.length < 2 ^ 63 := by change inout.val.length < _; rwa [same]
  rw [same] at result
  suffices spec : (if ENC then update_enc_avx512 else update_dec_avx512) inout hk (stateOf counter xi)
      (htableOf (avx512Block h.bv)) ⦃ r =>
        ∃ xi', r.2 = stateOf counter xi' ∧ BytesUpdated ENC h.bv alg kw counter xi bulk xi' r.1.val ⦄ by
    obtain ⟨r, run, xi', state, post⟩ := spec_eq_ok spec
    refine ⟨xi', r.1.val, ?_, post⟩
    cases ENC <;> simp only [Bool.false_eq_true, ↓reduceIte] at run <;>
      simp only [VaesKernel.update, initialized, fits, ↓reduceDIte] <;>
      exact updated_eq run state
  cases ENC
  · exact sysv_x86_64_call.vaesupdate (.vaesUpdateDecAvx512 inout hk _ _ small) _ fun s e =>
      result ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ s e
  · exact sysv_x86_64_call.vaesupdate (.vaesUpdateEncAvx512 inout hk _ _ small) _ fun s e =>
      result ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ s e

end rind.x86_64
