module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
import Rind.AesKw
public import Rind.Loop
public import Rind.X86_64.Aes.Funs
public import Rind.X86_64.AesCtr
public import Rind.X86_64.AesModesBlocks
public import Rind.X86_64.AesNiBridge
public import Rind.X86_64.PartialBlock
@[expose] public section

/-!
# AES-NI's counter mode as Rust calls it

The generic call rule turns `AesCtr`'s proofs of `xor_ctr3`, `xor_ctr5` and `xor_ctr8` into
what Rust reads: each block of data XORed with FIPS 197's cipher of a counter
block. `xor_first` runs the first or second from any counter block, and
`apply_by8` runs the last on the 128-byte chunks and then on the rest padded with zeros, which
together are Vale's GCTR.
-/

open Aeneas Aeneas.Std Result rind.vale rind.simd

namespace rind.x86_64.aesCtr
open rind.x86_64.aes

section call
open VG rind.abi rind.x86_64.sysv
open rind.modes (getElem!_bvs)
open rind.x86_64.hashBlocks (row)
open rind.x86_64.aesNi (Rounds)

/-! ## Blocks of bytes -/

/-- Block `i` of some bytes. -/
def block (bs : List (BitVec 8)) (i : Nat) : BitVec 128 := leBytesToQuad32 ((bs.drop (16 * i)).take 16)

theorem byte_block (bs : List (BitVec 8)) (i : Nat) {j : Nat} (hj : j < 16) :
    byte (block bs i) j = bs[16 * i + j]! := by
  rw [block, byte_leBytesToQuad32 _ hj]
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_drop, hj]

/-- Memory that holds some bytes holds each block of them. -/
theorem row_block {m : Mem} {a : Addr} {n i : Nat} {bs : List (BitVec 8)} (h : memoryBytes m a (16 * n) = bs)
    (hi : i < n) : row m a i = block bs i := by
  have part : ((memoryBytes m a (16 * n)).drop (16 * i)).take 16 =
      memoryBytes m (a + BitVec.ofNat 64 (16 * i)) 16 := by
    apply List.ext_getElem
    · simp [memoryBytes]; omega
    · intro j h1 h2
      simp only [memoryBytes, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop,
        BitVec.add_assoc, ← BitVec.ofNat_add]
  have value : (row m a i).toLEBytes = memoryBytes m (a + BitVec.ofNat 64 (16 * i)) 16 := by
    rw [← read_bytes, hashBlocks.row, Mem.readW]
    exact congrArg BitVec.toLEBytes (BitVec.setWidth_eq _)
  rw [block, ← h, part, ← value, toLEBytes_eq, leBytesToQuad32_leQuad32ToBytes]

/-- Block `i` of an array of blocks. -/
theorem block_flat (xs : List (Std.Array U8 16#usize)) {i : Nat} (hi : i < xs.length) :
    block (xs.flatMap bytes) i = loadBytes xs[i]!.val := by
  rw [block, piece (fun x => by simp) xs i hi, bytes_block, toLEBytes_eq, leBytesToQuad32_leQuad32ToBytes]
  rfl

/-! ## The calls -/

/-- What both blocks pass, for data that holds `n` blocks. -/
def ctrDesc {α : Type} [Layout α] [Fixed α] {n : Nat} (size : Fixed.size α = 16 * n) (small : n ≤ 8)
    (data : α) (y : Std.Array U8 16#usize) (keys : Slice (Std.Array U8 16#usize))
    (hk : 16 * keys.length < 2 ^ 63) : CallDesc α where
  args := [(.rdi, .refMut (bytes data)), (.rax, .imm ((BitVec.fromLEBytes (bytes y)).setWidth 64)),
    (.rdx, .imm ((BitVec.fromLEBytes (bytes y) >>> 64).setWidth 64)), (.rsi, .ref (bytes keys)),
    (.rcx, .imm (BitVec.ofNat 64 keys.length))]
  clobbers := [.r8, .rcx, .rsi]
  low := true
  fits := by simp [Arg.room, size]; scalar_tac
  onto := fun _ _ => Fixed.onto _ (by simp [contents, refMuts, memoryBytes])

/-- The cipher reads round keys 0 to `r` alone. -/
theorem cipher_congr {r : Nat} {k k' : Nat → BitVec 128} (h : ∀ i ≤ r, k i = k' i) (v : BitVec 128) :
    cipher r k v = cipher r k' v := by
  have same : ∀ x j, j ≤ r → aesNi.rounds evalRound k x j = aesNi.rounds evalRound k' x j := by
    intro x j hj
    induction j with
    | zero => rfl
    | succ j ih => rw [aesNi.rounds, aesNi.rounds, ih (by omega), h _ hj]
  rw [cipher, cipher, aesNi.cipher, aesNi.cipher, same _ _ (by omega), h 0 (by omega), h r (Nat.le_refl r)]

theorem ctr_call {α : Type} [Layout α] [Fixed α] {n r : Nat} (hn : n = 3 ∨ n = 5 ∨ n = 8) (hr : Rounds r)
    (size : Fixed.size α = 16 * n) (small : n ≤ 8) {data : α} {y : Std.Array U8 16#usize}
    {keys : Slice (Std.Array U8 16#usize)} (hk : 16 * keys.length < 2 ^ 63) (len : keys.val.length = r + 1)
    {rust : Result α}
    (sound : Sound (CallDesc.call rust (Rind.X86_64.AesCtr.prog n) (ctrDesc size small data y keys hk))) :
    rust ⦃ x => ∀ i < n, block (bytes x) i = block (bytes data) i ^^^
      cipher r (fun j => (keys.val.map decodeKeyBlock)[j]!) (counter (loadBytes y.val) i) ⦄ := by
  refine sound _ fun s e => ?_
  obtain ⟨rd, wr⟩ := Entry.plain e ⟨rfl, rfl, rfl⟩
  have regs := e.args
  simp only [ctrDesc, List.forall_mem_cons, Arg.At] at regs
  obtain ⟨⟨start, -⟩, lo, top, ⟨held, -⟩, count, -⟩ := regs
  have pre : Pre n r s := by
    refine ⟨?_, ?_, count.trans (congrArg (BitVec.ofNat 64) len)⟩
    · rw [rd]
      simp only [ctrDesc, refs, List.filterMap_cons, List.filterMap_nil, slice_length, size_array, size_u8, len]; rfl
    · rw [wr]
      simp only [ctrDesc, refMuts, List.filterMap_cons, List.filterMap_nil, bytes_length, size]; rfl
  obtain ⟨t, u, run, post⟩ := (ctr_correct hn hr).1 s pre
  have key (j : Nat) (hj : j ≤ r) : row s.vg.mem (s.vg.gpr .rsi) j = (keys.val.map decodeKeyBlock)[j]! := by
    rw [getElem!_pos _ j (by simp only [List.length_map, len]; omega), List.getElem_map]
    exact row_of held (by rw [len]; omega)
  refine ⟨t, u, run, ⟨fun g hg => post.gpr g fun m => hg (by simp [ctrDesc] at m ⊢; tauto), nofun,
    fun _ => ?_, fun _ => ?_, ?_, ?_⟩, fun x hx i hi => ?_⟩
  · exact congrArg (fun r => (r.1, r.2.1)) post.rest
  · exact congrArg (·.2.2.2) post.rest
  · exact congrArg (·.2.2.1) post.rest
  · intro a ha
    exact post.mem a fun w hw => ha w (by
      simp only [List.mem_singleton] at hw
      subst hw
      simp [ctrDesc, Operands.owned, refMuts, size])
  · change bytes x = memoryBytes u.vg.mem (s.vg.gpr .rdi) _ ++ [] at hx
    rw [List.append_nil, bytes_length, size] at hx
    rw [bytes_length, size] at start
    rw [← row_block hx.symm hi, post.out i hi, row_block start hi, lo, top, aesNi.words, cipher_congr key]

/-! ## The two blocks under an expanded key -/

theorem rounds_nr (alg : Algorithm) : Rounds (nr alg) := by
  cases alg
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

private theorem array_slice {α : Type} {n : Usize} (a : Std.Array α n) : a.to_slice.val.length = n.val := by
  rw [Std.Array.val_to_slice]
  exact a.property

/-- The round keys that a key passes are FIPS 197's. -/
theorem all_round_keys_eq {hk : low.x86_64.aes.HwKey} {alg : Algorithm} {kw : List (BitVec 32)}
    (h : HwKeyIs alg kw hk) : ∃ keys, low.x86_64.aes.HwKey.all_round_keys hk = ok keys ∧
      keys.val.length = nr alg + 1 ∧ keys.val.map decodeKeyBlock = keyToRoundKeys alg kw := by
  cases hk with
  | Aes128 k => obtain ⟨rfl, hrk⟩ := h; exact ⟨_, rfl, array_slice k.round_keys, by rwa [Std.Array.val_to_slice]⟩
  | Aes192 k => obtain ⟨rfl, hrk⟩ := h; exact ⟨_, rfl, array_slice k.round_keys, by rwa [Std.Array.val_to_slice]⟩
  | Aes256 k => obtain ⟨rfl, hrk⟩ := h; exact ⟨_, rfl, array_slice k.round_keys, by rwa [Std.Array.val_to_slice]⟩

variable {hk : low.x86_64.aes.HwKey} {alg : Algorithm} {kw : List (BitVec 32)}

private theorem keys_small {keys : Slice (Std.Array U8 16#usize)} (len : keys.val.length = nr alg + 1) :
    16 * keys.length < 2 ^ 63 := by
  have : nr alg ≤ 14 := by cases alg <;> decide
  change 16 * keys.val.length < _
  omega

private theorem cipher_aes {keys : Slice (Std.Array U8 16#usize)} (len : keys.val.length = nr alg + 1)
    (hrk : keys.val.map decodeKeyBlock = keyToRoundKeys alg kw) (J : Quad32) (i : Nat) :
    cipher (nr alg) (fun j => (keys.val.map decodeKeyBlock)[j]!) (counter (reverseBytesQuad32 J) i) =
      aesEncrypt alg kw (reverseBytesQuad32 (inc32 J i)) := by
  rw [cipher, aesNi.cipher_eq alg _ (by rw [List.length_map, len]), hrk, counter, reverseBytesQuad32_involutive,
    aesEncrypt]

/-- One call of `xor_ctr3` XORs the cipher of three counter blocks from `y` into the data. -/
theorem xor_ctr3_spec (h : HwKeyIs alg kw hk) (J : Quad32) (y : Std.Array U8 16#usize)
    (hy : loadBytes y.val = reverseBytesQuad32 J) (data : Std.Array (Std.Array U8 16#usize) 3#usize)
    {keys : Slice (Std.Array U8 16#usize)} (run : low.x86_64.aes.HwKey.all_round_keys hk = ok keys) :
    low.x86_64.aes_ctr.xor_ctr3 data y keys ⦃ x => ∀ i < 3, loadBytes x.val[i]!.val =
      loadBytes data.val[i]!.val ^^^ aesEncrypt alg kw (reverseBytesQuad32 (inc32 J i)) ⦄ := by
  obtain ⟨keys', run', len, hrk⟩ := all_round_keys_eq h
  obtain rfl : keys' = keys := by simpa using run'.symm.trans run
  apply WP.spec_mono (ctr_call (α := Std.Array (Std.Array U8 16#usize) 3#usize) (n := 3) (.inl rfl) (rounds_nr alg)
    rfl (by decide) (keys_small len) len (sysv_x86_64_call.aesni (.xorCtr3 data y keys' (keys_small len))))
  intro x hx i hi
  have := hx i hi
  rwa [hy, cipher_aes len hrk, show bytes x = x.val.flatMap bytes from rfl,
    show bytes data = data.val.flatMap bytes from rfl, block_flat _ (by simpa using hi),
    block_flat _ (by simpa using hi)] at this

/-- One call of `xor_ctr5` XORs the cipher of five counter blocks from `y` into the data. -/
theorem xor_ctr5_spec (h : HwKeyIs alg kw hk) (J : Quad32) (y : Std.Array U8 16#usize)
    (hy : loadBytes y.val = reverseBytesQuad32 J) (data : Std.Array (Std.Array U8 16#usize) 5#usize)
    {keys : Slice (Std.Array U8 16#usize)} (run : low.x86_64.aes.HwKey.all_round_keys hk = ok keys) :
    low.x86_64.aes_ctr.xor_ctr5 data y keys ⦃ x => ∀ i < 5, loadBytes x.val[i]!.val =
      loadBytes data.val[i]!.val ^^^ aesEncrypt alg kw (reverseBytesQuad32 (inc32 J i)) ⦄ := by
  obtain ⟨keys', run', len, hrk⟩ := all_round_keys_eq h
  obtain rfl : keys' = keys := by simpa using run'.symm.trans run
  apply WP.spec_mono (ctr_call (α := Std.Array (Std.Array U8 16#usize) 5#usize) (n := 5) (.inr (.inl rfl))
    (rounds_nr alg) rfl (by decide) (keys_small len) len
    (sysv_x86_64_call.aesni (.xorCtr5 data y keys' (keys_small len))))
  intro x hx i hi
  have := hx i hi
  rwa [hy, cipher_aes len hrk, show bytes x = x.val.flatMap bytes from rfl,
    show bytes data = data.val.flatMap bytes from rfl, block_flat _ (by simpa using hi),
    block_flat _ (by simpa using hi)] at this

/-- `xor_first` XORs the cipher of the counter blocks from `y` into at least the first `n` blocks of data. -/
theorem xor_first_spec (h : HwKeyIs alg kw hk) (J : Quad32) (y : Std.Array U8 16#usize)
    (hy : loadBytes y.val = reverseBytesQuad32 J) (n : Usize) (data : Std.Array (Std.Array U8 16#usize) 5#usize) :
    low.x86_64.aes_ctr.xor_first hk y n data ⦃ x => ∀ i < 5, i < n.val → loadBytes x.val[i]!.val =
      loadBytes data.val[i]!.val ^^^ aesEncrypt alg kw (reverseBytesQuad32 (inc32 J i)) ⦄ := by
  obtain ⟨keys, run, -, -⟩ := all_round_keys_eq h
  unfold low.x86_64.aes_ctr.xor_first
  by_cases few : n.val ≤ 3
  · rw [ite_eq_left (by scalar_tac)]
    simp only [Array.to_slice_mut, lift, bind_ok]
    have hd : data.val.length = 5 := data.property
    have hs : data.to_slice.val = data.val := Std.Array.val_to_slice data
    step with rind.modes.as_chunks_mut_spec 3#usize (by decide) data.to_slice as ⟨c, t, back, hcl, hci, htl, hback⟩
    have hsl : data.to_slice.length = 5 := by change data.to_slice.val.length = 5; rw [hs, hd]
    have hcl : c.val.length = 5 / 3 := by rw [← hsl]; exact hcl
    rw [hsl, hs] at htl
    rw [hs] at hci
    have hc1 : c.val.length = 1 := hcl
    step as ⟨three, set, hthree, hset⟩
    simp only [run, bind_ok]
    step with xor_ctr3_spec h J y hy three run as ⟨out, hout⟩
    have hset' : (set out).val = [out] := by
      rw [hset]
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hc1
      simp [ha]
    have hol : out.val.length = 3 := out.property
    have htl' : t.val.length = 2 := by simp [htl, hd]
    have hall : (back (set out, t)).val = out.val ++ t.val := by
      rw [hback _ _ (by rw [hset']; simp [hol, htl']; scalar_tac), hset']
      simp
    have hfs : (data.from_slice (back (set out, t))).val = out.val ++ t.val := by
      rw [Std.Array.from_slice_val _ _ (by rw [hall]; simp [hol, htl']), hall]
    intro i hi hin
    have hfirst : three.val[i]! = data.val[i]! := by
      rw [hthree, hci 0 (by omega)]
      have hi' : i < data.val.length := by omega
      simp [List.getElem!_eq_getElem?_getD, show i < 3 by omega, List.getElem?_eq_getElem hi']
    rw [hfs, getElem!_append_of_lt _ _ (by omega), hout i (by omega), hfirst]
  · rw [ite_eq_right (by scalar_tac), run, bind_ok]
    apply WP.spec_mono (xor_ctr5_spec h J y hy data run)
    exact fun x hx i hi _ => hx i hi

/-- One call of `xor_ctr8` XORs GCTR's keystream into 128 bytes. -/
theorem xor_ctr8_spec (h : HwKeyIs alg kw hk) (J : Quad32) (y : Std.Array U8 16#usize)
    (hy : loadBytes y.val = reverseBytesQuad32 J) (data : Std.Array U8 128#usize)
    {keys : Slice (Std.Array U8 16#usize)} (run : low.x86_64.aes.HwKey.all_round_keys hk = ok keys) :
    low.x86_64.aes_ctr.xor_ctr8 data y keys ⦃ x => ∀ m < 128,
      x.val[m]!.bv = data.val[m]!.bv ^^^ ksByte alg kw J m ⦄ := by
  obtain ⟨keys', run', len, hrk⟩ := all_round_keys_eq h
  obtain rfl : keys' = keys := by simpa using run'.symm.trans run
  apply WP.spec_mono (ctr_call (α := Std.Array U8 128#usize) (n := 8) (.inr (.inr rfl)) (rounds_nr alg)
    rfl (by decide) (keys_small len) len (sysv_x86_64_call.aesni (.xorCtr8 data y keys' (keys_small len))))
  intro x hx m hm
  have same := congrArg (byte · (m % 16)) (hx (m / 16) (by omega))
  simp only [byte_xor, byte_block _ _ (Nat.mod_lt m (by decide : 16 > 0)), Nat.div_add_mod] at same
  rw [hy, cipher_aes len hrk, show bytes x = x.val.flatMap bytes from rfl,
    show bytes data = data.val.flatMap bytes from rfl, flatMap_u8, flatMap_u8,
    getElem!_bvs _ (by simpa using hm), getElem!_bvs _ (by simpa using hm)] at same
  exact same

end call

/-! ## The counter block -/

section counter
open rind.modes

/-- `counter_block` is the nonce, then the counter's bytes, big-endian. -/
theorem counter_block_spec (n : Std.Array U8 12#usize) (c : U32) :
    low.x86_64.aes_ctr.counter_block n c ⦃ y =>
      loadBytes y.val = leBytesToQuad32 (n.val.map (·.bv) ++ be32 c.val) ⦄ := by
  have hn : n.val.length = 12 := n.property
  unfold low.x86_64.aes_ctr.counter_block
  step as ⟨s, hs, hsl⟩
  step with rind.spec.try_from_copy_ok 8#usize core.marker.CopyU8 s (by scalar_tac) as ⟨r, a, hr, ha⟩
  subst hr
  simp only [core.result.Result.unwrap, lift, bind_ok]
  step as ⟨s1, hs1, hsl1⟩
  step with rind.spec.try_from_copy_ok 4#usize core.marker.CopyU8 s1 (by scalar_tac) as ⟨r1, a1, hr1, ha1⟩
  subst hr1
  simp only [bind_ok]
  step as ⟨i3, _, hi3⟩
  step as ⟨i6, _, hi6⟩
  rw [to_le_bytes_eq, load_store]
  refine (congrArg ((core.convert.num.FromU128U64.from (core.num.U64.from_le_bytes a)).bv ||| ·) hi6).trans ?_
  have hlo (t : Nat) : (core.num.U64.from_le_bytes a).bv.getLsbD t = (decide (t < 64) && bit n.val t) := by
    have := getLsbD_window n.val a.val (j := 0) (w := 8) (by rw [ha, hs]; simp [List.slice]) (by omega) t
    simp only [Nat.mul_zero, Nat.zero_add] at this
    rw [← this]
    show (BitVec.cast (by simp) (BitVec.fromLEBytes (List.map U8.bv a.val))).getLsbD t = _
    rw [BitVec.getLsbD_cast]
  have hhi (t : Nat) : (core.num.U32.from_le_bytes a1).bv.getLsbD t = (decide (t < 32) && bit n.val (64 + t)) := by
    have := getLsbD_window n.val a1.val (j := 8) (w := 4)
      (by rw [ha1, hs1]; simp [List.slice, hn, List.take_of_length_le]) (by omega) t
    rw [← this]
    show (BitVec.cast (by simp) (BitVec.fromLEBytes (List.map U8.bv a1.val))).getLsbD t = _
    rw [BitVec.getLsbD_cast]
  have hctr (t : Nat) : (core.num.U32.from_le_bytes (core.num.U32.to_be_bytes c)).bv.getLsbD t =
      ((be32 c.val)[t / 8]!).getLsbD (t % 8) := by
    show (BitVec.cast (by simp) (BitVec.fromLEBytes (List.map U8.bv (core.num.U32.to_be_bytes c).val))).getLsbD t = _
    rw [BitVec.getLsbD_cast, getLsbD_fromLEBytes]
    have bytes : (core.num.U32.to_be_bytes c).val.map (·.bv) = be32 c.val := by
      simpa only [core.num.U32.to_be_bytes, Std.Array.from_val] using bvs_toBEBytes32 c
    rw [bytes]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have low64 (x : U64) : (core.convert.num.FromU128U64.from x).bv = x.bv.setWidth 128 := rfl
  have low32 (x : U32) : (core.convert.num.FromU64U32.from x).bv = x.bv.setWidth 64 := rfl
  rw [getLsbD_leBytesToQuad32 _ hk]
  have or64 (x y : U64) : (x ||| y).bv = x.bv ||| y.bv := rfl
  simp only [low64, low32, or64, hi3, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  have nonce (j : Nat) (hj : j < 96) : ((n.val.map (·.bv) ++ be32 c.val)[j / 8]!).getLsbD (j % 8) = bit n.val j := by
    rw [getElem!_append_of_lt _ _ (by simp only [List.length_map, hn]; omega), getElem!_bvs _ (by omega), bit]
  by_cases h1 : k < 64
  · rw [nonce k (by omega)]
    erw [hlo]
    simp [h1, hk]
  by_cases h2 : k < 96
  · rw [nonce k h2]
    erw [hlo, hhi]
    simp [h1, hk, show k - 64 < 32 by omega, show k - 64 < 64 by omega, show k - 64 < 128 by omega, show 64 + (k - 64) = k by omega]
  · rw [getElem!_append_of_ge _ _ (by simp only [List.length_map, hn]; omega), List.length_map, hn,
      show k / 8 - 12 = (k - 96) / 8 by omega, show k % 8 = (k - 96) % 8 by omega]
    erw [hlo, hhi, hctr]
    simp [h1, hk, show ¬ k - 64 < 32 by omega, show k - 64 < 64 by omega, show k - 64 < 128 by omega,
      show k - 96 < 64 by omega, show k - 64 - 32 = k - 96 by omega]

end counter

end rind.x86_64.aesCtr

namespace rind.x86_64
open rind.x86_64.aes rind.modes

/-! ## GCM's counter -/

/-- The counter block of a nonce and a counter, in GHASH's byte order. -/
def gcmCounter (n : Std.Array U8 12#usize) (c : U32) : Quad32 :=
  reverseBytesQuad32 (leBytesToQuad32 (bvs n.val ++ be32 c.val))

theorem gcmCounter_add (n : Std.Array U8 12#usize) (c step : U32) :
    gcmCounter n (core.num.U32.wrapping_add c step) = inc32 (gcmCounter n c) step.val := by
  apply (Function.Involutive.injective reverseBytesQuad32_involutive)
  rw [← low.x86_64.aes_nohw.counter_rev, gcmCounter, gcmCounter, reverseBytesQuad32_involutive,
    reverseBytesQuad32_involutive, aesCtr32Block_bytes _ (by simp) _ _ c.hBounds,
    core.num.U32.wrapping_add_val_eq]
  simp only [UScalar.size, UScalarTy.numBits]

/-- A counter block's nonce and counter make it again. -/
theorem gcmCounter_split (y : Std.Array U8 16#usize) (J : Quad32) (hy : loadBytes y.val = reverseBytesQuad32 J)
    (n : Std.Array U8 12#usize) (hn : n.val = y.val.take 12) (w : Std.Array U8 4#usize) (hw : w.val = y.val.drop 12) :
    gcmCounter n (core.num.U32.from_be_bytes w) = J := by
  have word : (core.num.U32.from_be_bytes w).val = ofBe (bvs w.val) := by
    unfold core.num.U32.from_be_bytes
    simp only [UScalar.val, BitVec.toNat_cast]
    exact toNat_fromBEBytes _
  rw [gcmCounter, word, be32_ofBe _ (by simp), hn, hw, bvs, bvs, ← List.map_append, List.take_append_drop]
  change reverseBytesQuad32 (loadBytes y.val) = J
  rw [hy, reverseBytesQuad32_involutive]

theorem aes_ctr_counter_block_spec (n : Std.Array U8 12#usize) (c : U32) :
    low.x86_64.aes_ctr.counter_block n c ⦃ y => loadBytes y.val = reverseBytesQuad32 (gcmCounter n c) ⦄ := by
  apply WP.spec_mono (aesCtr.counter_block_spec n c)
  intro y hy
  rw [gcmCounter, reverseBytesQuad32_involutive, hy]

/-! ## `apply_by8` -/

section by8
variable {hk : low.x86_64.aes.HwKey} {alg : Algorithm} {kw : List (BitVec 32)}

/-- `ctr8` XORs GCTR's keystream into each chunk, eight blocks further on in each. -/
theorem hw_ctr8_spec (h : HwKeyIs alg kw hk) (n : Std.Array U8 12#usize) (c : U32)
    (chunks : Slice (Std.Array U8 128#usize)) :
    low.x86_64.aes.HwKey.Insts.RindLowGenericCtrCtr8.ctr8 hk n c chunks ⦃ r => r.val.length = chunks.val.length ∧
      ∀ q < chunks.val.length, ∀ m < 128,
        (r.val[q]!).val[m]!.bv = (chunks.val[q]!).val[m]!.bv ^^^ ksByte alg kw (gcmCounter n c) (128 * q + m) ⦄ := by
  unfold low.x86_64.aes.HwKey.Insts.RindLowGenericCtrCtr8.ctr8
    low.x86_64.aes.HwKey.Insts.RindLowGenericCtrCtr8.ctr8_loop
  obtain ⟨keys, run, -, -⟩ := aesCtr.all_round_keys_eq h
  have hl : (Slice.len chunks).val = chunks.val.length := by simp
  apply loop.spec_decr_nat (fun x => chunks.val.length - x.1.start.val)
    (fun x => x.1.end.val = chunks.val.length ∧ x.1.start.val ≤ chunks.val.length ∧
      x.2.1.val.length = chunks.val.length ∧
      gcmCounter n x.2.2 = inc32 (gcmCounter n c) (8 * x.1.start.val) ∧
      (∀ q < x.1.start.val, ∀ m < 128, (x.2.1.val[q]!).val[m]!.bv =
        (chunks.val[q]!).val[m]!.bv ^^^ ksByte alg kw (gcmCounter n c) (128 * q + m)) ∧
      ∀ q < chunks.val.length, x.1.start.val ≤ q → x.2.1.val[q]! = chunks.val[q]!)
  · rintro ⟨it, cs, c'⟩ ⟨he, hs, hlen, hc, hd, ht⟩
    simp only at he hs hlen hc hd ht ⊢
    unfold low.x86_64.aes.HwKey.Insts.RindLowGenericCtrCtr8.ctr8_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      step with aes_ctr_counter_block_spec as ⟨y, hy⟩
      step as ⟨a, back, ha, hback⟩
      simp only [run, bind_ok]
      step with aesCtr.xor_ctr8_spec h _ y hy a run as ⟨a1, ha1⟩
      simp only [lift, bind_ok, WP.spec_ok]
      have hib : it.start.val < cs.val.length := by omega
      have hav : a = chunks.val[it.start.val]! := by
        rw [← ht _ (by omega) (Nat.le_refl _), ha, ← getElem!_pos]
      have hv : (back a1).val = cs.val.set it.start.val a1 := by simp [hback]
      have hen' : it'.end.val = it.end.val := by rw [hen]
      refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, by omega⟩
      · rw [hv, List.length_set, hlen]
      · rw [gcmCounter_add, hc, inc32_inc32, hst]
        congr 1
      · intro q hq m hm
        rw [hv, getElem!_set _ _ _ hib]
        split_ifs with e
        · subst e
          rw [ha1 m hm, hav, hc, ksByte_inc]
          congr 2
          omega
        · exact hd q (by omega) m hm
      · intro q hq hq'
        rw [hv, getElem!_set _ _ _ hib, ite_eq_right (by omega), ht q hq (by omega)]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      simp only [WP.spec_ok]
      exact ⟨hlen, fun q hq => hd q (by omega)⟩
  · refine ⟨hl, by simp, rfl, ?_, by simp, fun _ _ _ => rfl⟩
    simp only [show (0#usize : Usize).val = 0 from rfl, Nat.mul_zero, inc32_zero]

/-- `apply_by8` is GCTR from the counter block of the nonce and counter: `ctr8`
runs on the 128-byte chunks, then on the rest padded with zeros. -/
theorem apply_by8_spec (h : HwKeyIs alg kw hk) (n : Std.Array U8 12#usize) (c : U32) (inout : Slice U8) :
    low.x86_64.aes_ctr.apply_by8 hk n c inout ⦃ r =>
      bvs r.val = gctrEncrypt (gcmCounter n c) (bvs inout.val) alg kw ⦄ := by
  have finish (r : Slice U8) (hr : r.val.length = inout.length ∧ ∀ j < inout.length,
      r.val[j]!.bv = inout.val[j]!.bv ^^^ ksByte alg kw (gcmCounter n c) j) :
      bvs r.val = gctrEncrypt (gcmCounter n c) (bvs inout.val) alg kw := by
    obtain ⟨hl, hr⟩ := hr
    have hl : r.val.length = inout.val.length := hl
    refine eq_gctr _ _ _ _ _ (by simpa using hl) fun j hj => ?_
    have hj : j < inout.val.length := by simpa using hj
    rw [getElem!_bvs _ (by omega), getElem!_bvs _ hj, hr j hj]
  unfold low.x86_64.aes_ctr.apply_by8 low.generic.ctr.by8
  step with as_chunks_mut_spec 128#usize (by decide) inout as ⟨chunks, tail, back, hcl, hci, htl, hback⟩
  have h128 : (128#usize : Usize).val = 128 := rfl
  have hcl' : chunks.val.length = inout.val.length / 128 := hcl
  have htlen : tail.val.length = inout.val.length - inout.val.length / 128 * 128 := by
    rw [htl, List.length_drop]
  have hmax : inout.val.length ≤ Usize.max := inout.property
  have hfit (c1 : Slice (Std.Array U8 128#usize)) (t1 : Slice U8) (h1 : c1.val.length = chunks.val.length)
      (h2 : t1.val.length = tail.val.length) :
      (c1.val.flatMap (·.val) ++ t1.val).length ≤ Usize.max := by
    rw [List.length_append, length_flatMapN, h128, h1, h2, hcl', htlen]; omega
  step with hw_ctr8_spec h n c chunks as ⟨chunks1, hl1, hd1⟩
  simp only [core.slice.Slice.is_empty, bind_ok]
  by_cases none : tail.length = 0
  · rw [ite_eq_left (by simpa using none), WP.spec_ok]
    exact finish _ (chunks_assemble (by decide) (ksByte alg kw (gcmCounter n c)) inout chunks chunks1 tail tail
      hcl hci htl hl1 hd1 rfl (fun i hi => by omega) _ (hback _ _ (hfit _ _ hl1 rfl)))
  · rw [ite_eq_right (by simpa using none)]
    have short : tail.val.length < 128 := by omega
    simp only [lift, bind_ok]
    step as ⟨a1, bk0, ha1, hbk0⟩
    obtain rfl : a1 = Array.repeat 128#usize 0#u8 := ha1
    step as ⟨s, bk, hs, hsl, hbk⟩
    step as ⟨s1, hs1⟩
    subst hs1
    simp only [Array.to_slice_mut]
    have hpad : (bk s1).val.length = 128 := (bk s1).property
    have hsl1 : (bk0 (bk s1)).to_slice.val = [bk s1] := by
      rw [Array.to_slice, Slice.from_val, hbk0]; rfl
    step with hw_ctr8_spec h n _ (bk0 (bk s1)).to_slice as ⟨s3, hl3, hd3⟩
    rw [hsl1] at hl3 hd3
    have hl3 : s3.val.length = 1 := hl3
    have hfs : ((bk0 (bk s1)).from_slice s3).val = s3.val := Array.from_slice_val _ _ (by rw [hl3]; rfl)
    step with Array.index_usize_spec ((bk0 (bk s1)).from_slice s3) 0#usize (by simp [Std.Array.length, hfs, hl3])
      as ⟨a3, ha3⟩
    have ha3 : a3 = s3.val[0]! := by rw [ha3, ← getElem!_pos]; simp only [hfs]
    have ha3l : a3.val.length = 128 := a3.property
    step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := s1.len } a3.to_slice
      (by simp [Array.to_slice, Slice.from_val, ha3l]; omega) as ⟨s4, hs4, hs4l⟩
    step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s1 s4 (by rw [hs4l]; simp)
      as ⟨tail1, htail1⟩
    subst htail1
    have hs4l : tail1.val.length = s1.val.length := by
      rw [show tail1.val.length = tail1.length from rfl, hs4l]; simp
    refine finish _ (chunks_assemble (by decide) (ksByte alg kw (gcmCounter n c)) inout chunks chunks1 s1 tail1
      hcl hci htl hl1 hd1 hs4l (fun i hi => ?_) _ (hback _ _ (hfit _ _ hl1 hs4l)))
    have hi : i < s1.val.length := hi
    have at0 := hd3 0 (by simp) i (by omega)
    have hc : inc32 (gcmCounter n c) (8 * chunks.val.length) = gcmCounter n (core.num.U32.wrapping_add c
        (core.num.U32.wrapping_mul (UScalar.cast UScalarTy.U32 chunks1.len) 8#u32)) := by
      rw [gcmCounter_add, core.num.U32.wrapping_mul_val_eq, UScalar.cast_val_eq, Slice.len_val,
        show chunks1.length = chunks.val.length from hl1, inc32_eq, inc32_eq]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, UScalar.size, UScalarTy.numBits, show (8#u32).val = 8 from rfl]
      omega
    rw [← hc, ksByte_inc, List.getElem!_cons_zero] at at0
    rw [hs4, List.getElem!_slice _ _ _ _ ⟨by simp; omega, by simp; omega⟩, Nat.zero_add, Array.to_slice,
      Slice.from_val, ha3, at0, hbk, List.getElem!_setSlice!_middle _ _ _ _ (by simp [Std.Array.repeat_val]; omega),
      Nat.sub_zero, h128]
    congr 2
    change 16 * (8 * chunks.val.length) + _ = 128 * chunks.val.length + i
    omega

end by8

end rind.x86_64
