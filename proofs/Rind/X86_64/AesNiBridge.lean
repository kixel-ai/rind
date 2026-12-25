module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Abi
public import Rind.X86_64.AesNi
public import Rind.X86_64.HashBlocksBridge
@[expose] public section

/-!
# AES-NI's single blocks and key schedules as Rust calls them

The generic call rule gives each block's proof its entry state and turns the
final memory into what Rust reads: `aes*_encrypt` is the cipher under the
round keys Rust passes, `aes*_decrypt` the equivalent inverse cipher under
the same keys reversed, and `aes*_invert` writes those keys. `aes*_expand`
writes the key's round keys.
-/

open Aeneas Aeneas.Std Result VG rind.vale rind.simd rind.abi rind.x86_64.sysv
open rind.x86_64.hashBlocks (row)

namespace rind.x86_64.aesNi

private theorem result_eq {α : Type} {m : Result α} {x : α} (h : m ⦃ r => r = x ⦄) : m = ok x := by
  cases m with
  | ret r => exact congrArg ok ((WP.spec_ok r).mp h)
  | vis e k => exact ((WP.spec_vis e k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

/-! ## The calls -/

/-- What the six single blocks pass, for any number of round keys. -/
def blockDesc {N : Usize} (small : N.val ≤ 15) (out b : Std.Array U8 16#usize)
    (rk : Std.Array (Std.Array U8 16#usize) N) : CallDesc (Std.Array U8 16#usize) where
  args := [(.rdi, .refMut (bytes out)), (.rax, .imm ((BitVec.fromLEBytes (bytes b)).setWidth 64)),
    (.rcx, .imm ((BitVec.fromLEBytes (bytes b) >>> 64).setWidth 64)), (.rdx, .ref (bytes rk))]
  clobbers := []
  low := true
  fits := by simp [Arg.room]; omega
  onto := fun _ _ => Fixed.onto _ (by simp [contents, refMuts, memoryBytes])

/-- What the three inverse schedules pass. -/
def invertDesc {N : Usize} (small : N.val ≤ 15) (out rk : Std.Array (Std.Array U8 16#usize) N) :
    CallDesc (Std.Array (Std.Array U8 16#usize) N) where
  args := [(.rdi, .refMut (bytes out)), (.rsi, .ref (bytes rk))]
  clobbers := []
  low := true
  fits := by simp [Arg.room]; omega
  onto := fun _ _ => Fixed.onto _ (by simp [contents, refMuts, memoryBytes])

/-- What the three key schedules pass. -/
def expandDesc {L : Usize} (small : L.val ≤ 32) (out : Std.Array (Std.Array U8 16#usize) 15#usize)
    (key : Std.Array U8 L) : CallDesc (Std.Array (Std.Array U8 16#usize) 15#usize) where
  args := [(.rdx, .refMut (bytes out)), (.rdi, .ref (bytes key))]
  clobbers := [.rax]
  low := true
  fits := by simp [Arg.room]; omega
  onto := fun _ _ => Fixed.onto _ (by simp [contents, refMuts, memoryBytes])

/-- The halves of the `u128` that Rust reads a block as, rejoined. -/
theorem words (b : Std.Array U8 16#usize) :
    (BitVec.fromLEBytes (bytes b) >>> 64).setWidth 64 ++ (BitVec.fromLEBytes (bytes b)).setWidth 64 =
      loadBytes b.val := by
  change _ = decodeKeyBlock b
  rw [bytes_block]
  generalize decodeKeyBlock b = x
  rw [BitVec.fromLEBytes_toLEBytes (by decide : 128 % 8 = 0)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_append]
  by_cases h : i < 64
  · simp [h]
  · simp [h, BitVec.getLsbD_ushiftRight, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

theorem block_call {n : Nat} {N : Usize} (hN : N.val = n + 1) (small : N.val ≤ 15)
    {step last : BitVec 128 → BitVec 128 → BitVec 128} {code : Prog asm.I}
    (correct : ∀ s, Pre n s → ∃ t u, Exec asm.I code s t u ∧ Post step last n s u)
    {out b : Std.Array U8 16#usize} {rk : Std.Array (Std.Array U8 16#usize) N}
    {rust : Result (Std.Array U8 16#usize)}
    (sound : Sound (CallDesc.call rust code (blockDesc small out b rk))) :
    rust = ok (storeBytes (cipher step last n (fun i => (rk.val.map decodeKeyBlock)[i]!) (loadBytes b.val))) := by
  refine result_eq (sound _ fun s ⟨⟨regs, _, _⟩, _, rd, wr⟩ => ?_)
  simp only [blockDesc, List.forall_mem_cons, Arg.At] at regs
  obtain ⟨-, lo, hi, ⟨keys, -⟩, -⟩ := regs
  have pre : Pre n s := by
    refine ⟨?_, ?_⟩
    · rw [rd]
      simp only [blockDesc, refs, List.filterMap_cons, List.filterMap_nil, bytes_length, size_array, size_u8, hN] <;> rfl
    · rw [wr]
      simp only [blockDesc, refMuts, List.filterMap_cons, List.filterMap_nil, bytes_length, size_array, size_u8] <;> rfl
  obtain ⟨t, u, run, post⟩ := correct s pre
  have len : rk.val.length = n + 1 := by rw [rk.property, hN]
  have key (i : Nat) (hi : i ≤ n) : row s.vg.mem (s.vg.gpr .rdx) i = (rk.val.map decodeKeyBlock)[i]! := by
    rw [getElem!_pos _ i (by simp [len]; omega), List.getElem_map]
    exact row_of keys (by omega)
  -- The cipher reads round keys 0 to `n` alone.
  have same : ∀ x k, k ≤ n → rounds step (row s.vg.mem (s.vg.gpr .rdx)) x k =
      rounds step (fun i => (rk.val.map decodeKeyBlock)[i]!) x k := by
    intro x k hk
    induction k with
    | zero => rfl
    | succ k ih => rw [rounds, rounds, ih (by omega), key _ hk]
  refine ⟨t, u, run, ⟨fun r _ => congrFun post.gpr r, nofun, fun _ => ?_, fun _ => ?_, ?_, ?_⟩, fun r hr => ?_⟩
  · exact congrArg (fun r => (r.1, r.2.1)) post.rest
  · exact congrArg (·.2.2.2) post.rest
  · exact congrArg (·.2.2.1) post.rest
  · intro a ha
    exact post.mem a fun w hw => ha w (by
      simp only [List.mem_singleton] at hw
      subst hw
      simp [blockDesc, Operands.owned, refMuts])
  · change bytes r = memoryBytes u.vg.mem (s.vg.gpr .rdi) _ ++ [] at hr
    rw [List.append_nil] at hr
    have read : u.vg.mem.readW (s.vg.gpr .rdi) 128 = decodeKeyBlock r := by
      have := row_of (xs := [r]) (by simpa using hr.symm) (i := 0) (by simp)
      simpa [row] using this
    have out := post.out
    rw [read, lo, hi, words, cipher, same _ _ (by omega), key 0 (by omega), key n (by omega)] at out
    rw [← store_decode r, out, cipher]

theorem invert_call {n : Nat} {N : Usize} (hN : N.val = n + 1) (small : N.val ≤ 15) {code : Prog asm.I}
    (correct : ∀ s, InvertPre n s → ∃ t u, Exec asm.I code s t u ∧ InvertPost n s u)
    {out rk : Std.Array (Std.Array U8 16#usize) N} {rust : Result (Std.Array (Std.Array U8 16#usize) N)}
    (sound : Sound (CallDesc.call rust code (invertDesc small out rk))) :
    rust ⦃ r => ∀ i ≤ n, (r.val.map decodeKeyBlock)[i]! = invKey (rk.val.map decodeKeyBlock) n i ⦄ := by
  refine sound _ fun s ⟨⟨regs, _, shared⟩, _, rd, wr⟩ => ?_
  simp only [invertDesc, List.forall_mem_cons, Arg.At] at regs
  obtain ⟨-, ⟨keys, -⟩, -⟩ := regs
  have size (x : Std.Array (Std.Array U8 16#usize) N) : (bytes x).length = 16 * (n + 1) := by
    simp only [bytes_length, size_array, size_u8, hN] <;> rfl
  have pre : InvertPre n s := by
    refine ⟨?_, ?_, ?_⟩
    · rw [rd]
      simp only [invertDesc, refs, List.filterMap_cons, List.filterMap_nil, size] <;> rfl
    · rw [wr]
      simp only [invertDesc, refMuts, List.filterMap_cons, List.filterMap_nil, size] <;> rfl
    · exact shared _ (by simp [invertDesc, refs, size, hN]) _ (by simp [invertDesc, Operands.owned, refMuts, size, hN])
  obtain ⟨t, u, run, post⟩ := correct s pre
  have len (x : Std.Array (Std.Array U8 16#usize) N) : x.val.length = n + 1 := by rw [x.property, hN]
  have key (i : Nat) (hi : i ≤ n) : row s.vg.mem (s.vg.gpr .rsi) i = (rk.val.map decodeKeyBlock)[i]! := by
    rw [getElem!_pos _ i (by simp [len]; omega), List.getElem_map]
    exact row_of keys (by rw [len]; omega)
  refine ⟨t, u, run, ⟨fun r _ => congrFun post.gpr r, nofun, fun _ => ?_, fun _ => ?_, ?_, ?_⟩, fun r hr => ?_⟩
  · exact congrArg (fun r => (r.1, r.2.1)) post.rest
  · exact congrArg (·.2.2.2) post.rest
  · exact congrArg (·.2.2.1) post.rest
  · intro a ha
    exact post.mem a fun w hw => ha w (by
      simp only [List.mem_singleton] at hw
      subst hw
      simp [invertDesc, Operands.owned, refMuts, size, hN])
  · change bytes r = memoryBytes u.vg.mem (s.vg.gpr .rdi) _ ++ [] at hr
    rw [List.append_nil] at hr
    intro i hi
    rw [getElem!_pos _ i (by simp [len]; omega), List.getElem_map, ← row_of hr.symm (by rw [len]; omega),
      post.out i hi, inverse, key _ (by omega), invKey]
    by_cases first : i = 0
    · subst first; simp
    · by_cases final : i = n
      · subst final; simp [first]
      · simp [first, final]

theorem expand_call (alg : Algorithm) {L : Usize} (hL : L.val = 4 * nk alg) (small : L.val ≤ 32)
    {out : Std.Array (Std.Array U8 16#usize) 15#usize} {key : Std.Array U8 L}
    {rust : Result (Std.Array (Std.Array U8 16#usize) 15#usize)}
    (sound : Sound (CallDesc.call rust (expand alg) (expandDesc small out key))) :
    rust ⦃ r => ∀ i ≤ nr alg,
      (r.val.map decodeKeyBlock)[i]! = (keyToRoundKeys alg (seqNat8ToSeqNat32LE (spec.bvs key.val)))[i]! ⦄ := by
  refine sound _ fun s ⟨⟨regs, _, _⟩, _, rd, wr⟩ => ?_
  simp only [expandDesc, List.forall_mem_cons, Arg.At] at regs
  obtain ⟨-, ⟨held, -⟩, -⟩ := regs
  have size : (bytes key).length = 4 * nk alg := by simp [bytes_length, size_array, size_u8, hL]
  have room (x : Std.Array (Std.Array U8 16#usize) 15#usize) : (bytes x).length = 240 := by
    simp [bytes_length, size_array, size_u8]
  have pre : ExpandPre alg s := by
    refine ⟨?_, ?_⟩
    · rw [rd]
      simp only [expandDesc, refs, List.filterMap_cons, List.filterMap_nil, size] <;> rfl
    · rw [wr]
      simp only [expandDesc, refMuts, List.filterMap_cons, List.filterMap_nil, room] <;> rfl
  obtain ⟨t, u, run, post⟩ := (expand_correct alg).1 s pre
  refine ⟨t, u, run, ⟨fun r hr => post.gpr r fun h => ?_, nofun, fun _ => ?_, fun _ => ?_, ?_, ?_⟩, fun r hr => ?_⟩
  · subst h; simp [expandDesc] at hr
  · exact congrArg (fun r => (r.1, r.2.1)) post.rest
  · exact congrArg (·.2.2.2) post.rest
  · exact congrArg (·.2.2.1) post.rest
  · intro a ha
    exact post.mem a fun w hw => ha w (by
      simp only [List.mem_singleton] at hw
      subst hw
      simp [expandDesc, Operands.owned, refMuts, room])
  · change bytes r = memoryBytes u.vg.mem (s.vg.gpr .rdx) _ ++ [] at hr
    rw [List.append_nil] at hr
    intro i hi
    have most : nr alg ≤ 14 := by cases alg <;> decide
    have mine : i < r.val.length := by simp; omega
    have read : memoryBytes s.vg.mem (s.vg.gpr .rdi) (4 * nk alg) = spec.bvs key.val := by
      rw [← size]; exact held.trans (flatMap_u8 key.val)
    rw [getElem!_pos _ i (by simpa using mine), List.getElem_map, ← row_of hr.symm mine, post.out i hi, read]

/-! ## FIPS 197's ciphers -/

theorem rounds_foldl (step : BitVec 128 → BitVec 128 → BitVec 128) (l : List (BitVec 128)) (x : BitVec 128) :
    ∀ n, n + 1 ≤ l.length → rounds step (fun i => l[i]!) x n = ((l.drop 1).take n).foldl step x
  | 0, _ => rfl
  | n + 1, h => by
    rw [rounds, rounds_foldl step l x n (by omega), List.take_add_one, List.foldl_append, List.getElem?_drop,
      List.getElem?_eq_getElem (by omega), getElem!_pos l (n + 1) (by omega)]
    simp [Nat.add_comm 1 n]

theorem cipher_eq (alg : Algorithm) (l : List (BitVec 128)) (hl : l.length = nr alg + 1) (x : BitVec 128) :
    cipher evalRound (fun s k => shiftRows (subBytes s) ^^^ k) (nr alg) (fun i => l[i]!) x = evalCipher alg x l := by
  simp only [cipher, evalCipher]
  rw [rounds_foldl _ _ _ _ (by omega), evalRounds_foldl _ _ (by omega)]

theorem inverse_cipher_eq (alg : Algorithm) (l : List (BitVec 128)) (hl : l.length = nr alg + 1) (x : BitVec 128) :
    cipher eqInvRound (fun s k => invShiftRows (invSubBytes s) ^^^ k) (nr alg) (fun i => l[i]!) x =
      eqInvCipher alg x l.reverse := by
  have pos : 1 ≤ nr alg := by cases alg <;> decide
  have hr : l.reverse.length = nr alg + 1 := by simpa using hl
  have first : l.reverse[nr alg]! = l[0]! := by
    rw [getElem!_pos _ _ (by omega), getElem!_pos l 0 (by omega), List.getElem_reverse]
    simp [hl]
  have final : l.reverse[0]! = l[nr alg]! := by
    rw [getElem!_pos _ _ (by omega), getElem!_pos l (nr alg) (by omega), List.getElem_reverse]
    simp [hl]
  have middle := reverse_slice l.reverse hr
  rw [List.reverse_reverse] at middle
  simp only [cipher, eqInvCipher]
  rw [rounds_foldl _ _ _ _ (by omega), eqInvRounds_foldl _ _ _ (by omega),
    Nat.sub_add_cancel pos, first, final, middle]

/-! ## The twelve functions -/

variable (out b : Std.Array U8 16#usize)

private theorem length {N : Usize} {n : Nat} (rk : Std.Array (Std.Array U8 16#usize) N) (hN : N.val = n) :
    (rk.val.map decodeKeyBlock).length = n := by rw [List.length_map, rk.property, hN]

theorem aes128_encrypt_eq (rk : Std.Array (Std.Array U8 16#usize) 11#usize) :
    low.x86_64.aes.aes128_encrypt out b rk =
      ok (storeBytes (evalCipher .AES_128 (loadBytes b.val) (rk.val.map decodeKeyBlock))) := by
  rw [← cipher_eq .AES_128 _ (length rk rfl)]
  exact block_call (n := 10) rfl (by decide) (encrypt_correct (.inl rfl)).1
    (sysv_x86_64_call.aesni (.aes128Encrypt out b rk))

theorem aes192_encrypt_eq (rk : Std.Array (Std.Array U8 16#usize) 13#usize) :
    low.x86_64.aes.aes192_encrypt out b rk =
      ok (storeBytes (evalCipher .AES_192 (loadBytes b.val) (rk.val.map decodeKeyBlock))) := by
  rw [← cipher_eq .AES_192 _ (length rk rfl)]
  exact block_call (n := 12) rfl (by decide) (encrypt_correct (.inr (.inl rfl))).1
    (sysv_x86_64_call.aesni (.aes192Encrypt out b rk))

theorem aes256_encrypt_eq (rk : Std.Array (Std.Array U8 16#usize) 15#usize) :
    low.x86_64.aes.aes256_encrypt out b rk =
      ok (storeBytes (evalCipher .AES_256 (loadBytes b.val) (rk.val.map decodeKeyBlock))) := by
  rw [← cipher_eq .AES_256 _ (length rk rfl)]
  exact block_call (n := 14) rfl (by decide) (encrypt_correct (.inr (.inr rfl))).1
    (sysv_x86_64_call.aesni (.aes256Encrypt out b rk))

theorem aes128_decrypt_eq (rk : Std.Array (Std.Array U8 16#usize) 11#usize) :
    low.x86_64.aes.aes128_decrypt out b rk =
      ok (storeBytes (eqInvCipher .AES_128 (loadBytes b.val) (rk.val.map decodeKeyBlock).reverse)) := by
  rw [← inverse_cipher_eq .AES_128 _ (length rk rfl)]
  exact block_call (n := 10) rfl (by decide) (decrypt_correct (.inl rfl)).1
    (sysv_x86_64_call.aesni (.aes128Decrypt out b rk))

theorem aes192_decrypt_eq (rk : Std.Array (Std.Array U8 16#usize) 13#usize) :
    low.x86_64.aes.aes192_decrypt out b rk =
      ok (storeBytes (eqInvCipher .AES_192 (loadBytes b.val) (rk.val.map decodeKeyBlock).reverse)) := by
  rw [← inverse_cipher_eq .AES_192 _ (length rk rfl)]
  exact block_call (n := 12) rfl (by decide) (decrypt_correct (.inr (.inl rfl))).1
    (sysv_x86_64_call.aesni (.aes192Decrypt out b rk))

theorem aes256_decrypt_eq (rk : Std.Array (Std.Array U8 16#usize) 15#usize) :
    low.x86_64.aes.aes256_decrypt out b rk =
      ok (storeBytes (eqInvCipher .AES_256 (loadBytes b.val) (rk.val.map decodeKeyBlock).reverse)) := by
  rw [← inverse_cipher_eq .AES_256 _ (length rk rfl)]
  exact block_call (n := 14) rfl (by decide) (decrypt_correct (.inr (.inr rfl))).1
    (sysv_x86_64_call.aesni (.aes256Decrypt out b rk))

theorem aes128_invert_spec (inverse rk : Std.Array (Std.Array U8 16#usize) 11#usize) :
    low.x86_64.aes.aes128_invert inverse rk ⦃ r =>
      (r.val.map decodeKeyBlock).reverse = eqInvRoundKeys .AES_128 (rk.val.map decodeKeyBlock) ⦄ :=
  WP.spec_mono (invert_call (n := 10) rfl (by decide) (invert_correct (.inl rfl)).1
    (sysv_x86_64_call.aesni (.aes128Invert inverse rk)))
    fun r h => invKeys_reverse .AES_128 _ _ (length r rfl) fun i hi => h i (Nat.le_of_lt_succ hi)

theorem aes192_invert_spec (inverse rk : Std.Array (Std.Array U8 16#usize) 13#usize) :
    low.x86_64.aes.aes192_invert inverse rk ⦃ r =>
      (r.val.map decodeKeyBlock).reverse = eqInvRoundKeys .AES_192 (rk.val.map decodeKeyBlock) ⦄ :=
  WP.spec_mono (invert_call (n := 12) rfl (by decide) (invert_correct (.inr (.inl rfl))).1
    (sysv_x86_64_call.aesni (.aes192Invert inverse rk)))
    fun r h => invKeys_reverse .AES_192 _ _ (length r rfl) fun i hi => h i (Nat.le_of_lt_succ hi)

theorem aes256_invert_spec (inverse rk : Std.Array (Std.Array U8 16#usize) 15#usize) :
    low.x86_64.aes.aes256_invert inverse rk ⦃ r =>
      (r.val.map decodeKeyBlock).reverse = eqInvRoundKeys .AES_256 (rk.val.map decodeKeyBlock) ⦄ :=
  WP.spec_mono (invert_call (n := 14) rfl (by decide) (invert_correct (.inr (.inr rfl))).1
    (sysv_x86_64_call.aesni (.aes256Invert inverse rk)))
    fun r h => invKeys_reverse .AES_256 _ _ (length r rfl) fun i hi => h i (Nat.le_of_lt_succ hi)

variable (schedule : Std.Array (Std.Array U8 16#usize) 15#usize)

theorem aes128_expand_spec (key : Std.Array U8 16#usize) :
    low.x86_64.aes.aes128_expand schedule key ⦃ r => ∀ i ≤ nr .AES_128,
      (r.val.map decodeKeyBlock)[i]! = (keyToRoundKeys .AES_128 (seqNat8ToSeqNat32LE (spec.bvs key.val)))[i]! ⦄ :=
  expand_call .AES_128 rfl (by decide) (sysv_x86_64_call.aesni (.aes128Expand schedule key))

theorem aes192_expand_spec (key : Std.Array U8 24#usize) :
    low.x86_64.aes.aes192_expand schedule key ⦃ r => ∀ i ≤ nr .AES_192,
      (r.val.map decodeKeyBlock)[i]! = (keyToRoundKeys .AES_192 (seqNat8ToSeqNat32LE (spec.bvs key.val)))[i]! ⦄ :=
  expand_call .AES_192 rfl (by decide) (sysv_x86_64_call.aesni (.aes192Expand schedule key))

theorem aes256_expand_spec (key : Std.Array U8 32#usize) :
    low.x86_64.aes.aes256_expand schedule key ⦃ r => ∀ i ≤ nr .AES_256,
      (r.val.map decodeKeyBlock)[i]! = (keyToRoundKeys .AES_256 (seqNat8ToSeqNat32LE (spec.bvs key.val)))[i]! ⦄ :=
  expand_call .AES_256 rfl (by decide) (sysv_x86_64_call.aesni (.aes256Expand schedule key))

end rind.x86_64.aesNi
