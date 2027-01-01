module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Abi.AesNi
public import Rind.X86_64.AesNi
public import Rind.X86_64.HashBlocksBridge
public import Rind.BytesLayout
@[expose] public section

/-!
# AES-NI's single blocks and key schedules as Rust calls them

The generic call rule gives each block's proof its entry state and turns the
final memory into what Rust reads: `aes*_encrypt` is the cipher under the
round keys Rust passes, `aes*_encrypt_low` its first word, `aes*_decrypt` the equivalent inverse cipher under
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

/-- What the three encryptions pass, for any number of round keys. -/
def encryptDesc {N : Usize} (small : N.val ≤ 15) (out b : Std.Array U8 16#usize)
    (rk : Std.Array (Std.Array U8 16#usize) N) : CallDesc (Std.Array U8 16#usize) where
  args := [(.rdi, .refMut (bytes out)), (.rsi, .ref (bytes b)), (.rdx, .ref (bytes rk))]
  clobbers := volatile
  low := true
  high := true
  masks := true
  fits := by simp [Arg.room]; omega
  onto := fun _ _ => Fixed.onto _ (by simp [contents, refMuts, memoryBytes])

/-- What the three encryptions of a block in registers pass. -/
def wordsDesc {N : Usize} (small : N.val ≤ 15) (out b : Std.Array U8 16#usize)
    (rk : Std.Array (Std.Array U8 16#usize) N) : CallDesc (Std.Array U8 16#usize) where
  args := [(.rdi, .refMut (bytes out)), (.rsi, .imm ((BitVec.fromLEBytes (bytes b)).setWidth 64)),
    (.rdx, .ref (bytes rk)), (.rcx, .imm ((BitVec.fromLEBytes (bytes b) >>> 64).setWidth 64))]
  clobbers := volatile
  low := true
  high := true
  masks := true
  fits := by simp [Arg.room]; omega
  onto := fun _ _ => Fixed.onto _ (by simp [contents, refMuts, memoryBytes])

/-- What the three decryptions pass. -/
def blockDesc {N : Usize} (small : N.val ≤ 15) (out b : Std.Array U8 16#usize)
    (rk : Std.Array (Std.Array U8 16#usize) N) : CallDesc (Std.Array U8 16#usize) where
  args := [(.rdi, .refMut (bytes out)), (.rax, .imm ((BitVec.fromLEBytes (bytes b)).setWidth 64)),
    (.rcx, .imm ((BitVec.fromLEBytes (bytes b) >>> 64).setWidth 64)), (.rdx, .ref (bytes rk))]
  clobbers := []
  low := true
  fits := by simp [Arg.room]; omega
  onto := fun _ _ => Fixed.onto _ (by simp [contents, refMuts, memoryBytes])

/-- What the two encryptions that return a word pass. -/
def lowDesc {N : Usize} (small : N.val ≤ 15) (b : Std.Array U8 16#usize)
    (rk : Std.Array (Std.Array U8 16#usize) N) : CallDesc Unit where
  args := [(.rdi, .ref (bytes b)), (.rsi, .ref (bytes rk))]
  clobbers := volatile
  low := true
  high := true
  masks := true
  fits := by simp [Arg.room]; omega
  onto := fun _ _ => ⟨(), rfl⟩

/-- What the three inverse schedules pass. -/
def invertDesc {N : Usize} (small : N.val ≤ 15) (out rk : Std.Array (Std.Array U8 16#usize) N) :
    CallDesc (Std.Array (Std.Array U8 16#usize) N) where
  args := [(.rdi, .refMut (bytes out)), (.rsi, .ref (bytes rk))]
  clobbers := []
  low := true
  fits := by simp [Arg.room]; omega
  onto := fun _ _ => Fixed.onto _ (by simp [contents, refMuts, memoryBytes])

/-- What the three key schedules pass. -/
def expandDesc {L N : Usize} (small : L.val ≤ 32) (keys : N.val ≤ 15) (out : Std.Array (Std.Array U8 16#usize) N)
    (key : Std.Array U8 L) : CallDesc (Std.Array (Std.Array U8 16#usize) N) where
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

/-- The cipher reads round keys 0 to `n` alone. -/
theorem cipher_congr {step last : BitVec 128 → BitVec 128 → BitVec 128} {n : Nat} {k k' : Nat → BitVec 128}
    (h : ∀ i ≤ n, k i = k' i) (x : BitVec 128) : cipher step last n k x = cipher step last n k' x := by
  have same : ∀ x j, j ≤ n → rounds step k x j = rounds step k' x j := by
    intro x j hj
    induction j with
    | zero => rfl
    | succ j ih => rw [rounds, rounds, ih (by omega), h _ hj]
  rw [cipher, cipher, same _ _ (by omega), h 0 (by omega), h n (Nat.le_refl n)]

/-- Round key `i` at `r`, where Rust passes its round keys. -/
theorem key_row {n : Nat} {N : Usize} (hN : N.val = n + 1) {rk : Std.Array (Std.Array U8 16#usize) N} {mem : Mem}
    {a : Addr} (keys : memoryBytes mem a (bytes rk).length = bytes rk) (i : Nat) (hi : i ≤ n) :
    row mem a i = (rk.val.map decodeKeyBlock)[i]! := by
  have len : rk.val.length = n + 1 := by rw [rk.property, hN]
  rw [getElem!_pos _ i (by simp [len]; omega), List.getElem_map]
  exact row_of keys (by omega)

/-- What a cipher's proof says of the bytes Rust reads back, when Rust's round keys are at RDX. -/
theorem Post.result {n : Nat} {N : Usize} (hN : N.val = n + 1) {step last : BitVec 128 → BitVec 128 → BitVec 128}
    {x : BitVec 128} {s u : asm.S} (post : Post step last n x s u) {rk : Std.Array (Std.Array U8 16#usize) N}
    (keys : memoryBytes s.vg.mem (s.vg.gpr .rdx) (bytes rk).length = bytes rk) {r : Std.Array U8 16#usize}
    (hr : bytes r = memoryBytes u.vg.mem (s.vg.gpr .rdi) 16) :
    r = storeBytes (cipher step last n (fun i => (rk.val.map decodeKeyBlock)[i]!) x) := by
  have read : u.vg.mem.readW (s.vg.gpr .rdi) 128 = decodeKeyBlock r := by
    have := row_of (xs := [r]) (by simpa using hr.symm) (i := 0) (by simp)
    simpa [row] using this
  rw [← store_decode r, ← read, post.out, cipher_congr (key_row hN keys)]

theorem encrypt_call {n : Nat} {N : Usize} (hN : N.val = n + 1) (small : N.val ≤ 15)
    {step last : BitVec 128 → BitVec 128 → BitVec 128} {code : Prog asm.I}
    (correct : ∀ s, EncryptPre n s → ∃ t u, Exec asm.I code s t u ∧
      Post step last n (row s.vg.mem (s.vg.gpr .rsi) 0) s u)
    {out b : Std.Array U8 16#usize} {rk : Std.Array (Std.Array U8 16#usize) N}
    {rust : Result (Std.Array U8 16#usize)}
    (sound : Sound (CallDesc.call rust code (encryptDesc small out b rk))) :
    rust = ok (storeBytes (cipher step last n (fun i => (rk.val.map decodeKeyBlock)[i]!) (loadBytes b.val))) := by
  refine result_eq (sound _ fun s e => ?_)
  obtain ⟨rd, wr⟩ := Entry.plain e ⟨rfl, rfl, rfl⟩
  have regs := e.args
  simp only [encryptDesc, List.forall_mem_cons, Arg.At] at regs
  obtain ⟨-, ⟨input, -⟩, ⟨keys, -⟩, -⟩ := regs
  have pre : EncryptPre n s := by
    refine ⟨?_, ?_⟩
    · rw [rd]
      simp only [encryptDesc, refs, List.filterMap_cons, List.filterMap_nil, bytes_length, size_array, size_u8, hN] <;> rfl
    · rw [wr]
      simp only [encryptDesc, refMuts, List.filterMap_cons, List.filterMap_nil, bytes_length, size_array, size_u8] <;> rfl
  have block : row s.vg.mem (s.vg.gpr .rsi) 0 = loadBytes b.val :=
    row_of (xs := [b]) (by simpa using input) (i := 0) (by simp)
  obtain ⟨t, u, run, post⟩ := correct s pre
  rw [block] at post
  refine ⟨t, u, run, .of (changed := []) rfl ⟨rfl, rfl, rfl⟩ (fun r _ => congrFun post.gpr r)
    (congrArg (·.2.2.1) post.rest) fun a ha => ?_, fun r hr => post.result hN keys ?_⟩
  · exact post.mem a fun w hw => ha w (by
      simp only [List.mem_singleton] at hw
      subst hw
      simp [encryptDesc, Operands.owned, refMuts])
  · change bytes r = memoryBytes u.vg.mem (s.vg.gpr .rdi) _ ++ [] at hr
    simpa using hr

theorem encrypt_words_call {n : Nat} {N : Usize} (hN : N.val = n + 1) (small : N.val ≤ 15)
    {step last : BitVec 128 → BitVec 128 → BitVec 128} {code : Prog asm.I}
    (correct : ∀ s, Pre n s → ∃ t u, Exec asm.I code s t u ∧
      Post step last n (s.vg.gpr .rcx ++ s.vg.gpr .rsi) s u)
    {out b : Std.Array U8 16#usize} {rk : Std.Array (Std.Array U8 16#usize) N}
    {rust : Result (Std.Array U8 16#usize)}
    (sound : Sound (CallDesc.call rust code (wordsDesc small out b rk))) :
    rust = ok (storeBytes (cipher step last n (fun i => (rk.val.map decodeKeyBlock)[i]!) (loadBytes b.val))) := by
  refine result_eq (sound _ fun s e => ?_)
  obtain ⟨rd, wr⟩ := Entry.plain e ⟨rfl, rfl, rfl⟩
  have regs := e.args
  simp only [wordsDesc, List.forall_mem_cons, Arg.At] at regs
  obtain ⟨-, lo, ⟨keys, -⟩, hi, -⟩ := regs
  have pre : Pre n s := by
    refine ⟨?_, ?_⟩
    · rw [rd]
      simp only [wordsDesc, refs, List.filterMap_cons, List.filterMap_nil, bytes_length, size_array, size_u8, hN] <;> rfl
    · rw [wr]
      simp only [wordsDesc, refMuts, List.filterMap_cons, List.filterMap_nil, bytes_length, size_array, size_u8] <;> rfl
  obtain ⟨t, u, run, post⟩ := correct s pre
  rw [lo, hi, words] at post
  refine ⟨t, u, run, .of (changed := []) rfl ⟨rfl, rfl, rfl⟩ (fun r _ => congrFun post.gpr r)
    (congrArg (·.2.2.1) post.rest) fun a ha => ?_, fun r hr => post.result hN keys ?_⟩
  · exact post.mem a fun w hw => ha w (by
      simp only [List.mem_singleton] at hw
      subst hw
      simp [wordsDesc, Operands.owned, refMuts])
  · change bytes r = memoryBytes u.vg.mem (s.vg.gpr .rdi) _ ++ [] at hr
    simpa using hr

theorem encrypt_low_call {n : Nat} {N : Usize} (hN : N.val = n + 1) (small : N.val ≤ 15)
    {step last : BitVec 128 → BitVec 128 → BitVec 128} {code : Prog asm.I}
    (correct : ∀ s, LowPre n s → ∃ t u, Exec asm.I code s t u ∧
      LowPost step last n (row s.vg.mem (s.vg.gpr .rdi) 0) s u)
    {b : Std.Array U8 16#usize} {rk : Std.Array (Std.Array U8 16#usize) N} {rust : Result U64}
    (sound : Sound (CallDesc.callWith rust code (lowDesc small b rk) fun (_ : Unit) (r : U64) => r)) :
    rust = ok ⟨(cipher step last n (fun i => (rk.val.map decodeKeyBlock)[i]!) (loadBytes b.val)).setWidth 64⟩ := by
  refine result_eq (sound _ fun s e => ?_)
  obtain ⟨rd, wr⟩ := Entry.plain e ⟨rfl, rfl, rfl⟩
  have regs := e.args
  simp only [lowDesc, List.forall_mem_cons, Arg.At] at regs
  obtain ⟨⟨input, -⟩, ⟨keys, -⟩, -⟩ := regs
  have pre : LowPre n s := by
    refine ⟨?_, ?_⟩
    · rw [rd]
      simp only [lowDesc, refs, List.filterMap_cons, List.filterMap_nil, bytes_length, size_array, size_u8, hN] <;> rfl
    · rw [wr]
      rfl
  have block : row s.vg.mem (s.vg.gpr .rdi) 0 = loadBytes b.val :=
    row_of (xs := [b]) (by simpa using input) (i := 0) (by simp)
  obtain ⟨t, u, run, post⟩ := correct s pre
  rw [block] at post
  refine ⟨t, u, run, .of (changed := [.rax]) rfl ⟨rfl, rfl, rfl⟩ (fun r hr => post.gpr r (by simpa using hr))
    (congrArg (·.2.2.1) post.rest) fun a _ => congrFun post.mem a, fun r ⟨_, _, hr⟩ => ?_⟩
  rw [hr, ← cipher_congr (key_row hN keys), ← post.out]
  simp only [Returns.read]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  simp [show i < 64 from hi]

theorem decrypt_call {n : Nat} {N : Usize} (hN : N.val = n + 1) (small : N.val ≤ 15)
    {step last : BitVec 128 → BitVec 128 → BitVec 128} {code : Prog asm.I}
    (correct : ∀ s, Pre n s → ∃ t u, Exec asm.I code s t u ∧
      Post step last n (s.vg.gpr .rcx ++ s.vg.gpr .rax) s u)
    {out b : Std.Array U8 16#usize} {rk : Std.Array (Std.Array U8 16#usize) N}
    {rust : Result (Std.Array U8 16#usize)}
    (sound : Sound (CallDesc.call rust code (blockDesc small out b rk))) :
    rust = ok (storeBytes (cipher step last n (fun i => (rk.val.map decodeKeyBlock)[i]!) (loadBytes b.val))) := by
  refine result_eq (sound _ fun s e => ?_)
  obtain ⟨rd, wr⟩ := Entry.plain e ⟨rfl, rfl, rfl⟩
  have regs := e.args
  simp only [blockDesc, List.forall_mem_cons, Arg.At] at regs
  obtain ⟨-, lo, hi, ⟨keys, -⟩, -⟩ := regs
  have pre : Pre n s := by
    refine ⟨?_, ?_⟩
    · rw [rd]
      simp only [blockDesc, refs, List.filterMap_cons, List.filterMap_nil, bytes_length, size_array, size_u8, hN] <;> rfl
    · rw [wr]
      simp only [blockDesc, refMuts, List.filterMap_cons, List.filterMap_nil, bytes_length, size_array, size_u8] <;> rfl
  obtain ⟨t, u, run, post⟩ := correct s pre
  rw [lo, hi, words] at post
  refine ⟨t, u, run, ⟨fun r _ => congrFun post.gpr r, nofun, fun _ => ?_, fun _ => ?_, ?_, ?_⟩,
    fun r hr => post.result hN keys ?_⟩
  · exact congrArg (fun r => (r.1, r.2.1)) post.rest
  · exact congrArg (·.2.2.2) post.rest
  · exact congrArg (·.2.2.1) post.rest
  · intro a ha
    exact post.mem a fun w hw => ha w (by
      simp only [List.mem_singleton] at hw
      subst hw
      simp [blockDesc, Operands.owned, refMuts])
  · change bytes r = memoryBytes u.vg.mem (s.vg.gpr .rdi) _ ++ [] at hr
    simpa using hr

theorem invert_call {n : Nat} {N : Usize} (hN : N.val = n + 1) (small : N.val ≤ 15) {code : Prog asm.I}
    (correct : ∀ s, InvertPre n s → ∃ t u, Exec asm.I code s t u ∧ InvertPost n s u)
    {out rk : Std.Array (Std.Array U8 16#usize) N} {rust : Result (Std.Array (Std.Array U8 16#usize) N)}
    (sound : Sound (CallDesc.call rust code (invertDesc small out rk))) :
    rust ⦃ r => ∀ i ≤ n, (r.val.map decodeKeyBlock)[i]! = invKey (rk.val.map decodeKeyBlock) n i ⦄ := by
  refine sound _ fun s e => ?_
  obtain ⟨rd, wr⟩ := Entry.plain e ⟨rfl, rfl, rfl⟩
  have regs := e.args
  have shared := e.shared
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

theorem expand_call (alg : Algorithm) {L N : Usize} (hL : L.val = 4 * nk alg) (hN : N.val = nr alg + 1)
    (small : L.val ≤ 32) (keys : N.val ≤ 15) {out : Std.Array (Std.Array U8 16#usize) N} {key : Std.Array U8 L}
    {rust : Result (Std.Array (Std.Array U8 16#usize) N)}
    (sound : Sound (CallDesc.call rust (expand alg) (expandDesc small keys out key))) :
    rust ⦃ r => r.val.map decodeKeyBlock = keyToRoundKeys alg (seqNat8ToSeqNat32LE (spec.bvs key.val)) ⦄ := by
  refine sound _ fun s e => ?_
  obtain ⟨rd, wr⟩ := Entry.plain e ⟨rfl, rfl, rfl⟩
  have regs := e.args
  simp only [expandDesc, List.forall_mem_cons, Arg.At] at regs
  obtain ⟨-, ⟨held, -⟩, -⟩ := regs
  have size : (bytes key).length = 4 * nk alg := by simp [bytes_length, size_array, size_u8, hL]
  have room (x : Std.Array (Std.Array U8 16#usize) N) : (bytes x).length = 16 * (nr alg + 1) := by
    simp only [bytes_length, size_array, size_u8, hN]; rfl
  have pre : ExpandPre alg s := by
    refine ⟨?_, ?_⟩
    · rw [rd]
      simp only [expandDesc, refs, List.filterMap_cons, List.filterMap_nil, size]
    · rw [wr]
      simp only [expandDesc, refMuts, List.filterMap_cons, List.filterMap_nil, room]; rfl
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
    have read : memoryBytes s.vg.mem (s.vg.gpr .rdi) (4 * nk alg) = spec.bvs key.val := by
      rw [← size]; exact held.trans (flatMap_u8 key.val)
    have count : r.val.length = nr alg + 1 := by rw [r.property, hN]
    have schedule : (keyToRoundKeys alg (seqNat8ToSeqNat32LE (spec.bvs key.val))).length = nr alg + 1 := by
      simp [keyToRoundKeys_eq]
    refine List.ext_getElem (by rw [List.length_map, count, schedule]) fun i h1 h2 => ?_
    rw [List.getElem_map, ← getElem!_pos (keyToRoundKeys _ _) i h2, ← read, ← post.out i (by omega)]
    exact (row_of hr.symm (by simpa using h1)).symm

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

/-! ## The functions -/

variable (out b : Std.Array U8 16#usize)

private theorem length {N : Usize} {n : Nat} (rk : Std.Array (Std.Array U8 16#usize) N) (hN : N.val = n) :
    (rk.val.map decodeKeyBlock).length = n := by rw [List.length_map, rk.property, hN]

theorem aes128_encrypt_eq (rk : Std.Array (Std.Array U8 16#usize) 11#usize) :
    low.x86_64.aes.aes128_encrypt out b rk =
      ok (storeBytes (evalCipher .AES_128 (loadBytes b.val) (rk.val.map decodeKeyBlock))) := by
  rw [← cipher_eq .AES_128 _ (length rk rfl)]
  exact encrypt_call (n := 10) rfl (by decide) (encrypt_correct (.inl rfl)).1
    (sysv_x86_64_call.aesni (.aes128Encrypt out b rk))

theorem aes192_encrypt_eq (rk : Std.Array (Std.Array U8 16#usize) 13#usize) :
    low.x86_64.aes.aes192_encrypt out b rk =
      ok (storeBytes (evalCipher .AES_192 (loadBytes b.val) (rk.val.map decodeKeyBlock))) := by
  rw [← cipher_eq .AES_192 _ (length rk rfl)]
  exact encrypt_call (n := 12) rfl (by decide) (encrypt_correct (.inr (.inl rfl))).1
    (sysv_x86_64_call.aesni (.aes192Encrypt out b rk))

theorem aes256_encrypt_eq (rk : Std.Array (Std.Array U8 16#usize) 15#usize) :
    low.x86_64.aes.aes256_encrypt out b rk =
      ok (storeBytes (evalCipher .AES_256 (loadBytes b.val) (rk.val.map decodeKeyBlock))) := by
  rw [← cipher_eq .AES_256 _ (length rk rfl)]
  exact encrypt_call (n := 14) rfl (by decide) (encrypt_correct (.inr (.inr rfl))).1
    (sysv_x86_64_call.aesni (.aes256Encrypt out b rk))

theorem aes128_encrypt_words_eq (rk : Std.Array (Std.Array U8 16#usize) 11#usize) :
    low.x86_64.aes.aes128_encrypt_words out b rk =
      ok (storeBytes (evalCipher .AES_128 (loadBytes b.val) (rk.val.map decodeKeyBlock))) := by
  rw [← cipher_eq .AES_128 _ (length rk rfl)]
  exact encrypt_words_call (n := 10) rfl (by decide) (encrypt_words_correct (.inl rfl)).1
    (sysv_x86_64_call.aesni (.aes128EncryptWords out b rk))

theorem aes192_encrypt_words_eq (rk : Std.Array (Std.Array U8 16#usize) 13#usize) :
    low.x86_64.aes.aes192_encrypt_words out b rk =
      ok (storeBytes (evalCipher .AES_192 (loadBytes b.val) (rk.val.map decodeKeyBlock))) := by
  rw [← cipher_eq .AES_192 _ (length rk rfl)]
  exact encrypt_words_call (n := 12) rfl (by decide) (encrypt_words_correct (.inr (.inl rfl))).1
    (sysv_x86_64_call.aesni (.aes192EncryptWords out b rk))

theorem aes256_encrypt_words_eq (rk : Std.Array (Std.Array U8 16#usize) 15#usize) :
    low.x86_64.aes.aes256_encrypt_words out b rk =
      ok (storeBytes (evalCipher .AES_256 (loadBytes b.val) (rk.val.map decodeKeyBlock))) := by
  rw [← cipher_eq .AES_256 _ (length rk rfl)]
  exact encrypt_words_call (n := 14) rfl (by decide) (encrypt_words_correct (.inr (.inr rfl))).1
    (sysv_x86_64_call.aesni (.aes256EncryptWords out b rk))

theorem aes128_encrypt_low_eq (rk : Std.Array (Std.Array U8 16#usize) 11#usize) :
    low.x86_64.aes.aes128_encrypt_low b rk =
      ok ⟨(evalCipher .AES_128 (loadBytes b.val) (rk.val.map decodeKeyBlock)).setWidth 64⟩ := by
  rw [← cipher_eq .AES_128 _ (length rk rfl)]
  exact encrypt_low_call (n := 10) rfl (by decide) (encrypt_low_correct (.inl rfl)).1
    (sysv_x86_64_call.aesni (.aes128EncryptLow b rk))

theorem aes256_encrypt_low_eq (rk : Std.Array (Std.Array U8 16#usize) 15#usize) :
    low.x86_64.aes.aes256_encrypt_low b rk =
      ok ⟨(evalCipher .AES_256 (loadBytes b.val) (rk.val.map decodeKeyBlock)).setWidth 64⟩ := by
  rw [← cipher_eq .AES_256 _ (length rk rfl)]
  exact encrypt_low_call (n := 14) rfl (by decide) (encrypt_low_correct (.inr (.inr rfl))).1
    (sysv_x86_64_call.aesni (.aes256EncryptLow b rk))

theorem aes128_decrypt_eq (rk : Std.Array (Std.Array U8 16#usize) 11#usize) :
    low.x86_64.aes.aes128_decrypt out b rk =
      ok (storeBytes (eqInvCipher .AES_128 (loadBytes b.val) (rk.val.map decodeKeyBlock).reverse)) := by
  rw [← inverse_cipher_eq .AES_128 _ (length rk rfl)]
  exact decrypt_call (n := 10) rfl (by decide) (decrypt_correct (.inl rfl)).1
    (sysv_x86_64_call.aesni (.aes128Decrypt out b rk))

theorem aes192_decrypt_eq (rk : Std.Array (Std.Array U8 16#usize) 13#usize) :
    low.x86_64.aes.aes192_decrypt out b rk =
      ok (storeBytes (eqInvCipher .AES_192 (loadBytes b.val) (rk.val.map decodeKeyBlock).reverse)) := by
  rw [← inverse_cipher_eq .AES_192 _ (length rk rfl)]
  exact decrypt_call (n := 12) rfl (by decide) (decrypt_correct (.inr (.inl rfl))).1
    (sysv_x86_64_call.aesni (.aes192Decrypt out b rk))

theorem aes256_decrypt_eq (rk : Std.Array (Std.Array U8 16#usize) 15#usize) :
    low.x86_64.aes.aes256_decrypt out b rk =
      ok (storeBytes (eqInvCipher .AES_256 (loadBytes b.val) (rk.val.map decodeKeyBlock).reverse)) := by
  rw [← inverse_cipher_eq .AES_256 _ (length rk rfl)]
  exact decrypt_call (n := 14) rfl (by decide) (decrypt_correct (.inr (.inr rfl))).1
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

theorem aes128_expand_spec (out : Std.Array (Std.Array U8 16#usize) 11#usize) (key : Std.Array U8 16#usize) :
    low.x86_64.aes.aes128_expand out key ⦃ r =>
      r.val.map decodeKeyBlock = keyToRoundKeys .AES_128 (seqNat8ToSeqNat32LE (spec.bvs key.val)) ⦄ :=
  expand_call .AES_128 rfl rfl (by decide) (by decide) (sysv_x86_64_call.aesni (.aes128Expand out key))

theorem aes192_expand_spec (out : Std.Array (Std.Array U8 16#usize) 13#usize) (key : Std.Array U8 24#usize) :
    low.x86_64.aes.aes192_expand out key ⦃ r =>
      r.val.map decodeKeyBlock = keyToRoundKeys .AES_192 (seqNat8ToSeqNat32LE (spec.bvs key.val)) ⦄ :=
  expand_call .AES_192 rfl rfl (by decide) (by decide) (sysv_x86_64_call.aesni (.aes192Expand out key))

theorem aes256_expand_spec (out : Std.Array (Std.Array U8 16#usize) 15#usize) (key : Std.Array U8 32#usize) :
    low.x86_64.aes.aes256_expand out key ⦃ r =>
      r.val.map decodeKeyBlock = keyToRoundKeys .AES_256 (seqNat8ToSeqNat32LE (spec.bvs key.val)) ⦄ :=
  expand_call .AES_256 rfl rfl (by decide) (by decide) (sysv_x86_64_call.aesni (.aes256Expand out key))

end rind.x86_64.aesNi
