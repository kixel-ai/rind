module
public import Rind.AesModesBytes
public import Rind.ChaCha20Stream
public import Rind.Core.Num
public import Rind.Loop
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.modes

/-!
# Key streams a cursor resumes

AES-CTR and ChaCha20 each XOR a message with a key stream. `xorFrom` XORs it
from any byte of the stream, so a message's parts, each from where the last
ended, are the whole message's (`xorFrom_append`). `aesCtr_eq_xorFrom` and
`encrypt_eq_xorFrom` say so of SP 800-38A's and RFC 8439's modes, and
`xor_loop_spec` proves the loop that consumes a buffered block. Nothing here is
a target's. Each target's `AesCtrStreamApi` and `ChaCha20StreamApi` use it.
-/

namespace rind.stream

/-- `data` XORed with the key stream `ks` from byte `pos` on. -/
def xorFrom (ks : Nat → BitVec 8) (pos : Nat) (data : List (BitVec 8)) : List (BitVec 8) :=
  (List.range data.length).map fun i => data[i]! ^^^ ks (pos + i)

theorem length_xorFrom (ks : Nat → BitVec 8) (pos : Nat) (data : List (BitVec 8)) :
    (xorFrom ks pos data).length = data.length := by simp [xorFrom]

theorem xorFrom_nil (ks : Nat → BitVec 8) (pos : Nat) : xorFrom ks pos [] = [] := rfl

theorem xorFrom_append (ks : Nat → BitVec 8) (pos : Nat) (a b : List (BitVec 8)) :
    xorFrom ks pos (a ++ b) = xorFrom ks pos a ++ xorFrom ks (pos + a.length) b := by
  simp only [xorFrom, List.length_append, List.range_add, List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.1 hi
    simp [getElem!_def, List.getElem?_append_left hi]
  · refine List.map_congr_left fun i _ => ?_
    simp [getElem!_def, List.getElem?_append_right, Nat.add_assoc]

/-- Only the bytes of the key stream that the data reaches matter. -/
theorem xorFrom_congr {ks ks' : Nat → BitVec 8} {pos pos' : Nat} {data : List (BitVec 8)}
    (h : ∀ i < data.length, ks (pos + i) = ks' (pos' + i)) :
    xorFrom ks pos data = xorFrom ks' pos' data :=
  List.map_congr_left fun i hi => by rw [h i (List.mem_range.1 hi)]

/-- A list that is the data XORed with the key stream at every byte. -/
theorem eq_xorFrom {ks : Nat → BitVec 8} {pos : Nat} {data out : List (BitVec 8)}
    (hl : out.length = data.length) (h : ∀ i < data.length, out[i]! = data[i]! ^^^ ks (pos + i)) :
    out = xorFrom ks pos data := by
  refine List.ext_getElem (by rw [hl, length_xorFrom]) fun i h1 _ => ?_
  rw [← getElem!_pos out i h1, h i (by omega)]
  simp [xorFrom]

/-! ## The loop that consumes a buffered block, `mid::util::xor_keystream` -/

/-- `xor_keystream`'s loop body, as each family's translation spells it. -/
def xorBody (stream : Slice U8) (x : core.ops.range.Range Usize × Slice U8) :
    Result (ControlFlow (core.ops.range.Range Usize × Slice U8) (Slice U8)) := do
  let (o, iter1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize x.1
  match o with
  | none => ok (.done x.2)
  | some i =>
    let i1 ← Slice.index_usize stream i
    let i2 ← Slice.index_usize x.2 i
    let i3 ← lift (i2 ^^^ i1)
    let s ← Slice.update x.2 i i3
    ok (.cont (iter1, s))

theorem xor_loop_spec (ks : Nat → BitVec 8) (pos : Nat) (bytes stream : Slice U8)
    (iter : core.ops.range.Range Usize) (hs : iter.start.val = 0) (he : iter.end.val = bytes.length)
    (hlen : bytes.length ≤ stream.length)
    (hks : ∀ i < bytes.length, (stream.val[i]!).bv = ks (pos + i)) :
    loop (xorBody stream) (iter, bytes) ⦃ r =>
      r.length = bytes.length ∧ r.val.map (·.bv) = xorFrom ks pos (bytes.val.map (·.bv)) ⦄ := by
  have key : loop (xorBody stream) (iter, bytes) ⦃ r => r.length = bytes.length ∧ ∀ j < bytes.length,
      r.val[j]!.bv = bytes.val[j]!.bv ^^^ stream.val[j]!.bv ⦄ := by
    apply loop.spec_decr_nat (fun x => bytes.length - x.1.start.val)
      (fun x => x.1.start.val ≤ bytes.length ∧ x.1.end.val = bytes.length ∧
        x.2.length = bytes.length ∧ ∀ j < bytes.length, x.2.val[j]!.bv =
          if j < x.1.start.val then bytes.val[j]!.bv ^^^ stream.val[j]!.bv else bytes.val[j]!.bv)
    · rintro ⟨it, x⟩ ⟨h1, h2, h3, h4⟩
      simp only at h1 h2 h3 h4 ⊢
      unfold xorBody
      by_cases hlt : it.start.val < it.end.val
      · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
        subst ho
        have hi : it.start.val < bytes.length := by omega
        step*
        refine ⟨by omega, by rw [hen]; omega, by simp [s_post, h3], fun j hj => ?_, by omega⟩
        simp only [s_post, Slice.set_val_eq]
        have hxl : x.val.length = bytes.length := h3
        have hsl : stream.val.length = stream.length := rfl
        by_cases hj' : j = it.start.val
        · subst hj'
          have hx := h4 it.start.val hi
          have e1 : i1.bv = stream.val[it.start.val]!.bv := by
            rw [i1_post, getElem!_pos stream.val it.start.val (by omega)]
          have e2 : i2.bv = bytes.val[it.start.val]!.bv := by
            rw [i2_post, ← getElem!_pos x.val it.start.val (by omega), hx]; simp
          simp [getElem!_def, List.getElem?_set_self (show it.start.val < x.val.length by omega),
            i3_post1, e1, e2, hst]
        · have hne : (x.val.set it.start.val i3)[j]! = x.val[j]! := by
            simp [getElem!_def, List.getElem?_set_ne (Ne.symm hj')]
          rw [hne, h4 j hj, hst]
          split_ifs <;> first | rfl | (exfalso; omega)
      · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
        subst ho
        simp only [WP.spec_ok]
        refine ⟨h3, fun j hj => ?_⟩
        rw [h4 j hj]
        simp [show j < it.start.val by omega]
    · exact ⟨by simp [hs], he, rfl, fun j _ => by simp [hs]⟩
  · refine WP.spec_mono key ?_
    rintro r ⟨hr, h⟩
    refine ⟨hr, eq_xorFrom (by simpa using hr) fun i hi => ?_⟩
    have hi : i < bytes.length := by simpa using hi
    have hrl : r.val.length = bytes.length := hr
    have hbl : bytes.val.length = bytes.length := rfl
    have hx := h i hi
    rw [hks i hi, getElem!_pos r.val i (by omega), getElem!_pos bytes.val i (by omega)] at hx
    rw [getElem!_pos _ i (by simp; omega), getElem!_pos _ i (by simp; omega)]
    simpa using hx

/-- `usize::div_ceil`, as rounded-up natural-number division. -/
theorem div_ceil_spec (a b : Usize) (hb : 0 < b.val) :
    core.num.Usize.div_ceil a b ⦃ r => r.val = (a.val + b.val - 1) / b.val ⦄ := by
  rw [div_ceil_eq, dite_eq_right (by omega), WP.spec_ok, UScalar.ofNatCore_val_eq]

/-! ## AES-CTR -/

/-- Byte `i` of SP 800-38A's CTR key stream, as `aesCtr` spells it. -/
def aesStream (alg : Algorithm) (key : List (BitVec 8)) (m : Nat) (t0 : List (BitVec 8)) (i : Nat) :
    BitVec 8 :=
  (aesBlock alg key (be128 (ctrBlock m (ofBe t0) (i / 16))))[i % 16]!

theorem aesCtr_eq_xorFrom (alg : Algorithm) (key : List (BitVec 8)) (m : Nat) (t0 data : List (BitVec 8)) :
    aesCtr alg key m t0 data = xorFrom (aesStream alg key m t0) 0 data := by
  simp [aesCtr, xorFrom, aesStream]

/-- Short of the wrap, the counter block is the first one plus the count. -/
theorem ctrBlock_eq_add {m t q : Nat} (h : t % 2 ^ m + q < 2 ^ m) : ctrBlock m t q = t + q := by
  rw [ctrBlock, Nat.mod_eq_of_lt h]
  have := Nat.div_add_mod' t (2 ^ m)
  omega

theorem ctrBlock_add (m t q j : Nat) : ctrBlock m (ctrBlock m t q) j = ctrBlock m t (q + j) := by
  have hp : 0 < 2 ^ m := Nat.two_pow_pos m
  have h1 : ctrBlock m t q / 2 ^ m = t / 2 ^ m := by
    rw [ctrBlock, Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt (Nat.mod_lt _ hp), Nat.zero_add]
  have h2 : ctrBlock m t q % 2 ^ m = (t % 2 ^ m + q) % 2 ^ m := by
    rw [ctrBlock, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]
  unfold ctrBlock at h1 h2 ⊢
  rw [h1, h2, Nat.mod_add_mod, Nat.add_assoc]

/-- CTR from the counter block `q` blocks on is the same key stream from byte
`16 * q`. -/
theorem aesCtr_resume (alg : Algorithm) (key : List (BitVec 8)) (m : Nat) (t0 t1 data : List (BitVec 8))
    (q : Nat) (h : ofBe t0 % 2 ^ m + q < 2 ^ m) (h1 : ofBe t1 = ofBe t0 + q) :
    aesCtr alg key m t1 data = xorFrom (aesStream alg key m t0) (16 * q) data := by
  rw [aesCtr_eq_xorFrom]
  refine xorFrom_congr fun i _ => ?_
  rw [aesStream, aesStream, h1, ← ctrBlock_eq_add h, ctrBlock_add, Nat.zero_add,
    show (16 * q + i) / 16 = q + i / 16 by omega, show (16 * q + i) % 16 = i % 16 by omega]

/-- Byte `j` of the key stream's block `q`. -/
theorem aesStream_block (alg : Algorithm) (key : List (BitVec 8)) (m : Nat) (t0 : List (BitVec 8))
    (q j : Nat) (hj : j < 16) (h : ofBe t0 % 2 ^ m + q < 2 ^ m) :
    aesStream alg key m t0 (16 * q + j) = (aesBlock alg key (be128 (ofBe t0 + q)))[j]! := by
  rw [aesStream, show (16 * q + j) / 16 = q by omega, show (16 * q + j) % 16 = j by omega, ctrBlock_eq_add h]

/-! ## ChaCha20 -/

open rind.spec

/-- The counter's little-endian bytes, ahead of anything, read back as a word. -/
theorem le32_toLEBytes (x : BitVec 32) (N : List (BitVec 8)) :
    chacha20.le32 (x.toLEBytes ++ N)[0]! (x.toLEBytes ++ N)[1]! (x.toLEBytes ++ N)[2]!
      (x.toLEBytes ++ N)[3]! = x := by
  have hT : x.toLEBytes.length = 4 := by simp [BitVec.toLEBytes_length]
  obtain ⟨b0, b1, b2, b3, hb⟩ : ∃ b0 b1 b2 b3, x.toLEBytes = [b0, b1, b2, b3] := by
    match x.toLEBytes, hT with
    | [b0, b1, b2, b3], _ => exact ⟨_, _, _, _, rfl⟩
  have h : ∀ l, l = x.toLEBytes → (BitVec.fromLEBytes l).toNat = x.toNat := by
    rintro l rfl
    rw [BitVec.fromLEBytes_toLEBytes (by decide : 32 % 8 = 0) x, BitVec.toNat_cast]
  replace h := h _ hb.symm
  rw [hb]
  change chacha20.le32 b0 b1 b2 b3 = x
  exact BitVec.eq_of_toNat_eq h

/-- Byte `i` of RFC 8439's key stream from the block counter `c`. -/
def chachaStream (key : List (BitVec 8)) (c : chacha20.Word) (nonce : List (BitVec 8)) (i : Nat) : BitVec 8 :=
  (chacha20.block key (c + BitVec.ofNat 32 (i / 64)) nonce)[i % 64]!

theorem getElem?_flatMap_blocks (f : Nat → List (BitVec 8)) (hf : ∀ j, (f j).length = 64) :
    ∀ n i, i < 64 * n → ((List.range n).flatMap f)[i]? = (f (i / 64))[i % 64]?
  | 0, i, h => by omega
  | n + 1, i, h => by
    have hl : ((List.range n).flatMap f).length = 64 * n := by
      simp [List.length_flatMap, hf, Nat.mul_comm]
    rw [List.range_succ, List.flatMap_append]
    by_cases hi : i < 64 * n
    · rw [List.getElem?_append_left (by omega), getElem?_flatMap_blocks f hf n i hi]
    · rw [List.getElem?_append_right (by omega), hl, List.flatMap_singleton,
        show i / 64 = n by omega, show i % 64 = i - 64 * n by omega]

theorem encrypt_eq_xorFrom (key nonce data : List (BitVec 8)) (c : chacha20.Word) (hk : key.length = 32)
    (hn : nonce.length = 12) :
    chacha20.encrypt key c nonce data = xorFrom (chachaStream key c nonce) 0 data := by
  have hb : ∀ j, (chacha20.block key (c + BitVec.ofNat 32 j) nonce).length = 64 :=
    fun j => s2n.length_block _ _ _ hk hn
  have hl : ((List.range ((data.length + 63) / 64)).flatMap fun j =>
      chacha20.block key (c + BitVec.ofNat 32 j) nonce).length = 64 * ((data.length + 63) / 64) := by
    simp [List.length_flatMap, hb, Nat.mul_comm]
  rw [chacha20stream.encrypt_eq_zipWith key nonce data c hk hn ((data.length + 63) / 64) (by omega)]
  refine eq_xorFrom (by rw [List.length_zipWith, hl]; omega) fun i hi => ?_
  have hs := getElem?_flatMap_blocks (fun j => chacha20.block key (c + BitVec.ofNat 32 j) nonce) hb
    ((data.length + 63) / 64) i (by omega)
  have hm : i % 64 < (chacha20.block key (c + BitVec.ofNat 32 (i / 64)) nonce).length := by rw [hb]; omega
  rw [List.getElem?_eq_getElem hm] at hs
  simp [getElem!_def, List.getElem?_zipWith, hs, List.getElem?_eq_getElem hi, chachaStream,
    List.getElem?_eq_getElem hm]

/-- Encryption from the block counter `q` blocks on is the same key stream
from byte `64 * q`. -/
theorem encrypt_resume (key nonce data : List (BitVec 8)) (c : chacha20.Word) (q : Nat)
    (hk : key.length = 32) (hn : nonce.length = 12) :
    chacha20.encrypt key (c + BitVec.ofNat 32 q) nonce data =
      xorFrom (chachaStream key c nonce) (64 * q) data := by
  rw [encrypt_eq_xorFrom key nonce data _ hk hn]
  refine xorFrom_congr fun i _ => ?_
  rw [chachaStream, chachaStream, Nat.zero_add, show (64 * q + i) / 64 = q + i / 64 by omega,
    show (64 * q + i) % 64 = i % 64 by omega, BitVec.ofNat_add, BitVec.add_assoc]

/-- Byte `j` of the key stream's block `q`. -/
theorem chachaStream_block (key nonce : List (BitVec 8)) (c : chacha20.Word) (q j : Nat) (hj : j < 64) :
    chachaStream key c nonce (64 * q + j) = (chacha20.block key (c + BitVec.ofNat 32 q) nonce)[j]! := by
  rw [chachaStream, show (64 * q + j) / 64 = q by omega, show (64 * q + j) % 64 = j by omega]

end rind.stream
