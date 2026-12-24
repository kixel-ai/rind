module
public import Rind.HaclAes
public import Rind.AesModes
import Rind.AesSbox
import Rind.AesModesBytes
@[expose] public section

/-!
# HACL*'s AES and CTR are Vale's AES and rind's 128-bit-counter CTR

`aesEncryptBlock_eq` proves `Rind.HaclAes`'s transliteration of HACL*'s
`Spec.AES` AES-128 and AES-256, key expansion and cipher, equal to Vale's
`aes_encrypt_LE`, as `Rind.Aes`'s `aesBlock` reads it. The S-box is the
`Rind.AesSbox` table, `fmul` by two and three is `xtime`, and each key
expansion step is `Rind.Aes`'s `nextKey` of Vale's schedule. HACL*'s
`aes_keygen_assist` never sets byte 5 and sets byte 6 twice, but both callers
then overwrite bytes 0 to 7.

`counterMode_eq` proves HACL*'s `Spec.Agile.CTR.counter_mode` for AES-128 and
AES-256 rind's `aesCtr128` from the nonce zero-padded to a block, and
`counterMode_eq_aesCtr` the same of `aesCtr` counting all 128 bits, for keys
of HACL*'s lengths, nonces of at most 16 bytes, and fewer than `2^32` bytes,
which HACL*'s types require.
-/

namespace rind.hacl

open rind.vale rind.simd rind.modes

/-! ## The field: `sub_byte` is the S-box, and `fmul` by two and three is `xtime` -/

private theorem fexp_one (a : BitVec 8) : fexp a 1 = a := by rw [fexp]; simp

private theorem fexp_odd (a : BitVec 8) {k : Nat} (hk : 1 ≤ k) :
    fexp a (2 * k + 1) = fmul a (fmul (fexp a k) (fexp a k)) := by
  rw [fexp, dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    show (2 * k + 1) / 2 = k by omega]

private theorem fexp_even (a : BitVec 8) {k : Nat} (hk : 2 ≤ k) :
    fexp a (2 * k) = fmul (fexp a k) (fexp a k) := by
  rw [fexp, dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    show 2 * k / 2 = k by omega]

/-- `finv`'s squarings and products, unrolled from `fexp`'s recursion, which the
kernel would otherwise reduce through well-founded recursion. -/
private def finvChain (a : BitVec 8) : BitVec 8 :=
  let e3 := fmul a (fmul a a)
  let e7 := fmul a (fmul e3 e3)
  let e15 := fmul a (fmul e7 e7)
  let e31 := fmul a (fmul e15 e15)
  let e63 := fmul a (fmul e31 e31)
  let e127 := fmul a (fmul e63 e63)
  fmul e127 e127

private theorem finv_eq (a : BitVec 8) : finv a = finvChain a := by
  rw [finv, show 254 = 2 * 127 from rfl, fexp_even a (by decide), show 127 = 2 * 63 + 1 from rfl,
    fexp_odd a (by decide), show 63 = 2 * 31 + 1 from rfl, fexp_odd a (by decide),
    show 31 = 2 * 15 + 1 from rfl, fexp_odd a (by decide), show 15 = 2 * 7 + 1 from rfl,
    fexp_odd a (by decide), show 7 = 2 * 3 + 1 from rfl, fexp_odd a (by decide),
    show 3 = 2 * 1 + 1 from rfl, fexp_odd a (by decide), fexp_one]
  rfl

private def subByteChain (input : BitVec 8) : BitVec 8 :=
  let s := finvChain input
  s ^^^ (s.rotateLeft 1 ^^^ (s.rotateLeft 2 ^^^ (s.rotateLeft 3 ^^^ (s.rotateLeft 4 ^^^ toElem 99))))

/-- `sub_byte` is FIPS 197's Figure 7, checked on all 256 bytes. -/
private theorem subByte_tree (c : BitVec 8) : subByte c = rind.vale.sboxTree c := by
  have all : ∀ i : Fin 256, let x := BitVec.ofNat 8 i.val
      subByteChain x = rind.vale.sboxTree x := by decide +kernel
  have := all ⟨c.toNat, c.isLt⟩
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  rw [subByte, finv_eq]; exact this

private theorem fmul_two (c : BitVec 8) : fmul c two = rind.vale.xtime c := by
  have all : ∀ i : Fin 256, let x := BitVec.ofNat 8 i.val
      fmul x two = rind.vale.xtime x := by decide +kernel
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using all ⟨c.toNat, c.isLt⟩

private theorem fmul_three (c : BitVec 8) : fmul c three = rind.vale.xtime c ^^^ c := by
  have all : ∀ i : Fin 256, let x := BitVec.ofNat 8 i.val
      fmul x three = rind.vale.xtime x ^^^ x := by decide +kernel
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using all ⟨c.toNat, c.isLt⟩

/-! ## The round: HACL*'s steps on a block's bytes are Vale's on its `quad32` -/

private theorem bytes_lit (q : Quad32) :
    leQuad32ToBytes q = [byte q 0, byte q 1, byte q 2, byte q 3, byte q 4, byte q 5, byte q 6, byte q 7,
      byte q 8, byte q 9, byte q 10, byte q 11, byte q 12, byte q 13, byte q 14, byte q 15] := rfl

private theorem subBytes_bytes (q : Quad32) :
    rind.hacl.subBytes (leQuad32ToBytes q) = leQuad32ToBytes (rind.vale.subBytes q) := by
  simp (disch := decide) only [bytes_lit, rind.hacl.subBytes, byte_subBytes, List.map_cons, List.map_nil,
    subByte_tree, ← sbox_eq_tree]

private theorem shiftRows_bytes (q : Quad32) :
    rind.hacl.shiftRows (leQuad32ToBytes q) = leQuad32ToBytes (rind.vale.shiftRows q) := by
  simp (disch := decide) only [bytes_lit, byte_shiftRows]
  rfl

private theorem mixColumns_bytes (q : Quad32) :
    rind.hacl.mixColumns (leQuad32ToBytes q) = leQuad32ToBytes (rind.vale.mixColumns q) := by
  simp (disch := decide) only [bytes_lit, mixColumns_eq, fips197MixColumns, byte_ofBytes]
  simp only [rind.hacl.mixColumns, rind.hacl.mixColumn, mix4, fadd, fmul_two, fmul_three]
  simp [BitVec.xor_assoc]

private theorem xorBlock_bytes (x y : Quad32) :
    xorBlock (leQuad32ToBytes x) (leQuad32ToBytes y) = leQuad32ToBytes (x ^^^ y) :=
  (leQuad32ToBytes_xor x y).symm

private theorem aesEnc_bytes (k s : Quad32) :
    aesEnc (leQuad32ToBytes k) (leQuad32ToBytes s) = leQuad32ToBytes (evalRound s k) := by
  simp only [aesEnc, subBytes_bytes, shiftRows_bytes, mixColumns_bytes, addRoundKey, xorBlock_bytes, evalRound]

private theorem aesEncLast_bytes (k s : Quad32) :
    aesEncLast (leQuad32ToBytes k) (leQuad32ToBytes s) =
      leQuad32ToBytes (rind.vale.shiftRows (rind.vale.subBytes s) ^^^ k) := by
  simp only [aesEncLast, subBytes_bytes, shiftRows_bytes, addRoundKey, xorBlock_bytes]

/-! ## The key schedule: each HACL* step is `nextKey` -/

/-- `key_expansion_step`'s shifted copy is the block shifted up a word. -/
private theorem shift32_bytes (k : Quad32) :
    updateSub (create 16 (toElem 0)) 4 12 (sub (leQuad32ToBytes k) 0 12) = leQuad32ToBytes (k <<< 32) := by
  simp (disch := decide) only [bytes_lit, byte_shl]
  rfl

/-- `key_expansion_step`'s three shifted XORs are `xorPrefix`'s two. -/
private theorem xorPrefix_steps (k : Quad32) :
    (k ^^^ k <<< 32 ^^^ (k ^^^ k <<< 32) <<< 32) ^^^ (k ^^^ k <<< 32 ^^^ (k ^^^ k <<< 32) <<< 32) <<< 32 =
      xorPrefix k := by
  have h2 : k ^^^ k <<< 32 ^^^ (k ^^^ k <<< 32) <<< 32 = k ^^^ k <<< 64 := by
    rw [BitVec.shiftLeft_xor_distrib, ← BitVec.shiftLeft_add, BitVec.xor_assoc,
      ← BitVec.xor_assoc (k <<< 32), BitVec.xor_self, BitVec.zero_xor]
  have h3 : k <<< 64 <<< 32 = k <<< 32 <<< 64 := by rw [← BitVec.shiftLeft_add, ← BitVec.shiftLeft_add]
  rw [h2, xorPrefix, BitVec.shiftLeft_xor_distrib, BitVec.shiftLeft_xor_distrib, h3, BitVec.xor_assoc,
    BitVec.xor_assoc, ← BitVec.xor_assoc (k <<< 64), BitVec.xor_comm (k <<< 64) (k <<< 32), BitVec.xor_assoc]

private theorem keyExpansionStep_bytes (t a : Quad32) :
    keyExpansionStep (leQuad32ToBytes t) (leQuad32ToBytes a) = leQuad32ToBytes (xorPrefix t ^^^ a) := by
  simp only [keyExpansionStep, shift32_bytes, xorBlock_bytes, xorPrefix_steps]

private theorem wbyte_setWidth (r : BitVec 8) {b : Nat} (hb : b < 4) :
    wbyte (r.setWidth 32) b = if b = 0 then r else 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [wbyte, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, BitVec.getLsbD_setWidth]
  interval_cases b <;> simp
  all_goals first | (intro; omega) | (intro; exact BitVec.getLsbD_of_ge _ _ (by omega))

/-- `keygen_assist0`: `RotWord` and `SubWord` of the last word, plus `rcon`, in all four. -/
private theorem keygenAssist0_bytes (rcon : BitVec 8) (t : Quad32) :
    keygenAssist0 rcon (leQuad32ToBytes t) =
      leQuad32ToBytes (ofLanes32 fun _ => subWord (rotWord (lane32 t 3)) ^^^ rcon.setWidth 32) := by
  simp (disch := decide) only [bytes_lit, byte_ofLanes32, wbyte_xor, wbyte_subWord, wbyte_rotWord, wbyte_lane32,
    wbyte_setWidth]
  simp only [keygenAssist0, aesKeygenAssist, updateSub, sub, slice, create, subByte_tree, ← sbox_eq_tree]
  simp [BitVec.xor_comm]

/-- `keygen_assist1`: `SubWord` of the last word in all four. -/
private theorem keygenAssist1_bytes (t : Quad32) :
    keygenAssist1 (leQuad32ToBytes t) = leQuad32ToBytes (ofLanes32 fun _ => subWord (lane32 t 3)) := by
  simp (disch := decide) only [bytes_lit, byte_ofLanes32, wbyte_subWord, wbyte_lane32]
  simp only [keygenAssist1, aesKeygenAssist, updateSub, sub, slice, create, subByte_tree, ← sbox_eq_tree]
  simp

/-! ## The expanded key: round keys' bytes, one after another -/

/-- Round keys `f 0` to `f (n - 1)`, as bytes, one after another. -/
private def flat (n : Nat) (f : Nat → Quad32) : List (BitVec 8) :=
  (List.range n).flatMap fun r => leQuad32ToBytes (f r)

private theorem length_bytes (q : Quad32) : (leQuad32ToBytes q).length = 16 := by simp [leQuad32ToBytes]

private theorem flat_succ (n : Nat) (f : Nat → Quad32) :
    flat (n + 1) f = flat n f ++ leQuad32ToBytes (f n) := by
  simp [flat, List.range_succ, List.flatMap_append]

private theorem length_flat (n : Nat) (f : Nat → Quad32) : (flat n f).length = 16 * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [flat_succ, List.length_append, ih, length_bytes]; omega

private theorem sub_flat_append {n r : Nat} (f : Nat → Quad32) (l : List (BitVec 8)) (h : r < n) :
    sub (flat n f ++ l) (16 * r) 16 = leQuad32ToBytes (f r) := by
  induction n generalizing l with
  | zero => omega
  | succ n ih =>
    rw [flat_succ, List.append_assoc]
    by_cases hr : r < n
    · exact ih _ hr
    · have : r = n := by omega
      subst this
      simp only [sub, slice, Nat.add_sub_cancel_left]
      rw [List.drop_append_of_le_length (by rw [length_flat]), List.drop_of_length_le (by rw [length_flat]),
        List.nil_append, List.take_append_of_le_length (by rw [length_bytes]),
        List.take_of_length_le (by rw [length_bytes])]

private theorem sub_flat {n r : Nat} (f : Nat → Quad32) (h : r < n) :
    sub (flat n f) (16 * r) 16 = leQuad32ToBytes (f r) := by
  rw [← sub_flat_append f [] h, List.append_nil]

private theorem updateSub_flat (n m : Nat) (f : Nat → Quad32) (z : BitVec 8) :
    updateSub (flat n f ++ create (16 * (m + 1)) z) (16 * n) 16 (leQuad32ToBytes (f n)) =
      flat (n + 1) f ++ create (16 * m) z := by
  simp only [updateSub, slice, Nat.sub_zero, List.drop_zero, flat_succ, List.append_assoc, create,
    List.take_append, List.drop_append, length_flat,
    List.length_append, List.length_replicate,
    List.drop_of_length_le (by rw [length_flat]; omega : (flat n f).length ≤ 16 * n + 16),
    List.drop_replicate, List.take_replicate, Nat.sub_self, List.nil_append]
  rw [List.take_of_length_le (by rw [length_flat]), show min 0 (16 * (m + 1) - (0 - 16 * n)) = 0 by omega,
    show min (16 * n + 16 * (m + 1) - (16 * n + 16)) (16 * (m + 1) - (16 * n + 16 - 16 * n)) = 16 * m by omega]
  rfl

private theorem aesRcon_eq {r : Nat} (h : r < 10) : aesRcon r = (rconSpec (r + 1)).setWidth 32 := by
  interval_cases r <;> decide +kernel

private theorem lane32_roundKey (alg : Algorithm) (key : List (BitVec 32)) (r : Nat) :
    lane32 (roundKey alg key r) 3 = keyWord alg key (4 * r + 3) :=
  (lane32_mkfour _ _ _ _).2.2.2

/-- One round key of AES-128's schedule, as HACL*'s loop computes it. -/
private theorem step128 (key : List (BitVec 32)) {r : Nat} (h : r < 10) :
    keyExpansionStep (leQuad32ToBytes (roundKey .AES_128 key r))
        (keygenAssist0 (rconSpec (r + 1)) (leQuad32ToBytes (roundKey .AES_128 key r))) =
      leQuad32ToBytes (roundKey .AES_128 key (r + 1)) := by
  rw [keygenAssist0_bytes, keyExpansionStep_bytes, nextKey_eq, roundKey128_succ, lane32_roundKey, aesRcon_eq h]

private theorem step256_even (key : List (BitVec 32)) {s : Nat} (h : s < 7) :
    keyExpansionStep (leQuad32ToBytes (roundKey .AES_256 key (2 * s)))
        (keygenAssist0 (rconSpec (s + 1)) (leQuad32ToBytes (roundKey .AES_256 key (2 * s + 1)))) =
      leQuad32ToBytes (roundKey .AES_256 key (2 * s + 2)) := by
  rw [keygenAssist0_bytes, keyExpansionStep_bytes, nextKey_eq, roundKey256_even, aesRcon_eq (by omega)]

private theorem step256_odd (key : List (BitVec 32)) (s : Nat) :
    keyExpansionStep (leQuad32ToBytes (roundKey .AES_256 key (2 * s + 1)))
        (keygenAssist1 (leQuad32ToBytes (roundKey .AES_256 key (2 * s + 2)))) =
      leQuad32ToBytes (roundKey .AES_256 key (2 * s + 3)) := by
  rw [keygenAssist1_bytes, keyExpansionStep_bytes, nextKey_eq, roundKey256_odd]

/-- Round key `q`'s bytes are the key's from `16 q`, while within the key. -/
private theorem roundKey_key (alg : Algorithm) (key : List (BitVec 8)) {q : Nat} (hq : 4 * q + 3 < nk alg)
    (hl : 16 * q + 16 ≤ key.length) :
    leQuad32ToBytes (roundKey alg (seqNat8ToSeqNat32LE key) q) = sub key (16 * q) 16 := by
  have hs : (sub key (16 * q) 16).length = 16 := by simp [sub, slice]; omega
  rw [← leQuad32ToBytes_leBytesToQuad32 _ hs]
  congr 1
  rw [load_words key (sub key (16 * q) 16) q hl (fun i hi => by simp [sub, slice, List.getElem!_eq_getElem?_getD, hi]),
    roundKey, keyWord_key _ _ (by omega), keyWord_key _ _ (by omega), keyWord_key _ _ (by omega),
    keyWord_key _ _ (by omega)]

private theorem aes128KeyExpansion_eq (key : List (BitVec 8)) (hk : key.length = 16) :
    aes128KeyExpansion key = flat 11 (roundKey .AES_128 (seqNat8ToSeqNat32LE key)) := by
  set rk := roundKey .AES_128 (seqNat8ToSeqNat32LE key)
  have init : updateSub (create (11 * 16) (toElem 0)) 0 16 key = flat 1 rk ++ create (16 * 10) (toElem 0) := by
    have h0 : leQuad32ToBytes (rk 0) = key := by
      rw [roundKey_key _ _ (by decide) (by omega)]; simp [sub, slice, hk]
    simp only [updateSub, slice, create, flat, List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil, h0]
    rw [Nat.sub_self, List.take_zero, List.nil_append, List.length_replicate, List.drop_replicate,
      List.take_replicate]
    congr 2
  have loop : ∀ j ≤ 10, repeati j (fun i kex =>
        let p := sub kex (i * 16) 16
        let a := keygenAssist0 (rconSpec (i + 1)) p
        let n := keyExpansionStep p a
        updateSub kex ((i + 1) * 16) 16 n) (flat 1 rk ++ create (16 * 10) (toElem 0)) =
      flat (j + 1) rk ++ create (16 * (10 - j)) (toElem 0) := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [repeati, ih (by omega)]
      simp only
      rw [Nat.mul_comm j 16, sub_flat_append _ _ (by omega), step128 _ (by omega), Nat.mul_comm (j + 1) 16,
        show 10 - j = (10 - (j + 1)) + 1 by omega, updateSub_flat]
  rw [aes128KeyExpansion]
  simp only
  rw [init, loop 10 (le_refl _)]
  simp [create]

private theorem aes256KeyExpansion_eq (key : List (BitVec 8)) (hk : key.length = 32) :
    aes256KeyExpansion key = flat 15 (roundKey .AES_256 (seqNat8ToSeqNat32LE key)) := by
  set rk := roundKey .AES_256 (seqNat8ToSeqNat32LE key)
  have init : updateSub (create (15 * 16) (toElem 0)) 0 32 key = flat 2 rk ++ create (16 * 13) (toElem 0) := by
    have h0 : flat 2 rk = key := by
      rw [flat_succ, flat_succ, show flat 0 rk = [] from rfl, List.nil_append]
      have k0 := roundKey_key .AES_256 key (q := 0) (by decide) (by omega)
      have k1 := roundKey_key .AES_256 key (q := 1) (by decide) (by omega)
      rw [k0, k1]
      simp only [sub, slice, Nat.mul_zero, Nat.mul_one, Nat.add_sub_cancel_left, List.drop_zero, Nat.zero_add]
      rw [List.take_of_length_le (l := List.drop 16 key) (by simp [hk]), List.take_append_drop]
    simp only [updateSub, slice, create, h0]
    rw [Nat.sub_self, List.take_zero, List.nil_append, List.length_replicate, List.drop_replicate,
      List.take_replicate]
    congr 2
  have loop : ∀ j ≤ 6, repeati j (fun i keyEx =>
        let p0 := sub keyEx (2 * i * 16) 16
        let p1 := sub keyEx ((2 * i + 1) * 16) 16
        let a0 := keygenAssist0 (rconSpec (i + 1)) p1
        let n0 := keyExpansionStep p0 a0
        let a1 := keygenAssist1 n0
        let n1 := keyExpansionStep p1 a1
        let keyEx := updateSub keyEx ((2 * i + 2) * 16) 16 n0
        updateSub keyEx ((2 * i + 3) * 16) 16 n1) (flat 2 rk ++ create (16 * 13) (toElem 0)) =
      flat (2 * j + 2) rk ++ create (16 * (13 - 2 * j)) (toElem 0) := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [repeati, ih (by omega)]
      simp only
      rw [Nat.mul_comm (2 * j) 16, sub_flat_append _ _ (by omega), Nat.mul_comm (2 * j + 1) 16,
        sub_flat_append _ _ (by omega), step256_even _ (by omega), step256_odd, Nat.mul_comm (2 * j + 2) 16,
        show 13 - 2 * j = (12 - 2 * j) + 1 by omega, updateSub_flat, Nat.mul_comm (2 * j + 3) 16,
        show 12 - 2 * j = (13 - 2 * (j + 1)) + 1 by omega, updateSub_flat,
        show 2 * j + 2 + 1 + 1 = 2 * (j + 1) + 2 by omega]
  rw [aes256KeyExpansion]
  simp only
  rw [init, loop 6 (le_refl _)]
  rw [show 12 * 16 = 16 * (2 * 6) by rfl, sub_flat_append _ _ (by omega), show 13 * 16 = 16 * (2 * 6 + 1) by rfl,
    sub_flat_append _ _ (by omega), step256_even _ (by omega), show 14 * 16 = 16 * (2 * 6 + 2) by rfl,
    show 16 * (13 - 2 * 6) = 16 * (0 + 1) by rfl, updateSub_flat]
  simp [create]

/-! ## The cipher -/

/-- Vale's name for a HACL* AES variant. -/
def Variant.alg : Variant → Algorithm
  | .AES128 => .AES_128
  | .AES256 => .AES_256

private theorem numRounds_eq (v : Variant) : numRounds v = nr v.alg := by cases v <;> rfl

private theorem sub_sub_eq {α : Type} (l : List α) {a b c d : Nat} (h : c + d ≤ b) :
    sub (sub l a b) c d = sub l (a + c) d := by
  simp only [sub, slice, Nat.add_sub_cancel_left, List.drop_take, List.take_take, List.drop_drop]
  congr 1; omega

private theorem aesEncryptBlock_flat (v : Variant) (rk : Nat → Quad32) (s : Quad32) :
    aesEncryptBlock v (flat (numRounds v + 1) rk) (leQuad32ToBytes s) =
      leQuad32ToBytes (evalCipher v.alg s ((List.range (numRounds v + 1)).map rk)) := by
  have hn : 1 ≤ numRounds v := by cases v <;> decide
  have rounds : ∀ s, ∀ n ≤ numRounds v - 1, repeati n
      (fun i => aesEnc (sub (sub (flat (numRounds v + 1) rk) 16 ((numRounds v - 1) * 16)) (16 * i) 16))
      (leQuad32ToBytes s) = leQuad32ToBytes (evalRounds s ((List.range (numRounds v + 1)).map rk) n) := by
    intro s n hn'
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [repeati, ih (by omega), sub_sub_eq _ (by omega), show 16 + 16 * n = 16 * (n + 1) by omega,
        sub_flat _ (by omega), aesEnc_bytes, evalRounds, getElem!_range_map _ (by omega)]
  simp only [aesEncryptBlock, aesEncRounds]
  rw [show slice (flat (numRounds v + 1) rk) 0 16 = sub (flat (numRounds v + 1) rk) (16 * 0) 16 by
      simp [sub], sub_flat _ (by omega), addRoundKey, xorBlock_bytes, rounds _ _ (le_refl _),
    Nat.mul_comm (numRounds v) 16, sub_flat _ (by omega),
    aesEncLast_bytes, evalCipher, ← numRounds_eq, getElem!_range_map _ (by omega),
    getElem!_range_map _ (by omega)]

private theorem aesKeyExpansion_eq (v : Variant) (key : List (BitVec 8)) (hk : key.length = keySize v) :
    aesKeyExpansion v key = flat (numRounds v + 1) (roundKey v.alg (seqNat8ToSeqNat32LE key)) := by
  cases v
  · exact aes128KeyExpansion_eq key hk
  · exact aes256KeyExpansion_eq key hk

/-- HACL*'s AES-128 and AES-256 encryption is Vale's. -/
theorem aesEncryptBlock_eq (v : Variant) (key block : List (BitVec 8)) (hk : key.length = keySize v)
    (hb : block.length = 16) :
    aesEncryptBlock v (aesKeyExpansion v key) block = aesBlock v.alg key block := by
  rw [aesKeyExpansion_eq v key hk, ← leQuad32ToBytes_leBytesToQuad32 block hb, aesEncryptBlock_flat, aesBlock,
    leQuad32ToBytes_leBytesToQuad32 block hb, aesEncrypt, keyToRoundKeys_eq, numRounds_eq]

/-! ## Counter mode -/

private theorem natFromBytesBe_eq (l : List (BitVec 8)) : natFromBytesBe l = ofBe l := by
  induction l using List.reverseRecOn with
  | nil => rw [natFromBytesBe]; rfl
  | append_singleton l x ih =>
    rw [natFromBytesBe, dite_eq_right (by simp), ofBe_append, ← ih]
    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel, List.take_left',
      List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
    simp [ofBe]; ring

private theorem natToBytesBe_eq (len n : Nat) :
    natToBytesBe len n = (List.range len).map fun i => BitVec.ofNat 8 (n / 256 ^ (len - 1 - i)) := by
  induction len generalizing n with
  | zero => rfl
  | succ len ih =>
    rw [natToBytesBe, ih, List.range_succ, List.map_append, List.map_singleton]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Nat.div_one, show (2 : Nat) ^ 8 = 256 by rfl]
    congr 1
    · apply List.map_congr_left; intro i hi
      simp only [List.mem_range] at hi
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      congr 3; omega
    · simp only [List.cons.injEq, and_true]
      apply BitVec.eq_of_toNat_eq; simp

private theorem natToBytesBe_be128 (n : Nat) : natToBytesBe 16 n = be128 n := by
  rw [natToBytesBe_eq, be128]

private theorem load_iv (iv : List (BitVec 8)) {m : Nat} (hm : m ≤ iv.length) (h16 : iv.length ≤ 16) :
    repeati m (fun i b => b.set i iv[i]!) (create 16 (toElem 0)) = iv.take m ++ create (16 - m) (toElem 0) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 : min m iv.length = m := by omega
    have h2 : 16 - m = (16 - (m + 1)) + 1 := by omega
    rw [repeati, ih (by omega), List.set_append_right _ _ (by simp)]
    simp only [List.length_take, h1, Nat.sub_self, create, h2, List.replicate_succ, List.set_cons_zero]
    rw [List.take_succ_eq_append_getElem (by omega), List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some, List.append_assoc, List.singleton_append]

private theorem generateBlocks_eq {β : Type} (n : Nat) (g : Nat → List β) :
    generateBlocks n (fun i _ => ((), g i)) () = ((), (List.range n).flatMap g) := by
  unfold generateBlocks
  induction n with
  | zero => rfl
  | succ n ih => rw [repeati, ih, List.range_succ, List.flatMap_append]; simp

/-- Vale's name for a HACL* cipher algorithm. -/
def CipherAlg.alg (a : CipherAlg) : Algorithm := (aesAlgOfAlg a).alg

private theorem ctrBlock_eq (a : CipherAlg) (k iv : List (BitVec 8)) (c : Nat) (hk : k.length = keyLength a)
    (hiv : iv.length ≤ 16) :
    rind.hacl.ctrBlock a k iv c =
      aesBlock a.alg k (be128 ((ofBe (iv ++ create (16 - iv.length) (toElem 0)) + c) % 2 ^ 128)) := by
  rw [rind.hacl.ctrBlock, load_iv iv (le_refl _) hiv, List.take_length, aesCtrBlockAddCounter, natFromBytesBe_eq,
    natToBytesBe_be128,
    expand, aesEncryptBlock_eq _ _ _ hk (length_be128 _)]
  rfl

private theorem getElem!_flat {n i : Nat} (f : Nat → Quad32) (h : i < 16 * n) :
    (flat n f)[i]! = (leQuad32ToBytes (f (i / 16)))[i % 16]! := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [flat_succ]
    by_cases hi : i < 16 * n
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by rw [length_flat]; omega),
        ← List.getElem!_eq_getElem?_getD, ih hi]
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by rw [length_flat]; omega),
        ← List.getElem!_eq_getElem?_getD, length_flat, show i / 16 = n by omega, show i - 16 * n = i % 16 by omega]

private theorem getElem!_zipWith {α β γ : Type} [Inhabited α] [Inhabited β] [Inhabited γ] (f : α → β → γ)
    (l1 : List α) (l2 : List β) {i : Nat} (h1 : i < l1.length) (h2 : i < l2.length) :
    (List.zipWith f l1 l2)[i]! = f l1[i]! l2[i]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2]

private theorem getElem!_take {α : Type} [Inhabited α] (l : List α) {i n : Nat} (h : i < n) :
    (l.take n)[i]! = l[i]! := by
  simp [List.getElem!_eq_getElem?_getD, h]

/-- HACL*'s inputs are `aesCtr128`'s. -/
theorem ctr128Inputs (a : CipherAlg) (key n data : List (BitVec 8)) (hk : key.length = keyLength a)
    (hn : n.length ≤ 16) (hd : data.length ≤ maxSizeT) :
    Ctr128Inputs a.alg key (n ++ create (16 - n.length) (toElem 0)) data := by
  refine ⟨?_, by simp [create]; omega, by simp [maxSizeT] at hd; omega⟩
  cases a
  · exact .inl ⟨rfl, hk⟩
  · exact .inr ⟨rfl, hk⟩

/-- HACL*'s AES-128 and AES-256 CTR is `aesCtr128` from the zero-padded nonce. -/
theorem counterMode_eq (a : CipherAlg) (key n data : List (BitVec 8)) (hk : key.length = keyLength a)
    (hn : n.length ≤ 16) (hd : data.length ≤ maxSizeT) :
    counterMode a key n data =
      aesCtr128 a.alg key (n ++ create (16 - n.length) (toElem 0)) data (ctr128Inputs a key n data hk hn hd) := by
  set t0 := n ++ create (16 - n.length) (toElem 0)
  set q := fun i => aesEncrypt a.alg (seqNat8ToSeqNat32LE key) (leBytesToQuad32 (be128 ((ofBe t0 + i) % 2 ^ 128)))
  set nB := if data.length % blockLength a = 0 then data.length / blockLength a else data.length / blockLength a + 1
  have hnB : data.length ≤ 16 * nB := by
    by_cases h : data.length % 16 = 0 <;> simp only [nB, blockLength, h, ite_true, ite_false] <;> omega
  have blocks : (List.range nB).flatMap (rind.hacl.ctrBlock a key n) = flat nB q := by
    simp only [flat]
    congr 1; funext i
    rw [ctrBlock_eq a key n i hk hn]; rfl
  rw [counterMode, ctrStream]
  simp only
  rw [generateBlocks_eq]
  simp only
  rw [blocks, aesCtr128]
  have hlen : (slice (flat nB q) 0 data.length).length = data.length := by
    simp [slice, length_flat]; omega
  apply eq_range_map _ _ (by simp [hlen])
  intro i hi
  rw [getElem!_zipWith _ _ _ hi (by rw [hlen]; exact hi)]
  simp only [slice, Nat.sub_zero, List.drop_zero]
  rw [getElem!_take _ hi, getElem!_flat _ (by omega)]
  rfl

/-- `be128` keeps the low 128 bits. -/
private theorem be128_mod (n : Nat) : be128 (n % 2 ^ 128) = be128 n := by
  simp only [be128]
  apply List.map_congr_left; intro i hi
  simp only [List.mem_range] at hi
  apply BitVec.eq_of_toNat_eq
  have hd : 256 ^ (15 - i) * 256 ∣ 2 ^ 128 := by
    rw [← pow_succ, show (256 : Nat) = 2 ^ 8 by rfl, ← pow_mul]
    exact Nat.pow_dvd_pow 2 (by omega)
  simp only [BitVec.toNat_ofNat, ← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd]

/-- `aesCtr` counting all 128 bits is `aesCtr128`. -/
theorem aesCtr_128 (alg : Algorithm) (key t0 data : List (BitVec 8)) (h : Ctr128Inputs alg key t0 data) :
    aesCtr alg key 128 t0 data = aesCtr128 alg key t0 data h := by
  rw [aesCtr, aesCtr128]
  apply List.map_congr_left; intro i _
  have hc : rind.vale.ctrBlock 128 (ofBe t0) (i / 16) % 2 ^ 128 = (ofBe t0 + i / 16) % 2 ^ 128 := by
    rw [rind.vale.ctrBlock, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod, Nat.mod_add_mod]
  rw [← be128_mod (rind.vale.ctrBlock 128 (ofBe t0) (i / 16)), hc]

/-- HACL*'s AES-128 and AES-256 CTR is `aesCtr` counting all 128 bits from the zero-padded nonce. -/
theorem counterMode_eq_aesCtr (a : CipherAlg) (key n data : List (BitVec 8)) (hk : key.length = keyLength a)
    (hn : n.length ≤ 16) (hd : data.length ≤ maxSizeT) :
    counterMode a key n data = aesCtr a.alg key 128 (n ++ create (16 - n.length) (toElem 0)) data := by
  rw [counterMode_eq a key n data hk hn hd, aesCtr_128]

end rind.hacl
