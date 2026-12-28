module
@[expose] public section

/-!
# rind's HOL Light ChaCha20-Poly1305 spec

The RFC 8439 spec of ChaCha20, Poly1305, and AEAD_CHACHA20_POLY1305 in
`thirdparty/s2n-bignum/common/chacha20poly1305.ml`, which rind's HOL
Light proofs of aws-lc's routines state their results against, with
s2n-bignum's `num_of_bytelist` and `bytelist_of_num` (`common/words2.ml`) and
HOL Light's `MAP2` (`lists.ml`) it uses, transliterated:
HOL Light's `EL n l` is `l[n]!`, `SUB_LIST (m,n) l` is `(l.drop m).take n`,
`list_of_seq f n` is `(List.range n).map f`, `ITLIST f l b` is `l.foldr f b`,
`REPLICATE` is `List.replicate`, `APPEND` is `++`, `word_rol` is `rotateLeft`,
`word_add`, `word_xor`, and `word_and` are `+`, `^^^`, and `&&&`, `word n` is
`BitVec.ofNat` and `val` is `toNat`, a boolean `=` is `decide`, and a
recursion on `SUC n` is one on `n + 1`. The theorems in `Rind.S2nChaCha20Poly1305` prove each is
`Rind.Exec.Rfc8439`'s.
-/

namespace rind.spec.s2n

/-- `num_of_bytelist`: the number little-endian bytes encode. -/
def numOfBytelist : List (BitVec 8) → Nat
  | [] => 0
  | h :: t => h.toNat + 256 * numOfBytelist t

/-- `bytelist_of_num`: `k` little-endian bytes of `n`. -/
def bytelistOfNum : Nat → Nat → List (BitVec 8)
  | 0, _ => []
  | k + 1, n => BitVec.ofNat 8 (n % 256) :: bytelistOfNum k (n / 256)

/-- `MAP2`: `f` over `l1` and the same positions of `l2`. HOL Light leaves
`HD []` and `TL []` unspecified, here `default` and `[]`; the spec runs it
only where `l2` is at least as long. -/
def map2 {α β γ : Type} [Inhabited β] (f : α → β → γ) : List α → List β → List γ
  | [], _ => []
  | h :: t, l => f h l.head! :: map2 f t l.tail

/-- `chacha20_quarter_round`. -/
def chacha20QuarterRound : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 →
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32
  | (a, b, c, d) =>
    let a := a + b
    let d := (d ^^^ a).rotateLeft 16
    let c := c + d
    let b := (b ^^^ c).rotateLeft 12
    let a := a + b
    let d := (d ^^^ a).rotateLeft 8
    let c := c + d
    let b := (b ^^^ c).rotateLeft 7
    (a, b, c, d)

/-- `chacha20_double_round`. -/
def chacha20DoubleRound (s : List (BitVec 32)) : List (BitVec 32) :=
  let (x0, x4, x8, x12) := chacha20QuarterRound (s[0]!, s[4]!, s[8]!, s[12]!)
  let (x1, x5, x9, x13) := chacha20QuarterRound (s[1]!, s[5]!, s[9]!, s[13]!)
  let (x2, x6, x10, x14) := chacha20QuarterRound (s[2]!, s[6]!, s[10]!, s[14]!)
  let (x3, x7, x11, x15) := chacha20QuarterRound (s[3]!, s[7]!, s[11]!, s[15]!)
  let (x0, x5, x10, x15) := chacha20QuarterRound (x0, x5, x10, x15)
  let (x1, x6, x11, x12) := chacha20QuarterRound (x1, x6, x11, x12)
  let (x2, x7, x8, x13) := chacha20QuarterRound (x2, x7, x8, x13)
  let (x3, x4, x9, x14) := chacha20QuarterRound (x3, x4, x9, x14)
  [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15]

/-- `chacha20_rounds`. -/
def chacha20Rounds : Nat → List (BitVec 32) → List (BitVec 32)
  | 0, s => s
  | n + 1, s => chacha20DoubleRound (chacha20Rounds n s)

/-- `chacha20_words`. -/
def chacha20Words (n : Nat) (b : List (BitVec 8)) : List (BitVec 32) :=
  (List.range n).map fun i => BitVec.ofNat 32 (numOfBytelist ((b.drop (4 * i)).take 4))

/-- `chacha20_state`. -/
def chacha20State (key : List (BitVec 8)) (counter : BitVec 32) (nonce : List (BitVec 8)) :
    List (BitVec 32) :=
  [0x61707865, 0x3320646e, 0x79622d32, 0x6b206574] ++
    (chacha20Words 8 key ++ (counter :: chacha20Words 3 nonce))

/-- `chacha20_block`. -/
def chacha20Block (key : List (BitVec 8)) (counter : BitVec 32) (nonce : List (BitVec 8)) :
    List (BitVec 8) :=
  let s := chacha20State key counter nonce
  (map2 (· + ·) (chacha20Rounds 10 s) s).foldr (fun w l => bytelistOfNum 4 w.toNat ++ l) []

/-- `chacha20_keystream`. -/
def chacha20Keystream (key : List (BitVec 8)) (counter : BitVec 32) (nonce : List (BitVec 8)) :
    Nat → List (BitVec 8)
  | 0 => []
  | n + 1 => chacha20Keystream key counter nonce n ++
    chacha20Block key (counter + BitVec.ofNat 32 n) nonce

/-- `chacha20_encrypt`. -/
def chacha20Encrypt (key : List (BitVec 8)) (counter : BitVec 32) (nonce msg : List (BitVec 8)) :
    List (BitVec 8) :=
  map2 (· ^^^ ·) msg (chacha20Keystream key counter nonce ((msg.length + 63) / 64))

/-- `p_1305`. -/
def p1305 : Nat := 2 ^ 130 - 5

/-- `poly1305_clamp`. -/
def poly1305Clamp (r : Nat) : Nat :=
  (BitVec.ofNat 128 r &&& BitVec.ofNat 128 0x0ffffffc0ffffffc0ffffffc0fffffff).toNat

/-- `poly1305_acc`. -/
def poly1305Acc (r : Nat) (msg : List (BitVec 8)) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let b := (msg.drop (16 * n)).take 16
    ((poly1305Acc r msg n + numOfBytelist b + 2 ^ (8 * b.length)) * r) % p1305

/-- `poly1305_mac`. -/
def poly1305Mac (key msg : List (BitVec 8)) : List (BitVec 8) :=
  let r := poly1305Clamp (numOfBytelist ((key.drop 0).take 16))
  let s := numOfBytelist ((key.drop 16).take 16)
  bytelistOfNum 16 (poly1305Acc r msg ((msg.length + 15) / 16) + s)

/-- `chacha20_poly1305_key_gen`. -/
def chacha20Poly1305KeyGen (key nonce : List (BitVec 8)) : List (BitVec 8) :=
  ((chacha20Block key 0 nonce).drop 0).take 32

/-- `chacha20_poly1305_pad16`. -/
def chacha20Poly1305Pad16 (x : List (BitVec 8)) : List (BitVec 8) :=
  List.replicate ((16 - x.length % 16) % 16) 0

/-- `chacha20_poly1305_mac_data`. -/
def chacha20Poly1305MacData (aad ct : List (BitVec 8)) : List (BitVec 8) :=
  aad ++ (chacha20Poly1305Pad16 aad ++ (ct ++ (chacha20Poly1305Pad16 ct ++
    (bytelistOfNum 8 aad.length ++ bytelistOfNum 8 ct.length))))

/-- `chacha20_poly1305_tag`. -/
def chacha20Poly1305Tag (key nonce aad ct : List (BitVec 8)) : List (BitVec 8) :=
  poly1305Mac (chacha20Poly1305KeyGen key nonce) (chacha20Poly1305MacData aad ct)

/-- `chacha20_poly1305_seal`. -/
def chacha20Poly1305Seal (key nonce aad msg : List (BitVec 8)) : List (BitVec 8) × List (BitVec 8) :=
  let ct := chacha20Encrypt key 1 nonce msg
  (ct, chacha20Poly1305Tag key nonce aad ct)

/-- `chacha20_poly1305_open`. -/
def chacha20Poly1305Open (key nonce aad ct tag : List (BitVec 8)) : List (BitVec 8) × Bool :=
  (chacha20Encrypt key 1 nonce ct, decide (chacha20Poly1305Tag key nonce aad ct = tag))

end rind.spec.s2n
