module
public import Rind.Leakage
public import Rind.GcmSpec
@[expose] public section

/-! # AArch64 and x86-64 GCM leakage for arbitrary input contexts

The assembly accepts expanded round keys and a hash subkey, including
combinations that need not arise from a single AES key. Evaluate Vale's
cipher on those round keys and GHASH on the supplied H. -/

namespace rind.leakage.gcm
open VG rind.vale
noncomputable section
abbrev Bytes := List (BitVec 8)

def block (bs : Bytes) := reverseBytesQuad32 (leBytesToQuad32 bs)
def mul (x y : Quad32) := toQuad32 (gf128MulRev (toPoly x) (toPoly y))

def ivBlock (h : Quad32) (iv : Bytes) : Quad32 :=
  if iv.length = 12 then block (iv ++ [0, 0, 0, 1]) else
    let padded := iv ++ List.replicate ((16 - iv.length % 16) % 16 + 8) 0 ++
      (List.range 8).map fun i => BitVec.ofNat 8 (8 * iv.length / 256 ^ (7 - i))
    toQuad32 (ghashPoly (toPoly h) 0 ((leBytesToSeqQuad32 padded).map polyLE))

def tag (alg : Algorithm) (w : Bytes) (h : Quad32) (iv a c : Bytes) : Bytes :=
  let x := reverseBytesQuad32 (ivBlock h iv)
  let stream := evalCipher alg x (leBytesToSeqQuad32 w)
  List.zipWith (· ^^^ ·) (leQuad32ToBytes (gcmHash (reverseBytesQuad32 h) a c))
    (leQuad32ToBytes stream)

/-- AArch64 always supplies eight powers. The x86-64 context has space for
48 powers and its count determines which tables are initialized. -/
inductive Layout where
  | narrow
  | wide

def Layout.room : Layout → Nat
  | .narrow => 8
  | .wide => 48

def count (m : Mem) (p : Addr) (l : Layout := .narrow) :=
  (m.readW (p + BitVec.ofNat 64 (256 + 16 * l.room)) 64).toNat

def flag (m : Mem) (p : Addr) (l : Layout := .narrow) :=
  let n := count m p l
  if 48 ≤ n then 3 else if 16 ≤ n then 2 else if 8 ≤ n then 1 else 0

def powers (m : Mem) (p : Addr) (n : Nat) :=
  let h := block (bytes m (p + 240) 16)
  let power := fun i =>
    let v := Nat.repeat (fun y => mul y h) i (1 <<< 127)
    (v <<< 1) ^^^ (if v.getMsbD 0 then 0xc2000000000000000000000000000001 else 0)
  ∀ k < n, m.readW (p + BitVec.ofNat 64 (256 + 32 * k)) 128 = power (2 * k + 2) ∧
    m.readW (p + BitVec.ofNat 64 (272 + 32 * k)) 128 = power (2 * k + 1)

def prepared (m : Mem) (p : Addr) : Prop := count m p = 8 ∧ powers m p 4

def widePrepared (m : Mem) (p : Addr) : Prop :=
  (8 ≤ count m p .wide → powers m p 4) ∧
  (16 ≤ count m p .wide → powers m p 8) ∧
  (48 ≤ count m p .wide → powers m p 24)

def Layout.ready : Layout → Mem → Addr → Prop
  | .narrow => prepared
  | .wide => widePrepared

def valid (r : Nat) := r = 10 ∨ r = 12 ∨ r = 14
instance (r : Nat) : Decidable (valid r) := by unfold valid; infer_instance

def auth (m : Mem) (p : Addr) (r : Nat) (iv a c t : Bytes) (n : Nat) : List Nat :=
  if ¬ valid r then [] else
    let alg := if r = 10 then Algorithm.AES_128 else if r = 12 then .AES_192 else .AES_256
    let mac := tag alg (bytes m p (16 * (r + 1))) (block (bytes m (p + 240) 16)) iv a c
    [if 4 ≤ n ∧ n ≤ 16 ∧ mac.take n = t then 1 else 0]

def prepareContract {M : ISA} (A : Abi M) (stack : Nat) : Inputs M :=
  inputs A stack { params := [("ctx", .array true .u64 49)] }

def sealContiguousPreparedContract {M : ISA} (A : Abi M) (stack : Nat) (l : Layout := .narrow) : Inputs M :=
  inputs A stack { params := [("ctx", .array false .u64 (33 + 2 * l.room)), ("rounds", .int .usize true),
    ("nonce", .slice false .u8 "nonce_len"), ("aad", .slice false .u8 "aad_len"),
    ("src", .inOutSlice .u8 "dst" "len"), ("tag", .array true .u8 16)] }
    (fun p r _ _ _ _ _ _ _ _ m => valid r.toNat ∧ l.ready m p)
    (some fun p _ _ _ _ _ _ _ _ _ m => [flag m p l])

def openSig (l : Layout) : Sig where
  params := [("ctx", .array false .u64 (33 + 2 * l.room)), ("rounds", .int .usize true),
    ("nonce", .slice false .u8 "nonce_len"), ("aad", .slice false .u8 "aad_len"),
    ("data", .slice true .u8 "len"), ("tag", .slice false .u8 "tag_len")]
  ret := some .u32

def openLeak (pb : Nat) (l : Layout := .narrow) : Curry ((openSig l).words pb) (Mem → List Nat) :=
  fun p r iv il a al c cl t tl m => flag m p l :: auth m p r.toNat (bytes m iv il.toNat)
    (bytes m a al.toNat) (bytes m c cl.toNat) (bytes m t tl.toNat) tl.toNat

def openPreparedContract {M : ISA} (A : Abi M) (stack : Nat) (l : Layout := .narrow) : Inputs M :=
  inputs A stack (openSig l) (fun p r _ _ _ _ _ _ _ _ m => valid r.toNat ∧ l.ready m p)
    (some (openLeak A.ptrBits l))

end
end rind.leakage.gcm
