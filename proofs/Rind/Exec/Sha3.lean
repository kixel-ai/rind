module
public import Rind.Exec.HashSpec
public import Rind.Exec.Keccak
@[expose] public section

open rind.exec

namespace rind.spec


/-- The state's bytes: each lane's, least significant first. -/
def stateBytes (L : List (BitVec 64)) : List Byte := L.flatMap BitVec.bytesLE

/-- The 25 lanes whose bytes are `S`. -/
def stateLanes (S : List Byte) : List (BitVec 64) :=
  (List.range 25).map fun i => (BitVec.packLE ((S.drop (8 * i)).take 8)).setWidth 64

/-- KECCAK-f[1600] on the state's bytes. -/
def keccakF (S : List Byte) : List Byte := stateBytes (keccak 24 (stateLanes S))

/-- `S` with `B` XORed into it from byte `off`. -/
def xorAt (S : List Byte) (off : Nat) (B : List Byte) : List Byte :=
  S.mapIdx fun i x => if off ≤ i ∧ i < off + B.length then x ^^^ B[i - off]! else x

/-- Appendix B.2's padding of `M` to whole `R`-byte blocks: the byte `d`, which
holds the suffix bits and the first padding bit, zeros, and the last
padding bit, the top bit of the last byte. -/
def keccakPad (R : Nat) (d : Byte) (M : List Byte) : List Byte :=
  let q := R - M.length % R
  xorAt (M ++ d :: List.replicate (q - 1) 0) (M.length + q - 1) [0x80]

/-- The state after absorbing each whole `R`-byte block of `P` into `S`. -/
def absorb (R : Nat) (S P : List Byte) : List Byte :=
  (blocks R P).foldl (fun S B => keccakF (xorAt S 0 B)) S

/-- `n` bytes squeezed from `S`: `R` from it, then `R` from each KECCAK-f of it
in turn. -/
def squeeze (R n : Nat) (S : List Byte) : List Byte :=
  (List.range n).map fun k => (rind.exec.iterate keccakF (k / R) S)[k % R]!

/-- Share each output block across its bytes when executing the specification. -/
def squeezeCached (R n : Nat) (S : List Byte) : List Byte :=
  let states := ((List.range (n / R)).scanl (fun s _ => keccakF s) S).toArray
  (List.range n).map fun k => (states[k / R]!)[k % R]!

@[csimp] theorem compile_squeeze : squeeze = squeezeCached := by
  funext R n S
  unfold squeeze squeezeCached
  refine List.map_congr_left fun k hk => ?_
  have h : k / R ≤ n / R := Nat.div_le_div_right (c := R) (Nat.le_of_lt (List.mem_range.mp hk))
  rw [getElem!_pos _ (k / R) (by simp; omega), List.getElem_toArray, List.getElem_scanl]
  have e (l : List Nat) (s : List Byte) :
      l.foldl (fun t _ => keccakF t) s = rind.exec.iterate keccakF l.length s := by
    induction l generalizing s with
    | nil => rfl
    | cons _ _ ih => exact ih _
  rw [e, List.length_take, List.length_range, Nat.min_eq_left h]

/-- The sponge at rate `R` bytes: `n` bytes of `M` padded with `d`. -/
def sponge (R : Nat) (d : Byte) (M : List Byte) (n : Nat) : List Byte :=
  squeeze R n (absorb R (List.replicate 200 0) (keccakPad R d M))

/-- The pad byte of SHA-3: suffix `01`, then the first padding bit. -/
def sha3Pad : Byte := 0x06

/-- The pad byte of SHAKE: suffix `1111`, then the first padding bit. -/
def shakePad : Byte := 0x1f

def sha3_256 (M : List Byte) : List Byte := sponge 136 sha3Pad M 32
def sha3_384 (M : List Byte) : List Byte := sponge 104 sha3Pad M 48
def sha3_512 (M : List Byte) : List Byte := sponge 72 sha3Pad M 64
def shake128 (M : List Byte) (n : Nat) : List Byte := sponge 168 shakePad M n
def shake256 (M : List Byte) (n : Nat) : List Byte := sponge 136 shakePad M n

end rind.spec
