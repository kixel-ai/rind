module
public import Rind.Drop.Explore
public import Rind.Drop.Blocks
@[expose] public section

/-!
# Values whose tags say what they own

An HPKE private key has two halves, each a Diffie-Hellman key or a boxed KEM
key, which the `free` in a static table frees. A `rind::KeyPair` is one of 20
keys. So each has a `Shape` per value of its tags, with the blocks the values
under them own, and a drop theorem for all of those shapes.

Like the tables in `Blocks.lean`, these shapes are read from the types in
`src` and are part of what the theorems say.
-/

namespace Rind.Drop

/-! ## A value `o` bytes into another -/

def Base.at (o : Nat) : Base → Base
  | [] => []
  | off :: b => (o + off) :: b

/-- An offset into the block at `b`. -/
def Base.past (o : Nat) (b : Base) (off : Nat) : Nat := if b = [] then o + off else off

def Len.at (o : Nat) : Len → Len
  | .const n => .const n
  | .field b off width shift => .field (Base.at o b) (Base.past o b off) width shift

def Effect.at (o : Nat) : Effect → Effect
  | .wipe b off l => .wipe (Base.at o b) (Base.past o b off) (l.at o)
  | .clobber b off l => .clobber (Base.at o b) (Base.past o b off) (l.at o)
  | .free b l => .free (Base.at o b) (l.at o)
  | .release b l => .release (Base.at o b) (l.at o)
  | .box off => .box (o + off)

def Block.at (o : Nat) (b : Block) : Block :=
  { b with base := Base.at o b.base, size := b.size.at o, tags := b.tags.map fun f => { f with off := o + f.off } }

/-! ## HPKE private keys -/

/-- A boxed KEM key: the certificate of its box's `free`, and where in the
value its `Key` is, a pointer to the static table and then the box. -/
structure Boxed where
  name : String
  off : Nat

/-- The boxes an HPKE private key holds under its tags: `d` of the half that
decapsulates, at the start, and `e` of the one that encapsulates, 408 bytes in.
Zero is a Diffie-Hellman key, which is in no box. -/
def hpkeBoxes (d e : Nat) : List Boxed :=
  [("box_decapsulation_key_", 0, d), ("box_encapsulation_key_", 408, e)].filterMap fun (role, half, tag) =>
    (["", "ml_kem512", "ml_kem768", "ml_kem1024", "xwing"][tag]?).bind fun kem =>
      if kem = "" then none else some ⟨role ++ kem, half + 8⟩

/-- The `free` of a half with that key, which calls the one in its static table. -/
def hpkeKey (key ops kem : String) : String :=
  "<rind::high::hpke::Key<rind::high::kem::" ++ key ++ "<" ++ kem ++ ">, rind::high::hpke::" ++ ops ++ "<" ++ kem ++ ">>>::free"
def private' : String → String := hpkeKey "DecapsulationKey" "PrivateOps"
def public' : String → String := hpkeKey "EncapsulationKey" "PublicOps"
def hpkePrivate : String := "<rind::high::hpke::PrivateKey as core::ops::drop::Drop>::drop"

/-- An HPKE private key under those tags, where `table` are the blocks of each
certificate's value and `symbol` is the function it certifies. -/
def hpkeShape (table : String → List Block) (symbol : String → String) (d e : Nat) : Shape where
  size := 736
  blocks := (hpkeBoxes d e).flatMap fun k => (table k.name).map (Block.at (k.off + 8))
  tags := [(0, .ofNat 8 d), (408, .ofNat 8 e)]
  tables := (hpkeBoxes d e).map fun k => ([k.off], symbol k.name)

/-- A path with each box's own paths in its place. -/
def expand (box : Nat → List (List Effect)) : List Effect → List (List Effect)
  | [] => [[]]
  | .box off :: es => (box off).flatMap fun b => (expand box es).map (b ++ ·)
  | e :: es => (expand box es).map (e :: ·)

/-- The certified paths of `hpke_private_key` that free exactly those boxes,
with each box's own certificate for its `free`. -/
def hpkePaths (certs : List Glue) (d e : Nat) : List (List Effect) :=
  let paths name := (certs.find? (·.name == name)).elim [] Glue.paths
  let held := (hpkeBoxes d e).map fun k => (k.off + 8, (paths k.name).map (·.map (Effect.at (k.off + 8))))
  let boxes := List.filterMap fun | .box off => some off | _ => none
  ((paths "hpke_private_key").filter (boxes · == held.map (·.1))).flatMap (expand fun off => (held.lookup off).getD [])

/-- Effects given latest first end in a wipe of the whole value and, as the
drop of a wiped field does, of a part of it. -/
def wipesLast (size : Nat) : List Effect → Bool
  | .wipe [] o (.const n) :: .wipe [] 0 (.const k) :: es => (k = size ∧ o + n ≤ size) && es.all (selfBounded size)
  | _ => false

/-- Whatever else they wrote to the value, they come to a wipe of it: `Covers`
at a fraction of its cost. -/
theorem wipesLast_run {size : Nat} (small : size < 2 ^ 64) {v : Nat → VG.Mem} {p : VG.Addr} {m : VG.Mem} {es : List Effect}
    (h : wipesLast size es.reverse = true) : run v p m es = Rind.Zero.wipe m p size := by
  unfold run
  generalize es.reverse = es at h
  unfold wipesLast at h
  split at h <;> try contradiction
  next o n k es =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨rfl, le⟩, inside⟩ := h
  funext x
  simp only [runRev, apply, selfWrite, Rind.Zero.wipe, ↓reduceIte, show p + BitVec.ofNat 64 0 = p from BitVec.add_zero _]
  by_cases hx : (x - p).toNat < k
  · simp only [hx, ↓reduceIte, ite_self]
  · rw [ite_eq_right fun h => hx (in_value le h), ite_eq_right hx, ite_eq_right hx]
    exact same_of_none small x _ inside (none_past _ (Nat.not_lt.mp hx) _ inside)

/-! ## Enums -/

/-- The certificate of a `Boxed` variant's payload. -/
def Variant.glue (v : Variant) : String := "boxed_" ++ if v.name = "rsa" then "rsa_key_pair" else v.name

/-- The enum's value under the tag `t`, which is the variant `v`'s. -/
def Enum.shape (table : String → List Block) (e : Enum) (v : Variant) (t : Nat) : Shape where
  size := e.size
  blocks := if v.wipes = .block then (table v.glue).map (Block.at v.off) else []
  tags := [(e.tagOff, .ofNat 8 t)]

/-- How much of the variant's payload its drop wipes: a key, but not a box's pointer. -/
def Variant.span (v : Variant) : Nat := if v.wipes = .whole then v.size else 0

/-- What the variant's drop does to its value is a wipe of the payload that its
accessor returns. -/
theorem Enum.covers {table : String → List Block} {e : Enum} (ok : e.ok = true) (width : e.tagWidth = 1) {v : Variant}
    (hv : v ∈ e.variants) {t : Nat} (ht : v.lo ≤ t ∧ t ≤ v.hi) {h : Heap} {rest : Cell → Prop} {scratch : VG.Addr → Prop}
    {m : VG.Mem} {p : VG.Addr} (own : (e.shape table v t).Owns h rest scratch m p) {es : List Effect} (hes : es ∈ e.on t) :
    run (fun _ _ => 0) p m es = Rind.Zero.wipe m (v.payload e m p) v.span := by
  have small : t < 256 := by
    simp only [Enum.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, width] at ok
    have := (ok.2 v hv).1.2
    omega
  have byte : ∀ a w, w = 1 → (m.read a w).toNat = (m a).toNat := by
    rintro a _ rfl
    simp [VG.Mem.read]
  have tag : e.tag m p = t := by
    rw [Enum.tag, byte _ _ width, own.tags e.tagOff _ (.head _), BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  rw [Variant.payload, tag, ite_eq_left ht, Enum.correct e ok v hv t ht es hes, Variant.span]
  cases v.wipes with
  | whole => rfl
  | block | box => funext x; simp [Rind.Zero.wipe]

end Rind.Drop
