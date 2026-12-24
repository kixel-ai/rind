module
public import Rind.Drop.Heap
import VerifiedGarbage.Proof.Framework.Mem
@[expose] public section

/-!
# A heap and a value the drop theorems are about

`Shape.Owns` holds of few memories, and a drop frees nothing of a value that
owns nothing. `owned` is, for any shape, a memory whose value has its tags and
tables and owns all of its blocks, and `leaky` an allocator whose
`__rust_dealloc` may just return.
-/

namespace Rind.Drop
open VG

/-- An allocator that never reuses a block, so it need not know which are live. -/
def leaky : Heap := ⟨fun _ => False, fun _ _ => True, fun _ _ => trivial⟩

/-- The value, a megabyte into memory, and its `k`th block, 64 KiB from the last. -/
def valueAt : Addr := 0x100000
def blockAt (k : Nat) : Addr := .ofNat 64 (0x400000 + 0x10000 * k)

/-- The value's `k`th static table, in the first megabyte with the program. -/
def tableAt (k : Nat) : Addr := .ofNat 64 (0xf0000 + 8 * k)

/-- Where the block at a base is, or the value. -/
def baseAt (blocks : List Block) (b : Base) : Addr := (blocks.findIdx? (·.base = b)).elim valueAt blockAt

/-- Zeros, but for what gives the value that shape: its tags, the pointers to
its tables, and its blocks' tags, pointers and, where it holds their length, a
length of four. -/
def owned (sh : Shape) : Mem :=
  let blocks : Mem := sh.blocks.zipIdx.foldl (fun (m : Mem) (b, k) =>
    let m := b.tags.foldl (fun m f => m.write (valueAt + .ofNat 64 f.off) 1 (if f.is then f.k else ~~~f.k)) m
    let m := m.write (baseAt sh.blocks b.base.dropLast + .ofNat 64 (b.base.getLast?.getD 0)) 8 (blockAt k)
    match b.size with
    | .const _ => m
    | .field c off _ _ => m.write (baseAt sh.blocks c + .ofNat 64 off) 8 4) fun _ => 0
  let tags : Mem := sh.tags.foldl (fun (m : Mem) (off, k) => m.write (valueAt + .ofNat 64 off) 1 k) blocks
  sh.tables.zipIdx.foldl (fun (m : Mem) ((b, _), k) => m.write (valueAt + .ofNat 64 (b.headD 0)) 8 (tableAt k)) tags

/-- Every address on the way to `b` is past the first megabyte. -/
def far (m : Mem) : Addr → Base → Bool
  | p, [] => 0x100000 ≤ p.toNat && p.toNat < 2 ^ 40
  | p, off :: b => 0x100000 ≤ p.toNat && p.toNat < 2 ^ 40 && off < 2 ^ 20 && far m (m.read (p + .ofNat 64 off) 8) b

/-- `owned` did give the value the shape. -/
def Shape.placed (sh : Shape) : Bool :=
  let m := owned sh
  sh.size ≤ 16384 && sh.blocks.length ≤ 5 && sh.tables.length ≤ 2 &&
  sh.tags.all (fun (off, k) => off < 2 ^ 20 && m (valueAt + .ofNat 64 off) == k) &&
  sh.tables.zipIdx.all (fun ((b, _), k) => b.length == 1 && b.headD 0 < 2 ^ 20 && m.read (valueAt + .ofNat 64 (b.headD 0)) 8 == tableAt k) &&
  sh.blocks.zipIdx.all fun (b, k) =>
    b.tags.all (fun f => f.off < 2 ^ 20 && f.on (m (valueAt + .ofNat 64 f.off))) && far m valueAt b.base &&
      start m valueAt b.base = blockAt k && 0 < b.size.of m valueAt && b.size.of m valueAt ≤ 0x10000 &&
      match b.size with
      | .const _ => true
      | .field c off width _ => far m valueAt c && off < 2 ^ 20 && width ≤ 8

theorem Shape.placed_size {sh : Shape} (ok : sh.placed = true) : sh.size ≤ 16384 := by
  simp only [Shape.placed, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ok.1.1.1.1.1

theorem at_value {off : Nat} (h : off < 2 ^ 20) : 0x100000 ≤ (valueAt + BitVec.ofNat 64 off).toNat := by
  simp only [valueAt, BitVec.ofNat_eq_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

variable {m m' : Mem} (same : ∀ x : Addr, 0x100000 ≤ x.toNat → m' x = m x)
include same

theorem far_read {p : Addr} {off n : Nat} (hp : 0x100000 ≤ p.toNat ∧ p.toNat < 2 ^ 40) (ho : off < 2 ^ 20) (hn : n ≤ 8) :
    m'.read (p + .ofNat 64 off) n = m.read (p + .ofNat 64 off) n :=
  Mem.read_congr fun i hi => same _ (by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega)

theorem far_start : ∀ {b : Base} {p : Addr}, far m p b = true → start m' p b = start m p b ∧
    0x100000 ≤ (start m p b).toNat ∧ (start m p b).toNat < 2 ^ 40
  | [], _, h => ⟨rfl, by simpa only [far, start, Bool.and_eq_true, decide_eq_true_eq] using h⟩
  | off :: b, p, h => by
    simp only [far, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [start, far_read same h.1.1 h.1.2 (Nat.le_refl 8)]
    exact far_start h.2

/-- Each table is where the value says. -/
theorem Shape.owned_table {sh : Shape} (ok : sh.placed = true) (eq : m = owned sh) {b : Base} {name : String}
    (h : (b, name) ∈ sh.tables) : ∃ k < 2, sh.tables[k]? = some (b, name) ∧ start m' valueAt b = tableAt k := by
  subst eq
  simp only [Shape.placed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨k, hk⟩ := List.getElem?_of_mem h
  obtain ⟨⟨one, lt⟩, is⟩ := ok.1.2 ((b, name), k) (List.mk_mem_zipIdx_iff_getElem?.mpr hk)
  refine ⟨k, Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hk).1 ok.1.1.1.2, hk, ?_⟩
  obtain ⟨off, rfl⟩ := List.length_eq_one_iff.mp (beq_iff_eq.mp one)
  rw [beq_iff_eq] at is
  exact (far_read same (by decide) lt (Nat.le_refl 8)).trans is

omit same in
/-- What the tables hold: each one's first quadword is its function's address. -/
def Shape.statics (sh : Shape) (symbol : String → Addr) (x : Addr) : VG.Byte :=
  (sh.tables[(x.toNat - 0xf0000) / 8]?).elim 0 fun t => (symbol t.2).extractLsb' (8 * (x.toNat % 8)) 8

omit same in
theorem table_byte {k i : Nat} (hk : k < 2) (hi : i < 8) : (tableAt k + BitVec.ofNat 64 i).toNat = 0xf0000 + 8 * k + i := by
  simp only [tableAt, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit same in
theorem Shape.statics_read {sh : Shape} {symbol : String → Addr} {k : Nat} {b : Base} {name : String}
    (is : ∀ x : Addr, 0xf0000 ≤ x.toNat → x.toNat < 0x100000 → m x = sh.statics symbol x) (hk : k < 2)
    (h : sh.tables[k]? = some (b, name)) : m.read (tableAt k) 8 = symbol name := by
  refine Eq.trans (Mem.read_congr (m' := Mem.writeW (fun _ => 0) (tableAt k) (symbol name)) fun i hi => ?_)
    (Mem.readW_writeW_self64 _ _ _)
  have at' := table_byte hk hi
  have back : (tableAt k + BitVec.ofNat 64 i - tableAt k).toNat = i := at_offset (by omega)
  rw [is _ (by omega) (by omega), Shape.statics, at', show (0xf0000 + 8 * k + i - 0xf0000) / 8 = k by omega, h,
    show (0xf0000 + 8 * k + i) % 8 = i by omega]
  simp only [Mem.writeW, Mem.write, back, ite_eq_left hi, Option.elim_some]
  rfl

/-- A value at `valueAt` owns each block of its table in a memory that is
`owned` but for the first megabyte, if the drop's scratch is elsewhere. -/
theorem Shape.owned_ready {sh : Shape} (ok : sh.placed = true) (eq : m = owned sh) {scratch : Addr → Prop}
    (clear : ∀ x : Addr, scratch x → x.toNat < 0x400000 ∧ ¬ (x - valueAt).toNat < 16384) :
    sh.Owns leaky (fun _ => False) scratch m' valueAt ∧
      ∀ b ∈ sh.blocks, sh.Has m' valueAt b ∧ ∃ k < 5, (b.cell m' valueAt).start = blockAt k ∧ (b.cell m' valueAt).size ≤ 0x10000 := by
  subst eq
  simp only [Shape.placed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨size, few⟩, _⟩, tags⟩, _⟩, ok⟩ := ok
  have at' (b : Block) (hb : b ∈ sh.blocks) : ∃ k < 5, sh.blocks[k]? = some b ∧ (∀ f ∈ b.tags, f.on (m' (valueAt + .ofNat 64 f.off)) = true) ∧
      start m' valueAt b.base = blockAt k ∧ 0 < b.size.of m' valueAt ∧ b.size.of m' valueAt ≤ 0x10000 := by
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hb
    obtain ⟨⟨⟨⟨⟨tags, base⟩, is⟩, pos⟩, le⟩, len⟩ := ok (b, k) (List.mk_mem_zipIdx_iff_getElem?.mpr hk)
    have lt := (List.getElem?_eq_some_iff.mp hk).1
    have of : b.size.of m' valueAt = b.size.of (owned sh) valueAt := by
      cases hs : b.size with
      | const => rfl
      | field c off width s =>
        simp only [hs, Bool.and_eq_true, decide_eq_true_eq] at len
        have c := far_start same len.1.1
        simp only [Len.of, c.1, far_read same c.2 len.1.2 len.2]
    refine ⟨k, by omega, hk, fun f hf => ?_, (far_start same base).1.trans is, of ▸ pos, of ▸ le⟩
    have tag := tags f hf
    rw [same _ (at_value tag.1)]
    exact tag.2
  have set (b : Block) (hb : b ∈ sh.blocks) : b.Set m' valueAt := by
    obtain ⟨k, hk, _, tags, is, _⟩ := at' b hb
    refine ⟨tags, fun _ z => ?_⟩
    rw [is] at z
    have := congrArg BitVec.toNat z
    simp only [blockAt, BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat] at this
    omega
  have within {k : Nat} (hk : k < 5) {n : Nat} (hn : n ≤ 0x10000) {x : Addr} (hx : (x - blockAt k).toNat < n) :
      0x400000 + 0x10000 * k ≤ x.toNat ∧ x.toNat < 0x400000 + 0x10000 * k + 0x10000 := by
    simp only [blockAt, BitVec.toNat_sub, BitVec.toNat_ofNat] at hx
    omega
  refine ⟨{ size := Nat.lt_of_le_of_lt size (by decide), live := trivial, alone := fun _ _ => id, small := ?_, apart := ?_,
            clear := ?_, value := fun x hx s => (clear x s).2 (Nat.lt_of_lt_of_le hx size), spared := fun _ _ => nofun, tags := fun off k h => ?_ }, fun b hb => ?_⟩
  · intro b hb
    obtain ⟨k, _, _, _, _, _, le⟩ := at' b hb.mem
    omega
  · intro b c hb hc ne x hx hx'
    obtain ⟨k, hk, kb, _, is, _, le⟩ := at' b hb.mem
    obtain ⟨j, hj, jc, _, is', _, le'⟩ := at' c hc.mem
    simp only [Cell.Has, Block.cell, is, is'] at hx hx'
    have := within hk le hx
    have := within hj le' hx'
    obtain rfl : k = j := by omega
    exact ne (Option.some.inj (kb.symm.trans jc))
  · intro b hb x hx
    obtain ⟨k, hk, _, _, is, _, le⟩ := at' b hb.mem
    simp only [Cell.Has, Block.cell, is] at hx
    have := within hk le hx
    refine ⟨?_, fun s => by have := (clear x s).1; omega⟩
    simp only [valueAt, BitVec.ofNat_eq_ofNat, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · have tag := tags (off, k) h
    rw [same _ (at_value tag.1)]
    exact beq_iff_eq.mp tag.2
  · obtain ⟨k, hk, _, _, is, pos, le⟩ := at' b hb
    exact ⟨⟨hb, fun c hc _ => set c hc, pos⟩, k, hk, is, le⟩

end Rind.Drop
