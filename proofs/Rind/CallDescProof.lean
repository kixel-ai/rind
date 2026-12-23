module
public import Rind.CallLayout
import VerifiedGarbage.Proof.Framework.Mem
@[expose] public section

/-! Registers and memory can hold any `Operands`, and the integers a proof
reads from memory are the ones Rust passed. -/

open VG Aeneas.Std
namespace rind.abi

variable {R : Type} {args : List (R × Arg)} {g h : R → Addr} {m : Mem} {p x : Addr}

/-! ## A place for every argument -/

theorem refs_congr (e : ∀ a ∈ args, g a.1 = h a.1) : refs args g = refs args h :=
  List.filterMap_congr fun a ha => by rcases a with ⟨r, _ | _ | _ | _⟩ <;> simp [e _ ha]

theorem refMuts_congr (e : ∀ a ∈ args, g a.1 = h a.1) : refMuts args g = refMuts args h :=
  List.filterMap_congr fun a ha => by rcases a with ⟨r, _ | _ | _ | _⟩ <;> simp [e _ ha]

private theorem byte_mem {n i : Nat} (hi : i < n) : (⟨p, n⟩ : Region).Contains (p + BitVec.ofNat 64 i) 1 := by
  change (p + BitVec.ofNat 64 i - p).toNat + 1 ≤ n
  rw [add_sub_cancel_left, BitVec.toNat_ofNat]
  have := Nat.mod_le i (2 ^ 64)
  omega

private theorem memoryBytes_congr {m' : Mem} {n : Nat}
    (e : ∀ x, (⟨p, n⟩ : Region).Contains x 1 → m' x = m x) : memoryBytes m' p n = memoryBytes m p n :=
  List.map_congr_left fun _ hi => e _ (byte_mem (List.mem_range.mp hi))

/-- The first multiple of `a` from `o` on. -/
private def up (o : Nat) (a : ℕ+) : Nat := a * ((o + (a - 1)) / a)

private theorem up_spec (o : Nat) (a : ℕ+) : o ≤ up o a ∧ up o a ≤ o + (a - 1) ∧ up o a % a = 0 := by
  have pos := a.pos
  have above := Nat.lt_mul_div_succ (o + (a - 1)) pos
  rw [Nat.mul_add, Nat.mul_one] at above
  refine ⟨?_, Nat.mul_div_le _ _, Nat.mul_mod_right _ _⟩
  unfold up
  omega

private theorem within {o n : Nat} (fit : o + n ≤ 2 ^ 64)
    (hx : (⟨BitVec.ofNat 64 o, n⟩ : Region).Contains x 1) : o ≤ x.toNat ∧ x.toNat < o + n := by
  change (x - BitVec.ofNat 64 o).toNat + 1 ≤ n at hx
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at hx
  omega

/-- Arguments in distinct registers, with memory that holds them from `o` on in the room they need. -/
structure Placed (args : List (R × Arg)) (o : Nat) (g : R → Addr) (m : Mem) : Prop where
  holds : ∀ a ∈ args, a.2.At m (g a.1)
  apart : (refMuts args g).Pairwise Region.Disjoint
  shared : ∀ r ∈ refs args g, ∀ w ∈ refMuts args g, r.Disjoint w
  bounds : ∀ r ∈ refs args g ++ refMuts args g,
    (∀ x, r.Contains x 1 → o ≤ x.toNat) ∧ r.base.toNat + r.len ≤ o + (args.map (·.2.room)).sum

/-- Put one buffer below the others. -/
private theorem Placed.cons [DecidableEq R] {rest : List (R × Arg)} {o p : Nat} {r : R} {a : Arg} {bytes : List (BitVec 8)}
    (old : Placed rest (p + bytes.length) g m) (fresh : ∀ b ∈ rest, b.1 ≠ r) (le : o ≤ p)
    (close : p + bytes.length ≤ o + a.room) (fit : p + bytes.length ≤ 2 ^ 64)
    (holds : ∀ m, memoryBytes m (BitVec.ofNat 64 p) bytes.length = bytes → a.At m (BitVec.ofNat 64 p))
    (kind : (∃ al, a = .ref bytes al) ∨ (∃ al, a = .refMut bytes al) ∨ ∃ al, a = .out bytes.length al) :
    ∃ g m, Placed ((r, a) :: rest) o g m ∧ g r = BitVec.ofNat 64 p := by
  let R : Region := ⟨BitVec.ofNat 64 p, bytes.length⟩
  let g' := Function.update g r R.base
  let m' : Mem := fun x => if h : (x - R.base).toNat < bytes.length then bytes[(x - R.base).toNat] else m x
  have same : ∀ b ∈ rest, g' b.1 = g b.1 := fun b hb => Function.update_of_ne (fresh b hb) _ _
  have here : g' r = R.base := Function.update_self ..
  have far : ∀ t ∈ refs rest g ++ refMuts rest g, R.Disjoint t := fun t ht x hR hx => by
    have := (old.bounds t ht).1 x hx
    have := within fit hR
    omega
  have keep : ∀ t ∈ refs rest g ++ refMuts rest g, memoryBytes m' t.base t.len = memoryBytes m t.base t.len :=
    fun t ht => memoryBytes_congr fun x hx => dite_eq_right fun lt => far t ht x lt hx
  have new : memoryBytes m' R.base bytes.length = bytes := by
    apply List.ext_getElem (by simp [memoryBytes])
    intro i h1 h2
    have e : (R.base + BitVec.ofNat 64 i - R.base).toNat = i := by
      rw [add_sub_cancel_left, BitVec.toNat_ofNat]
      omega
    simp only [memoryBytes, List.getElem_map, List.getElem_range, m', e, h2, dite_true]
  have args' : ∀ b ∈ (r, a) :: rest, b.2.At m' (g' b.1) := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [here]; exact holds _ new
    rw [same b hb]
    have at' := old.holds b hb
    rcases b with ⟨s, v | ⟨bs, al⟩ | ⟨bs, al⟩ | ⟨n, al⟩⟩
    · exact at'
    · exact ⟨(keep ⟨g s, bs.length⟩ (List.mem_append_left _
        (List.mem_filterMap.mpr ⟨_, hb, rfl⟩))).trans at'.1, at'.2⟩
    · exact ⟨(keep ⟨g s, bs.length⟩ (List.mem_append_right _
        (List.mem_filterMap.mpr ⟨_, hb, rfl⟩))).trans at'.1, at'.2⟩
    · exact at'
  have low : (∀ x, R.Contains x 1 → o ≤ x.toNat) ∧
      R.base.toNat + R.len ≤ o + (((r, a) :: rest).map (·.2.room)).sum := by
    refine ⟨fun x hx => le.trans (within fit hx).1, ?_⟩
    have := Nat.mod_le p (2 ^ 64)
    simp only [R, BitVec.toNat_ofNat, List.map_cons, List.sum_cons]
    omega
  have rs : refs rest g' = refs rest g := refs_congr same
  have ws : refMuts rest g' = refMuts rest g := refMuts_congr same
  have above : ∀ t ∈ refs rest g ++ refMuts rest g, (∀ x, t.Contains x 1 → o ≤ x.toNat) ∧
      t.base.toNat + t.len ≤ o + (((r, a) :: rest).map (·.2.room)).sum := by
    intro t ht
    obtain ⟨start, stop⟩ := old.bounds t ht
    refine ⟨fun x hx => by have := start x hx; omega, ?_⟩
    simp only [List.map_cons, List.sum_cons]
    omega
  refine ⟨g', m', ⟨args', ?_, ?_, ?_⟩, here⟩
  all_goals
    rcases kind with ⟨al, rfl⟩ | ⟨al, rfl⟩ | ⟨al, rfl⟩
    all_goals simp only [refs, refMuts, List.filterMap_cons] at rs ws far above ⊢
    all_goals simp only [rs, ws, here]
  · exact old.apart
  iterate 2 exact List.pairwise_cons.mpr ⟨fun t ht => far t (List.mem_append_right _ ht), old.apart⟩
  · intro t ht w hw
    rcases List.mem_cons.mp ht with rfl | ht
    · exact far w (List.mem_append_right _ hw)
    · exact old.shared t ht w hw
  iterate 2
    intro t ht w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact (far t (List.mem_append_left _ ht)).symm
    · exact old.shared t ht w hw
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact low
    · exact above t ht
  iterate 2
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact above t (List.mem_append_left _ ht)
    rcases List.mem_cons.mp ht with rfl | ht
    · exact low
    · exact above t (List.mem_append_right _ ht)

/-- Memory holds any arguments it has room for, and a first unaligned buffer is at the start. -/
theorem place [DecidableEq R] : ∀ (args : List (R × Arg)) (o : Nat), (args.map (·.1)).Nodup →
    o + (args.map (·.2.room)).sum ≤ 2 ^ 64 → ∃ g m, Placed args o g m ∧
      ∀ r bytes rest, args = (r, .refMut bytes) :: rest → g r = BitVec.ofNat 64 o
  | [], _, _, _ => ⟨fun _ => 0, fun _ => 0, ⟨by simp, .nil, by simp [refs], by simp [refs, refMuts]⟩, nofun⟩
  | (r, a) :: rest, o, distinct, fit => by
    rw [List.map_cons, List.nodup_cons] at distinct
    obtain ⟨fresh, distinct⟩ := distinct
    simp only [List.map_cons, List.sum_cons] at fit
    have other : ∀ b ∈ rest, b.1 ≠ r := fun b hb e => fresh (List.mem_map.mpr ⟨b, hb, e⟩)
    have buffer {bytes} {al : ℕ+} (room : a.room = bytes.length + (al - 1))
        (holds : ∀ m p, memoryBytes m p bytes.length = bytes ∧ p.toNat % al = 0 → a.At m p)
        (kind : (∃ al, a = .ref bytes al) ∨ (∃ al, a = .refMut bytes al) ∨ ∃ al, a = .out bytes.length al) :
        ∃ g m, Placed ((r, a) :: rest) o g m ∧ g r = BitVec.ofNat 64 (up o al) := by
      obtain ⟨le, low, multiple⟩ := up_spec o al
      rw [room] at fit
      obtain ⟨g, m, old, -⟩ := place rest (up o al + bytes.length) distinct (by omega)
      refine old.cons other le (by omega) (by omega) (fun m e => holds m _ ⟨e, ?_⟩) kind
      rw [BitVec.toNat_ofNat]
      rcases (show up o al ≤ 2 ^ 64 by omega).eq_or_lt with e | lt
      · rw [e]; simp
      · rwa [Nat.mod_eq_of_lt lt]
    cases a with
    | imm value =>
      obtain ⟨g, m, old, -⟩ := place rest o distinct (by omega)
      have same : ∀ b ∈ rest, Function.update g r value b.1 = g b.1 := fun b hb =>
        Function.update_of_ne (other b hb) _ _
      have rs : refs ((r, .imm value) :: rest) (Function.update g r value) = refs rest g := by
        rw [← refs_congr same]; rfl
      have ws : refMuts ((r, .imm value) :: rest) (Function.update g r value) = refMuts rest g := by
        rw [← refMuts_congr same]; rfl
      refine ⟨Function.update g r value, m, ⟨?_, ws ▸ old.apart, rs ▸ ws ▸ old.shared, ?_⟩, nofun⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact Function.update_self ..
        · rw [same b hb]; exact old.holds b hb
      · rw [rs, ws, List.map_cons, List.sum_cons]
        simpa [Arg.room] using old.bounds
    | ref bytes al =>
      obtain ⟨g, m, placed, -⟩ := buffer rfl (fun _ _ h => h) (.inl ⟨al, rfl⟩)
      exact ⟨g, m, placed, nofun⟩
    | refMut bytes al =>
      obtain ⟨g, m, placed, first⟩ := buffer rfl (fun _ _ h => h) (.inr (.inl ⟨al, rfl⟩))
      refine ⟨g, m, placed, fun _ _ _ e => ?_⟩
      cases e
      rw [first, up, PNat.one_coe, Nat.sub_self, Nat.div_one, Nat.one_mul, Nat.add_zero]
    | out size al =>
      have len : (List.replicate size (0 : BitVec 8)).length = size := List.length_replicate
      obtain ⟨g, m, placed, -⟩ := buffer (bytes := .replicate size 0) (al := al) (by rw [len]; rfl) (fun _ _ h => h.2)
        (.inr (.inr ⟨al, by rw [len]⟩))
      exact ⟨g, m, placed, nofun⟩

theorem refs_map {S : Type} (f : R → S) (g : S → Addr) (l : List (R × Arg)) :
    refs (l.map (Prod.map f id)) g = refs l (g ∘ f) := by
  rw [refs, List.filterMap_map]
  exact List.filterMap_congr fun a _ => by rcases a with ⟨r, _ | _ | _ | _⟩ <;> rfl

theorem refMuts_map {S : Type} (f : R → S) (g : S → Addr) (l : List (R × Arg)) :
    refMuts (l.map (Prod.map f id)) g = refMuts l (g ∘ f) := by
  rw [refMuts, List.filterMap_map]
  exact List.filterMap_congr fun a _ => by rcases a with ⟨r, _ | _ | _ | _⟩ <;> rfl

variable {α : Type} [Layout α] (d : Operands R α)

variable {d} in
/-- Only the argument registers matter. -/
theorem Operands.Passed.congr {sp : Addr} (passed : d.Passed g sp m) (same : ∀ a ∈ d.args, h a.1 = g a.1) :
    d.Passed h sp m := by
  have rs : refs d.args h = refs d.args g := refs_congr same
  have ws : d.owned h sp = d.owned g sp := congrArg _ (refMuts_congr same)
  exact ⟨fun a ha => by rw [same a ha]; exact passed.args a ha, ws ▸ passed.owned, rs ▸ ws ▸ passed.shared⟩

/-- Some registers and memory hold the arguments, above a stack at address 0. -/
theorem Operands.passed_satisfiable [DecidableEq R] : ∃ g m, d.Passed g (BitVec.ofNat 64 d.stack) m := by
  obtain ⟨g, m, placed, -⟩ := place d.args d.stack d.regs d.fits.2
  have low : ∀ w ∈ refs d.args g ++ refMuts d.args g,
      (⟨BitVec.ofNat 64 d.stack - BitVec.ofNat 64 d.stack, d.stack⟩ : Region).Disjoint w := by
    intro w hw x hx hx'
    rw [BitVec.sub_self] at hx
    have := within (o := 0) (by have := d.fits.1; omega) hx
    have := (placed.bounds w hw).1 x hx'
    omega
  refine ⟨g, m, placed.holds, List.pairwise_cons.mpr
    ⟨fun w hw => low w (List.mem_append_right _ hw), placed.apart⟩, fun r hr w hw => ?_⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · exact (low r (List.mem_append_left _ hr)).symm
  · exact placed.shared r hr w hw

theorem Operands.returned_satisfiable (gpr : R → Addr) (m : Mem) : ∃ r, d.Returned gpr m r := d.onto _ _

/-! ## Integers in memory -/

theorem read_bytes (m : Mem) (p : Addr) (n : Nat) : (m.read p n).toLEBytes = memoryBytes m p n := by
  have len : (m.read p n).toLEBytes.length = n := by rw [BitVec.toLEBytes_length]; omega
  apply List.ext_getElem (by rw [len]; simp [memoryBytes])
  intro i h1 h2
  rw [len] at h1
  simp only [memoryBytes, List.getElem_map, List.getElem_range]
  rw [← Mem.extractLsb'_read m p h1]
  apply BitVec.eq_of_getElem_eq
  intro j hj
  rw [BitVec.getElem_toLEBytes_eq_getElem _ _ _ (by omega) hj (by omega), BitVec.getElem_extractLsb',
    BitVec.getLsbD_eq_getElem (by omega)]

/-- The bytes of consecutive little-endian integers. -/
def le {w : Nat} (words : List (BitVec w)) : List (BitVec 8) := words.flatMap BitVec.toLEBytes

theorem le_length {k : Nat} (ws : List (BitVec (8 * k))) : (le ws).length = k * ws.length := by
  have : ∀ w ∈ ws, w.toLEBytes.length = k := fun w _ => by rw [BitVec.toLEBytes_length]; omega
  rw [le, List.length_flatMap, List.map_congr_left this, List.map_const', List.sum_replicate, smul_eq_mul,
    Nat.mul_comm]

/-- Bytes of memory are the integers read there. -/
theorem memoryBytes_eq (m : Mem) (p : Addr) (k n : Nat) :
    memoryBytes m p (k * n) = le ((List.range n).map fun i => m.read (p + BitVec.ofNat 64 (k * i)) k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, le, List.flatMap_append, ← le, ← ih, Nat.mul_succ]
    simp only [memoryBytes, List.range_add, List.map_append, List.map_map, List.map_cons, List.map_nil,
      List.flatMap_singleton, read_bytes]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem le_inj {k : Nat} (hk : 0 < k) : ∀ {xs ys : List (BitVec (8 * k))}, le xs = le ys → xs = ys
  | [], [], _ => rfl
  | [], y :: ys, h | y :: ys, [], h => by
    have := congrArg List.length h
    simp only [le_length, List.length_cons, List.length_nil, Nat.mul_succ] at this
    omega
  | x :: xs, y :: ys, h => by
    have := List.append_inj h (by simp only [BitVec.toLEBytes_length])
    have head : x = y := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      have e := BitVec.getElem_toLEBytes_eq_getElem x (i / 8) (i % 8) (by simp; omega) (by omega) (by omega)
      have f := BitVec.getElem_toLEBytes_eq_getElem y (i / 8) (i % 8) (by simp; omega) (by omega) (by omega)
      simp only [this.1, Nat.div_add_mod] at e f
      exact e.symm.trans f
    rw [head, le_inj hk this.2]

/-- The integers a proof reads are the ones whose bytes memory holds. -/
theorem read_le {k n : Nat} (hk : 0 < k) {ws : List (BitVec (8 * k))} (h : memoryBytes m p n = le ws) :
    ∀ i (hi : i < ws.length), m.read (p + BitVec.ofNat 64 (k * i)) k = ws[i] := by
  have len := congrArg List.length h
  rw [le_length, memoryBytes, List.length_map, List.length_range] at len
  subst len
  rw [memoryBytes_eq] at h
  intro i hi
  rw [← List.getElem_of_eq (le_inj hk h) (by simpa using hi), List.getElem_map, List.getElem_range]

/-! ## Rust values in memory -/

/-- Element `i` of the concatenated elements, each of `k` bytes. -/
theorem piece {α : Type} [Inhabited α] {f : α → List (BitVec 8)} {k : Nat} (len : ∀ x, (f x).length = k) :
    ∀ (xs : List α) (i : Nat), i < xs.length → ((xs.flatMap f).drop (k * i)).take k = f xs[i]!
  | [], _, h => by simp at h
  | x :: xs, 0, _ => by simp [← len x]
  | x :: xs, i + 1, h => by
    rw [List.flatMap_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (len x),
      List.getElem!_cons_succ]
    exact piece len xs i (by simpa using h)

/-- Memory that holds an array's bytes holds each element's. -/
theorem part_held {β : Type} [Inhabited β] {f : β → List (BitVec 8)} {k n : Nat} {xs : List β}
    (len : ∀ x, (f x).length = k) (h : memoryBytes m p n = xs.flatMap f) {i : Nat} (hi : i < xs.length) :
    memoryBytes m (p + BitVec.ofNat 64 (k * i)) k = f xs[i]! := by
  have size : n = k * xs.length := by
    have := congrArg List.length h
    rwa [List.length_flatMap, List.map_congr_left fun x _ => len x, List.map_const', List.sum_replicate,
      smul_eq_mul, Nat.mul_comm, memoryBytes, List.length_map, List.length_range] at this
  have fit : k * i + k ≤ n := by rw [size, ← Nat.mul_succ]; exact Nat.mul_le_mul_left k hi
  rw [← piece len xs i hi, ← h]
  apply List.ext_getElem
  · simp [memoryBytes]; omega
  · intro j h1 h2
    simp only [memoryBytes, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop,
      BitVec.add_assoc, ← BitVec.ofNat_add]

/-- Memory that holds two lists holds the second after the first. -/
theorem rest_held {a b : Nat} {xs ys : List (BitVec 8)} (h : memoryBytes m p (a + b) = xs ++ ys) (len : xs.length = a) :
    memoryBytes m (p + BitVec.ofNat 64 a) b = ys := by
  rw [memoryBytes, List.range_add, List.map_append, List.map_map] at h
  rw [← (List.append_inj h (by simp [len])).2]
  simp only [memoryBytes, Function.comp_def, BitVec.add_assoc, BitVec.ofNat_add]

theorem flatMap_le {β : Type} {w : Nat} (f : β → BitVec w) (xs : List β) :
    xs.flatMap (fun x => (f x).toLEBytes) = le (xs.map f) := by rw [le, List.flatMap_map]

/-- A byte occupies itself. -/
theorem flatMap_u8 (xs : List U8) : xs.flatMap bytes = xs.map (·.bv) :=
  (List.flatMap_congr fun x _ => by simp [bytes, BitVec.toLEBytes]).trans (List.map_eq_flatMap ..).symm

/-- The 64-bit words a proof reads are the ones whose bytes memory holds. -/
theorem read_words {n : Nat} {xs : List U64} (h : memoryBytes m p n = xs.flatMap bytes) :
    ∀ i (hi : i < xs.length), m.read (p + BitVec.ofNat 64 (8 * i)) 8 = xs[i].bv := fun i hi => by
  have := read_le (k := 8) (by decide) (h.trans (flatMap_le UScalar.bv xs)) i (by simpa using hi)
  rwa [List.getElem_map] at this

end rind.abi
