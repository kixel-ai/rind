module
public import Rind.CallDescProof
public import Rind.X86_64.SysV
public import VerifiedGarbage.TCB.X86_64.Target
import VerifiedGarbage.Proof.Framework.Mem
@[expose] public section

/-! Every description has a possible entry state and a possible result. -/

open VG VG.X86_64
namespace rind.x86_64.sysv
open abi
open asm (S I)

variable {α : Type} [Layout α] (d : CallDesc α)

/-- The size of the return address, if the code can tell where it is. -/
def CallDesc.link : Nat := if d.ret ∨ d.pushed ≠ [] then 8 else 0

/-- Where the stack pointer goes above address 0: past the stack, and the padding that aligns it. -/
def CallDesc.depth : Nat := (if d.sp16 then (24 - d.stack % 16) % 16 else 0) + d.stack

theorem CallDesc.depth_le : d.stack ≤ d.depth ∧ d.depth ≤ d.stack + (if d.sp16 then 15 else 0) ∧
    (d.sp16 → d.depth % 16 = 8) := by
  rw [depth]; split
  · omega
  · exact ⟨by omega, by omega, fun h => absurd h ‹_›⟩

/-- One buffer for the stack, the return address and the pushed arguments, then the statics and the arguments. -/
def CallDesc.laid : List (Option (String ⊕ Reg) × Arg) :=
  (none, .refMut (.replicate (d.depth + d.link) 0 ++ le d.pushed)) ::
    (d.statics.map (Prod.map (some ∘ .inl) id) ++ d.args.map (Prod.map (some ∘ .inr) id))

/-- Part of a region whose bytes do not wrap. -/
private theorem part {p x : Addr} {i n size : Nat} (fit : i + n ≤ size) (small : size ≤ 2 ^ 64)
    (h : (⟨p + BitVec.ofNat 64 i, n⟩ : Region).Contains x 1) :
    (⟨p, size⟩ : Region).Contains x 1 ∧ i ≤ (x - p).toNat ∧ (x - p).toNat < i + n := by
  simp only [Region.Contains] at h ⊢
  have e : x - (p + BitVec.ofNat 64 i) = x - p - BitVec.ofNat 64 i :=
    (BitVec.sub_sub ..).symm
  rw [e, BitVec.toNat_sub, BitVec.toNat_ofNat] at h
  have := (x - p).isLt
  omega

/-- Some entry state also keeps the pushed arguments clear of what the code reads. -/
theorem entry_apart : ∃ s, Entry d s ∧ ∀ r ∈ refs d.args s.vg.gpr ++ (refs d.statics s.vg.syms ++ refMuts d.statics s.vg.syms),
    r.Disjoint ⟨s.vg.gpr .rsp + 8, 8 * d.pushed.length⟩ := by
  have returns (h : d.ret) : d.link = 8 := ite_eq_left (.inl h)
  have pushes (h : 0 < d.pushed.length) : d.link = 8 := ite_eq_left (.inr (List.ne_nil_of_length_pos h))
  obtain ⟨deep, shallow, aligned⟩ := d.depth_le
  have fits := d.fits.1
  let size := d.depth + d.link + 8 * d.pushed.length
  let frame : List (BitVec 8) := .replicate (d.depth + d.link) 0 ++ le d.pushed
  have len : frame.length = size := by
    simp only [frame, size, List.length_append, List.length_replicate, le_length (k := 8)]
  have total : (d.laid.map (·.2.room)).sum =
      size + ((d.statics.map (·.2.room)).sum + (d.args.map (·.2.room)).sum) := by
    simp only [CallDesc.laid, List.map_cons, List.map_append, List.map_map, List.sum_cons, List.sum_append]
    congr 1
  have room : size + (d.statics.map (·.2.room)).sum + (d.args.map (·.2.room)).sum <
      min (2 ^ 64 + 1) (d.limit.getD (2 ^ 64 + 1)) := by
    refine lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right ?_ _) _) d.room
    simp only [size, CallDesc.link]
    split
    · omega
    · rename_i none
      simpa [not_not.mp (not_or.mp none).2] using shallow
  have cap : (d.laid.map (·.2.room)).sum < min (2 ^ 64 + 1) (d.limit.getD (2 ^ 64 + 1)) := by
    rw [total]; omega
  have names : (d.laid.map (·.1)).Nodup := by
    simp only [CallDesc.laid, List.map_cons, List.map_append, List.map_map]
    refine List.nodup_cons.mpr ⟨by simp, List.nodup_append'.mpr ⟨?_, ?_, ?_⟩⟩
    · simpa [Function.comp_def] using d.symbols.map ((Option.some_injective _).comp (Sum.inl_injective (β := Reg)))
    · simpa [Function.comp_def] using d.regs.map ((Option.some_injective _).comp (Sum.inr_injective (α := String)))
    · rintro _ h h'
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp h
      obtain ⟨_, -, e⟩ := List.mem_map.mp h'
      cases e
  obtain ⟨g, m, placed⟩ := place d.laid 0 names (by omega)
  -- The stack pointer is where the return address goes, and a repeat holds what its register does.
  let f := g none
  let sp := f + BitVec.ofNat 64 d.depth
  let own (r : Reg) : Addr := if r = .rsp then sp else g (some (.inr r))
  let gpr (r : Reg) : Addr := open Classical in if h : ∃ p ∈ d.same, p.1 = r then own h.choose.2 else own r
  let s₀ : S := { lo := 0, vg := {
    gpr, cf := none, zf := none, sf := none, of := none, mem := m, syms := fun n => g (some (.inl n)), rd := [], wr := [] } }
  let s : S := { s₀ with vg := { s₀.vg with
    rd := refs d.args gpr ++ refs (d.constants s₀) id
    wr := (if d.ret then [⟨gpr .rsp, 8⟩] else if d.stack = 0 then [] else [⟨gpr .rsp, 0⟩]) ++ refMuts d.args gpr } }
  obtain ⟨distinct, once⟩ := d.distinct
  obtain ⟨-, repeats, fresh⟩ := List.nodup_append'.mp distinct
  have alone {r : Reg} (h : r ∉ d.same.map (·.1)) : gpr r = own r :=
    dite_eq_right fun ⟨p, hp, e⟩ => h (e ▸ List.mem_map_of_mem hp)
  have rsp : gpr .rsp = sp := (alone (fresh List.mem_cons_self)).trans (ite_eq_left rfl)
  have arg : ∀ a ∈ d.args, gpr a.1 = g (some (.inr a.1)) := fun a ha =>
    (alone (fresh (List.mem_cons_of_mem _ (List.mem_map_of_mem ha)))).trans (ite_eq_right fun (e : a.1 = .rsp) =>
      (List.nodup_cons.mp (List.nodup_append'.mp distinct).1).1 (e ▸ List.mem_map_of_mem ha))
  -- Where the pieces are.
  have reads : refs d.laid g = refs d.statics s₀.vg.syms ++ refs d.args gpr := by
    rw [refs_congr (h := g ∘ some ∘ .inr) arg]
    rw [CallDesc.laid, refs, List.filterMap_cons, List.filterMap_append]
    exact congrArg₂ (· ++ ·) (refs_map (some ∘ Sum.inl) g d.statics) (refs_map (some ∘ Sum.inr) g d.args)
  have writes : refMuts d.laid g = ⟨f, size⟩ :: (refMuts d.statics s₀.vg.syms ++ refMuts d.args gpr) := by
    rw [refMuts_congr (h := g ∘ some ∘ .inr) arg, ← len]
    rw [CallDesc.laid, refMuts, List.filterMap_cons, List.filterMap_append]
    exact congrArg _ (congrArg₂ (· ++ ·) (refMuts_map (some ∘ Sum.inl) g d.statics) (refMuts_map (some ∘ Sum.inr) g d.args))
  obtain ⟨holds, apart, shared, -, near⟩ := placed
  have bounds := near _ [] (List.append_nil _).symm
  have start : f.toNat = 0 := by
    have := near [_] _ rfl ⟨f, frame.length⟩ (by simp [refs, refMuts, f, frame])
    simpa [Arg.room, frame] using this
  rw [writes] at apart shared bounds
  rw [reads] at shared bounds
  obtain ⟨apart, others⟩ := List.pairwise_cons.mp apart
  have kept := apart
  have others := (List.pairwise_append.mp others).2.1
  have apart : ∀ w ∈ refMuts d.args gpr, (⟨f, size⟩ : Region).Disjoint w := fun w hw =>
    apart w (List.mem_append_right _ hw)
  have small : size ≤ 2 ^ 64 := by omega
  have spn : sp.toNat = d.depth := by
    have : d.depth ≠ 2 ^ 64 := fun e => by
      cases h : d.sp16
      · simp only [h, Bool.false_eq_true, ↓reduceIte] at shallow; omega
      · have := aligned h; omega
    simp only [sp, BitVec.toNat_add, BitVec.toNat_ofNat, start]
    omega
  have stack {x} (h : (⟨gpr .rsp - BitVec.ofNat 64 d.stack, d.stack⟩ : Region).Contains x 1) :
      (⟨f, size⟩ : Region).Contains x 1 ∧ (x - f).toNat < d.depth := by
    rw [rsp, show sp - BitVec.ofNat 64 d.stack = f + BitVec.ofNat 64 (d.depth - d.stack) by
      simp only [sp]; bv_omega] at h
    have := part (size := size) (by omega) small h
    exact ⟨this.1, by omega⟩
  have ret {x} (given : d.ret) (h : (⟨gpr .rsp, 8⟩ : Region).Contains x 1) :
      (⟨f, size⟩ : Region).Contains x 1 ∧ d.depth ≤ (x - f).toNat ∧ (x - f).toNat < d.depth + 8 := by
    have := returns given
    rw [rsp] at h
    exact part (by omega) small h
  -- A constant is the pushed arguments, above the return address, or a static.
  let block : Region := ⟨f + BitVec.ofNat 64 (d.depth + 8), 8 * d.pushed.length⟩
  have above : sp + 8 = block.base := by simp only [sp, block, BitVec.add_assoc, BitVec.ofNat_add]; rfl
  have constant : ∀ r ∈ refs (d.constants s) id,
      (0 < d.pushed.length ∧ r = block) ∨ r ∈ refs d.statics s₀.vg.syms := by
    intro r hr
    rw [CallDesc.constants, refs, List.filterMap_append] at hr
    rcases List.mem_append.mp hr with hr | hr
    · split at hr
      · simp at hr
      · rename_i some
        refine .inl ⟨List.length_pos_iff.mpr some, (List.mem_singleton.mp hr).trans ?_⟩
        change (⟨gpr .rsp + 8, (le d.pushed).length⟩ : Region) = _
        rw [rsp, above, le_length (k := 8)]
    · exact .inr (by rwa [← refs, refs_map] at hr)
  have pushed {x} (some : 0 < d.pushed.length) (h : block.Contains x 1) :
      (⟨f, size⟩ : Region).Contains x 1 ∧ d.depth + 8 ≤ (x - f).toNat := by
    have := pushes some
    have := part (size := size) (by omega) small h
    exact ⟨this.1, by omega⟩
  have held : memoryBytes m f (d.depth + d.link + 8 * d.pushed.length) = .replicate (d.depth + d.link) 0 ++ le d.pushed := by
    have := (holds _ List.mem_cons_self).1
    change memoryBytes m f frame.length = _ at this
    rwa [len] at this
  refine ⟨s, ⟨⟨fun a ha => ?_, ?_, ?_⟩, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun r hr x hx hx' => ?_⟩
  · change a.2.At m (gpr a.1)
    rw [arg a ha]
    exact holds (some (.inr a.1), a.2) (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_map.mpr ⟨a, ha, rfl⟩)))
  · exact List.pairwise_cons.mpr ⟨fun w hw x hx => apart w hw x (stack hx).1, others⟩
  · intro r hr w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact fun x hx hx' => shared r (List.mem_append_right _ hr) _ List.mem_cons_self x hx (stack hx').1
    · exact shared r (List.mem_append_right _ hr) w (List.mem_cons_of_mem _ (List.mem_append_right _ hw))
  · change 0 + d.stack ≤ (gpr .rsp).toNat
    rw [rsp, spn]; omega
  · intro r hr
    have h : ∃ p ∈ d.same, p.1 = r.1 := ⟨r, hr, rfl⟩
    have e := List.inj_on_of_nodup_map repeats h.choose_spec.1 hr h.choose_spec.2
    change gpr r.1 = gpr r.2
    rw [alone (once r hr), show gpr r.1 = own h.choose.2 from dite_eq_left h, e]
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · split at ha
      · simp at ha
      · rename_i some
        obtain rfl := List.mem_singleton.mp ha
        refine ⟨?_, Nat.mod_one _⟩
        change memoryBytes m (gpr .rsp + 8) (le d.pushed).length = le d.pushed
        rw [rsp, above, le_length (k := 8)]
        have := rest_held held (by simp)
        rwa [pushes (List.length_pos_iff.mpr some)] at this
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
      exact holds (some (.inl t.1), t.2) (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map.mpr ⟨t, ht, rfl⟩)))
  · intro r hr w hw x hx hx'
    rcases constant r hr with ⟨hi, rfl⟩ | hr
    · rcases List.mem_cons.mp hw with rfl | hw
      · have := (pushed hi hx).2; have := (stack hx').2; omega
      · exact apart w hw x (pushed hi hx).1 hx'
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact shared r (List.mem_append_left _ hr) _ List.mem_cons_self x hx (stack hx').1
      · exact shared r (List.mem_append_left _ hr) w (List.mem_cons_of_mem _ (List.mem_append_right _ hw)) x hx hx'
  · intro given r hr x hx hx'
    have hx' := ret given hx'
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact shared r (List.mem_append_right _ hr) _ List.mem_cons_self x hx hx'.1
      · rcases constant r hr with ⟨hi, rfl⟩ | hr
        · have := (pushed hi hx).2; omega
        · exact shared r (List.mem_append_left _ hr) _ List.mem_cons_self x hx hx'.1
    · exact apart r hr x hx'.1 hx
  · intro given
    change (gpr .rsp).toNat % 16 = 8
    rw [rsp, spn]; exact aligned given
  · intro l hl r hr
    rw [Option.mem_def.mp hl, Option.getD_some] at cap
    have low {t : Region} (h : t ∈ refs d.statics s₀.vg.syms ++ refs d.args gpr ++
        ⟨f, size⟩ :: (refMuts d.statics s₀.vg.syms ++ refMuts d.args gpr)) : t.base.toNat + t.len < l := by
      have := bounds t h
      omega
    rcases List.mem_append.mp hr with hr | hr <;> rcases List.mem_append.mp hr with hr | hr
    · exact low (by simp [hr])
    · rcases constant r hr with ⟨hi, rfl⟩ | hr
      · have := pushes hi
        have := Nat.mod_le (f.toNat + (d.depth + 8) % 2 ^ 64) (2 ^ 64)
        have := Nat.mod_le (d.depth + 8) (2 ^ 64)
        simp only [block, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      · exact low (by simp [hr])
    · have : r.base = sp ∧ r.len ≤ d.link := by
        rw [← rsp]
        split at hr
        · rename_i given
          simp [List.mem_singleton.mp hr, returns given]
        · split at hr <;> simp_all
      rw [this.1, spn]
      omega
    · exact low (by simp [hr])
  · change (⟨gpr .rsp + 8, _⟩ : Region).Contains x 1 at hx'
    have some : 0 < d.pushed.length := by simp only [Region.Contains] at hx'; omega
    rw [rsp, above] at hx'
    have inside := (pushed some hx').1
    rcases List.mem_append.mp hr with hr | hr
    · exact shared r (List.mem_append_right _ hr) _ List.mem_cons_self x hx inside
    rcases List.mem_append.mp hr with hr | hr
    · exact shared r (List.mem_append_left _ hr) _ List.mem_cons_self x hx inside
    · exact kept r (List.mem_append_left _ hr) x inside hx

theorem entry_satisfiable : ∃ s, Entry d s := (entry_apart d).imp fun _ h => h.1

/-! ## What an entry state gives a proof -/

/-- A call that reads its borrows alone and leaves the return address be. -/
def CallDesc.Plain : Prop := d.ret = false ∧ d.pushed = [] ∧ d.statics = []

variable {d} {s : S}

theorem Entry.plain (e : Entry d s) (h : d.Plain) : s.vg.rd = refs d.args s.vg.gpr ∧
    s.vg.wr = (if d.stack = 0 then [] else [⟨s.vg.gpr .rsp, 0⟩]) ++ refMuts d.args s.vg.gpr := by
  obtain ⟨ret, pushed, statics⟩ := h
  have rd := e.rd
  have wr := e.wr
  rw [CallDesc.constants, pushed, statics, ite_eq_left rfl] at rd
  rw [ret] at wr
  exact ⟨rd.trans (List.append_nil _), wr⟩

/-- What a shared borrow says. -/
theorem Entry.ref (e : Entry d s) {r : Reg} {b : List (BitVec 8)} {align : ℕ+} (h : (r, .ref b align) ∈ d.args) :
    memoryBytes s.vg.mem (s.vg.gpr r) b.length = b ∧ (s.vg.gpr r).toNat % align = 0 ∧
      ⟨s.vg.gpr r, b.length⟩ ∈ s.vg.rd := by
  obtain ⟨held, aligned⟩ := e.args _ h
  exact ⟨held, aligned, e.rd ▸ List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, h, rfl⟩)⟩

/-- What a pushed argument or a static says. -/
theorem Entry.const (e : Entry d s) {p : Addr} {b : List (BitVec 8)} {align : ℕ+} (h : (p, .ref b align) ∈ d.constants s) :
    memoryBytes s.vg.mem p b.length = b ∧ p.toNat % align = 0 ∧ ⟨p, b.length⟩ ∈ s.vg.rd := by
  obtain ⟨held, aligned⟩ := e.constants _ h
  exact ⟨held, aligned, e.rd ▸ List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, h, rfl⟩)⟩

/-- Two regions that share no byte are apart. -/
theorem apart {r t : Region} (h : r.Disjoint t) (pr : 0 < r.len) (pt : 0 < t.len) :
    r.base.toNat + r.len ≤ t.base.toNat ∨ t.base.toNat + t.len ≤ r.base.toNat := by
  by_contra! both
  have low := h r.base
  have high := h t.base
  simp only [Region.Contains, BitVec.toNat_sub] at low high
  omega

/-- Each buffer is clear of the call's stack. -/
theorem Entry.frame (e : Entry d s) : ∀ r ∈ s.vg.rd ++ refMuts d.args s.vg.gpr,
    r.Disjoint ⟨s.vg.gpr .rsp - BitVec.ofNat 64 d.stack, d.stack⟩ := fun r hr => by
  rcases List.mem_append.mp hr with hr | hr
  · rw [e.rd] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact e.shared r hr _ List.mem_cons_self
    · exact e.constant r hr _ List.mem_cons_self
  · exact fun x h h' => (List.pairwise_cons.mp e.owned).1 r hr x h' h

/-- Each buffer ends below the limit, and is clear of the call's stack. -/
theorem Entry.off {l : Nat} (e : Entry d s) (limit : d.limit = some l) (stack : 0 < d.stack) :
    ∀ r ∈ s.vg.rd ++ refMuts d.args s.vg.gpr, 0 < r.len → r.base.toNat + r.len < l ∧
      (r.base.toNat + r.len ≤ (s.vg.gpr .rsp).toNat - d.stack ∨ (s.vg.gpr .rsp).toNat ≤ r.base.toNat) := by
  have room := e.stack
  refine fun r hr pos => ⟨e.limit l limit r (by rw [e.wr]; simp only [List.mem_append] at hr ⊢; tauto), ?_⟩
  have base : (s.vg.gpr .rsp - BitVec.ofNat 64 d.stack).toNat = (s.vg.gpr .rsp).toNat - d.stack := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have := apart (e.frame r hr) pos stack
  simp only [base] at this
  omega

/-- An address outside the call's stack is below it or above the stack pointer. -/
theorem Entry.beyond (e : Entry d s) {y : Addr}
    (h : ¬ (⟨s.vg.gpr .rsp - BitVec.ofNat 64 d.stack, d.stack⟩ : Region).Contains y 1) :
    y.toNat + d.stack < (s.vg.gpr .rsp).toNat ∨ (s.vg.gpr .rsp).toNat ≤ y.toNat := by
  have room := e.stack
  have base : (s.vg.gpr .rsp - BitVec.ofNat 64 d.stack).toNat = (s.vg.gpr .rsp).toNat - d.stack := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  simp only [Region.Contains, BitVec.toNat_sub, base] at h
  omega

/-- A function's proof that keeps the registers outside `changed` gives what Rust relies on. -/
theorem Frame.of {u : S} {changed : List Reg} (clobbers : d.clobbers = volatile)
    (vectors : d.low = true ∧ d.high = true ∧ d.masks = true) (gpr : ∀ g ∉ changed, u.vg.gpr g = s.vg.gpr g)
    (mxcsr : u.vg.mxcsr = s.vg.mxcsr) (mem : Outside (d.owned s.vg.gpr (s.vg.gpr .rsp)) s.vg.mem u.vg.mem)
    (few : changed.all (volatile.contains ·) = true := by decide) : Frame d s u := by
  refine ⟨fun r hr => gpr r fun h => hr ?_, by simp [vectors], by simp [vectors], by simp [vectors], mxcsr, mem⟩
  rw [clobbers]
  simpa using List.all_eq_true.mp few r h

/-- `Frame.of` for a proof that says which registers it keeps. -/
theorem Frame.saved {u : S} (clobbers : d.clobbers = volatile)
    (vectors : d.low = true ∧ d.high = true ∧ d.masks = true) (gpr : ∀ g ∈ calleeSaved, u.vg.gpr g = s.vg.gpr g)
    (mxcsr : u.vg.mxcsr = s.vg.mxcsr) (mem : Outside (d.owned s.vg.gpr (s.vg.gpr .rsp)) s.vg.mem u.vg.mem) :
    Frame d s u :=
  .of (changed := volatile) clobbers vectors
    (fun g hg => gpr g (by cases g <;> first | decide | exact absurd (by decide) hg)) mxcsr mem

/-- The return address ends below the limit, and so does each buffer, below the call's stack or above its return address. -/
theorem Entry.clear {l : Nat} (e : Entry d s) (ret : d.ret = true) (limit : d.limit = some l) (stack : 0 < d.stack) :
    (s.vg.gpr .rsp).toNat + 8 < l ∧
    ∀ r ∈ s.vg.rd ++ refMuts d.args s.vg.gpr, 0 < r.len → r.base.toNat + r.len < l ∧
      (r.base.toNat + r.len ≤ (s.vg.gpr .rsp).toNat - d.stack ∨ (s.vg.gpr .rsp).toNat + 8 ≤ r.base.toNat) := by
  have wr := e.wr
  simp only [ret, ↓reduceIte] at wr
  have top := e.limit l limit ⟨s.vg.gpr .rsp, 8⟩ (by simp [wr])
  refine ⟨top, fun r hr pos => ?_⟩
  have off := e.off limit stack r hr pos
  have := apart (e.ret ret r hr) pos (Nat.zero_lt_succ 7)
  dsimp only at this
  omega

/-- What the call reads is apart from what it writes. -/
theorem Entry.sep (e : Entry d s) {r w : Region} (hr : r ∈ s.vg.rd) (hw : w ∈ refMuts d.args s.vg.gpr) (pr : 0 < r.len)
    (pw : 0 < w.len) : w.base.toNat + w.len ≤ r.base.toNat ∨ r.base.toNat + r.len ≤ w.base.toNat := by
  refine (apart ?_ pr pw).symm
  rw [e.rd] at hr
  rcases List.mem_append.mp hr with hr | hr
  · exact e.shared r hr w (List.mem_cons_of_mem _ hw)
  · exact e.constant r hr w (List.mem_cons_of_mem _ hw)

variable (d)

theorem possible {Code : Type} {run : Code → S → List Leak → S → Prop} {rust : Aeneas.Std.Result α} {code : Code} :
    (∃ s, (d.callBy run rust code).entry s) ∧ ∀ s u, ∃ r, (d.callBy run rust code).output s u r :=
  ⟨entry_satisfiable d, fun _ _ => d.returned_satisfiable _ _⟩

theorem u128_possible {rust : Aeneas.Std.Result (Aeneas.Std.U128 × α)} {code : Prog I} :
    (∃ s, (d.u128 rust code).entry s) ∧ ∀ s u, ∃ r, (d.u128 rust code).output s u r := by
  refine ⟨entry_satisfiable d, fun s u => ?_⟩
  obtain ⟨r, h⟩ := d.returned_satisfiable s.vg.gpr u.vg.mem
  exact ⟨(⟨u.vg.gpr .rdx ++ u.vg.gpr .rax⟩, r), rfl, h⟩

theorem callWith_possible {α β ρ : Type} [Layout β] [Returns ρ] {d : CallDesc β} {rust : Aeneas.Std.Result α}
    {code : Prog I} {value : β → ρ → α} :
    (∃ s, (d.callWith rust code value).entry s) ∧ ∀ s u, ∃ r, (d.callWith rust code value).output s u r := by
  refine ⟨entry_satisfiable d, fun s u => ?_⟩
  obtain ⟨b, h⟩ := d.returned_satisfiable s.vg.gpr u.vg.mem
  exact ⟨value b (Returns.read (u.vg.gpr .rdx ++ u.vg.gpr .rax)), b, h, rfl⟩

private theorem low_word (rdx rax : BitVec 64) : (rdx ++ rax).setWidth 32 = rax.setWidth 32 := by
  rw [← BitVec.setWidth_setWidth_of_le (x := rdx ++ rax) (show 32 ≤ 64 by decide), BitVec.setWidth_append]
  simp

/-- An `i32` that code returns is the low half of `rax`. -/
theorem returned_i32 {rdx rax : BitVec 64} {v : Aeneas.Std.I32} :
    (Returns.read (rdx ++ rax) : Aeneas.Std.I32) = v ↔ rax.setWidth 32 = v.bv :=
  low_word rdx rax ▸ ⟨fun h => congrArg (·.bv) h, fun h => (Aeneas.Std.IScalar.eq_equiv_bv_eq ..).mpr h⟩

end rind.x86_64.sysv

/-! ## Calls of VG's programs -/

namespace rind.x86_64.sysv
open abi
open asm (S)

variable {α β : Type} [Layout β] {rust : Aeneas.Std.Result α} {code : Prog VG.X86_64.isa} {d : CallDesc β}
  {value : β → Aeneas.Std.U32 → α} {masks : d.masks = true}

theorem Entry.ofVg {s : S} (e : Entry d s) : Entry d (ofVg s.vg) :=
  { e with stack := (Nat.add_le_add_right (Nat.zero_le _) _).trans e.stack }

theorem vg_possible : (∃ s, (d.vg rust code value masks).entry s) ∧ ∀ s u, ∃ r, (d.vg rust code value masks).output s u r :=
  ⟨(entry_satisfiable d).imp' (·.vg) fun _ e => e.ofVg, fun s u =>
    (d.returned_satisfiable s.gpr u.mem).imp' (value · _) fun b h => ⟨b, h, rfl⟩⟩

/-- Memory can hold any bytes that do not wrap. -/
private theorem overwrite (m : Mem) (p : Addr) (bs : List (BitVec 8)) (fit : bs.length ≤ 2 ^ 64) :
    ∃ m' : Mem, memoryBytes m' p bs.length = bs ∧ ∀ x, ¬ (⟨p, bs.length⟩ : Region).Contains x 1 → m' x = m x := by
  refine ⟨fun x => if h : (x - p).toNat < bs.length then bs[(x - p).toNat] else m x, ?_, fun x h => dite_eq_right h⟩
  apply List.ext_getElem (by simp [memoryBytes])
  intro i h1 h2
  have e : (p + BitVec.ofNat 64 i - p).toNat = i := by
    rw [add_sub_cancel_left, BitVec.toNat_ofNat]
    omega
  simp only [memoryBytes, List.getElem_map, List.getElem_range, e, h2, dite_true]

/-- Whatever the registers that stand for pushed words hold can be pushed. -/
theorem vgPushed_possible {ptrs : List (Reg × Nat)}
    {ok : (.rsp :: ptrs.map (·.1)).Nodup ∧ (ptrs.map (·.2)).Nodup ∧ ∀ p ∈ ptrs, p.2 < d.pushed.length} :
    (∃ s, (d.vgPushed rust code ptrs value masks ok).entry s) ∧
      ∀ s u, ∃ r, (d.vgPushed rust code ptrs value masks ok).output s u r := by
  refine ⟨?_, fun s u => (d.returned_satisfiable (standIn ptrs s).gpr u.mem).imp' (value · _) fun b h => ⟨b, h, rfl⟩⟩
  obtain ⟨s, e, clear⟩ := entry_apart d
  obtain ⟨-, slots, fits⟩ := ok
  let words : List (BitVec 64) := d.pushed.mapIdx fun i w =>
    ((ptrs.find? (·.2 = i)).map (s.vg.gpr ·.1)).getD w
  have len : words.length = d.pushed.length := List.length_mapIdx
  let block : Region := ⟨s.vg.gpr .rsp + 8, 8 * d.pushed.length⟩
  have size : (le words).length = 8 * d.pushed.length := by rw [le_length (k := 8), len]
  obtain ⟨m, written, others⟩ := overwrite s.vg.mem block.base (le words) (by
    have room := d.room
    have := Nat.min_le_left (2 ^ 64 + 1) (d.limit.getD (2 ^ 64 + 1))
    rw [size]
    by_cases none : d.pushed = []
    · simp [none]
    · rw [ite_eq_left (c := d.ret = true ∨ d.pushed ≠ []) (.inr none)] at room
      omega)
  rw [size] at others
  let t : VG.X86_64.State := { s.vg with mem := m }
  have read {i : Nat} (hi : i < d.pushed.length) : pushedWord t i = words[i]'(len ▸ hi) := by
    have := read_le (k := 8) (by decide) written i (len ▸ hi)
    rw [← this, pushedWord, show t.gpr .rsp + BitVec.ofNat 64 (8 * (i + 1)) = block.base + BitVec.ofNat 64 (8 * i) by
      simp only [t, block, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]; congr 1; exact BitVec.add_comm ..]
    exact (BitVec.setWidth_eq _).symm
  have found {p : Reg × Nat} (hp : p ∈ ptrs) : ptrs.find? (·.2 = p.2) = some p := by
    cases h : ptrs.find? (·.2 = p.2) with
    | none => exact absurd (List.find?_eq_none.mp h p hp) (by simp)
    | some q => rw [List.inj_on_of_nodup_map slots (List.mem_of_find?_eq_some h) hp (by simpa using List.find?_some h)]
  have same : standIn ptrs t = t := by
    refine congrArg (fun g => { t with gpr := g }) (funext fun r => ?_)
    cases h : ptrs.lookup r with
    | none => rfl
    | some i =>
      have hp : (r, i) ∈ ptrs := by
        obtain ⟨l, l', rfl, -⟩ := List.lookup_eq_some_iff.mp h
        simp
      have hi := fits _ hp
      simp only [Option.map_some, Option.getD_some]
      rw [read hi]
      simp only [words, List.getElem_mapIdx, found hp, Option.map_some, Option.getD_some]
  have push : (d.push ptrs t).pushed = words := by
    refine List.mapIdx_eq_mapIdx_iff.mpr fun i hi => ?_
    split
    · rw [read hi]; simp [words]
    · rename_i none
      rw [List.find?_eq_none.mpr fun p hp e => none (List.mem_map.mpr ⟨p, hp, by simpa using e⟩)]
      rfl
  have outside {b : Addr} {n : Nat} (h : (⟨b, n⟩ : Region).Disjoint block) : memoryBytes m b n = memoryBytes s.vg.mem b n :=
    memoryBytes_congr fun x hx => others x (h x hx)
  have empty : words = [] ↔ d.pushed = [] := by rw [← List.length_eq_zero_iff, len, List.length_eq_zero_iff]
  have before : d.constants s = (if d.pushed = [] then [] else [(block.base, .ref (le d.pushed))]) ++
      d.statics.map (Prod.map s.vg.syms id) := rfl
  have after : (d.push ptrs t).constants (ofVg t) = (if d.pushed = [] then [] else [(block.base, .ref (le words))]) ++
      d.statics.map (Prod.map s.vg.syms id) := by
    rw [CallDesc.constants, push]
    simp only [empty]
    rfl
  have regions : refs ((d.push ptrs t).constants (ofVg t)) id = refs (d.constants s) id := by
    rw [before, after, refs, refs, List.filterMap_append, List.filterMap_append]
    split
    · rfl
    · simp only [List.filterMap_cons, size, le_length (k := 8)]
  have mine : 0 < d.pushed.length → block ∈ refs (d.constants s) id := fun some => by
    rw [before, ite_eq_right (List.ne_nil_of_length_pos some), refs, List.filterMap_append]
    exact List.mem_append_left _ (by simp [block, le_length (k := 8)])
  have shared (r) (h : r ∈ refs d.args s.vg.gpr ++ (refs d.statics s.vg.syms ++ refMuts d.statics s.vg.syms)) : r.Disjoint block :=
    clear r h
  have keep {q : Addr} {a : Arg} (held : a.At s.vg.mem q)
      (ref : ∀ b al, a = .ref b al → (⟨q, b.length⟩ : Region).Disjoint block)
      (own : ∀ b al, a = .refMut b al → (⟨q, b.length⟩ : Region).Disjoint block) : a.At m q := by
    cases a with
    | ref b al => exact ⟨(outside (ref b al rfl)).trans held.1, held.2⟩
    | refMut b al => exact ⟨(outside (own b al rfl)).trans held.1, held.2⟩
    | _ => exact held
  refine ⟨t, ?_⟩
  change Entry (d.push ptrs t) (ofVg (standIn ptrs t))
  rw [same]
  have f := e.ofVg
  exact {
    args := fun ⟨r, a⟩ ha => keep (e.args _ ha)
      (fun b al h => shared _ (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, ha, by rw [show a = _ from h]; rfl⟩)))
      (fun b al h x hx hx' => e.constant _ (mine (by simp only [Region.Contains, block] at hx'; omega)) _
        (List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨_, ha, by rw [show a = _ from h]; rfl⟩)) x hx' hx)
    owned := e.owned
    shared := e.shared
    stack := f.stack
    rd := by rw [regions]; exact e.rd
    wr := e.wr
    same := e.same
    constants := by
      rw [after]
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · split at ha
        · simp at ha
        · obtain rfl := List.mem_singleton.mp ha
          exact ⟨written, Nat.mod_one _⟩
      · have held := e.constants a (by rw [before]; exact List.mem_append_right _ ha)
        obtain ⟨⟨n, c⟩, hc, rfl⟩ := List.mem_map.mp ha
        exact keep held
          (fun b al h => shared _ (List.mem_append_right _ (List.mem_append_left _
            (List.mem_filterMap.mpr ⟨_, hc, by rw [show c = _ from h]; rfl⟩))))
          (fun b al h => shared _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_filterMap.mpr ⟨_, hc, by rw [show c = _ from h]; rfl⟩))))
    constant := by rw [regions]; exact e.constant
    ret := e.ret
    sp16 := e.sp16
    limit := e.limit }

end rind.x86_64.sysv
