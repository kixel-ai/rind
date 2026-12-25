module
public import Trial.Forms.MemoryElement
public import Trial.Forms.MemoryGroup
@[expose] public section

/-! Loads and stores of several vector registers. -/

namespace Trial
set_option maxHeartbeats 4000000
open Armv9 Register

/-- `steps` from `i` on. -/
def stepsFrom (g : Nat → ArmPilot.SailM Unit) (i : Nat) : Nat → ArmPilot.SailM Unit
  | 0 => Pure.pure ()
  | n + 1 => do g i; stepsFrom g (i + 1) n

theorem stepsFrom_succ : stepsFrom g i (n + 1) = (do stepsFrom g i n; g (i + n)) := by
  induction n generalizing i with
  | zero => simp [stepsFrom]
  | succ n ih =>
    rw [stepsFrom, ih, stepsFrom, bind_assoc, show i + 1 + n = i + (n + 1) by omega]

theorem steps_eq : steps g k = stepsFrom g 0 k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [stepsFrom_succ, steps, ih, Nat.zero_add]

theorem keepsFrom (h : ∀ i, Keeps (g i)) : ∀ n i, Keeps (stepsFrom g i n)
  | 0, _ => inferInstanceAs (Keeps (Pure.pure ()))
  | n + 1, i => have := keepsFrom h n (i + 1); inferInstanceAs (Keeps (g i >>= fun _ => stepsFrom g (i + 1) n))
instance [h : ∀ i, Keeps (g i)] : Keeps (steps g k) := by rw [steps_eq]; exact keepsFrom h k 0
instance : Keeps (loadStep p T w b e) := by unfold loadStep; infer_instance
instance : Keeps (storeStep p T w b e) := by unfold storeStep; infer_instance
instance : Keeps (loadAt a T w b e) := by unfold loadAt; infer_instance
instance : Keeps (pairStep p T T₂ w b e) := by unfold pairStep; infer_instance

variable [Hooks] [El0]

/-- Sail's loop does what the slice's steps do, if each round does under the invariant `I`. -/
theorem Refines.steps [∀ i, Keeps (g i)] {f : Int → β → Armv9.SailM (ForInStep β)} {I : Nat → β → Prop} {k : Nat} {s : β}
    (init : I 0 s) (body : ∀ i < k, ∀ s, I i s → Refines (fun r _ => ∃ s', r = .yield s' ∧ I (i + 1) s') (f i s) (g i >>= checked j n st)) :
    Refines (fun s _ => I k s) (forIn ((List.range k).map Int.ofNat) s f) (steps g k >>= checked j n st) := by
  rw [steps_eq, List.range_eq_range']
  suffices ∀ r i s, i + r = k → I i s → Refines (fun s _ => I k s) (forIn ((List.range' i r).map Int.ofNat) s f) (stepsFrom g i r >>= checked j n st) from
    this k 0 s (by omega) init
  intro r
  induction r with
  | zero => rintro i s rfl h; simp only [stepsFrom, List.range'_zero, List.map_nil, List.forIn_nil]; exact Refines.last (.pure h)
  | succ r ih =>
    intro i s hi h
    have := fun i => keepsFrom (g := g) inferInstance r i
    simp only [List.range'_succ, List.map_cons, List.forIn_cons, stepsFrom, bind_assoc]
    refine (body i (by omega) s h).within ?_
    rintro _ _ ⟨s', rfl, h'⟩
    exact ih (i + 1) s' (by omega) h'

/-- One register of a multiple load: `k` elements of `b` bytes from `a + o`. -/
theorem loadBlock [Later j] {k b T : Nat} {T' : Nat} {o : BitVec 64} (hT : T ≤ 31) (same : T = T') (hw : k * (8 * b) = w) (sizes : w = 64 ∨ w = 128) (hb : b ∈ [1, 2, 4, 8])
    (hp : a + o = p) : Refines (fun s _ => s.1 = o + .ofNat 64 (k * b))
    (forIn (List.map Int.ofNat (List.range k)) (o, r, tt) fun e (s : BitVec 64 × BitVec w × Int) => do
      let rval ← Functions.V_read T w
      let x ← Hooks.Mem_read (a + s.1) (Int.ediv (8 * b : Nat) 8).nat! d
      let x ← Functions.Elem_set rval e (8 * b) x.width!
      Functions.V_set T w x
      Pure.pure (.yield (s.1 + .ofNat 64 (8 * b / 8), x, tt')))
    ((do ArmPilot.V_set T' (8 * (w / 8)) (← ArmPilot.readGroup p (w / 8) (8 * b / 8) k)) >>= checked j b false) := by
  subst same hp
  have pos : 0 < k := Nat.pos_of_ne_zero fun h => by rw [h, Nat.zero_mul] at hw; omega
  have pos' : 0 < b := by simp at hb; omega
  have size : 8 * b / 8 = b := by omega
  have reg : w ∈ [8, 16, 32, 64, 128] := by simp; omega
  have mem : b ∈ [1, 2, 4, 8, 16] := by simp at hb ⊢; omega
  obtain ⟨n, rfl⟩ : ∃ n, w = 8 * n := ⟨w / 8, by omega⟩
  have all : k * b = n := by rw [Nat.mul_left_comm] at hw; omega
  rw [show 8 * n / 8 = n by omega, size, ← loadSteps pos all (by omega)]
  refine Refines.steps (I := fun i (s : BitVec 64 × BitVec (8 * n) × Int) => s.1 = o + .ofNat 64 (i * b)) (by simp) fun i hi s h => ?_
  simp only [loadStep, bind_assoc]
  refine Refines.bind (V_read hT reg) ?_
  intro x _ e; subst e
  rw [h]
  have fits : (i + 1) * (8 * b) ≤ 8 * n := by rw [← hw]; exact Nat.mul_le_mul_right _ hi
  refine Refines.within (memReadLow (by rw [byteCount, size]) mem (BitVec.add_assoc ..).symm rfl rfl) ?_
  intro _ _ e; obtain ⟨z, e₁, e₂⟩ := e; subst e₁ e₂
  rw [show ((i : Nat) : Int) = Int.ofNat i from rfl]
  have set := elem_set x i (8 * b) (z.setWidth (8 * b)) fits (by omega)
  rw [width!_eq (by rw [byteCount]; omega), BitVec.setWidth_setWidth_of_le _ (by rw [byteCount]; omega)]
  rw [set, pure_bind]
  refine Refines.bind (V_set hT reg) fun _ _ _ => .done (.pure ⟨_, rfl, ?_⟩)
  rw [Nat.add_one_mul i b, BitVec.ofNat_add, BitVec.add_assoc]

theorem storeBlock [Later j] {k b T : Nat} {T' : Nat} {o : BitVec 64} (hT : T ≤ 31) (same : T = T') (hw : k * (8 * b) = w) (sizes : w = 64 ∨ w = 128) (hb : b ∈ [1, 2, 4, 8])
    (hp : a + o = p) : Refines (fun s _ => s.1 = o + .ofNat 64 (k * b))
    (forIn (List.map Int.ofNat (List.range k)) (o, r, tt) fun e (s : BitVec 64 × BitVec w × Int) => do
      let rval ← Functions.V_read T w
      let x ← Functions.Elem_read rval e (8 * b)
      Hooks.Mem_set (a + s.1) (Int.ediv (8 * b : Nat) 8).nat! d x.width!
      Pure.pure (.yield (s.1 + .ofNat 64 (8 * b / 8), rval, tt')))
    ((do ArmPilot.writeGroup p (w / 8) (8 * b / 8) k (← ArmPilot.V_read T' (8 * (w / 8)))) >>= checked j b true) := by
  subst same hp
  have pos : 0 < k := Nat.pos_of_ne_zero fun h => by rw [h, Nat.zero_mul] at hw; omega
  have pos' : 0 < b := by simp at hb; omega
  have size : 8 * b / 8 = b := by omega
  have reg : w ∈ [8, 16, 32, 64, 128] := by simp; omega
  have mem : b ∈ [1, 2, 4, 8, 16] := by simp at hb ⊢; omega
  obtain ⟨n, rfl⟩ : ∃ n, w = 8 * n := ⟨w / 8, by omega⟩
  have all : k * b = n := by rw [Nat.mul_left_comm] at hw; omega
  rw [show 8 * n / 8 = n by omega, size, ← storeSteps all (by omega)]
  refine Refines.steps (I := fun i (s : BitVec 64 × BitVec (8 * n) × Int) => s.1 = o + .ofNat 64 (i * b)) (by simp) fun i hi s h => ?_
  simp only [storeStep, bind_assoc]
  refine Refines.bind (V_read hT reg) ?_
  intro x _ e; subst e
  rw [h]
  have fits : (i + 1) * (8 * b) ≤ 8 * n := by rw [← hw]; exact Nat.mul_le_mul_right _ hi
  rw [show ((i : Nat) : Int) = Int.ofNat i from rfl, elem_read x i (8 * b) fits (by omega), pure_bind]
  refine Refines.within (memWrite (by rw [byteCount, size]) mem (BitVec.add_assoc ..).symm ?_ rfl rfl) fun _ _ _ => .done (.pure ⟨_, rfl, ?_⟩)
  · rw [width!_eq (by rw [byteCount]; omega), BitVec.setWidth_setWidth_of_le _ (by rw [byteCount]; omega), BitVec.setWidth_eq]
  · rw [Nat.add_one_mul i b, BitVec.ofNat_add, BitVec.add_assoc]

/-- One register of the slice's `vectorBlocks`. -/
def block (op : ArmPilot.MemOp) (a : BitVec 64) (n b k t i : Nat) : ArmPilot.SailM Unit :=
  match op with
  | .MemOp_LOAD => do ArmPilot.V_set ((t + i) % 32) (8 * n) (← ArmPilot.readGroup (a + .ofNat 64 (i * n)) n b k)
  | .MemOp_STORE => do ArmPilot.writeGroup (a + .ofNat 64 (i * n)) n b k (← ArmPilot.V_read ((t + i) % 32) (8 * n))

omit [Hooks] [El0] in
instance : Keeps (block op a n b k t i) := by cases op <;> (unfold block; infer_instance)

omit [Hooks] [El0] in
theorem vectorBlocks_eq (ht : t ≤ 31) : ArmPilot.vectorBlocks op a n b k t r = steps (block op a n b k t) r := by
  rw [steps_eq]
  suffices ∀ r i p t', p = a + .ofNat 64 (i * n) → t' = (t + i) % 32 →
      ArmPilot.vectorBlocks op p n b k t' r = stepsFrom (block op a n b k t) i r from
    this r 0 a t (by simp) (by omega)
  intro r
  induction r with
  | zero => intros; rfl
  | succ r ih =>
    rintro i _ _ rfl rfl
    rw [stepsFrom, ← ih (i + 1) (a + .ofNat 64 (i * n) + .ofNat 64 n) (((t + i) % 32 + 1) % 32)
      (by rw [Nat.add_one_mul i n, BitVec.ofNat_add, BitVec.add_assoc]) (by omega)]
    cases op <;> simp only [ArmPilot.vectorBlocks, block, bind_assoc]

omit [Hooks] [El0] in
theorem nthRegister (t i : Nat) : ((t : Int) + (i : Int)).nat!.mod 32 = (t + i) % 32 := by
  rw [show (t : Int) + (i : Int) = ((t + i : Nat) : Int) from rfl, nat!_natCast]; rfl

/-- The registers of a multiple load, one after another. -/
theorem loadBlocks [Later j] {k b t rpt : Nat} {tt : Int} {r : BitVec w} (sizes : w = 64 ∨ w = 128) (hb : b ∈ [1, 2, 4, 8]) (hw : k * (8 * b) = w) :
    Refines (fun s _ => s.1 = .ofNat 64 (rpt * (w / 8)))
    (forIn (List.map Int.ofNat (List.range rpt)) (0#64, r, tt) fun (r : Int) (s : BitVec 64 × BitVec w × Int) => do
      let x ← forIn (List.map Int.ofNat (List.range k)) (s.1, s.2.1, s.2.2) fun e (s : BitVec 64 × BitVec w × Int) => do
        let rval ← Functions.V_read (((t : Int) + r).nat!.mod 32 : Nat) w
        let x ← Hooks.Mem_read (a + s.1) (Int.ediv (8 * b : Nat) 8).nat! d
        let x ← Functions.Elem_set rval e (8 * b) x.width!
        Functions.V_set (((t : Int) + r).nat!.mod 32 : Nat) w x
        Pure.pure (.yield (s.1 + .ofNat 64 (8 * b / 8), x, ((((t : Int) + r).nat!.mod 32 + 1) % 32 : Nat)))
      Pure.pure (.yield (x.1, x.2.1, x.2.2)))
    (steps (block .MemOp_LOAD a (w / 8) (8 * b / 8) k t) rpt >>= checked j b false) := by
  refine Refines.steps (I := fun i (s : BitVec 64 × BitVec w × Int) => s.1 = .ofNat 64 (i * (w / 8))) (by simp) fun i hi s h => ?_
  simp only [nthRegister, block]
  refine Refines.within (loadBlock (by omega) rfl hw sizes hb (by rw [h])) fun x _ e => .done (.pure ⟨_, rfl, ?_⟩)
  rw [e, h, ← BitVec.ofNat_add, Nat.add_one_mul i, show k * b = w / 8 by rw [← hw, Nat.mul_left_comm]; omega]

theorem storeBlocks [Later j] {k b t rpt : Nat} {tt : Int} {r : BitVec w} (sizes : w = 64 ∨ w = 128) (hb : b ∈ [1, 2, 4, 8]) (hw : k * (8 * b) = w) :
    Refines (fun s _ => s.1 = .ofNat 64 (rpt * (w / 8)))
    (forIn (List.map Int.ofNat (List.range rpt)) (0#64, r, tt) fun (r : Int) (s : BitVec 64 × BitVec w × Int) => do
      let x ← forIn (List.map Int.ofNat (List.range k)) (s.1, s.2.1, s.2.2) fun e (s : BitVec 64 × BitVec w × Int) => do
        let rval ← Functions.V_read (((t : Int) + r).nat!.mod 32 : Nat) w
        let x ← Functions.Elem_read rval e (8 * b)
        Hooks.Mem_set (a + s.1) (Int.ediv (8 * b : Nat) 8).nat! d x.width!
        Pure.pure (.yield (s.1 + .ofNat 64 (8 * b / 8), rval, ((((t : Int) + r).nat!.mod 32 + 1) % 32 : Nat)))
      Pure.pure (.yield (x.1, x.2.1, x.2.2)))
    (steps (block .MemOp_STORE a (w / 8) (8 * b / 8) k t) rpt >>= checked j b true) := by
  refine Refines.steps (I := fun i (s : BitVec 64 × BitVec w × Int) => s.1 = .ofNat 64 (i * (w / 8))) (by simp) fun i hi s h => ?_
  simp only [nthRegister, block]
  refine Refines.within (storeBlock (by omega) rfl hw sizes hb (by rw [h])) fun x _ e => .done (.pure ⟨_, rfl, ?_⟩)
  rw [e, h, ← BitVec.ofNat_add, Nat.add_one_mul i, show k * b = w / 8 by rw [← hw, Nat.mul_left_comm]; omega]

/-- Finish an executor whose registers `h` loads or stores. -/
scoped macro "multiple " rpt:ident k:ident hn:ident ht:ident hm:ident same:ident h:term : tactic => `(tactic| (
  heads
  simp only [loop _ $rpt rfl, loop _ $k rfl]
  unrolled 1
  simp only [vectorBlocks_eq $ht]
  tidy
  iterate 5 (go1 <;> tidy)
  refine Refines.bind (baseAddress $hn) ?_
  intro _ _ e; subst e
  simp only [show ((1 : Nat) == 1) = true from rfl, ite_true, bind_assoc]
  refine Refines.within $h ?_
  intro _ _ e
  refine Refines.skip (anyReg _) fun _ _ => Refines.sample sampleFP ?_
  exact (postIndex $hn $hm $same (by rw [e, Nat.mul_one])).last))

omit [Hooks] [El0] in
theorem inBytes (h : e ∈ [8, 16, 32, 64]) : ∃ b, e = 8 * b ∧ b ∈ [1, 2, 4, 8] :=
  ⟨e / 8, by simp at h; omega, by simp at h ⊢; omega⟩

theorem loadsExec [Later j] {m k rpt : Nat} {m' k' : Int} (hn : n ≤ 31) (ht : t ≤ 31) (hm : m ≤ 31) (same : wb = true → m' = m) (sizes : w = 64 ∨ w = 128)
    (he : e ∈ [8, 16, 32, 64]) (hk : k' = k) (hw : k * e = w) (hs : s = e / 8) (hst : st = false) : Refines Eq
    (Functions.execute_aarch64_instrs_memory_vector_multiple_no_wb w k' e m' .MemOp_LOAD n nt rpt 1 t tag wb)
    (ArmPilot.execute_aarch64_instrs_memory_vector_multiple_no_wb w k e m .MemOp_LOAD n nt' rpt 1 t tag' wb >>= checked j s st) := by
  obtain ⟨b, rfl, hb⟩ := inBytes he
  obtain rfl : s = b := by omega
  clear hs
  subst hk hst
  multiple rpt k hn ht hm same (loadBlocks sizes hb hw)

theorem storesExec [Later j] {m k rpt : Nat} {m' k' : Int} (hn : n ≤ 31) (ht : t ≤ 31) (hm : m ≤ 31) (same : wb = true → m' = m) (sizes : w = 64 ∨ w = 128)
    (he : e ∈ [8, 16, 32, 64]) (hk : k' = k) (hw : k * e = w) (hs : s = e / 8) (hst : st = true) : Refines Eq
    (Functions.execute_aarch64_instrs_memory_vector_multiple_no_wb w k' e m' .MemOp_STORE n nt rpt 1 t tag wb)
    (ArmPilot.execute_aarch64_instrs_memory_vector_multiple_no_wb w k e m .MemOp_STORE n nt' rpt 1 t tag' wb >>= checked j s st) := by
  obtain ⟨b, rfl, hb⟩ := inBytes he
  obtain rfl : s = b := by omega
  clear hs
  subst hk hst
  multiple rpt k hn ht hm same (storeBlocks sizes hb hw)

/-- One element of one register, before whatever follows. -/
theorem loadOne [Later j] {b T e n : Nat} {L : ArmPilot.SailM β} [Checks L j b false] {K : BitVec (8 * n) → Armv9.SailM α} (hT : T ≤ 31) (reg : 8 * n ∈ [8, 16, 32, 64, 128]) (hb : b ∈ [1, 2, 4, 8])
    (fits : (e + 1) * (8 * b) ≤ 8 * n) (hp : a = p) (rest : ∀ x, Refines R (K x) L) : Refines R
    (do
      let x ← Functions.V_read T (8 * n)
      let y ← Hooks.Mem_read a (Int.ediv (8 * b : Nat) 8).nat! d
      let z ← Functions.Elem_set x (e : Int) (8 * b) y.width!
      Functions.V_set T (8 * n) z
      K z)
    (do loadAt p T (8 * n) b e; L) := by
  have pos : 0 < b := by simp at hb; omega
  have size : 8 * b / 8 = b := by omega
  have mem : b ∈ [1, 2, 4, 8, 16] := by simp at hb ⊢; omega
  simp only [loadAt, bind_assoc]
  refine Refines.bind (V_read hT reg) ?_
  intro x _ e'; subst e'
  refine Refines.within (memReadLow (by rw [byteCount, size]) mem hp rfl rfl) ?_
  intro _ _ e; obtain ⟨z, e₁, e₂⟩ := e; subst e₁ e₂
  rw [show ((e : Nat) : Int) = Int.ofNat e from rfl]
  rw [width!_eq (by rw [byteCount]; omega), BitVec.setWidth_setWidth_of_le _ (by rw [byteCount]; omega), elem_set x e (8 * b) _ fits (by omega), pure_bind]
  exact Refines.bind (V_set hT reg) fun _ _ _ => rest _

/-- Two registers whose elements alternate in memory, before whatever follows. -/
theorem loadPairs [Later j] {k b t : Nat} {L : ArmPilot.SailM β} [Checks L j b false] {tt : Int} {r : BitVec w} {K : BitVec 64 × BitVec w × Int → Armv9.SailM α}
    (ht : t ≤ 31) (sizes : w = 64 ∨ w = 128) (hb : b ∈ [1, 2, 4, 8]) (hw : k * (8 * b) = w)
    (rest : ∀ s, s.1 = .ofNat 64 (1 * 2 * (w / 8)) → Refines R (K s) L) : Refines R
    (forIn (List.map Int.ofNat (List.range k)) (0#64, r, tt) (fun (e : Int) (s : BitVec 64 × BitVec w × Int) => do
      let x ← Functions.V_read ((t + 0).mod 32 : Nat) w
      let y ← Hooks.Mem_read (a + s.1) (Int.ediv (8 * b : Nat) 8).nat! d
      let z ← Functions.Elem_set x e (8 * b) y.width!
      Functions.V_set ((t + 0).mod 32 : Nat) w z
      let x ← Functions.V_read (((t + 0).mod 32 + 1) % 32 : Nat) w
      let y ← Hooks.Mem_read (a + (s.1 + .ofNat 64 (8 * b / 8))) (Int.ediv (8 * b : Nat) 8).nat! d
      let z ← Functions.Elem_set x e (8 * b) y.width!
      Functions.V_set (((t + 0).mod 32 + 1) % 32 : Nat) w z
      Pure.pure (.yield (s.1 + .ofNat 64 (8 * b / 8) + .ofNat 64 (8 * b / 8), z, ((((t + 0).mod 32 + 1) % 32 + 1) % 32 : Nat)))) >>= K)
    (do
      let data ← ArmPilot.readGroup a (2 * (w / 8)) (8 * b / 8) (k * 2)
      ArmPilot.V_set t w ((ArmPilot.unzip data (8 * b) k 0).setWidth w)
      ArmPilot.V_set ((t + 1) % 32) w ((ArmPilot.unzip data (8 * b) k 1).setWidth w)
      L) := by
  have pos : 0 < k := Nat.pos_of_ne_zero fun h => by rw [h, Nat.zero_mul] at hw; omega
  have pos' : 0 < b := by simp at hb; omega
  have size : 8 * b / 8 = b := by omega
  have reg : w ∈ [8, 16, 32, 64, 128] := by simp; omega
  obtain ⟨n, rfl⟩ : ∃ n, w = 8 * n := ⟨w / 8, by omega⟩
  have all : k * b = n := by rw [Nat.mul_left_comm] at hw; omega
  rw [show 8 * n / 8 = n by omega, size, show (t + 0).mod 32 = t from Nat.mod_eq_of_lt (by omega)] at *
  have e := congrArg (· >>= fun _ => L) (pairSteps (p := a) (T := t) (T₂ := (t + 1) % 32) (by omega) pos' pos all (by omega))
  simp only [bind_assoc] at e
  rw [← e]
  refine Refines.within (Refines.steps (I := fun i (s : BitVec 64 × BitVec (8 * n) × Int) => s.1 = .ofNat 64 (2 * i * b)) (by simp) ?_)
    fun s _ e => rest s (e.trans (by rw [Nat.mul_assoc, all, Nat.one_mul]))
  intro i hi s h
  have fits : (i + 1) * (8 * b) ≤ 8 * n := by rw [← hw]; exact Nat.mul_le_mul_right _ hi
  simp only [pairStep, bind_assoc]
  rw [h]
  refine loadOne ht reg hb fits rfl fun _ => loadOne (by omega) reg hb fits ?_ fun _ => .done (.pure ⟨_, rfl, ?_⟩)
  · rw [Nat.add_one_mul (2 * i), BitVec.ofNat_add]
  · dsimp only
    rw [show 2 * (i + 1) * b = 2 * i * b + b + b by rw [Nat.mul_add, Nat.add_mul]; omega, BitVec.ofNat_add, BitVec.ofNat_add]

theorem pairsExec [Later j] {m k : Nat} {m' k' : Int} (hn : n ≤ 31) (ht : t ≤ 31) (hm : m ≤ 31) (same : wb = true → m' = m) (sizes : w = 64 ∨ w = 128)
    (he : e ∈ [8, 16, 32, 64]) (hk : k' = k) (hw : k * e = w) (hs : s = e / 8) (hst : st = false) : Refines Eq
    (Functions.execute_aarch64_instrs_memory_vector_multiple_no_wb w k' e m' .MemOp_LOAD n nt 1 2 t tag wb)
    (ArmPilot.execute_aarch64_instrs_memory_vector_multiple_no_wb w k e m .MemOp_LOAD n nt' 1 2 t tag' wb >>= checked j s st) := by
  obtain ⟨b, rfl, hb⟩ := inBytes he
  obtain rfl : s = b := by omega
  clear hs
  subst hk hst
  heads
  simp only [loop _ k rfl]
  unrolled 2
  unrolled 1
  tidy
  iterate 5 (go1 <;> tidy)
  refine Refines.bind (baseAddress hn) ?_
  intro _ _ e; subst e
  simp only [show ((2 : Nat) == 1) = false from rfl, show ((2 : Nat) == 2 && (1 : Nat) == 1 && ArmPilot.MemOp.MemOp_LOAD == .MemOp_LOAD) = true from rfl,
    Bool.false_eq_true, ite_true, ite_false, bind_assoc]
  refine loadPairs ht sizes hb hw fun _ e => ?_
  refine Refines.skip (anyReg _) fun _ _ => Refines.sample sampleFP ?_
  exact (postIndex hn hm same e).last

end Trial
