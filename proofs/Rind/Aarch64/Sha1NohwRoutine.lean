module
public import Rind.Aarch64.Sha1NohwBlock
@[expose] public section

/-!
The scalar SHA-1 routine end to end: the prologue saves the frame and loads
the chaining value, each loop iteration runs `body_ok` and the CBNZ, and the
epilogue restores the callee-saved registers before RET.
-/

namespace rind.aarch64.sha1Nohw
open ArmPilot ArmPilot.Routine VG rind.spec holSha1

theorem readLE_read (m : Mem) (a : Addr) (n : Nat) : readLE m a n = Mem.read m a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [readLE, Mem.read, ih]

theorem read_write_self (m : Mem) (a : Addr) (n : Nat) (v : BitVec (8*n)) (hn : n < 2^64) :
    Mem.read (Mem.write m a n v) a n = v :=
  Mem.read_eq_of_bytes fun i hi => by
    simp only [Mem.write, Mem.sub_ofNat_toNat a (show i < 2^64 by omega), hi, ite_true]

theorem frameAt_eq (s : Machine) (imm : BitVec 7) (c : Addr) (h : sign_extend imm 64 <<< 3 = c) :
    frameAt s imm = s.sp + c := by rw [frameAt, h]

theorem line_stpPre (s : Machine) (al : s.sp.toNat % 16 = 0) (fs : List Fields) :
    line (.stpPre 29 31 30 0x74 0 2 :: fs) s = line fs { { s with
      sp := frameAt s 0x74,
      mem := Mem.write (Mem.write s.mem (frameAt s 0x74) 8 (s.x 29)) (frameAt s 0x74 + 8) 8 (s.x 30),
      trace := s.trace ++ [frameAt s 0x74, frameAt s 0x74 + 8] } with pc := s.pc + 4 } :=
  line_cons (run_stpPre s al 0x74) rfl rfl

theorem line_movFp (s : Machine) (fs : List Fields) :
    line (.add 29 31 0 0 0 0 1 :: fs) s = line fs { s.writeX 29 s.sp with pc := s.pc + 4 } :=
  line_cons (run_movFp s) rfl rfl

theorem line_stpX (s : Machine) (al : s.sp.toNat % 16 = 0) (t t2 : R) (imm : BitVec 7) (fs : List Fields) :
    line (stpX t t2 imm :: fs) s = line fs { s with
      mem := Mem.write (Mem.write s.mem (frameAt s imm) 8 (s.x t)) (frameAt s imm + 8) 8 (s.x t2),
      trace := s.trace ++ [frameAt s imm, frameAt s imm + 8], pc := s.pc + 4 } :=
  line_cons (run_stpX s al t t2 imm) rfl rfl

theorem fa2 (s : Machine) : frameAt s 2 = s.sp + 16 := frameAt_eq _ _ _ (by decide)
theorem fa4 (s : Machine) : frameAt s 4 = s.sp + 32 := frameAt_eq _ _ _ (by decide)
theorem fa6 (s : Machine) : frameAt s 6 = s.sp + 48 := frameAt_eq _ _ _ (by decide)
theorem fa8 (s : Machine) : frameAt s 8 = s.sp + 64 := frameAt_eq _ _ _ (by decide)
theorem fa10 (s : Machine) : frameAt s 10 = s.sp + 80 := frameAt_eq _ _ _ (by decide)

theorem sep_intro {a b : Addr} {n k : Nat} (h : ∀ x, (x - a).toNat < n → (x - b).toNat < k → False) :
    Mem.Sep a n b k := h

theorem sep_false {a b x : Addr} {n k : Nat} (h : Mem.Sep a n b k) (h1 : (x - a).toNat < n)
    (h2 : (x - b).toNat < k) : False := h x h1 h2

theorem write_skip {m : Mem} {b x : Addr} {n : Nat} {v : BitVec (8 * n)} (h : (x - b).toNat < n → False) :
    m.write b n v x = m x := Mem.write_apply h

set_option hygiene false in
/-- Side conditions of `read_write_sep` and `write_skip` under simp's reducible transparency:
two frame slots or a byte outside the frame by offsets, a state word against the frame by `sep`. -/
macro "sep_tac" : tactic => `(tactic| first
  | (refine sep_intro fun x h1 h2 => ?_
     first | bv_omega | (refine sep_false sep (x := x) ?_ ?_ <;> bv_omega))
  | (refine fun h => ?_; bv_omega)
  | (show _ < 2^64; decide)
  | fail "not separate")

/-- The frame holds the caller's x29 and x19–x28. -/
structure Saved (m : Mem) (f : Addr) (a : Machine) : Prop where
  fp : Mem.read m f 8 = a.x 29
  regs : ∀ j < 10, Mem.read m (f + BitVec.ofNat 64 (16 + 8*j)) 8 = a.x (19 + j)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem prologue_ok (a : Machine) (al : a.sp.toNat % 16 = 0) (sep : Mem.Sep (a.x 0) 20 (a.sp - 96) 96) :
    ∃ s, line prologue a = some s ∧ Holds s (digest a (a.x 0)) ∧ Saved s.mem (a.sp - 96) a ∧
      (∀ x, ¬ (x - (a.sp - 96)).toNat < 96 → s.mem x = a.mem x) ∧
      s.sp = a.sp - 96 ∧ s.x 29 = a.sp - 96 ∧ (∀ n, n < 3 ∨ n = 18 ∨ n = 30 → s.x n = a.x n) ∧
      s.z = a.z ∧ s.vl = a.vl ∧ s.dit = a.dit ∧
      s.trace = a.trace ++ (elements (a.sp - 96) 8 12 ++ elements (a.x 0) 4 5) := by
  have hf : frameAt a 0x74 = a.sp - 96 := by
    rw [frameAt_eq a _ (-96) (by decide), BitVec.sub_eq_add_neg]
  have alf : (a.sp - 96).toNat % 16 = 0 := by bv_omega
  unfold prologue
  simp (disch := first | decide | (simp only [Machine.writeX, hf]; exact alf) | exact al) only
    [line_stpPre, line_movFp, line_stpX, line_ldpW, line_ldrW]
  refine ⟨_, rfl, ?_⟩
  simp only [Machine.writeX, put, fa2, fa4, fa6, fa8, fa10, hf, BitVec.add_assoc, BitVec.reduceAdd]
  generalize a.sp - 96 = f at *
  refine ⟨⟨?h0, ?h1, ?h2, ?h3, ?h4⟩, ⟨?fp, fun j hj => ?regs⟩, fun x hx => ?out, ?sp, ?x29,
    fun n hn => ?keep, ?z, ?vl, ?dit, ?tr⟩
  case regs =>
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
    all_goals simp (disch := sep_tac) [Mem.read_write_sep, read_write_self]
  case keep =>
    have : n ≠ 20 ∧ n ≠ 21 ∧ n ≠ 22 ∧ n ≠ 23 ∧ n ≠ 24 ∧ n ≠ 29 := by omega
    simp [this]
  case out => simp (disch := sep_tac) only [write_skip]
  all_goals simp (disch := sep_tac) [w, digest, elements, List.range_succ, readLE_read, wordAt0,
    wordAt2, Mem.read_write_sep, read_write_self, BitVec.add_assoc]

theorem line_ldpX (s : Machine) (al : s.sp.toNat % 16 = 0) (t t2 : R) (imm : BitVec 7) (ne : t ≠ t2)
    (fs : List Fields) :
    line (ldpX t t2 imm :: fs) s = line fs { { (s.writeX t (Mem.read s.mem (frameAt s imm) 8)).writeX t2
      (Mem.read s.mem (frameAt s imm + 8) 8) with trace := s.trace ++ [frameAt s imm, frameAt s imm + 8] } with
        pc := s.pc + 4 } :=
  line_cons (run_ldpX s al t t2 imm ne) rfl rfl

theorem line_ldrPostSp (s : Machine) (al : s.sp.toNat % 16 = 0) (fs : List Fields) :
    line (.ldrPost 29 31 0x60 1 3 :: fs) s = line fs { { s.writeX 29 (Mem.read s.mem s.sp 8) with
      sp := s.sp + 96, trace := s.trace ++ [s.sp] } with pc := s.pc + 4 } := by
  have e := run_ldrPostSp s al 0x60
  rw [show sign_extend (0x60 : BitVec 9) 64 = 96 by decide] at e
  exact line_cons e rfl rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- The epilogue reloads x19–x28 and x29 from the frame and pops it. -/
theorem epilogue_ok {t a : Machine} (al : t.sp.toNat % 16 = 0) (sv : Saved t.mem t.sp a) :
    ∃ u, line epilogue t = some u ∧ (∀ n, 19 ≤ n → n ≤ 29 → u.x n = a.x n) ∧
      (∀ n, n < 19 ∨ n = 30 → u.x n = t.x n) ∧ u.sp = t.sp + 96 ∧ u.mem = t.mem ∧
      u.z = t.z ∧ u.vl = t.vl ∧ u.dit = t.dit ∧ u.trace = t.trace ++ (elements (t.sp + 16) 8 10 ++ [t.sp]) := by
  have r0 : Mem.read t.mem (t.sp + 16#64) 8 = a.x 19 := sv.regs 0 (by omega)
  have r1 : Mem.read t.mem (t.sp + 24#64) 8 = a.x 20 := sv.regs 1 (by omega)
  have r2 : Mem.read t.mem (t.sp + 32#64) 8 = a.x 21 := sv.regs 2 (by omega)
  have r3 : Mem.read t.mem (t.sp + 40#64) 8 = a.x 22 := sv.regs 3 (by omega)
  have r4 : Mem.read t.mem (t.sp + 48#64) 8 = a.x 23 := sv.regs 4 (by omega)
  have r5 : Mem.read t.mem (t.sp + 56#64) 8 = a.x 24 := sv.regs 5 (by omega)
  have r6 : Mem.read t.mem (t.sp + 64#64) 8 = a.x 25 := sv.regs 6 (by omega)
  have r7 : Mem.read t.mem (t.sp + 72#64) 8 = a.x 26 := sv.regs 7 (by omega)
  have r8 : Mem.read t.mem (t.sp + 80#64) 8 = a.x 27 := sv.regs 8 (by omega)
  have r9 : Mem.read t.mem (t.sp + 88#64) 8 = a.x 28 := sv.regs 9 (by omega)
  have fp := sv.fp
  unfold epilogue
  simp (disch := first | exact al | (simp only [Machine.writeX]; exact al) | decide) only
    [line_ldpX, line_ldrPostSp]
  refine ⟨_, rfl, ?_⟩
  simp only [Machine.writeX, fa2, fa4, fa6, fa8, fa10, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨fun n lo hi => ?_, fun n hn => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 := by
      omega
    all_goals simp [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, fp]
  · have : n ≠ 19 ∧ n ≠ 20 ∧ n ≠ 21 ∧ n ≠ 22 ∧ n ≠ 23 ∧ n ≠ 24 ∧ n ≠ 25 ∧ n ≠ 26 ∧ n ≠ 27 ∧ n ≠ 28 ∧
      n ≠ 29 := by omega
    simp [this]
  all_goals simp [elements, List.range_succ, BitVec.add_assoc]

theorem store_outside (m : Mem) (q : Addr) (v : List W) (x : Addr) (hx : ¬ (x - q).toNat < 20) :
    store m q v x = m x := by
  simp (disch := sep_tac) only [store, write_skip]

set_option maxHeartbeats 1000000 in
theorem state_store (m : Mem) (q : Addr) (v : List W) (hv : v.length = 5) : state (store m q v) q = v := by
  match v, hv with
  | [v0, v1, v2, v3, v4], _ =>
    simp (disch := sep_tac) [state, store, elements, List.range_succ, Mem.read_write_sep, read_write_self]

theorem elements_succ (p : Addr) (d n : Nat) :
    elements p d (n+1) = elements p d n ++ [p + BitVec.ofNat 64 (d*n)] := by
  simp [elements, List.range_succ]

/-- The chaining value after `i` blocks of the caller's input. -/
def chain (a : Machine) : Nat → List W
  | 0 => digest a (a.x 0)
  | i + 1 => block (inputWords a.mem (a.x 1 + BitVec.ofNat 64 (64 * i))) (chain a i)

theorem length_chain (a : Machine) (i : Nat) : (chain a i).length = 5 := by
  cases i with
  | zero => simp [chain, digest, elements]
  | succ i => rfl

theorem chain_expected (a : Machine) (i : Nat) :
    chain a i = (elements (a.x 1) 64 i).foldl
      (fun h p => sha1.compress h ((elements p 1 64).map a.mem)) (digest a (a.x 0)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [elements_succ, List.foldl_append, ← ih, List.foldl_cons, List.foldl_nil, chain, inputWords,
      block_words _ _ (length_chain a i) (by simp [elements])]

/-- The loop head after `i` blocks, against the entry state `a` and the state `s0` after the prologue. -/
structure Head (a s0 : Machine) (i : Nat) (s : Machine) : Prop where
  base : s.x 0 = a.x 0
  data : s.x 1 = a.x 1 + BitVec.ofNat 64 (64 * i)
  count : s.x 2 = a.x 2 - BitVec.ofNat 64 i
  keep : ∀ n, n = 18 ∨ n = 29 ∨ n = 30 → s.x n = s0.x n
  sp : s.sp = s0.sp
  z : s.z = s0.z
  vl : s.vl = s0.vl
  dit : s.dit = s0.dit
  hold : Holds s (chain a i)
  stored : state s.mem (a.x 0) = chain a i
  mem : ∀ x, ¬ (x - a.x 0).toNat < 20 → s.mem x = s0.mem x
  trace : s.trace = s0.trace ++ (elements (a.x 1) 64 i).flatMap fun p =>
    elements p 8 8 ++ elements (a.x 0) 4 5 ++ elements (a.x 0) 4 5

/-- One block from the loop head. The input bytes are still the caller's: the stores so far
only reach the digest and the prologue only the frame, both separate from the input. -/
theorem step_ok {a s0 s : Machine} {i : Nat} (pre : Pre a) (hi : i < (a.x 2).toNat)
    (out : ∀ x, ¬ (x - (a.sp - 96)).toNat < 96 → s0.mem x = a.mem x) (hd : Head a s0 i s) :
    ∃ u, line body s = some u ∧ Head a s0 (i+1) u := by
  obtain ⟨u, l, hu, mu, x0, x1, x2, keep, spu, zu, vlu, ditu, tu⟩ :=
    body_ok hd.hold (by rw [hd.base, hd.stored])
  have input : inputWords s.mem (s.x 1) = inputWords a.mem (a.x 1 + BitVec.ofNat 64 (64 * i)) := by
    rw [hd.data]
    unfold inputWords
    congr 1
    apply List.map_congr_left
    intro q hq
    simp only [elements, List.mem_map, List.mem_range] at hq
    obtain ⟨j, hj, rfl⟩ := hq
    have inData : ((a.x 1 + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 (1 * j)) - a.x 1).toNat <
        64 * (a.x 2).toNat := by
      have := pre.size
      bv_omega
    rw [hd.mem _ (pre.dataState _ inData), out _ (pre.dataFrame _ inData)]
  rw [input, hd.base] at mu
  rw [input] at hu
  refine ⟨u, l, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hu, ?_, ?_, ?_⟩⟩
  · rw [x0, hd.base]
  · rw [x1, hd.data]; bv_omega
  · rw [x2, hd.count]; bv_omega
  · intro n hn; rw [keep n hn, hd.keep n hn]
  · rw [spu, hd.sp]
  · rw [zu, hd.z]
  · rw [vlu, hd.vl]
  · rw [ditu, hd.dit]
  · rw [mu, state_store _ _ _ rfl]; rfl
  · intro x hx
    rw [mu, store_outside _ _ _ _ hx, hd.mem _ hx]
  · rw [tu, hd.trace, hd.data, hd.base, elements_succ (a.x 1) 64 i, List.flatMap_append,
      List.flatMap_singleton]
    simp only [List.append_assoc]

theorem Head.repc {a s0 u : Machine} {i : Nat} (h : Head a s0 i u) (p : Addr) : Head a s0 i { u with pc := p } :=
  ⟨h.base, h.data, h.count, h.keep, h.sp, h.z, h.vl, h.dit,
    ⟨h.hold.a, h.hold.b, h.hold.c, h.hold.d, h.hold.e⟩, h.stored, h.mem, h.trace⟩

theorem Saved.congr {m m' : Mem} {f : Addr} {a : Machine} (sv : Saved m f a)
    (h : ∀ x, (x - f).toNat < 96 → m' x = m x) : Saved m' f a := by
  refine ⟨?_, fun j hj => ?_⟩
  · rw [← sv.fp]; exact Mem.read_congr fun i hi => h _ (by bv_omega)
  · rw [← sv.regs j hj]; exact Mem.read_congr fun i hi => h _ (by bv_omega)

/-! ## The emitted words -/

/-- The release words at `entry`, which `Sha1NohwCheck.lean` compares with the library's symbol. -/
def Placed (im : Image) (entry : Addr) : Prop :=
  ∀ i < words.length, im.fetch (entry + BitVec.ofNat 64 (4 * i)) = words[i]?

theorem code_length : code.length = words.length := by
  simpa using (congrArg List.length decodes).symm

theorem segment {im : Image} {entry : Addr} (pl : Placed im entry) {pre fs post : List Fields}
    (h : code = pre ++ fs ++ post) : Loaded im (entry + BitVec.ofNat 64 (4 * pre.length)) fs := by
  unfold Loaded
  apply List.ext_getElem?
  intro i
  by_cases hi : i < fs.length
  · have hk : pre.length + i < words.length := by
      rw [← code_length, h]; simp only [List.length_append]; omega
    have addr : entry + BitVec.ofNat 64 (4 * pre.length) + BitVec.ofNat 64 (4 * i) =
        entry + BitVec.ofNat 64 (4 * (pre.length + i)) := by
      rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
    have d := congrArg (·[pre.length + i]?) decodes
    have c : code[pre.length + i]? = fs[i]? := by
      rw [h, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left hi]
    simp only [List.getElem?_map, c] at d
    simp only [elements, List.getElem?_map, List.getElem?_range (show i < fs.length from hi), Option.map_some,
      addr, pl _ hk]
    rw [List.getElem?_eq_getElem hk] at d ⊢
    simpa [List.getElem?_eq_getElem hi] using d
  · simp [elements, hi]

/-- The words of a released symbol, loaded at address 0. -/
def release (code : ByteArray) : Image where
  fetch pc :=
    if pc.toNat % 4 = 0 ∧ pc.toNat + 4 ≤ code.size then
      some (readLE (fun p => BitVec.ofNat 8 code[p.toNat]!.toNat) pc 4)
    else none
  symbols := fun _ => 0
  loads := fun _ => True
  stores := fun _ => True
  veneerAt := fun _ => none
  ip0 := fun s => s.x 16
  ip1 := fun s => s.x 17
  nzcv := fun s => s.nzcv

/-- The released bytes hold `words`, which `Sha1NohwCheck.lean` evaluates on the release symbol. -/
def released (code : ByteArray) : Bool :=
  (List.range words.length).all fun i => (release code).fetch (BitVec.ofNat 64 (4 * i)) == words[i]?

theorem placed_release {code : ByteArray} (h : released code = true) : Placed (release code) 0 := by
  intro i hi
  simp only [released, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  rw [show (0 : Addr) + BitVec.ofNat 64 (4 * i) = BitVec.ofNat 64 (4 * i) by simp]
  exact h i hi

theorem prologue_length : prologue.length = 10 := rfl
set_option maxRecDepth 100000 in
theorem body_length : body.length = 1000 := rfl
theorem epilogue_length : epilogue.length = 6 := rfl

set_option maxRecDepth 100000 in
theorem fetch_cbnz {im : Image} {entry : Addr} (pl : Placed im entry) :
    im.fetch (entry + 4040) = some 0xb5ff8302 := pl 1010 (by decide)

set_option maxRecDepth 100000 in
theorem fetch_ret {im : Image} {entry : Addr} (pl : Placed im entry) :
    im.fetch (entry + 4068) = some 0xd65f03c0 := pl 1017 (by decide)

/-! ## Composition -/

theorem cbnz_field : code = (prologue ++ body) ++ [.cbnz 2 0x7fc18 1 1] ++ (epilogue ++ [.ret 0 30 0 0 2 0]) := by
  simp only [code, List.append_assoc]

/-- From the loop head with `k ≥ 1` blocks left, run them all and fall through the CBNZ. -/
theorem loop_ok {im : Image} {entry : Addr} (pl : Placed im entry) {a s0 : Machine} (pre : Pre a)
    (out : ∀ x, ¬ (x - (a.sp - 96)).toNat < 96 → s0.mem x = a.mem x) (k : Nat) :
    ∀ i s, i + k = (a.x 2).toNat → 0 < k → Head a s0 i s → s.pc = entry + 40 →
      ∃ t, SailExec im s (List.replicate k (elements (entry + 40) 4 1001)).flatten t ∧
        Head a s0 (a.x 2).toNat t ∧ t.pc = entry + 4044 := by
  induction k with
  | zero => intro i s _ hk; omega
  | succ k ih =>
    intro i s hik _ hd pc
    obtain ⟨u, l, hu⟩ := step_ok pre (by omega) out hd
    have ld : Loaded im s.pc body := by
      have := segment pl (pre := prologue) (fs := body)
        (post := [.cbnz 2 0x7fc18 1 1] ++ epilogue ++ [.ret 0 30 0 0 2 0])
        (by simp only [code, List.append_assoc])
      rwa [prologue_length, show entry + BitVec.ofNat 64 (4 * 10) = entry + 40 from rfl, ← pc] at this
    obtain ⟨ex, upc⟩ := line_sound ld l
    rw [body_length, pc] at ex upc
    have upc' : u.pc = entry + 4040 := by rw [upc, BitVec.add_assoc]; rfl
    have one : SailExec im s (elements (entry + 40) 4 1001)
        { u with pc := if u.x 2 = 0 then entry + 4044 else entry + 40 } := by
      rw [elements_succ, show entry + 40 + BitVec.ofNat 64 (4 * 1000) = u.pc by rw [upc', BitVec.add_assoc]; rfl]
      exact .seq ex (.word (by rw [upc']; exact fetch_cbnz pl) (loopBranch u entry upc'))
    have n64 := pre.size
    have zero : u.x 2 = 0 ↔ k = 0 := by rw [hu.count]; constructor <;> intro h <;> bv_omega
    rw [List.replicate_succ, List.flatten_cons]
    by_cases hk : k = 0
    · subst hk
      rw [ite_eq_left (zero.mpr rfl)] at one
      rw [List.replicate_zero, List.flatten_nil, List.append_nil]
      refine ⟨_, one, ?_, rfl⟩
      rw [show (a.x 2).toNat = i + 1 by omega]
      exact hu.repc _
    · rw [ite_eq_right (mt zero.mp hk)] at one
      obtain ⟨t, et, ht, tpc⟩ := ih (i+1) _ (by omega) (by omega) (hu.repc (entry + 40)) rfl
      exact ⟨t, .seq one et, ht, tpc⟩

/-- `Sha1NohwContract`'s statement holds for any image that holds the release words at `entry`,
such as `release` of bytes `released` accepts. -/
theorem contract {im : Image} {entry : Addr} (pl : Placed im entry) : Contract im entry := by
  intro a pc pre
  subst pc
  obtain ⟨s0, l0, hold0, sv0, out0, sp0, x29, keep0, z0, vl0, dit0, t0⟩ :=
    prologue_ok a pre.align pre.stateFrame
  have ld0 : Loaded im a.pc prologue := by
    have := segment pl (pre := []) (fs := prologue)
      (post := body ++ [.cbnz 2 0x7fc18 1 1] ++ epilogue ++ [.ret 0 30 0 0 2 0])
      (by simp only [code, List.append_assoc, List.nil_append])
    simpa using this
  obtain ⟨e0, pc0⟩ := line_sound ld0 l0
  rw [prologue_length] at e0 pc0
  have inState (x : Addr) (k : Nat) (hk : k < 20) (hx : x = a.x 0 + BitVec.ofNat 64 k) :
      s0.mem x = a.mem x := by
    refine out0 _ (pre.stateFrame _ ?_)
    rw [hx]; bv_omega
  have h0 : Head a s0 0 s0 := by
    refine ⟨keep0 0 (by omega), by simp [keep0 1 (by omega)], by simp [keep0 2 (by omega)], fun _ _ => rfl,
      rfl, rfl, rfl, rfl, hold0, ?_, fun _ _ => rfl, by simp [elements]⟩
    unfold state chain digest
    apply List.map_congr_left
    intro q hq
    simp only [elements, List.mem_map, List.mem_range] at hq
    obtain ⟨j, hj, rfl⟩ := hq
    rw [readLE_read]
    exact Mem.read_congr fun i hi => inState _ (4 * j + i) (by omega) (by bv_omega)
  have n0 := pre.positive
  obtain ⟨t, et, ht, tpc⟩ := loop_ok pl pre out0 (a.x 2).toNat 0 s0 (by omega) n0 h0
    (by rw [pc0]; rfl)
  have alT : t.sp.toNat % 16 = 0 := by rw [ht.sp, sp0]; have := pre.align; bv_omega
  have svT : Saved t.mem t.sp a := by
    rw [ht.sp, sp0]
    exact sv0.congr fun x hx => ht.mem x fun hs => pre.stateFrame x hs hx
  obtain ⟨u, lu, regs, keepU, spU, memU, zU, vlU, ditU, tU⟩ := epilogue_ok alT svT
  have ldE : Loaded im t.pc epilogue := by
    have := segment pl (pre := prologue ++ body ++ [.cbnz 2 0x7fc18 1 1]) (post := [.ret 0 30 0 0 2 0]) rfl
    rwa [List.length_append, List.length_append, prologue_length, body_length,
      show a.pc + BitVec.ofNat 64 (4 * (10 + 1000 + [Fields.cbnz 2 0x7fc18 1 1].length)) = a.pc + 4044 from rfl,
      ← tpc] at this
  obtain ⟨eE, pcE⟩ := line_sound ldE lu
  rw [epilogue_length, tpc] at pcE
  rw [epilogue_length] at eE
  have pcR : u.pc = a.pc + 4068 := by rw [pcE, BitVec.add_assoc]; rfl
  refine ⟨{ u with pc := u.x 30 }, ?_, ?_⟩
  · have ret : SailExec im u [u.pc] { u with pc := u.x 30 } :=
      .word (by rw [pcR]; exact fetch_ret pl) rfl
    have all := SailExec.seq (SailExec.seq e0 et) (SailExec.seq eE ret)
    rw [tpc] at all
    unfold fetches
    rw [elements_succ (a.pc + 4044) 4 6, show a.pc + 4044 + BitVec.ofNat 64 (4 * 6) = u.pc by
      rw [pcR, BitVec.add_assoc]; rfl]
    simpa only [List.append_assoc] using all
  · have keep (n : Nat) (h : n = 18 ∨ n = 30) : u.x n = a.x n := by
      rw [keepU n (by omega), ht.keep n (by omega), keep0 n (by omega)]
    refine ⟨?_, fun x hx => ?_, ?_, fun n lo hi => ?_, ?_, ?_, ?_, keep 30 (by omega), ?_⟩
    · change (elements (a.x 0) 4 5).map (fun q => readLE u.mem q 4) = _
      rw [memU, expected, ← chain_expected, ← ht.stored]
      simp only [state, readLE_read]
    · simp only [writable, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hx
      change u.mem x = _
      rw [memU, ht.mem x hx.1, out0 x hx.2]
    · change u.sp = _
      rw [spU, ht.sp, sp0]; bv_omega
    · change u.x n = _
      by_cases h : n = 18 ∨ n = 30
      · exact keep n h
      · exact regs n (by omega) (by omega)
    · change u.z = _; rw [zU, ht.z, z0]
    · change u.vl = _; rw [vlU, ht.vl, vl0]
    · change u.dit = _; rw [ditU, ht.dit, dit0]
    · change u.trace = _
      rw [tU, ht.trace, t0, ht.sp, sp0]
      simp only [addresses, List.append_assoc]

end rind.aarch64.sha1Nohw
