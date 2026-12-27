module
public import Rind.RsaLemmas
public import Rind.X86_64.Abi.Mont
public import Rind.X86_64.MontNohwProof
public import Rind.X86_64.Mulx4xProof
public import Rind.X86_64.Mxcsr
public import Rind.X86_64.Power5Proof
public import Rind.X86_64.Sqr8xInternal
public import Rind.X86_64.SysVProof
public import VerifiedGarbage.Proof.Framework.Semantics
import VerifiedGarbage.Proof.Framework.X86_64.Avx
@[expose] public section

/-! The generic call rule gives the proofs of aws-lc's Montgomery routines their
entry states and turns the numbers they leave in memory into Rust's. -/

open Aeneas Aeneas.Std Result VG VG.X86_64 rind.abi rind.mont rind.spec.rsa rind.x86_64.asm rind.x86_64.sysv
open rind.spec (wordsNat)
open rind.x86_64.mul4x (num wa words)

namespace rind.x86_64

/-- One word from each of the interleaved rows of 32 powers. -/
def column (table : List rsa.low.x86_64.mont_exp.Row) (p : Nat) : List U64 :=
  table.map fun row => row.val.getD p 0#u64

namespace montCall

/-! ## Numbers in memory -/

variable {M : Mem} {p : Addr} {n : Nat}

theorem wa_eq (p : Addr) (i : Nat) : wa p i = p + BitVec.ofNat 64 (8 * i) := by
  rw [wa, BitVec.ofNat_mul, BitVec.mul_comm]

/-- The number that some words make. -/
theorem value : ∀ {xs : List U64} {f : Nat → BitVec 64}, (∀ i (hi : i < xs.length), f i = xs[i].bv) →
    val f xs.length = wordsNat xs
  | [], _, _ => rfl
  | x :: xs, f, h => by
    rw [List.length_cons, val, gsum_succ, wordsNat_cons, h 0 (Nat.succ_pos _)]
    exact congrArg (x.val + 2 ^ 64 * ·) (value fun i hi => h (i + 1) (Nat.succ_lt_succ hi))

theorem word_held {xs : List U64} (h : memoryBytes M p n = xs.flatMap bytes) {i : Nat} (hi : i < xs.length) :
    words M p i = xs[i].bv := by
  rw [words, wa_eq]
  exact (BitVec.setWidth_eq _).trans (read_words h i hi)

/-- The number that a slice's words make. -/
theorem held {xs : List U64} (h : memoryBytes M p n = xs.flatMap bytes) : val (words M p) xs.length = wordsNat xs :=
  value fun _ hi => word_held h hi

/-- The lowest word, which is all a proof asks of the modulus's inverse. -/
theorem low_held {xs : List U64} (h : memoryBytes M p n = xs.flatMap bytes) (pos : 0 < xs.length) :
    (words M p 0).toNat = wordsNat xs % 2 ^ 64 := by
  rw [word_held h pos]
  cases xs with
  | nil => cases pos
  | cons x xs => rw [wordsNat_cons, Nat.add_mul_mod_self_left]; exact (Nat.mod_eq_of_lt x.bv.isLt).symm

/-- The table's entry `i`, a word from each row. -/
theorem entry_held {rows : List rsa.low.x86_64.mont_exp.Row} (h : memoryBytes M p n = rows.flatMap bytes) {i : Nat}
    (hi : i < 32) : val (powerx5.entry M p i) rows.length = wordsNat (column rows i) := by
  have := value (xs := column rows i) (f := powerx5.entry M p i) fun j hj => ?_
  · rwa [column, List.length_map] at this
  have hj : j < rows.length := by simpa [column] using hj
  have row := part_held (k := 256) (f := bytes) (fun x => by simp) h hj
  rw [getElem!_pos rows j hj] at row
  have len : i < rows[j].val.length := by simpa using hi
  have word := read_words row i len
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at word
  simp only [column, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem len, Option.getD_some]
  rw [powerx5.entry, wa_eq, show 8 * (32 * j + i) = 256 * j + 8 * i by omega]
  exact (BitVec.setWidth_eq _).trans word

/-! ## Entry states -/

variable {d : CallDesc (Slice U64)} {z m : Slice U64} {n0 : U64} {frame : Nat → Nat} {l k : Nat} {s : S}

/-- What the routines' descriptions share: `k` words in each buffer, a `frame` that depends on `k`, and memory that
ends below `l`. -/
structure Describes (d : CallDesc (Slice U64)) (z m : Slice U64) (n0 : U64) (frame : Nat → Nat) (l : Nat) : Prop where
  writes : ∀ g, refMuts d.args g = [⟨g .rdi, 8 * m.length⟩]
  modulus : (.rcx, .ref (bytes m)) ∈ d.args
  inverse : (.r8, .ref (bytes n0) 8) ∈ d.args
  count : (.r9, .imm (BitVec.ofNat 64 m.length)) ∈ d.args
  size : z.length = m.length
  some : 0 < m.length
  few : m.length < 2 ^ 29
  stack : d.stack = frame m.length
  uses : 0 < frame m.length
  ret : d.ret = true
  limit : d.limit = .some l
  space : l ≤ 2 ^ 64
  clobbers : d.clobbers = volatile
  vectors : d.low = true ∧ d.high = true ∧ d.masks = true

/-- `n` bytes at `p` that a routine reads, clear of its frame, its return address and the `k` words it writes. -/
structure Reads (s : S) (k frame l : Nat) (p : Addr) (n : Nat) : Prop where
  rd : ⟨p, n⟩ ∈ s.vg.rd
  off : p.toNat + n ≤ 2 ^ 64 ∧ (p.toNat + n ≤ (s.vg.gpr .rsp).toNat - frame ∨ (s.vg.gpr .rsp).toNat + 8 ≤ p.toNat)
  sep : (s.vg.gpr .rdi).toNat + 8 * k ≤ p.toNat ∨ p.toNat + n ≤ (s.vg.gpr .rdi).toNat
  fin : p.toNat + n < l

/-- What every routine's proof assumes. -/
structure Ready (s : S) (m : Slice U64) (n0 : U64) (frame k l : Nat) : Prop where
  wr : ∃ rest, s.vg.wr = ⟨s.vg.gpr .rsp, 8⟩ :: rest ∧ ⟨s.vg.gpr .rdi, 8 * k⟩ ∈ rest
  lo : s.lo.toNat + frame ≤ (s.vg.gpr .rsp).toNat
  sp : (s.vg.gpr .rsp).toNat + 8 < l
  out : (s.vg.gpr .rdi).toNat + 8 * k ≤ 2 ^ 64 ∧
    ((s.vg.gpr .rdi).toNat + 8 * k ≤ (s.vg.gpr .rsp).toNat - frame ∨ (s.vg.gpr .rsp).toNat + 8 ≤ (s.vg.gpr .rdi).toNat)
  modulus : Reads s k frame l (s.vg.gpr .rcx) (8 * k)
  inverse : Reads s k frame l (s.vg.gpr .r8) 8
  value : val (words s.vg.mem (s.vg.gpr .rcx)) k = wordsNat m.val
  low : (words s.vg.mem (s.vg.gpr .rcx) 0).toNat = wordsNat m.val % 2 ^ 64
  inv : (s.vg.mem.readW (s.vg.gpr .r8) 64).toNat = n0.val

theorem Describes.reads (h : Describes d z m n0 frame l) (e : Entry d s) (hk : k = m.length) (hr : ⟨p, n⟩ ∈ s.vg.rd)
    (pos : 0 < n) : Reads s k (frame k) l p n := by
  subst hk
  have space := h.space
  have clear := (e.clear h.ret h.limit (h.stack ▸ h.uses)).2 ⟨p, n⟩ (List.mem_append_left _ hr) pos
  rw [h.stack] at clear
  have sep := e.sep hr (w := ⟨s.vg.gpr .rdi, 8 * m.length⟩) (by simp [h.writes]) pos
    (Nat.mul_pos (by decide) h.some)
  exact ⟨hr, ⟨clear.1.le.trans space, clear.2⟩, sep, clear.1⟩

/-- A slice of `k` words that a routine reads. -/
theorem Describes.input (h : Describes d z m n0 frame l) (e : Entry d s) (hk : k = m.length) {r : Reg} {x : Slice U64}
    (arg : (r, .ref (bytes x)) ∈ d.args) (len : x.length = m.length) :
    Reads s k (frame k) l (s.vg.gpr r) (8 * k) ∧ val (words s.vg.mem (s.vg.gpr r)) k = wordsNat x.val := by
  obtain ⟨mem, -, rd⟩ := e.ref arg
  have size : (bytes x).length = 8 * k := by rw [slice_length, size_u64, hk, ← len]
  rw [size] at rd
  refine ⟨h.reads e hk rd (hk ▸ Nat.mul_pos (by decide) h.some), ?_⟩
  rw [hk, ← len]
  exact held mem

theorem Describes.count_eq (h : Describes d z m n0 frame l) (e : Entry d s) : (s.vg.gpr .r9).toNat = m.length := by
  have few := h.few
  rw [show s.vg.gpr .r9 = _ from e.args _ h.count, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem Describes.ready (h : Describes d z m n0 frame l) (e : Entry d s) (hk : k = m.length) :
    Ready s m n0 (frame k) k l := by
  obtain ⟨modulus, value⟩ := h.input e hk h.modulus rfl
  obtain ⟨inverse, -, rd⟩ := e.ref h.inverse
  have clear := e.clear h.ret h.limit (h.stack ▸ h.uses)
  have out := clear.2 ⟨s.vg.gpr .rdi, 8 * m.length⟩ (by simp [h.writes]) (Nat.mul_pos (by decide) h.some)
  have room := e.stack
  have wr := e.wr
  simp only [h.ret, h.writes, ← hk, ↓reduceIte, List.singleton_append] at wr
  rw [h.stack, ← hk] at out room
  have space := h.space
  have size : (bytes n0).length = 8 := bytes_length n0
  rw [size] at rd inverse
  have word := read_words (xs := [n0]) (inverse.trans (List.append_nil _).symm) 0 Nat.one_pos
  rw [Nat.mul_zero, BitVec.add_zero] at word
  exact ⟨⟨_, wr, .head _⟩, room, clear.1, ⟨out.1.le.trans space, out.2⟩, modulus, h.reads e hk rd (Nat.succ_pos _),
    value, low_held (e.ref h.modulus).1 h.some, congrArg BitVec.toNat ((BitVec.setWidth_eq _).trans word)⟩

/-! ## Results -/

/-- A routine's proof gives Rust's result. -/
theorem call {rust : Result (Slice U64)} {prog : Prog I} (sound : abi.Sound (d.call rust prog))
    (h : Describes d z m n0 frame l) (keeps : prog.allInstrs mxcsr.keeps = true) {Q : Slice U64 → Prop}
    (correct : ∀ s, Entry d s → Describes d z m n0 frame l → ∃ t u k, k = m.length ∧ Exec I prog s t u ∧
      (∀ y, 8 * k ≤ (y - s.vg.gpr .rdi).toNat →
        frame k ≤ (y - (s.vg.gpr .rsp - BitVec.ofNat 64 (frame k))).toNat → u.vg.mem y = s.vg.mem y) ∧
      abiPreserved s.vg u.vg ∧
      ∀ r : Slice U64, val (words u.vg.mem (s.vg.gpr .rdi)) k = wordsNat r.val → Q r) :
    rust ⦃ r => r.length = z.length ∧ Q r ⦄ := by
  refine sound _ fun s e => ?_
  obtain ⟨t, u, k, rfl, run, mem, ⟨saved, -, -⟩, res⟩ := correct s e h
  have writes := h.writes s.vg.gpr
  refine ⟨t, u, run, ⟨fun r hr => saved r ?_, by simp [h.vectors], by simp [h.vectors], by simp [h.vectors],
    mxcsr.kept keeps run, fun y hy => ?_⟩, fun r hr => ?_⟩
  · rw [h.clobbers] at hr; revert hr; cases r <;> decide
  · rw [Operands.owned, h.stack, writes] at hy
    exact mem y (rind.asm.outside (hy _ (.tail _ (.head _)))) (rind.asm.outside (hy _ (.head _)))
  · change bytes r = contents _ (refMuts d.args s.vg.gpr) at hr
    rw [writes, contents, List.flatMap_singleton] at hr
    have len := congrArg List.length hr
    simp only [slice_length, size_u64, memoryBytes, List.length_map, List.length_range] at len
    have len : r.val.length = m.length := by omega
    exact ⟨len.trans h.size.symm, res r (len ▸ held hr.symm)⟩

/-- What a product leaves: `x·y / 2^(64k)` modulo `m`, reduced. -/
def Product (x y m r : Slice U64) : Prop :=
  wordsNat r.val < wordsNat m.val ∧
    wordsNat r.val * 2 ^ (64 * m.length) % wordsNat m.val = wordsNat x.val * wordsNat y.val % wordsNat m.val

variable (x y : Slice U64) (hz : z.length = m.length) (hx : x.length = m.length) (hw : m.length < 2 ^ 29)
  (hn : (wordsNat m.val % 2 ^ 64 * n0.val + 1) % 2 ^ 64 = 0) (lt : wordsNat x.val < wordsNat m.val)
include hz hx hw hn lt

theorem nohw_call_spec (hy : y.length = m.length) (hk : 2 ≤ m.length) :
    low.x86_64.mont.nohw_call z x y m n0 ⦃ r => r.length = z.length ∧ Product x y m r ⦄ := by
  refine call (z := z) (m := m) (n0 := n0) (frame := (8 * · + 1088)) (l := 2 ^ 64) (sysv_x86_64_call.mont (.nohw z x y m n0 hz hx hy ⟨hk, hw⟩)) {
    writes := fun _ => by simp [refMuts, ← hz], modulus := by simp, inverse := by simp, count := by simp
    size := hz, some := by omega, few := hw, stack := rfl, uses := by omega, ret := rfl, limit := rfl, space := le_rfl
    clobbers := rfl, vectors := ⟨rfl, rfl, rfl⟩ } (by decide +kernel) fun s e h => ?_
  have k : num s = m.length := h.count_eq e
  obtain ⟨wr, lo, sp, out, np, ip, mv, low, inv⟩ := h.ready e k
  obtain ⟨xp, xv⟩ := h.input e k (r := .rsi) (x := x) (by simp) hx
  obtain ⟨yp, yv⟩ := h.input e k (r := .rdx) (x := y) (by simp) hy
  obtain ⟨t, u, run, p⟩ := montNohw.bn_mul_mont_nohw_correct.1 s ⟨by omega, by omega, ⟨8, wr⟩, xp.rd, yp.rd, np.rd, ip.rd, lo,
    sp.le, xp.off, yp.off, np.off, ip.off, out, np.sep, by rw [low, inv]; exact hn, by rw [xv, mv]; exact lt⟩
  refine ⟨t, u, _, k, run, p.mem, p.abi, fun r hr => ?_⟩
  have res := And.intro p.lt p.mont
  rwa [hr, xv, yv, mv, k] at res

theorem mul4x_call_spec (hy : y.length = m.length) (hk : 8 ≤ m.length) (hd : m.length % 4 = 0) :
    low.x86_64.mont.mul4x_call z x y m n0 ⦃ r => r.length = z.length ∧ Product x y m r ⦄ := by
  refine call (z := z) (m := m) (n0 := n0) (frame := (8 * · + 1104)) (l := 2 ^ 64) (sysv_x86_64_call.mont (.mul4x z x y m n0 hz hx hy ⟨hk, hd, hw⟩)) {
    writes := fun _ => by simp [refMuts, ← hz], modulus := by simp, inverse := by simp, count := by simp
    size := hz, some := by omega, few := hw, stack := rfl, uses := by omega, ret := rfl, limit := rfl, space := le_rfl
    clobbers := rfl, vectors := ⟨rfl, rfl, rfl⟩ } (by decide +kernel) fun s e h => ?_
  have k : num s = m.length := h.count_eq e
  obtain ⟨wr, lo, sp, out, np, ip, mv, low, inv⟩ := h.ready e k
  obtain ⟨xp, xv⟩ := h.input e k (r := .rsi) (x := x) (by simp) hx
  obtain ⟨yp, yv⟩ := h.input e k (r := .rdx) (x := y) (by simp) hy
  obtain ⟨t, u, run, p⟩ := mul4x.bn_mul4x_mont_correct.1 s ⟨by omega, by omega, by omega, wr, xp.rd, yp.rd, np.rd, ip.rd, lo,
    sp.le, xp.off, yp.off, np.off, ip.off, out, np.sep, by rw [low, inv]; exact hn, by rw [xv, mv]; exact lt⟩
  refine ⟨t, u, _, k, run, p.mem, p.abi, fun r hr => ?_⟩
  have res := And.intro p.lt p.mont
  rwa [hr, xv, yv, mv, k] at res

theorem mulx4x_call_spec (token : low.x86_64.cpu.HaveBmi2Adx) (linux : LinuxBuild) (hy : y.length = m.length)
    (hk : 8 ≤ m.length) (hd : m.length % 4 = 0) :
    low.x86_64.mont.mulx4x_call z x y m n0 token ⦃ r => r.length = z.length ∧ Product x y m r ⦄ := by
  refine call (z := z) (m := m) (n0 := n0) (frame := (8 * · + 248)) (l := 2 ^ 64)
    (sysv_x86_64_call.mont (.mulx4x z x y m n0 token hz hx hy ⟨hk, hd, hw⟩ linux)) {
    writes := fun _ => by simp [refMuts, ← hz], modulus := by simp, inverse := by simp, count := by simp
    size := hz, some := by omega, few := hw, stack := rfl, uses := by omega, ret := rfl, limit := rfl, space := le_rfl
    clobbers := rfl, vectors := ⟨rfl, rfl, rfl⟩ } (by decide +kernel) fun s e h => ?_
  have k : num s = m.length := h.count_eq e
  obtain ⟨wr, lo, sp, out, np, ip, mv, low, inv⟩ := h.ready e k
  obtain ⟨xp, xv⟩ := h.input e k (r := .rsi) (x := x) (by simp) hx
  obtain ⟨yp, yv⟩ := h.input e k (r := .rdx) (x := y) (by simp) hy
  obtain ⟨t, u, run, p⟩ := mulx4x.bn_mulx4x_mont_correct.1 s ⟨by omega, by omega, by omega, wr, xp.rd, yp.rd, np.rd, ip.rd,
    lo, sp.le, xp.off, yp.off, np.off, ip.off, out, np.sep, by rw [low, inv]; exact hn, by rw [xv, mv]; exact lt⟩
  refine ⟨t, u, _, k, run, p.mem, p.abi, fun r hr => ?_⟩
  have res := And.intro p.lt p.mont
  rwa [hr, xv, yv, mv, k] at res

theorem sqr8x_call_spec (hk : 8 ≤ m.length) (hd : m.length % 8 = 0) :
    low.x86_64.mont.sqr8x_call z x m n0 ⦃ r => r.length = z.length ∧ Product x x m r ⦄ := by
  refine call (z := z) (m := m) (n0 := n0) (frame := (48 * · + 184)) (l := 2 ^ 63) (sysv_x86_64_call.mont (.sqr8x z x m n0 hz hx ⟨hk, hd, hw⟩)) {
    writes := fun _ => by simp [refMuts, ← hz], modulus := by simp, inverse := by simp, count := by simp
    size := hz, some := by omega, few := hw, stack := rfl, uses := by omega, ret := rfl, limit := rfl, space := by decide
    clobbers := rfl, vectors := ⟨rfl, rfl, rfl⟩ } (by decide +kernel) fun s e h => ?_
  have k : num s = m.length := h.count_eq e
  obtain ⟨wr, lo, sp, out, np, ip, mv, low, inv⟩ := h.ready e k
  obtain ⟨xp, xv⟩ := h.input e k (r := .rsi) (x := x) (by simp) hx
  obtain ⟨t, u, run, p⟩ := sqr8xmont.bn_sqr8x_mont_correct.1 s ⟨⟨by omega, by omega, by omega, wr, xp.rd, np.rd, ip.rd, lo,
    sp.le, xp.off, np.off, ip.off, out, np.sep, by rw [low, inv]; exact hn, by rw [xv, mv]; exact lt⟩,
    np.fin.trans (by decide)⟩
  refine ⟨t, u, _, k, run, p.mem, p.abi, fun r hr => ?_⟩
  have res := And.intro p.lt p.mont
  rwa [hr, xv, mv, k] at res

theorem sqrx8x_call_spec (token : low.x86_64.cpu.HaveBmi2Adx) (hk : 8 ≤ m.length) (hd : m.length % 8 = 0) :
    low.x86_64.mont.sqrx8x_call z x m n0 token ⦃ r => r.length = z.length ∧ Product x x m r ⦄ := by
  refine call (z := z) (m := m) (n0 := n0) (frame := (48 * · + 184)) (l := 2 ^ 63) (sysv_x86_64_call.mont (.sqrx8x z x m n0 token hz hx ⟨hk, hd, hw⟩)) {
    writes := fun _ => by simp [refMuts, ← hz], modulus := by simp, inverse := by simp, count := by simp
    size := hz, some := by omega, few := hw, stack := rfl, uses := by omega, ret := rfl, limit := rfl, space := by decide
    clobbers := rfl, vectors := ⟨rfl, rfl, rfl⟩ } (by decide +kernel) fun s e h => ?_
  have k : num s = m.length := h.count_eq e
  obtain ⟨wr, lo, sp, out, np, ip, mv, low, inv⟩ := h.ready e k
  obtain ⟨xp, xv⟩ := h.input e k (r := .rsi) (x := x) (by simp) hx
  obtain ⟨t, u, run, p⟩ := sqrx8xmont.bn_sqrx8x_mont_correct.1 s ⟨by omega, by omega, by omega, wr, xp.rd, np.rd, ip.rd, lo,
    sp.le, xp.off, np.off, ip.off, out, np.sep, by rw [low, inv]; exact hn, by rw [xv, mv]; exact lt⟩
  refine ⟨t, u, _, k, run, p.mem, p.abi, fun r hr => ?_⟩
  have res := And.intro p.lt p.mont
  rwa [hr, xv, mv, k] at res

omit hz hx hw hn lt

/-! ## The exponentiation step -/

open powerx5 (entry incAddr power width)
open Rind.X86_64.Mulx4xInternal (incName incWords)

variable {table : Slice rsa.low.x86_64.mont_exp.Row} {i : U64}

/-- What both exponentiation steps' proofs assume besides `Ready`. -/
structure PowerReady (s : S) (z : Slice U64) (table : Slice rsa.low.x86_64.mont_exp.Row) (i : U64) (k : Nat) : Prop where
  same : s.vg.gpr .rsi = s.vg.gpr .rdi
  base : val (words s.vg.mem (s.vg.gpr .rdi)) k = wordsNat z.val
  rows : Reads s k (powerx5.frameLen k) (2 ^ 63) (s.vg.gpr .rdx) (256 * k)
  aligned : (s.vg.gpr .rdx).toNat % 16 = 0
  entry : val (entry s.vg.mem (s.vg.gpr .rdx) (i.val % 32)) k = wordsNat (column table.val (i.val % 32))
  index : Reads s k (powerx5.frameLen k) (2 ^ 63) (s.vg.gpr .rsp + 8) 8
  power : power s = i.val % 32
  inc : Reads s k (powerx5.frameLen k) (2 ^ 63) (incAddr s) 32
  incAligned : (incAddr s).toNat % 16 = 0
  incHeld : ∀ j < 4, s.vg.mem.readW (wa (incAddr s) j) 64 = incWords.getD j 0

theorem Describes.power (h : Describes d z m n0 powerx5.frameLen (2 ^ 63)) (e : Entry d s) (hk : k = m.length)
    (src : (.rdi, .refMut (bytes z)) ∈ d.args) (rows : (.rdx, .ref (bytes table) 64) ∈ d.args)
    (len : table.length = m.length) (pushed : d.pushed = [i.bv % 32])
    (statics : d.statics = [(incName, .ref (le incWords) 64)]) (same : d.same = [(.rsi, .rdi)]) :
    PowerReady s z table i k := by
  have consts : d.constants s =
      [(s.vg.gpr .rsp + 8, .ref (i.bv % 32).toLEBytes), (incAddr s, .ref (le incWords) 64)] := by
    rw [CallDesc.constants, pushed, statics]; rfl
  obtain ⟨tab, tabAligned, tabRd⟩ := e.ref rows
  obtain ⟨idx, -, idxRd⟩ := e.const (p := s.vg.gpr .rsp + 8) (b := (i.bv % 32).toLEBytes) (by rw [consts]; exact .head _)
  obtain ⟨inc, incAligned, incRd⟩ := e.const (p := incAddr s) (b := le incWords) (by rw [consts]; exact .tail _ (.head _))
  have size : (bytes table).length = 256 * k := by
    have : (bytes table).length = 256 * table.val.length := by simp
    rw [this, hk, ← len]
  rw [size] at tabRd
  rw [show (i.bv % 32).toLEBytes.length = 8 from BitVec.toLEBytes_length _] at idxRd
  rw [show (le incWords).length = 32 from le_length (k := 8) incWords] at incRd
  have word : s.vg.mem.readW (s.vg.gpr .rsp + 8) 64 = i.bv % 32 := by
    have := read_le (k := 8) (ws := [i.bv % 32]) (by decide) (idx.trans (List.append_nil _).symm) 0 Nat.one_pos
    rw [Nat.mul_zero, BitVec.add_zero] at this
    exact (BitVec.setWidth_eq _).trans this
  refine ⟨e.same (.rsi, .rdi) (by simp [same]), ?_, h.reads e hk tabRd (by have := h.some; omega), ?_, ?_,
    h.reads e hk idxRd (by decide), ?_, h.reads e hk incRd (by decide), ?_, fun j hj => ?_⟩
  · rw [hk, ← h.size]; exact held (e.args _ src).1
  · change _ % 64 = 0 at tabAligned; omega
  · rw [hk, ← len]; exact entry_held tab (Nat.mod_lt _ (by decide))
  · have low := VG.X86_64.readW_extract s.vg.mem (s.vg.gpr .rsp + 8) (w := 64) (k := 0) (n := 4) (by decide)
    rw [word, BitVec.add_zero] at low
    rw [powerx5.power, ← low, BitVec.extractLsb'_toNat, BitVec.toNat_umod]
    change (i.val % 32) >>> 0 % 2 ^ 32 = _
    rw [Nat.shiftRight_zero]
    omega
  · change _ % 64 = 0 at incAligned; omega
  · rw [wa_eq, List.getD_eq_getElem _ _ hj]
    exact (BitVec.setWidth_eq _).trans (read_le (k := 8) (by decide) inc j hj)

/-- What the step leaves: `z^32` times the table's entry `i`, over `2^(64k · 32)`, modulo `m`. -/
def Power (z : Slice U64) (table : Slice rsa.low.x86_64.mont_exp.Row) (m : Slice U64) (i : U64) (r : Slice U64) : Prop :=
  wordsNat r.val * (2 ^ (64 * m.length)) ^ 32 % wordsNat m.val =
    wordsNat z.val ^ 32 * wordsNat (column table.val (i.val % 32)) % wordsNat m.val

theorem width_eq (h : Describes d z m n0 frame l) (e : Entry d s) : width s = m.length := by
  have few := h.few
  rw [width, h.count_eq e]
  exact Nat.mod_eq_of_lt (by omega)

variable (table i) (ht : table.length = m.length)
include hz hw ht

theorem power5_call_spec (hk : 8 ≤ m.length) (hd : m.length % 8 = 0) (hw' : m.length < 2 ^ 27)
    (hn : (wordsNat m.val % 2 ^ 64 * n0.val + 1) % 2 ^ 64 = 0) :
    low.x86_64.mont_exp.power5_call z table m n0 i ⦃ r => r.length = z.length ∧ Power z table m i r ⦄ := by
  refine call (z := z) (m := m) (n0 := n0) (frame := powerx5.frameLen) (l := 2 ^ 63) (sysv_x86_64_call.mont (.power5 z table m n0 i hz ht ⟨hk, hd, hw'⟩)) {
    writes := fun _ => by simp [refMuts, ← hz], modulus := by simp, inverse := by simp, count := by simp
    size := hz, some := by omega, few := hw, stack := rfl, uses := Nat.succ_pos _, ret := rfl, limit := rfl
    space := by decide, clobbers := rfl, vectors := ⟨rfl, rfl, rfl⟩ } (by decide +kernel) fun s e h => ?_
  have k := width_eq h e
  obtain ⟨⟨rest, wr, dst⟩, lo, sp, out, np, ip, mv, low, inv⟩ := h.ready e k
  have q := h.power (table := table) (i := i) e k (by simp) (by simp) ht rfl rfl rfl
  have top : (s.vg.gpr .rsp + 8).toNat = (s.vg.gpr .rsp).toNat + 8 := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by simp; omega)
  have index := q.index.sep
  have fin := q.index.fin
  have last := q.rows.fin
  rw [top] at index fin
  obtain ⟨t, u, run, p⟩ := power5.bn_power5_correct.1 s ⟨np.fin.trans (by decide), by omega, by omega, by omega,
    ⟨rest, wr, dst⟩, by rw [q.same, wr]; exact List.mem_append_right _ (.tail _ dst), np.rd, q.rows.rd, ip.rd, q.index.rd,
    q.inc.rd, lo, by omega, by rw [q.same]; exact out, np.off, ip.off, out, q.rows.off, by omega, q.inc.off, np.sep,
    q.rows.sep, q.inc.sep, by omega, q.aligned, q.incAligned, q.incHeld, by rw [low, inv]; exact hn,
    by rw [q.power]; exact Nat.mod_lt _ (by decide)⟩
  refine ⟨t, u, _, k, run, p.mem, p.abi, fun r hr => ?_⟩
  have res := p.mont
  rwa [hr, q.same, q.base, q.power, q.entry, mv, k] at res

theorem powerx5_call_spec (token : low.x86_64.cpu.HaveBmi1Bmi2Adx) (hk : 8 ≤ m.length) (hd : m.length % 8 = 0)
    (hw' : m.length < 2 ^ 27) (hn : (wordsNat m.val % 2 ^ 64 * n0.val + 1) % 2 ^ 64 = 0) :
    low.x86_64.mont_exp.powerx5_call z table m n0 i token ⦃ r => r.length = z.length ∧ Power z table m i r ⦄ := by
  refine call (z := z) (m := m) (n0 := n0) (frame := powerx5.frameLen) (l := 2 ^ 63) (sysv_x86_64_call.mont (.powerx5 z table m n0 i token hz ht ⟨hk, hd, hw'⟩)) {
    writes := fun _ => by simp [refMuts, ← hz], modulus := by simp, inverse := by simp, count := by simp
    size := hz, some := by omega, few := hw, stack := rfl, uses := Nat.succ_pos _, ret := rfl, limit := rfl
    space := by decide, clobbers := rfl, vectors := ⟨rfl, rfl, rfl⟩ } (by decide +kernel) fun s e h => ?_
  have k := width_eq h e
  obtain ⟨⟨rest, wr, dst⟩, lo, sp, out, np, ip, mv, low, inv⟩ := h.ready e k
  have q := h.power (table := table) (i := i) e k (by simp) (by simp) ht rfl rfl rfl
  have top : (s.vg.gpr .rsp + 8).toNat = (s.vg.gpr .rsp).toNat + 8 := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by simp; omega)
  have index := q.index.sep
  have fin := q.index.fin
  have last := q.rows.fin
  rw [top] at index fin
  obtain ⟨t, u, run, p⟩ := powerx5.bn_powerx5_correct.1 s ⟨by omega, by omega, by omega,
    ⟨rest, wr, dst⟩, by rw [q.same, wr]; exact List.mem_append_right _ (.tail _ dst), np.rd, q.rows.rd, ip.rd, q.index.rd,
    q.inc.rd, lo, by omega, by rw [q.same]; exact out, np.off, ip.off, out, q.rows.off, by omega, q.inc.off, np.sep,
    q.rows.sep, q.inc.sep, by omega, q.aligned, q.incAligned, q.incHeld, by rw [low, inv]; exact hn,
    by rw [q.power]; exact Nat.mod_lt _ (by decide)⟩
  refine ⟨t, u, _, k, run, p.mem, p.abi, fun r hr => ?_⟩
  have res := p.mont
  rwa [hr, q.same, q.base, q.power, q.entry, mv, k] at res

end montCall
end rind.x86_64
