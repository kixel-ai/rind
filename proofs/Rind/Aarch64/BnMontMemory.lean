module
public import Rind.Aarch64.BnMontMath
public import RindIsa.AArch64.BnMulMont
@[expose] public section

/-! The generic frame is a 64-byte register save followed by k temporary
words, rounded down to a 16-byte boundary. Addresses wrap as in VG. -/

open VG VG.AArch64 rind.aarch64.asm rind.mont
namespace rind.aarch64.bn

def bytes (i : Nat) : W := BitVec.ofNat 64 (8*i)
def ptr (a : Addr) (i : Nat) := a + bytes i
def words (m : Mem) (a : Addr) (i : Nat) : W := m.read (ptr a i) 8
def arr (a : Addr) (k : Nat) : Region := ⟨a, 8*k⟩

theorem ptr_zero (a : Addr) : ptr a 0 = a := by simp [ptr, bytes]
theorem ptr_succ (a : Addr) (i : Nat) : ptr a (i+1) = ptr a i + 8 := by
  rw [ptr, ptr, bytes, bytes, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]; rfl

theorem slot {i k : Nat} (a : Addr) (hi : i < k) : (arr a k).Contains (ptr a i) 8 := by
  simp only [arr, Region.Contains, ptr, add_sub_left, bytes, BitVec.toNat_ofNat]
  have := Nat.mod_le (8*i) (2^64)
  omega

theorem rd_slot {rs : List Region} {a : Addr} {i k : Nat} (h : InRegions rs a (8*k)) (hi : i < k) :
    InRegions rs (ptr a i) 8 := InRegions.sub h (8*i) 8 (by omega)

theorem readable {rs : List Region} {a : Addr} {n : Nat} (h : InRegions rs a n) (xs : List Region) :
    InRegions (xs ++ rs) a n := by
  obtain ⟨r, h, hr⟩ := h
  exact ⟨r, List.mem_append_right xs h, hr⟩

structure Args where
  z : Addr
  x : Addr
  y : Addr
  m : Addr
  inv : Addr
  sp : Addr
  k : Nat

def args (s : S) : Args :=
  ⟨s.vg.gpr .x0, s.vg.gpr .x1, s.vg.gpr .x2, s.vg.gpr .x3, s.vg.gpr .x4, s.vg.sp, (s.vg.gpr .x5).toNat⟩

namespace Args
variable (p : Args)
def fp := p.sp - 64
def frame : Region := ⟨p.sp - BitVec.ofNat 64 (8*p.k+72), 8*p.k+72⟩
def tp := (p.fp - bytes p.k) &&& 0xfffffffffffffff0#64
def tmp := arr p.tp p.k
def dst := arr p.z p.k
def input (a : Addr) (len : Nat) :=
  p.frame.Disjoint ⟨a,len⟩ ∧ p.dst.Disjoint ⟨a,len⟩
def a (s : S) := words s.vg.mem p.x
def b (s : S) := words s.vg.mem p.y
def n (s : S) := words s.vg.mem p.m
def w (s : S) : W := s.vg.mem.read p.inv 8
def pass (s : S) (i : Nat) (t : Digits) : Pass := ⟨p.a s, p.n s, t, p.b s i, p.w s⟩
end Args

structure Valid (p : Args) (s : S) : Prop where
  small : 2 ≤ p.k
  big : p.k < 2^58
  generic : p.k % 4 ≠ 0
  align : p.sp.toNat % 16 = 0
  stack : InRegions s.vg.wr p.frame.base p.frame.len
  output : InRegions s.vg.wr p.z (8*p.k)
  rx : InRegions (s.vg.rd ++ s.vg.wr) p.x (8*p.k)
  ry : InRegions (s.vg.rd ++ s.vg.wr) p.y (8*p.k)
  rm : InRegions (s.vg.rd ++ s.vg.wr) p.m (8*p.k)
  ri : InRegions (s.vg.rd ++ s.vg.wr) p.inv 8
  sep : p.frame.Disjoint p.dst
  sx : p.input p.x (8*p.k)
  sy : p.input p.y (8*p.k)
  sm : p.input p.m (8*p.k)
  si : p.input p.inv 8
  inverse : (val (p.n s) p.k * (p.w s).toNat + 1) % 2^64 = 0

def Pre (s : S) := Valid (args s) s

variable {p : Args} {s : S}

theorem round16 (x : W) : (x &&& 0xfffffffffffffff0#64).toNat = x.toNat - x.toNat % 16 := by
  have h : x &&& 0xfffffffffffffff0#64 = (x >>> 4) <<< 4 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h16 : (0xfffffffffffffff0#64).getLsbD i = decide (4 ≤ i) := by interval_cases i <;> rfl
    rw [BitVec.getLsbD_and, h16, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h : 4 ≤ i
    · simp [h, hi, show 4 + (i - 4) = i by omega]
    · simp [h]
  rw [h, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have := x.isLt
  omega

theorem aligned_sub {a b : W} {n : Nat} (hn : n ∣ 2^64)
    (ha : n ∣ a.toNat) (hb : n ∣ b.toNat) : (a-b).toNat % n = 0 := by
  rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ hn]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_sub hn hb) ha)

theorem Valid.align_fp (h : Valid p s) : p.fp.toNat % 16 = 0 :=
  aligned_sub (by decide) (Nat.dvd_of_mod_eq_zero h.align) (by decide)

theorem Valid.align_tp (_h : Valid p s) : p.tp.toNat % 16 = 0 := by
  rw [Args.tp, round16]; omega

private theorem round_gap (u : W) (hu : u.toNat % 8 = 0) :
    ∃ d : Nat, d ≤ 8 ∧ u &&& 0xfffffffffffffff0#64 = u - BitVec.ofNat 64 d := by
  have h8 : u.toNat % 16 % 8 = 0 := by rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16), hu]
  refine ⟨u.toNat % 16, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [round16, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := u.isLt
  have := Nat.mod_le u.toNat 16
  omega

private theorem sub_gap (a b c : W) : (a - b) - (a - c) = c - b := by bv_omega
private theorem sub_pair (a b c : W) : a - (a - b - c) = b + c := by bv_omega
private theorem frame_base (sp k : W) : sp - (k + 72) = sp - 64 - k - 8 := by bv_omega

private theorem offsets (k d : Nat) (hk : k < 2^58) (hd : d ≤ 8) :
    ((8 : W) - BitVec.ofNat 64 d).toNat ≤ 8 ∧ (bytes k + BitVec.ofNat 64 d).toNat ≥ 8*k ∧
    (bytes k + BitVec.ofNat 64 d).toNat ≤ 8*k+8 ∧ (bytes k + 8).toNat = 8*k+8 := by
  simp only [bytes, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, show (8 : W).toNat = 8 from rfl]
  omega

theorem Valid.layout (h : Valid p s) :
    (p.tp - p.frame.base).toNat ≤ 8 ∧ (p.fp - p.tp).toNat ≥ 8*p.k ∧
    (p.fp - p.tp).toNat ≤ 8*p.k+8 ∧ (p.fp - p.frame.base).toNat = 8*p.k+8 := by
  have hu : (p.fp - bytes p.k).toNat % 8 = 0 := by
    apply aligned_sub (by decide)
    · exact dvd_trans (by decide : 8 ∣ 16) (Nat.dvd_of_mod_eq_zero h.align_fp)
    · apply Nat.dvd_of_mod_eq_zero
      rw [bytes, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.mul_mod_right]
  obtain ⟨d, hd, ht⟩ := round_gap _ hu
  have hf : p.frame.base = p.fp - bytes p.k - 8 := by
    unfold Args.frame Args.fp bytes
    rw [BitVec.ofNat_add]
    exact frame_base _ _
  rw [Args.tp, ht, hf, sub_gap, sub_pair, sub_pair]
  exact offsets _ _ h.big hd

theorem Valid.tmp_in (h : Valid p s) {x : Addr} (hx : p.tmp.Contains x 1) : p.frame.Contains x 1 := by
  have he : (x - p.frame.base).toNat ≤ (x - p.tp).toNat + (p.tp - p.frame.base).toNat := by bv_omega
  have := h.layout.1
  change (x - p.tp).toNat + 1 ≤ 8*p.k at hx
  change (x - p.frame.base).toNat + 1 ≤ 8*p.k+72
  omega

theorem Valid.stack_at (h : Valid p s) (a : Addr) (n : Nat) (ha : (a - p.frame.base).toNat + n ≤ 8*p.k+72) :
    InRegions s.vg.wr a n := by
  obtain ⟨r, hr, hc⟩ := h.stack
  refine ⟨r, hr, ?_⟩
  have he : (a - r.base).toNat ≤ (a - p.frame.base).toNat + (p.frame.base - r.base).toNat := by bv_omega
  change (p.frame.base - r.base).toNat + (8*p.k+72) ≤ r.len at hc
  unfold Region.Contains; omega

theorem Valid.wt (h : Valid p s) : InRegions s.vg.wr p.tp (8*p.k) :=
  h.stack_at _ _ (by have := h.layout.1; omega)

theorem Valid.wf (h : Valid p s) : InRegions s.vg.wr p.fp 64 :=
  h.stack_at _ _ (by have := h.layout.2.2.2; omega)

theorem Valid.save_in (h : Valid p s) {x : Addr} (hx : (arr p.fp 8).Contains x 1) :
    p.frame.Contains x 1 ∧ ¬ p.tmp.Contains x 1 := by
  have he : (x - p.frame.base).toNat ≤ (x - p.fp).toNat + (p.fp - p.frame.base).toNat := by bv_omega
  have ht : x - p.tp = (x - p.fp) + (p.fp - p.tp) := by bv_omega
  obtain ⟨_, h1, h2, h3⟩ := h.layout
  have := h.big
  change (x - p.fp).toNat + 1 ≤ 64 at hx
  change (x - p.frame.base).toNat + 1 ≤ 8*p.k+72 ∧ ¬ (x - p.tp).toNat + 1 ≤ 8*p.k
  rw [ht, BitVec.toNat_add]; omega

/-- The record at FP survives temporary and result stores. -/
def spills (p : Args) (s : S) : Mem :=
  let m := s.vg.mem.write (p.fp + 0) 8 s.x29
  let m := m.write (p.fp + 8) 8 (s.vg.gpr .x30)
  let m := m.write (p.fp + 16) 8 (s.vg.gpr .x19)
  let m := m.write (p.fp + 24) 8 (s.vg.gpr .x20)
  let m := m.write (p.fp + 32) 8 (s.vg.gpr .x21)
  let m := m.write (p.fp + 40) 8 (s.vg.gpr .x22)
  let m := m.write (p.fp + 48) 8 (s.vg.gpr .x23)
  m.write (p.fp + 56) 8 (s.vg.gpr .x24)

def Safe (p : Args) (s : S) (m : Mem) : Prop :=
  ∀ x, ¬p.tmp.Contains x 1 → ¬p.dst.Contains x 1 → m x = spills p s x

theorem spills_other (x : Addr) (h : ¬ (arr p.fp 8).Contains x 1) : spills p s x = s.vg.mem x := by
  have hh := rind.asm.outside h
  have away (i : W) (hi : i.toNat ≤ 56) : 8 ≤ (x - (p.fp+i)).toNat := by bv_omega
  unfold spills
  have skip (m : Mem) (i : W) (v : W) (hi : i.toNat ≤ 56) :
      m.write (p.fp+i) 8 v x = m x := write_other _ _ _ _ _ (away i hi)
  simp (disch := decide) only [skip]

variable {m : Mem} {i j : Nat}

theorem Safe.put (h : Safe p s m) {a : Addr} (ha : p.tmp.Contains a 8 ∨ p.dst.Contains a 8) (v : W) :
    Safe p s (m.write a 8 v) := by
  intro x ht hz
  rw [write_other, h x ht hz]
  by_contra! he
  have eq : a + BitVec.ofNat 64 (x-a).toNat = x := by rw [BitVec.ofNat_toNat]; bv_omega
  rcases ha with ha|ha
  · exact ht (eq ▸ rind.asm.contains_byte ha he)
  · exact hz (eq ▸ rind.asm.contains_byte ha he)

theorem Safe.keep (h : Safe p s m) (v : Valid p s) (x : Addr)
    (hf : ¬p.frame.Contains x 1) (hz : ¬p.dst.Contains x 1) : m x = s.vg.mem x :=
  (h x (fun ht => hf (v.tmp_in ht)) hz).trans (spills_other x fun hs => hf (v.save_in hs).1)

theorem Safe.read (h : Safe p s m) (v : Valid p s) {a : Addr} {len : Nat}
    (sep : p.input a len) {x : Addr} (hx : Region.Contains ⟨a,len⟩ x 8) :
    m.read x 8 = s.vg.mem.read x 8 := by
  apply rind.asm.read_in hx
  intro y hy
  exact h.keep v y (fun hf => sep.1 y hf hy) (fun hz => sep.2 y hz hy)

theorem Safe.saved (h : Safe p s m) (v : Valid p s) (i : W) (hi : i.toNat ≤ 56) :
    m.read (p.fp+i) 8 = (spills p s).read (p.fp+i) 8 := by
  apply rind.asm.read_in (r := arr p.fp 8) (by simp only [Region.Contains, arr, add_sub_left]; omega)
  intro y hy
  exact h y (v.save_in hy).2 (v.sep y (v.save_in hy).1)

/-- Simultaneously describe the completed prefix and unread suffix of an
in-place pass. The initial pass and subtraction have no unread suffix. -/
def Prefix (m : Mem) (a : Addr) (f : Digits) (j : Nat) := ∀ i < j, words m a i = f i
def Suffix (m : Mem) (a : Addr) (f : Digits) (j k : Nat) := ∀ i, j ≤ i → i < k → words m a i = f i

theorem other_slot (m : Mem) (a : Addr) (v : W) (hi : i < 2^60) (hj : j < 2^60) (hne : i ≠ j) :
    words (m.write (ptr a j) 8 v) a i = words m a i := by
  apply read_congr
  intro c hc
  apply write_other
  rw [show ptr a i + BitVec.ofNat 64 c - ptr a j = bytes i + BitVec.ofNat 64 c - bytes j by unfold ptr; bv_omega]
  simp only [bytes, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem Prefix.push {a : Addr} {f : Digits} (h : Prefix m a f j) (hj : j < 2^58) :
    Prefix (m.write (ptr a j) 8 (f j)) a f (j+1) := by
  intro i hi
  by_cases he : i = j
  · subst i; exact rind.asm.read_write8 _ _ _
  · rw [other_slot _ _ _ (by omega) (by omega) he]; exact h i (by omega)

theorem Suffix.push {a : Addr} {f : Digits} {k : Nat} (h : Suffix m a f j k) (hk : k < 2^58)
    (hj : j < k) (v : W) : Suffix (m.write (ptr a j) 8 v) a f (j+1) k := by
  intro i hi hi'
  rw [other_slot _ _ _ (by omega) (by omega) (by omega)]
  exact h i (by omega) hi'

theorem other_array {x y : Addr} {k l : Nat} (sep : (arr x k).Disjoint (arr y l))
    (hi : i < l) (hj : j < k) (v : W) :
    words (m.write (ptr x j) 8 v) y i = words m y i := by
  apply rind.asm.read_in (slot y hi)
  intro a ha
  apply write_other
  by_contra! he
  have eq : ptr x j + BitVec.ofNat 64 (a - ptr x j).toNat = a := by rw [BitVec.ofNat_toNat]; bv_omega
  exact sep a (eq ▸ rind.asm.contains_byte (slot x hj) he) ha

end rind.aarch64.bn
