module
public import Rind.X86_64.ChaCha20Poly1305BatchSse
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec
open rind.spec.chacha20stream (bump keyBlock ksOf length_ksOf)
open rind.chacha20poly1305mem
open Rind.X86_64.ChaCha20Poly1305

/-!
# Full AVX2 pairs

The permutation arranges the low block first and the high block second.
The XORs read a whole pair before the first store. Each load only changes
its own register, so earlier results survive and later inputs remain live.
-/

namespace rind.x86_64.chacha20poly1305asm.Batch

open WideFeed (Block)
open Interleave (Group)
open Interleave.Small (get words)

def loads : Nat → List XReg → List Ins
  | _, [] => []
  | k, r :: rs => .vg (.vbinLoad .vpxor .l256 r r (m .rsi k)) :: loads (k+32) rs

def perm (r : Group) := r.apply fun a b c d tmp =>
  [v (.vperm2i128 tmp b a 2), v (.vperm2i128 b b a 19),
    v (.vperm2i128 a d c 2), v (.vperm2i128 c d c 19)]

def regs (r : Group) := r.apply fun a b c _ tmp => [tmp, a, b, c]

def avx (r : Group) (o : Nat) := perm r ++ loads o (regs r) ++ stores true o (regs r)

example : (OpenAvx2.tail256Done.drop 8).take 12 = avx .second 0 := rfl
example : (OpenAvx2.tail384Done.drop 12).take 24 = avx .third 0 ++ avx .second 128 := rfl
example : (SealAvx2.tail384RoundsAnd2xhash_2.drop 12).take 24 = avx .third 0 ++ avx .second 128 := rfl
example : (OpenAvx2.tail512Done.drop 30).take 24 = avx .third 128 ++ avx .second 256 := rfl

variable {b : Buffer} {j o i k n : Nat} {s t : S} {r : Group} {st : Block}

def Same (s t : S) (rs : List XReg) :=
  ∀ x ∉ rs, t.vg.xmm x = s.vg.xmm x ∧ t.vg.ymmHi x = s.vg.ymmHi x

private theorem one (h : At b j o s) (fit : j + k + 32 ≤ b.len) (le : o ≤ k) (r : XReg)
    (row : (s.vg.ymm r).toLEBytes = (b.ks.drop (j+k)).take 32) :
    ∃ t w, execBlock I [.vg (.vbinLoad .vpxor .l256 r r (m .rsi k))] s = some (t,w) ∧
      At b j o t ∧ Buffer.Keeps s t ∧ Same s t [r] ∧
      (t.vg.ymm r).toLEBytes = (b.output.drop (j+k)).take 32 := by
  have rd : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .rsi k)) 32 := by
    rw [ea h.src]; exact inRegions_rw (Buffer.access h.wr fit)
  let u := s.vg.mem.readW (s.vg.ea (m .rsi k)) 256
  let g := s.vg.setV .l256 r (s.vg.xmm r ^^^ u.extractLsb' 0 128) (s.vg.ymmHi r ^^^ u.extractLsb' 128 128)
  refine ⟨{s with vg := g}, [.addr (s.vg.ea (m .rsi k))], ?_, ⟨h.src, h.dst, h.len, h.wr, h.done⟩,
    ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · simp [execBlock, I, Rind.X86_64.isa, Rind.X86_64.exec, VG.X86_64.exec, State.load256, rd,
      Rind.X86_64.addrs, VG.X86_64.addrs]
    rfl
  · intro x hx
    simp only [List.mem_singleton] at hx
    simp only [g, xmm_setV, ymmHi_setV256, hx, ↓reduceIte, and_self]
  · have eq : g.ymm r = s.vg.ymm r ^^^ u := by
      simp only [State.ymm, g, xmm_setV, ymmHi_setV256, ↓reduceIte]
      rw [← BitVec.xor_append, BitVec.extractLsb'_append_extractLsb']
    change (g.ymm r).toLEBytes = _
    rw [eq]
    exact h.read le fit _ row

theorem Chunks.congr {p : Bool} {rs : List XReg} {l : List VG.Byte}
    (h : Chunks p l j (OpenXor.data p s.vg) k rs)
    (same : ∀ r ∈ rs, OpenXor.data p t.vg r = OpenXor.data p s.vg r) :
    Chunks p l j (OpenXor.data p t.vg) k rs := by
  induction rs generalizing k with
  | nil => trivial
  | cons r rs ih =>
    rw [Chunks] at h ⊢
    refine ⟨?_, ih h.2 (fun x hx => same x (List.mem_cons_of_mem _ hx))⟩
    exact (congrArg BitVec.toLEBytes (same r (by simp))).trans h.1

private theorem read_all (h : At b j o s) (rs : List XReg) (unique : rs.Nodup) (le : o ≤ k)
    (fit : j + k + 32 * rs.length ≤ b.len) (rows : Chunks true b.ks j (OpenXor.data true s.vg) k rs) :
    ∃ t w, execBlock I (loads k rs) s = some (t,w) ∧ At b j o t ∧ Buffer.Keeps s t ∧ Same s t rs ∧
      Chunks true b.output j (OpenXor.data true t.vg) k rs := by
  induction rs generalizing k s with
  | nil => exact ⟨s, [], rfl, h, .refl _, fun _ _ => ⟨rfl,rfl⟩, trivial⟩
  | cons r rs ih =>
    rw [Chunks] at rows
    rw [List.length_cons] at fit
    obtain ⟨nr, uniq⟩ := List.nodup_cons.mp unique
    obtain ⟨u, _, e, hu, f, keep, val⟩ := one h (by omega) le r rows.1
    have same (x : XReg) (hx : x ∈ rs) : u.vg.ymm x = s.vg.ymm x := by
      have a := keep x (by simp; rintro rfl; contradiction)
      rw [State.ymm, a.1, a.2]; rfl
    obtain ⟨t, _, run, ht, g, rest, out⟩ := ih hu uniq (k := k+32) (by omega) (by omega)
      (rows.2.congr same)
    refine ⟨t, _, execBlock_append_of e run, ht, f.trans g, ?_, ?_⟩
    · intro x hx
      obtain ⟨a, c⟩ := not_or.mp (mt List.mem_cons.mpr hx)
      have p := rest _ c
      have q := keep x (by simpa using a)
      exact ⟨p.1.trans q.1, p.2.trans q.2⟩
    · rw [Chunks]
      have a := rest r nr
      have eq : t.vg.ymm r = u.vg.ymm r := by rw [State.ymm, a.1, a.2]; rfl
      exact ⟨(congrArg BitVec.toLEBytes eq).trans val, out⟩

/-- Load every input before writing the first result. Only the listed registers change. -/
theorem packed_store (h : At b j o s) (rs : List XReg) (unique : rs.Nodup)
    (fit : j + o + 32 * rs.length ≤ b.len) (rows : Chunks true b.ks j (OpenXor.data true s.vg) o rs) :
    ∃ t w, execBlock I (loads o rs ++ stores true o rs) s = some (t,w) ∧
      At b j (o+32*rs.length) t ∧ Buffer.Keeps s t ∧ Same s t rs := by
  obtain ⟨u, _, e, hu, g, same, out⟩ := read_all h rs unique le_rfl fit rows
  obtain ⟨t, _, run, ht, f, lo, hi⟩ := write (avx := true) hu rs fit out
  refine ⟨t, _, execBlock_append_of e run, ht, g.trans f, ?_⟩
  intro x hx
  rw [lo, hi]
  exact same x hx

private def packed (g : State) (r : Group) : State :=
  r.apply fun a b c d tmp =>
    let g₁ := g.setV .l256 tmp (g.xmm a) (g.xmm b)
    let g₂ := g₁.setV .l256 b (g.ymmHi a) (g.ymmHi b)
    let g₃ := g₂.setV .l256 a (g.xmm c) (g.xmm d)
    g₃.setV .l256 c (g.ymmHi c) (g.ymmHi d)

private theorem perm_eq (s : S) (r : Group) :
    execBlock I (perm r) s = some ({s with vg := packed s.vg r}, []) := by
  cases r <;> rfl

private theorem pack_frame (h : At b j o s) (r : Group) :
    let t := {s with vg := packed s.vg r}
    At b j o t ∧ Buffer.Keeps s t ∧ Other r s t := by
  have eq : novec (packed s.vg r) = novec s.vg := by
    cases r <;> simp only [packed, Group.apply, novec_setV]
  have regs : (packed s.vg r).gpr = s.vg.gpr := by have e := congrArg State.gpr eq; exact e
  have wr : (packed s.vg r).wr = s.vg.wr := by have e := congrArg State.wr eq; exact e
  have mem : (packed s.vg r).mem = s.vg.mem := by have e := congrArg State.mem eq; exact e
  dsimp only
  refine ⟨⟨by rw [regs]; exact h.src, by rw [regs]; exact h.dst, by rw [regs]; exact h.len,
    by rw [wr]; exact h.wr, by rw [mem]; exact h.done⟩,
    ⟨fun x _ => congrFun regs x, ?_, wr, ?_, rfl, rfl, ?_⟩, ?_⟩
  · have e := congrArg State.rd eq; exact e
  · have e := congrArg State.syms eq; exact e
  · have e := congrArg State.mxcsr eq; exact e
  · intro q ne hi
    cases r <;> cases q <;> cases hi <;> first | contradiction |
      simp [Interleave.Small.get, Interleave.Small.lane, packed, Group.apply, xmm_setV, ymmHi_setV256]

private theorem pack_rows (fit : j + o + 128 ≤ b.len) (len : st.length = 16)
    (ks : b.ks = ksOf st n) (idx : j + o = 64 * i)
    (rows : ∀ hi : Bool, get hi r s.vg = words (keyBlock (bump st (i + 1 + hi.toNat)))) :
    Chunks true b.ks j (OpenXor.data true (packed s.vg r)) o (regs r) := by
  have bound := b.enough
  rw [ks, length_ksOf _ len] at bound
  have lo := rows false
  have hi := rows true
  have a := OpenXor.chunk32 (i := i) (n := n) len (by omega) 0 (by decide)
  have c := OpenXor.chunk32 (i := i) (n := n) len (by omega) 1 (by decide)
  have d := OpenXor.chunk32 (i := i+1) (n := n) len (by omega) 0 (by decide)
  have e := OpenXor.chunk32 (i := i+1) (n := n) len (by omega) 1 (by decide)
  cases r <;>
    simp only [Interleave.Small.get, Bool.false_eq_true, ↓reduceIte, Interleave.Small.lane, Group.apply, words,
      Prod.mk.injEq, Bool.toNat_false, Bool.toNat_true, Nat.add_zero, regs, Chunks, OpenXor.width, OpenXor.data,
      and_true, State.ymm, packed, xmm_setV, ymmHi_setV256, reduceCtorEq] at lo hi ⊢
  all_goals
    rw [ks, lo.1, lo.2.1, lo.2.2.1, lo.2.2.2, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2,
      show j + (o+32+32+32) = 64 * (i+1) + 32 * 1 by omega,
      show j + (o+32+32) = 64 * (i+1) + 32 * 0 by omega,
      show j + (o+32) = 64 * i + 32 * 1 by omega, idx]
    exact ⟨a, c, d, e⟩

private theorem same_other (f : Same s t (regs r)) : Other r s t := by
  intro q ne hi
  have h (x : XReg) (hx : x ∉ regs r) :
      (if hi then t.vg.ymmHi else t.vg.xmm) x = (if hi then s.vg.ymmHi else s.vg.xmm) x := by
    cases hi
    · exact (f x hx).1
    · exact (f x hx).2
  cases r <;> cases q <;> first | contradiction |
    simp [Interleave.Small.get, Interleave.Small.lane, Group.apply, h, regs] at *

theorem avx_eq (h : At b j o s) (fit : j + o + 128 ≤ b.len) (len : st.length = 16)
    (ks : b.ks = ksOf st n) (idx : j + o = 64 * i)
    (rows : ∀ hi : Bool, get hi r s.vg = words (keyBlock (bump st (i + 1 + hi.toNat)))) :
    ∃ t w, execBlock I (avx r o) s = some (t, w) ∧ At b j (o+128) t ∧ Buffer.Keeps s t ∧ Other r s t := by
  have size : (regs r).length = 4 := by cases r <;> rfl
  have uniq : (regs r).Nodup := by cases r <;> decide
  obtain ⟨hp, f, other⟩ := pack_frame h r
  obtain ⟨t, _, e, ht, g, same⟩ := packed_store hp _ uniq (by rw [size]; exact fit)
    (pack_rows fit len ks idx rows)
  rw [size] at ht
  rw [avx, List.append_assoc]
  refine ⟨t, _, execBlock_append_of (perm_eq s r) e, ht, f.trans g, ?_⟩
  intro q ne high
  rw [same_other same q ne high, other q ne high]

end rind.x86_64.chacha20poly1305asm.Batch

/-- info: 'rind.x86_64.chacha20poly1305asm.Batch.avx_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Batch.avx_eq
