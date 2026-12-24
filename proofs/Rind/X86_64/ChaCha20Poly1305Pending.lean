module
public import Rind.X86_64.ChaCha20Poly1305SealLast
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad
open Rind.X86_64.ChaCha20Poly1305

/-!
# Seal's pending ciphertext

RSI has advanced past the stores while RDI is still the hash cursor.
RCX counts the gap in bytes. The loop consumes exactly this gap in
whole blocks, without disturbing the final keystream registers.
-/

namespace rind.x86_64.chacha20poly1305asm.SealHash

open OpenXor (width)

structure Pending (p : Bool) (b : Buffer) (s : S) (r0 r1 : Addr) (aad : List VG.Byte) (n j : Nat) (t : S) : Prop where
  keep : Buffer.Control s t
  src : t.vg.gpr .rsi = b.atByte n
  dst : t.vg.gpr .rdi = b.atByte j
  len : (t.vg.gpr .rbx).toNat = b.len - n
  cnt : (t.vg.gpr .rcx).toNat = n - j
  done : b.Done t.vg.mem n
  aligned : j % 16 = 0
  acc : Acc t (value b r0 r1 aad j)
  rows : Stream p b t n (.xmm0 :: rest p)

namespace Pending

def chunk (p : Bool) := if p then SealAvx2.shortHashRemainder_1 else SealSse.upTo128TailHash_1

def bump (p : Bool) : List Ins :=
  [.vg (.alu .sub .rcx (.imm 16)), if p then .vg (.alu .add .rdi (.imm 16)) else .lea .rdi (m .rdi 16)]

theorem chunk_eq (p : Bool) : chunk p = block false 0 ++ bump p := by cases p <;> rfl

def code (p : Bool) : Prog I :=
  seqs [.block SealSse.upTo128TailHash, .ite (.vg .b) (.block [])
    (.loop (seqs [.block (chunk p), .block SealSse.upTo128TailHash]) (.vg .ae))]

example : SealAvx2.shortHashRemainder = SealSse.upTo128TailHash ∧
    SealAvx2.cmpq16Rcx = SealSse.upTo128TailHash := ⟨rfl,rfl⟩

variable {p : Bool} {b : Buffer} {s t u : S} {j n k : Nat} {kp r0 r1 : Addr}
  {key aad : List VG.Byte} {regions : List Region}

private theorem bump_eq (p : Bool) (s : S) :
    ∃ t, execBlock I (bump p) s = some (t, []) ∧ Buffer.Control s t ∧
      t.vg.gpr .rsi = s.vg.gpr .rsi ∧ t.vg.gpr .rdi = s.vg.gpr .rdi + 16 ∧
      t.vg.gpr .rbx = s.vg.gpr .rbx ∧ t.vg.gpr .rcx = s.vg.gpr .rcx - 16 ∧
      t.vg.mem = s.vg.mem ∧ t.vg.xmm = s.vg.xmm ∧ t.vg.ymmHi = s.vg.ymmHi ∧
      ∀ a, Acc s a → Acc t a := by
  cases p
  all_goals
    refine ⟨?_, ?_, ?_⟩
    pick_goal 2
    · rfl
    exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => ⟨h.lt,h.mod⟩⟩

private theorem step (h : Pending p b s r0 r1 aad n j t) (frame : b.Frame t kp r0 r1 key aad regions)
    (le : n ≤ b.len) (fit : j + 16 ≤ n) :
    ∃ u w, execBlock I (chunk p) t = some (u,w) ∧ Pending p b s r0 r1 aad n (j+16) u := by
  have ea : t.vg.ea (m .rdi 0) = b.atByte j := (BitVec.add_zero _).trans h.dst
  obtain ⟨u, _, e, f, out⟩ := run mul_multiplies false 0 ea h.done fit le h.aligned frame h.acc
  obtain ⟨v, move, g, src, dst, len, cnt, mem, lo, hi, acc⟩ := bump_eq p u
  rw [chunk_eq]
  refine ⟨v, _, execBlock_append_of e move, h.keep.trans (f.toControl.trans g),
    src.trans (f.src.trans h.src), ?_, by rw [len,f.len]; exact h.len, ?_,
    by rw [mem, f.mem]; exact h.done, by have := h.aligned; omega, acc _ out, ?_⟩
  · rw [dst, f.dst, next, h.dst, Buffer.atByte, Buffer.atByte, BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl
  · rw [cnt, f.cnt, BitVec.toNat_sub_of_le (by change 16 ≤ (t.vg.gpr .rcx).toNat; rw [h.cnt]; omega),
      h.cnt]
    change n - j - 16 = n - (j+16)
    omega
  · apply h.rows.congr
    intro r _
    cases p
    · exact congrFun (lo.trans f.xmm) _
    · change v.vg.ymm r = t.vg.ymm r
      rw [State.ymm, lo, hi, f.xmm, f.hi]; rfl

private def test (t : S) :=
  let x := t.vg.gpr .rcx
  { t with vg := arithFlags t.vg (x - 16) (x.toNat < 16) (subOverflow x 16 (x - 16)) }

private theorem compare (h : Pending p b s r0 r1 aad n j t) :
    execBlock I SealSse.upTo128TailHash t = some (test t, []) ∧
    Pending p b s r0 r1 aad n j (test t) ∧
    I.eval (.vg .b) (test t) = some (decide (n < j+16)) ∧
    I.eval (.vg .ae) (test t) = some (decide (j+16 ≤ n)) := by
  have c : (test t).vg.cf = some (decide (n < j+16)) := by
    change some (decide ((t.vg.gpr .rcx).toNat < 16)) = _
    rw [h.cnt]; simp [show n - j < 16 ↔ n < j + 16 by omega]
  refine ⟨rfl, ⟨h.keep.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, h.src,h.dst,h.len,h.cnt,h.done,h.aligned,
    ⟨h.acc.lt,h.acc.mod⟩, ?_⟩, c, ?_⟩
  · apply h.rows.congr
    intro r _
    cases p <;> rfl
  · rw [eval_ae, c]; simp

theorem catch_up (h : Pending p b s r0 r1 aad n j t) (frame : b.Frame s kp r0 r1 key aad regions)
    (done : b.Done s.vg.mem k) (le : n ≤ b.len) (gap : j ≤ n) (aligned : n % 16 = 0) :
    ∃ u w, Exec I (code p) t w u ∧ Inv p b s r0 r1 aad n u := by
  let m := (n-j)/16
  have count : j + 16 * m = n := by have := h.aligned; unfold m; omega
  have close {v : S} (a : Pending p b s r0 r1 aad n n v) : Inv p b s r0 r1 aad n v :=
    ⟨a.keep, ⟨a.src,a.dst,a.len,a.done⟩, aligned, a.acc, a.rows⟩
  obtain ⟨e, init, flag, _⟩ := compare h
  by_cases z : m = 0
  · rw [decide_eq_true (by omega)] at flag
    rw [show j = n by omega] at init
    exact ⟨_, _, Exec.seq (Exec.block e) (Exec.iteT flag (Exec.block rfl)), close init⟩
  rw [decide_eq_false (by omega)] at flag
  let inv := fun i v => Pending p b s r0 r1 aad n (j+16*i) v
  have one : ∀ i v, inv i v → i < m →
      ∃ u w, Exec I (seqs [.block (chunk p), .block SealSse.upTo128TailHash]) v w u ∧
        I.eval (.vg .ae) u = some (decide (i+1 < m)) ∧ inv (i+1) u := by
    intro i v a lt
    obtain ⟨_, _, run, next⟩ := step a (frame.after done a.done a.keep) le (by omega)
    obtain ⟨cmp, out, _, back⟩ := compare next
    refine ⟨_, _, Exec.seq (Exec.block run) (Exec.block cmp), back.trans ?_, ?_⟩
    · simp only [show j+16*i+16+16 ≤ n ↔ i+1 < m by omega]
    · unfold inv; rw [Nat.mul_succ, ← Nat.add_assoc]; exact out
  obtain ⟨u, _, run, out⟩ := Interleave.loop_exists inv m one (m-1) 0 _ (by omega) init
  unfold inv at out
  rw [count] at out
  exact ⟨u, _, Exec.seq (Exec.block e) (Exec.iteF flag run), close out⟩

/-- Seal from the pending output through the final byte loop and register restores. -/
theorem finish (h : Pending p b s r0 r1 aad n j t) (frame : b.Frame s kp r0 r1 key aad regions)
    (done : b.Done s.vg.mem k) (le : n ≤ b.len) (gap : j ≤ n) (aligned : n % 16 = 0)
    (mask : 0 < b.len % 16 → Mask b s) :
    ∃ u w, Exec I (.seq (code p) (.seq (xorCode p) (Finish.code true p))) t w u ∧
      b.Returned true s u key aad regions := by
  obtain ⟨v, _, e, inv⟩ := catch_up h frame done le gap aligned
  obtain ⟨u, _, run, out⟩ := through_return inv frame done le mask
  exact ⟨u, _, Exec.seq e run, out⟩

end Pending

end rind.x86_64.chacha20poly1305asm.SealHash

/-- info: 'rind.x86_64.chacha20poly1305asm.SealHash.Pending.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.SealHash.Pending.finish
