module
public import Rind.X86_64.ChaCha20Poly1305Buffer
public import Rind.X86_64.ChaCha20Poly1305AvxLoops
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad
open rind.chacha20poly1305mem
open Rind.X86_64.ChaCha20Poly1305

/-!
# The last four vectors of open

SSE4.1 consumes 16 bytes and AVX2 consumes 32. Both compare before
entering and after each store. Neither changes the hash accumulator.
Only rows that still overlap the message need to hold keystream.
-/

namespace rind.x86_64.chacha20poly1305asm.OpenXor

def width (avx : Bool) := if avx then 32 else 16

def data (avx : Bool) (g : State) (r : XReg) : BitVec (8 * width avx) :=
  match avx with
  | true => g.ymm r
  | false => g.xmm r

def reg : Nat → XReg
  | 0 => .xmm0
  | 1 => .xmm4
  | 2 => .xmm8
  | _ => .xmm12

def check (avx : Bool) := if avx then OpenAvx2.tail128Xor else OpenSse.tail64DecLoop
def body (avx : Bool) := if avx then OpenAvx2.tail128Xor_1 else OpenSse.tail64DecLoop_1

def vectorLoop (avx : Bool) (ops : List Ins) : Prog I :=
  seqs [.block (check avx), .ite (.vg .b) (.block [])
    (.loop (seqs [.block ops, .block (check avx)]) (.vg .ae))]

def code (avx : Bool) := vectorLoop avx (body avx)

structure Step (avx : Bool) (s t : S) : Prop extends Buffer.Keeps s t where
  len : t.vg.gpr .rbx = s.vg.gpr .rbx - BitVec.ofNat 64 (width avx)
  src : t.vg.gpr .rsi = s.vg.gpr .rsi + BitVec.ofNat 64 (width avx)
  dst : t.vg.gpr .rdi = s.vg.gpr .rdi + BitVec.ofNat 64 (width avx)
  shift : ∀ k < 3, data avx t.vg (reg k) = data avx s.vg (reg (k + 1))
  mem : t.vg.mem = s.vg.mem.writeW (s.vg.gpr .rdi)
    (data avx s.vg .xmm0 ^^^ s.vg.mem.readW (s.vg.gpr .rsi) (8 * width avx))

private theorem step (avx : Bool) (s : S)
    (hr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rsi) (width avx))
    (hw : InRegions s.vg.wr (s.vg.gpr .rdi) (width avx)) :
    ∃ t w, execBlock I (body avx) s = some (t, w) ∧ Step avx s t := by
  cases avx
  · let len := s.vg.gpr .rbx
    let a : S := {s with vg := (arithFlags s.vg (len - 16) (decide (len < 16))
      (subOverflow len 16 (len - 16))).setReg .rbx (len - 16)}
    have ha : execBlock I [.vg (.alu .sub .rbx (.imm 16))] s = some (a, []) := rfl
    have hs : a.vg.ea (m .rsi 0) = s.vg.gpr .rsi := BitVec.add_zero _
    have hd : a.vg.ea (m .rdi 0) = s.vg.gpr .rdi := BitVec.add_zero _
    have hx := xorSse_store a .xmm0 .xmm3 (by decide) (m .rsi 0) (m .rdi 0) (hs ▸ hr) (hd ▸ hw)
    dsimp only at hx
    rw [hs, hd] at hx
    have split : body false = [.vg (.alu .sub .rbx (.imm 16))] ++
        [.vg (.movdquLoad .xmm3 (m .rsi 0)), x (.bin .pxor .xmm0 .xmm3), .vg (.movdquStore (m .rdi 0) .xmm0)] ++
        [.lea .rsi (m .rsi 16), .lea .rdi (m .rdi 16), x (.bin .movdqa .xmm0 .xmm4),
          x (.bin .movdqa .xmm4 .xmm8), x (.bin .movdqa .xmm8 .xmm12)] := rfl
    refine ⟨?_, ?_, ?run, ?_⟩
    case run =>
      rw [split, execBlock_append, execBlock_append, ha]
      simp only [Option.bind_some, hx.1, Option.map_some, List.nil_append]
      rfl
    refine ⟨⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, ?_, rfl⟩
    · intro r h
      simp only [List.mem_cons, not_or] at h
      change (if r = .rdi then _ else if r = .rsi then _ else if r = .rbx then _ else s.vg.gpr r) = _
      simp [h.1, h.2.1, h.2.2.1]
    · intro j hj; interval_cases j <;> rfl
  · obtain ⟨t, e, l, p, q, a, b, c, m, _, keep⟩ := openAvx2_tail128_xor s hr hw
    refine ⟨t, _, e, keep, l, p, q, ?_, m⟩
    intro j hj
    interval_cases j
    · exact a
    · exact b
    · exact c

/-- The next four register positions, where the message still needs them. -/
def Rows (avx : Bool) (b : Buffer) (j : Nat) (g : State) : Prop :=
  ∀ k < 4, j + width avx * k < b.len →
    (data avx g (reg k)).toLEBytes = (b.ks.drop (j + width avx * k)).take (width avx)

structure Inv (avx : Bool) (b : Buffer) (s : S) (j : Nat) (t : S) : Prop where
  keep : Buffer.Keeps s t
  cursor : b.Cursor j t
  rows : Rows avx b j t.vg
  left : b.len ≤ j + width avx * 4

variable {avx : Bool} {b : Buffer} {s t : S} {j : Nat}

private theorem advance (h : Inv avx b s j t) (writable : InRegions s.vg.wr b.ptr b.len)
    (fit : j + width avx ≤ b.len) :
    ∃ u w, execBlock I (body avx) t = some (u, w) ∧ Inv avx b s (j + width avx) u := by
  have hw : InRegions t.vg.wr (b.atByte j) (width avx) := by
    rw [h.keep.wr]
    exact Buffer.access writable fit
  obtain ⟨u, w, e, stat⟩ := step avx t (by rw [h.cursor.src]; exact inRegions_rw hw) (by rw [h.cursor.dst]; exact hw)
  have pos : 0 < width avx := by cases avx <;> decide
  have row := h.rows 0 (by decide) (by omega)
  simp only [Nat.mul_zero, Nat.add_zero] at row
  refine ⟨u, w, e, h.keep.trans stat.toKeeps, h.cursor.next fit stat.src stat.dst stat.len _ row stat.mem, ?_,
    by have z := h.left; omega⟩
  intro k hk lt
  have lt3 : k < 3 := by
    by_contra bad
    have eq : k = 3 := by omega
    rw [eq] at lt
    have z := h.left
    omega
  rw [stat.shift k lt3, show j + width avx + width avx * k = j + width avx * (k + 1) by ring]
  apply h.rows _ (by omega)
  rw [Nat.mul_succ]; omega

def test (avx : Bool) (t : S) : S :=
  let x := t.vg.gpr .rbx
  let y := BitVec.ofNat 64 (width avx)
  { t with vg := arithFlags t.vg (x - y) (x.toNat < y.toNat) (subOverflow x y (x - y)) }

theorem compare (len : (t.vg.gpr .rbx).toNat = b.len - j) (avx : Bool) :
    execBlock I (check avx) t = some (test avx t, []) ∧
    I.eval (.vg .b) (test avx t) = some (decide (b.len < j + width avx)) ∧
    I.eval (.vg .ae) (test avx t) = some (decide (j + width avx ≤ b.len)) := by
  have pos : 0 < width avx := by cases avx <;> decide
  have val : (BitVec.ofNat 64 (width avx)).toNat = width avx := by cases avx <;> rfl
  have c : (test avx t).vg.cf = some (decide (b.len < j + width avx)) := by
    change some (decide ((t.vg.gpr .rbx).toNat < (BitVec.ofNat 64 (width avx)).toNat)) = _
    simp only [val, len, show b.len - j < width avx ↔ b.len < j + width avx by omega]
  refine ⟨by cases avx <;> rfl, c, ?_⟩
  rw [eval_ae, c]
  simp

/-- Both directions test the remaining length before each vector, including the first. -/
theorem vectors (avx : Bool) (ops : List Ins) (P : Nat → S → Prop)
    (len : ∀ k u, P k u → (u.vg.gpr .rbx).toNat = b.len - k)
    (tested : ∀ k u, P k u → P k (test avx u))
    (step : ∀ k u, P k u → k + width avx ≤ b.len →
      ∃ v w, execBlock I ops u = some (v,w) ∧ P (k + width avx) v)
    (h : P j t) (hj : j ≤ b.len) :
    ∃ u w k, Exec I (vectorLoop avx ops) t w u ∧ P k u ∧ j ≤ k ∧ k ≤ b.len ∧
      b.len < k + width avx ∧ (k - j) % width avx = 0 := by
  let n := (b.len - j) / width avx
  obtain ⟨e, skip, _⟩ := compare (len _ _ h) avx
  have ht := tested _ _ h
  have pos : 0 < width avx := by cases avx <;> decide
  by_cases short : b.len < j + width avx
  · rw [decide_eq_true short] at skip
    exact ⟨_, _, j, Exec.seq (Exec.block e) (Exec.iteT skip (Exec.block rfl)), ht, le_rfl, hj, short, by simp⟩
  rw [decide_eq_false short] at skip
  have hn : 0 < n := by unfold n; cases avx <;> simp [width] at * <;> omega
  let inv := fun i v => P (j + width avx * i) v
  have init : inv 0 (test avx t) := by simpa [inv] using ht
  have one : ∀ i v, inv i v → i < n → ∃ u w, Exec I (seqs [.block ops, .block (check avx)]) v w u ∧
      I.eval (.vg .ae) u = some (decide (i + 1 < n)) ∧ inv (i + 1) u := by
    intro i v hv lt
    have fit : j + width avx * i + width avx ≤ b.len := by
      unfold n at lt; cases avx <;> simp [width] at lt ⊢ <;> omega
    obtain ⟨z, _, ez, hz⟩ := step _ _ hv fit
    obtain ⟨cmp, _, flag⟩ := compare (len _ _ hz) avx
    have out := tested _ _ hz
    refine ⟨_, _, Exec.seq (Exec.block ez) (Exec.block cmp), ?_, ?_⟩
    · refine flag.trans ?_
      simp only [show j + width avx * i + width avx + width avx ≤ b.len ↔ i + 1 < n by
        unfold n; cases avx <;> simp [width] <;> omega]
    · unfold inv; rw [Nat.mul_succ, ← Nat.add_assoc]; exact out
  obtain ⟨u, _, eu, out⟩ := Interleave.loop_exists inv n one (n - 1) 0 _ (by omega) init
  refine ⟨u, _, j + width avx * n, Exec.seq (Exec.block e) (Exec.iteF skip eu), out, by omega, ?_, ?_, ?_⟩
  · unfold n; cases avx <;> simp [width] <;> omega
  · unfold n; cases avx <;> simp [width] <;> omega
  · simp

/-- The pre-test and back edge consume all whole vectors. -/
theorem loop (h : Inv avx b s j t) (writable : InRegions s.vg.wr b.ptr b.len) (hj : j ≤ b.len) :
    ∃ u w k, Exec I (code avx) t w u ∧ Inv avx b s k u ∧ j ≤ k ∧ k ≤ b.len ∧
      b.len < k + width avx ∧ (k - j) % width avx = 0 := by
  apply vectors avx (body avx) (Inv avx b s) (fun _ _ v => v.cursor.len) _ (fun _ _ v => advance v writable) h hj
  intro k u v
  exact ⟨v.keep.trans ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨v.cursor.src, v.cursor.dst, v.cursor.len, v.cursor.done⟩, v.rows, v.left⟩

end rind.x86_64.chacha20poly1305asm.OpenXor

/-- info: 'rind.x86_64.chacha20poly1305asm.OpenXor.loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.OpenXor.loop
