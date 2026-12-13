module
public import Rind.X86_64.ChaCha20Poly1305TailCount
public import Rind.X86_64.ChaCha20Poly1305TailFeed
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec
open rind.spec.chacha20stream (keyBlock)
open Rind.X86_64.ChaCha20Poly1305 (seqs)

/-!
# From the saved rows to keystream and accumulator

Open sets up its hash count from the input byte length. Seal enters with
a count of extra blocks in the previous output. The rounds do not spill,
so all the feed-forward loads still read the saved initial rows.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave.Small

open WideFeed (Block)

variable {d : Width} {s t u : S} {st : Block} {src r0 r1 : Addr} {i a n : Nat}

/-- The vector setup leaves both register rows and their copies in the frame. -/
structure Input (d : Width) (s : S) (st : Block) (i : Nat) : Prop where
  len : st.length = 16
  rows : Blocks d s.vg st i id
  slots : Slots d s.vg st i

/-- Vector and scalar writes that leave memory and RBP intact preserve the saved rows. -/
theorem slots_at (saved : Slots d s.vg st i) (bp : t.vg.gpr .rbp = s.vg.gpr .rbp)
    (eq : novec t.vg = novec (mix t s).vg) : Slots d t.vg st i := by
  intro r live
  have h := saved r live
  have sp : ∀ o, spillAt t.vg o = spillAt s.vg o := by intro o; simp [spillAt, bp]
  have sym : t.vg.syms = s.vg.syms := by
    have e := congrArg State.syms eq; exact e
  have l₁ : t.vg.load128 = s.vg.load128 := by
    have e := congrArg State.load128 eq; exact e
  have l₂ : t.vg.load256 = s.vg.load256 := by
    have e := congrArg State.load256 eq; exact e
  split at h <;> rename_i p
  · rw [ite_eq_left p]; simp only [l₂, sym, sp]; exact h
  · rw [ite_eq_right p]
    constructor <;> simp only [l₁, sym, sp]
    exact h.sigma
    exact h.aligned
    exact h.key0
    exact h.key1
    exact h.ctr
    exact h.align

/-- Changing just general registers and flags leaves the vector and hash inputs intact. -/
private theorem prepare (k : Setup d s src r0 r1 n) (iv : Input d s st i) (acc : Acc s a)
    (state : t = mix t s) (keep : ∀ r ∉ [Reg.rcx, .r8, .rsi, .rbx], t.vg.gpr r = s.vg.gpr r) :
    Setup d t src r0 r1 n ∧ Input d t st i ∧ Acc t a := by
  have bp := keep .rbp (by decide)
  have rd : t.vg.rd = s.vg.rd := by rw [state]; rfl
  have wr : t.vg.wr = s.vg.wr := by rw [state]; rfl
  have mem : t.vg.mem = s.vg.mem := by rw [state]; rfl
  refine ⟨⟨⟨rfl, ?_, ?_, ?_, ?_⟩, k.hr0, k.hr1, ?_, ?_⟩, ⟨iv.len, ?_, ?_⟩, ?_⟩
  · rw [bp, rd, wr]; exact k.key.rd0
  · rw [bp, rd, wr]; exact k.key.rd1
  · rw [bp, mem]; exact k.key.m0
  · rw [bp, mem]; exact k.key.m1
  · rw [state]
    cases d <;> first | exact ⟨k.mask.1, k.mask.2, k.mask.3, k.mask.4⟩ | exact ⟨k.mask.1, k.mask.2⟩
  · rw [rd, wr]; exact k.read
  · rw [state]; exact iv.rows
  · exact slots_at iv.slots bp (by rw [state]; rfl)
  · constructor <;> rw [keep .r10 (by decide), keep .r11 (by decide), keep .r12 (by decide)]
    · exact acc.lt
    · exact acc.mod

/-- Memory, regions, static addresses and the caller's stack limit are unchanged. -/
structure Preserved (s t : S) : Prop where
  data : novec t.vg = novec (mix t s).vg
  lo : t.lo = s.lo
  k : t.k = s.k

private theorem run_feed {v : S} (iv : Input d s st i) (state : t = mix t v)
    (nv : novec v.vg = novec s.vg) (lo : v.lo = s.lo) (k : v.k = s.k)
    (bp : t.vg.gpr .rbp = s.vg.gpr .rbp) (rows : Blocks d t.vg st i (chacha20.innerBlock^[10])) :
    ∃ u w, execBlock I (feedCode d) t = some (u, w) ∧ Blocks d u.vg st i keyBlock ∧
      Preserved s u ∧ u.vg.gpr = t.vg.gpr := by
  have eq : novec t.vg = novec (mix t s).vg := by
    rw [state]
    have a := congrArg (fun g => novec (mix t {s with vg := g}).vg) nv
    exact a
  have saved := slots_at iv.slots bp eq
  obtain ⟨u, w, e, out, f, l, ku⟩ := feed iv.len saved rows
  refine ⟨u, w, e, out, ⟨f.trans (eq.trans ?_), l.trans ?_, ku.trans ?_⟩, ?_⟩
  · have a := congrArg (fun g => novec (mix {t with vg := g} s).vg) f.symm
    exact a
  · rw [state]; exact lo
  · rw [state]; exact k
  · have a := congrArg State.gpr f
    exact a

/-- The register-only seal tail hashes the previous output before overwriting it. -/
theorem Seal.through_feed {b : Nat} (iv : Input d s st i)
    (k : Setup d s (s.vg.gpr .rdi) r0 r1 (rate d * 10 + b)) (acc : Acc s a)
    (hb : 1 ≤ b ∧ b ≤ 10) (cnt : s.vg.gpr .rcx = BitVec.ofNat 64 b)
    (r8 : s.vg.gpr .r8 = BitVec.ofNat 64 (10 - b)) :
    let n := rate d * 10 + b
    ∃ u w, Exec I (.seq (.loop (schedule d s r0 r1 a).outer .ge) (.block (feedCode d))) s w u ∧
      Blocks d u.vg st i keyBlock ∧ Preserved s u ∧
      (∀ r ∉ Reg.rcx :: .r8 :: .rdi :: hashClobbers, u.vg.gpr r = s.vg.gpr r) ∧
      u.vg.gpr .rdi = s.vg.gpr .rdi + BitVec.ofNat 64 (16 * n) ∧ Acc u (hashed s (s.vg.gpr .rdi) r0 r1 a n) := by
  intro n
  obtain ⟨t, _, e, h, _⟩ := correct k hb acc cnt r8
  obtain ⟨u, _, eu, out, frame, gpr⟩ := run_feed iv h.state (vec_novec d s 10) rfl rfl
    (h.keep _ (by decide)) (rows iv.len iv.rows h.state)
  refine ⟨u, _, Exec.seq e (Exec.block eu), out, frame, ?_, ?_, ?_⟩
  · rw [gpr]; exact h.keep
  · rw [gpr]; exact h.ptr
  · constructor <;> rw [gpr]
    · exact h.acc.lt
    · exact h.acc.mod

/-- Open has restored the input pointer and length and hashed every whole input block. -/
structure Opened (d : Width) (s u : S) (st : Block) (i : Nat) (r0 r1 : Addr) (a : Nat) : Prop where
  blocks : Blocks d u.vg st i keyBlock
  frame : Preserved s u
  keep : ∀ r ∉ Reg.rcx :: .r8 :: hashClobbers, u.vg.gpr r = s.vg.gpr r
  acc : Acc u (hashed s (s.vg.gpr .rsi) r0 r1 a ((s.vg.gpr .rbx).toNat / 16))

private theorem opened {v : S} (state : t = mix t s) (out : Blocks d u.vg st i keyBlock)
    (frame : Preserved t u) (gpr : u.vg.gpr = v.vg.gpr)
    (keep : ∀ r ∉ Reg.rcx :: .r8 :: hashClobbers, v.vg.gpr r = s.vg.gpr r)
    (ac : Acc v (hashed t (s.vg.gpr .rsi) r0 r1 a ((s.vg.gpr .rbx).toNat / 16))) :
    Opened d s u st i r0 r1 a := by
  refine ⟨out, ⟨frame.data.trans ?_, frame.lo.trans ?_, frame.k.trans ?_⟩, ?_, ?_⟩
  · rw [state]; rfl
  · rw [state]; rfl
  · rw [state]; rfl
  · rw [gpr]; exact keep
  · have mem : t.vg.mem = s.vg.mem := by rw [state]; rfl
    unfold hashed at ac
    rw [mem] at ac
    constructor <;> rw [gpr]
    · exact ac.lt
    · exact ac.mod

namespace Cursor

theorem through_feed {d : Tail} (iv : Input (width d) s st i)
    (k : Setup (width d) s (s.vg.gpr .rsi) r0 r1 ((s.vg.gpr .rbx).toNat / 16)) (acc : Acc s a)
    (lo : lower d < (s.vg.gpr .rbx).toNat) (hi : (s.vg.gpr .rbx).toNat ≤ lower d + 128) :
    ∃ u w, Exec I (seqs [.block (prepare d ++ adjust d),
      seqs [.loop (body d) (.vg .ne), .block (reset d), remaining], .block (feedCode (width d))]) s w u ∧
      Opened (width d) s u st i r0 r1 a := by
  obtain ⟨t, b, e, h, cnt, hb, enough⟩ := ready s d lo hi
  obtain ⟨kt, it, at'⟩ := Small.prepare k iv acc h.state h.keep
  rw [← h.src, ← h.len] at kt
  have bound : (t.vg.gpr .rsi).toNat ≤ 384 := by rw [h.len]; cases d <;> simp [lower] at hi <;> omega
  obtain ⟨v, _, ev, hv⟩ := correct kt bound hb enough cnt h.zero at'
  obtain ⟨u, _, eu, out, frame, gpr⟩ := run_feed it hv.state (vec_novec d t 10) rfl rfl
    (hv.keep _ (by decide)) (rows it.len it.rows hv.state)
  refine ⟨u, _, Exec.seq (Exec.block e) (Exec.seq ev (Exec.block eu)), opened h.state out frame gpr ?_ ?_⟩
  · intro r hr
    by_cases x : r = .rsi
    · subst r; exact hv.src.trans h.src
    by_cases y : r = .rbx
    · subst r; exact hv.len.trans h.len
    simp only [List.mem_cons, not_or] at hr
    exact (hv.keep r (by simp [hr.1, hr.2.1, x, y, hr.2.2])).trans (h.keep r (by simp [hr.1, hr.2.1, x, y]))
  · rw [← h.src, ← h.len]; exact hv.acc

end Cursor

namespace Indexed

def upper : Tail → Nat
  | .s64 => 64
  | .s128 | .a128 => 128
  | .s192 => 192

def hashLoop (d : Tail) : Prog I :=
  let p : Prog I := .loop (body d) (.vg .ne)
  match d with
  | .s192 => .seq p lastTwo
  | _ => p

private theorem run {d : Tail} (k : Setup (width d) t (t.vg.gpr .rsi) r0 r1 ((t.vg.gpr .rbx).toNat / 16))
    (hi : (t.vg.gpr .rbx).toNat ≤ upper d) (acc : Acc t a) (zero : t.vg.gpr .r8 = 0)
    (cnt : t.vg.gpr .rcx = count d (limit d (t.vg.gpr .rbx).toNat) ((t.vg.gpr .rbx).toNat % 16) 0) :
    let n := (t.vg.gpr .rbx).toNat
    ∃ v w rest, Exec I (hashLoop d) t w v ∧ Inv d t r0 r1 a (limit d n) rest 10 (n / 16) v := by
  intro n
  cases d <;> simp only [upper] at hi
  case s192 =>
    obtain ⟨v, w, e, h⟩ := correct192 k hi acc zero cnt
    exact ⟨v, w, 0, e, h⟩
  all_goals
    obtain ⟨v, w, e, h⟩ := correct (rest := n % 16) (d := _) k (by omega) (by omega) acc zero cnt
    exact ⟨v, w, _, e, h⟩

theorem through_feed {d : Tail} (iv : Input (width d) s st i)
    (k : Setup (width d) s (s.vg.gpr .rsi) r0 r1 ((s.vg.gpr .rbx).toNat / 16)) (acc : Acc s a)
    (hi : (s.vg.gpr .rbx).toNat ≤ upper d) :
    ∃ u w, Exec I (seqs [.block (prepare d), hashLoop d, .block (feedCode (width d))]) s w u ∧
      Opened (width d) s u st i r0 r1 a := by
  have le : upper d ≤ 192 := by cases d <;> decide
  obtain ⟨t, e, state, keep, zero, cnt⟩ := prepare_ok s d (hi.trans le)
  obtain ⟨kt, it, at'⟩ := Small.prepare k iv acc state
    (fun r h => keep r (by simp only [List.mem_cons, not_or] at h; simp [h.1, h.2.1]))
  have src := keep .rsi (by decide)
  have len := keep .rbx (by decide)
  rw [← src, ← len] at kt
  rw [← len] at hi cnt
  obtain ⟨v, _, _, ev, hv⟩ := run (d := d) kt hi at' zero cnt
  obtain ⟨u, _, eu, out, frame, gpr⟩ := run_feed it hv.state (vec_novec (width d) t 10) rfl rfl
    (hv.keep _ (by decide)) (rows it.len it.rows hv.state)
  refine ⟨u, _, Exec.seq (Exec.block e) (Exec.seq ev (Exec.block eu)), opened state out frame gpr ?_ ?_⟩
  · intro r hr
    refine (hv.keep r hr).trans (keep r ?_)
    simp only [List.mem_cons, not_or] at hr
    simp [hr.1, hr.2.1]
  · rw [← src, ← len]; exact hv.acc

end Indexed

end rind.x86_64.chacha20poly1305asm.Interleave.Small

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal.through_feed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr12_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr4_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr8_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb16._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb8._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pxor_W._native.bv_decide.ax_1_43,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12a._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12b._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7a._native.bv_decide.ax_1_45] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal.through_feed

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.Small.Cursor.through_feed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr12_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr4_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr8_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb16._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb8._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pxor_W._native.bv_decide.ax_1_43,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12b._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7a._native.bv_decide.ax_1_45] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.Small.Cursor.through_feed

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.Small.Indexed.through_feed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr12_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr4_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr8_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb16._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb8._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pxor_W._native.bv_decide.ax_1_43,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12a._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12b._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7a._native.bv_decide.ax_1_45] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.Small.Indexed.through_feed
