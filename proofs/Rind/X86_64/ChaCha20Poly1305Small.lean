module
public import Rind.X86_64.ChaCha20Poly1305SealTail
public import Rind.X86_64.ChaCha20Poly1305TailRounds
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec.poly1305
open Rind.X86_64.ChaCha20Poly1305
open Rind.X86_64.PolyHashAd (addAt mul)

/-!
# Register-only tails

One to three groups leave room for the scratch register, so memory stays
unchanged throughout the ten double rounds. Each seal tail consumes the
same pending ciphertext as the widest tail on its backend.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave.Small

inductive Width | s64 | s128 | s192 | a128 | a256 | a384

def masks (d : Width) (g : State) : Prop :=
  match d with
  | .s64 | .s128 | .s192 => Masks g
  | _ => MasksY g

def groups : Width → List Group
  | .s64 | .a128 => [.first]
  | .s128 | .a256 => [.first, .second]
  | .s192 | .a384 => [.first, .second, .third]

def round (d : Width) (g : State) : State :=
  match d with
  | .s64 | .s128 | .s192 => sweep (halfOut diagV) (groups d) (sweep (halfOut colV) (groups d) g)
  | _ => sweep (halfOutY diagV) (groups d) (sweep (halfOutY colV) (groups d) g)

/-- The vector part of the state after j double rounds. -/
def vec (d : Width) (s : S) (j : Nat) : S := { s with vg := (round d)^[j] s.vg }

theorem vec_novec (d : Width) (s : S) (j : Nat) : novec (vec d s j).vg = novec s.vg := by
  have once (g : State) : novec (round d g) = novec g := by
    cases d <;> simp only [round, groups, sweep, List.foldl_cons, List.foldl_nil, Group.apply,
      novec_halfOut, novec_halfOutY]
  induction j with
  | zero => rfl
  | succ j ih =>
    unfold vec
    rw [Function.iterate_succ_apply', once]
    exact ih

theorem advance (d : Width) (s t u : S) (j : Nat) (h : t = mix t (vec d s j)) :
    mix u { t with vg := round d t.vg } = mix u (vec d s (j + 1)) := by
  rw [h]
  unfold vec
  rw [Function.iterate_succ_apply']
  cases d <;> rfl

/-- Hash from the original input, using only the reads the loop performs. -/
structure Setup (d : Width) (s : S) (src r0 r1 : Addr) (total : Nat) : Prop where
  key : Key s (s.vg.gpr .rbp) r0 r1
  hr0 : r0.toNat < 2 ^ 60
  hr1 : r1.toNat < 2 ^ 60
  mask : masks d s.vg
  read : ∀ i < total, InRegions (s.vg.rd ++ s.vg.wr) (src + BitVec.ofNat 64 (16 * i)) 16

variable {d : Width} {s t : S} {src r0 r1 : Addr} {a j n total : Nat}

theorem mask_at (h : t = mix t (vec d s j)) (m : masks d s.vg) : masks d t.vg := by
  rw [h]
  have transport (v : S) : masks d (novec v.vg) → masks d (mix t v).vg := by
    cases d <;> intro m
    all_goals first | exact ⟨m.1, m.2, m.3, m.4⟩ | exact ⟨m.1, m.2⟩
  apply transport
  rw [vec_novec]
  cases d <;> first | exact ⟨m.1, m.2, m.3, m.4⟩ | exact ⟨m.1, m.2⟩

/-- A register-only round leaves the ciphertext and Poly1305 key intact. -/
theorem hash {v : S} (eq : novec v.vg = novec s.vg) (k : Setup d s src r0 r1 total) (h : t = mix t v)
    (bp : t.vg.gpr .rbp = s.vg.gpr .rbp) (ac : Acc t (hashed s src r0 r1 a n)) (lt : n < total)
    {code : List Ins} {trace : Addr → List Leak} (M : Multiplies code trace)
    (o : MemOp) (hb : o.base ≠ .r10) (hi : o.index ≠ some .r10)
    (addr : t.vg.ea o = src + BitVec.ofNat 64 (16 * n))
    (split : Split .regs (addAt o ++ code) (addAt o ++ code) []) :
    ∃ u w, execBlock I (addAt o ++ code) t = some (u, w) ∧
      Acc u (hashed s src r0 r1 a (n + 1)) ∧ Frame t u hashClobbers ∧ u = mix u v := by
  have mem : t.vg.mem = s.vg.mem := by
    rw [h]
    change (novec v.vg).mem = (novec s.vg).mem
    rw [eq]
  have rd : t.vg.rd = s.vg.rd := by
    rw [h]
    change (novec v.vg).rd = (novec s.vg).rd
    rw [eq]
  have wr : t.vg.wr = s.vg.wr := by
    rw [h]
    change (novec v.vg).wr = (novec s.vg).wr
    rw [eq]
  have key : Key t (s.vg.gpr .rbp) r0 r1 := by
    refine ⟨bp, ?_, ?_, ?_, ?_⟩
    · rw [rd, wr]; exact k.key.rd0
    · rw [rd, wr]; exact k.key.rd1
    · rw [mem]; exact k.key.m0
    · rw [mem]; exact k.key.m1
  have input := k.read n lt
  obtain ⟨_, e, av, _, f⟩ := hash_ok M t o hb hi
    (by rw [addr, rd, wr]; simpa using InRegions.sub input 0 8 (by decide))
    (by rw [addr, rd, wr]; exact InRegions.sub input 8 8 (by decide)) _ _ _ key k.hr0 k.hr1 _ ac
  rw [addr, mem] at av
  rw [hashed_succ]
  obtain ⟨_, run⟩ := split.exec e (show execBlock I [] t = some (t, []) from rfl) (fun _ _ => trivial)
  refine ⟨_, _, run, ⟨av.lt, av.mod.trans (Nat.mod_modEq _ _).symm⟩, ⟨f.gpr, rfl, rfl, rfl, rfl⟩, ?_⟩
  rw [h]
  rfl

namespace Seal

def rate : Width → Nat
  | .s64 | .s128 | .s192 => 1
  | _ => 2

def op : Width → List Ins
  | .a128 => polyMulx
  | _ => mul

def extra : Width → List Ins
  | .s64 => SealSse.tail64RoundsAndX2hash
  | .s128 => SealSse.tail128RoundsAndX2hash
  | .s192 => SealSse.tail192RoundsAndX2hash
  | .a128 => SealAvx2.tail128RoundsAnd3xhash
  | .a256 => SealAvx2.tail256RoundsAnd3xhash
  | .a384 => SealAvx2.tail384RoundsAnd3xhash

def fused : Width → List Ins
  | .s64 => SealSse.tail64RoundsAndX1hash
  | .s128 => SealSse.tail128RoundsAndX1hash
  | .s192 => SealSse.tail192RoundsAndX1hash
  | .a128 => SealAvx2.tail128RoundsAnd2xhash
  | .a256 => SealAvx2.tail256RoundsAnd2xhash
  | .a384 => SealAvx2.tail384RoundsAnd2xhash

structure Inv (d : Width) (s : S) (r0 r1 : Addr) (a j n : Nat) (t : S) : Prop where
  state : t = mix t (vec d s j)
  keep : ∀ r ∉ Reg.rcx :: .r8 :: .rdi :: hashClobbers, t.vg.gpr r = s.vg.gpr r
  ptr : t.vg.gpr .rdi = s.vg.gpr .rdi + BitVec.ofNat 64 (16 * n)
  acc : Acc t (hashed s (s.vg.gpr .rdi) r0 r1 a n)

def schedule (d : Width) (s : S) (r0 r1 : Addr) (a : Nat) : SealLoop :=
  ⟨extra d, fused d, rate d, Inv d s r0 r1 a⟩

/-- The outer loops with a signed nonnegative back edge are exactly the seal tails. -/
private def tails : Prog I → List (Prog I)
  | .seq a b | .ite _ a b => tails a ++ tails b
  | .loop body .ge => [.loop body .ge]
  | _ => []

example (s : S) (r0 r1 : Addr) (a : Nat) :
    tails sealSse = [Width.s64, .s128, .s192].map (fun d => .loop (schedule d s r0 r1 a).outer .ge) ∧
    tails sealAvx2 = .loop (AvxTail.schedule s r0 r1 a).outer .ge ::
      [Width.a384, .a256, .a128].map (fun d => .loop (schedule d s r0 r1 a).outer .ge) := ⟨rfl, rfl⟩

private theorem multiply (d : Width) : ∃ tr, Multiplies (op d) tr := by
  cases d <;> first | exact ⟨_, mul_multiplies⟩ | exact ⟨_, polyMulx_multiplies⟩

private theorem first (k : Setup d s (s.vg.gpr .rdi) r0 r1 total)
    (h : Inv d s r0 r1 a j n t) (lt : n < total) :
    ∃ u w, execBlock I (addAt (m .rdi 0) ++ op d) t = some (u, w) ∧
      Acc u (hashed s (s.vg.gpr .rdi) r0 r1 a (n + 1)) ∧ Frame t u hashClobbers ∧ u = mix u (vec d s j) := by
  obtain ⟨tr, M⟩ := multiply d
  exact hash (vec_novec d s j) k h.state (h.keep _ (by decide)) h.acc lt M (m .rdi 0)
    (by decide) (by decide) (by simp [State.ea, m, h.ptr]) (by cases d <;> exact ⟨rfl, rfl, rfl⟩)

private theorem single (k : Setup d s (s.vg.gpr .rdi) r0 r1 total)
    (h : Inv d s r0 r1 a j n t) (lt : n < total) :
    ∃ u w, Exec I (.block (extra d)) t w u ∧ Inv d s r0 r1 a j (n + 1) u ∧
      u.vg.gpr .rcx = t.vg.gpr .rcx ∧ u.vg.gpr .r8 = t.vg.gpr .r8 := by
  obtain ⟨v, _, e, ac, f, vecv⟩ := first k h lt
  let u := { v with vg := v.vg.setReg .rdi (v.vg.gpr .rdi + 16#64) }
  have lea : execBlock I [.lea .rdi (m .rdi 16)] v = some (u, []) := rfl
  have code : extra d = (addAt (m .rdi 0) ++ op d) ++ [.lea .rdi (m .rdi 16)] := by cases d <;> rfl
  rw [code]
  refine ⟨u, _, Exec.block (execBlock_append_of e lea), ⟨?_, ?_, ?_, ⟨ac.lt, ac.mod⟩⟩,
    f.gpr _ (by decide), f.gpr _ (by decide)⟩
  · change mix u v = _
    rw [vecv]; rfl
  · intro r hr
    have ne := hr
    rw [List.mem_cons, List.mem_cons, List.mem_cons, not_or, not_or, not_or] at ne
    simp only [u, gpr_setReg, ne.2.2.1, ↓reduceIte, f.gpr _ ne.2.2.2, h.keep _ hr]
  · change v.vg.gpr .rdi + 16#64 = _
    rw [f.gpr _ (by decide), h.ptr, add_ofNat, Nat.mul_succ]

private def hashes (d : Width) :=
  let one := addAt (m .rdi 0) ++ op d
  if rate d = 1 then one else one ++ (addAt (m .rdi 16) ++ op d)

private theorem hashes_ok (k : Setup d s (s.vg.gpr .rdi) r0 r1 total)
    (h : Inv d s r0 r1 a j n t) (lt : n + rate d ≤ total) :
    ∃ u w, execBlock I (hashes d) t = some (u, w) ∧
      Acc u (hashed s (s.vg.gpr .rdi) r0 r1 a (n + rate d)) ∧ Frame t u hashClobbers := by
  have rates : rate d = 1 ∨ rate d = 2 := by cases d <;> decide
  obtain ⟨v, _, e, ac, f, vecv⟩ := first k h (by omega)
  unfold hashes
  dsimp only
  rcases rates with r | r
  · rw [ite_eq_left r, r]; exact ⟨v, _, e, ac, f⟩
  rw [ite_eq_right (by omega), r]
  obtain ⟨tr, M⟩ := multiply d
  have addr : v.vg.ea (m .rdi 16) = s.vg.gpr .rdi + BitVec.ofNat 64 (16 * (n + 1)) := by
    simp only [State.ea, m, f.gpr _ (by decide : Reg.rdi ∉ hashClobbers), h.ptr, Nat.mul_succ]
    simp [BitVec.ofNat_add, BitVec.add_assoc]
  obtain ⟨u, _, second, au, fu, _⟩ := hash (vec_novec d s j) k vecv ((f.gpr _ (by decide)).trans (h.keep _ (by decide)))
    ac (by omega) M (m .rdi 16) (by decide) (by decide) addr (by cases d <;> exact ⟨rfl, rfl, rfl⟩)
  exact ⟨u, _, execBlock_append_of e second, au, f.trans fu⟩

private def endCode (d : Width) : List Ins := [.lea .rdi (m .rdi (16 * rate d)), .dec .rcx]

private theorem run {u : S} {w : List Leak} (hm : masks d t.vg)
    (e : execBlock I (hashes d ++ endCode d) t = some (u, w)) :
    ∃ tr, execBlock I (fused d) t = some (mix u { t with vg := round d t.vg }, tr) := by
  cases d
  · exact sealSse_tail64.sse_tail e hm
  · exact sealSse_tail128.sse_tail e hm
  · exact sealSse_tail192.sse_tail e hm
  · exact sealAvx2_tail128.avx2_tail e hm
  · exact sealAvx2_tail256.avx2_tail e hm
  · exact sealAvx2_tail384.avx2_tail e hm

private theorem runs {b : Nat} (k : Setup d s (s.vg.gpr .rdi) r0 r1 (rate d * 10 + b)) :
    SealLoop.Runs (schedule d s r0 r1 a) b := by
  constructor
  · intro j n t h u gpr
    change Inv d s r0 r1 a j n t at h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h.state]; rfl
    · intro r hr; change u.vg.gpr r = _; rw [gpr, h.keep r hr]
    · change u.vg.gpr .rdi = _; rw [gpr, h.ptr]
    · constructor <;> simp only [mix, gpr]
      · exact h.acc.lt
      · exact h.acc.mod
  · intro j n t h
    change Inv d s r0 r1 a j n t at h
    refine ⟨?_, ?_, h.ptr, ⟨h.acc.lt, h.acc.mod⟩⟩
    · rw [h.state]; rfl
    · intro r hr
      have ne : r ≠ .r8 := fun e => hr (by simp [e])
      simp only [gpr_decR, ne, ↓reduceIte, h.keep _ hr]
  · exact fun h lt => single k h lt
  · intro j n t h lt
    change Inv d s r0 r1 a j n t at h
    obtain ⟨v, _, e, ac, f⟩ := hashes_ok k h lt
    let u := { v with vg := decR (v.vg.setReg .rdi (v.vg.gpr .rdi + BitVec.ofNat 64 (16 * rate d))) .rcx }
    have lea : execBlock I (endCode d) v = some (u, []) := by cases d <;> rfl
    obtain ⟨_, ex⟩ := run (mask_at h.state k.mask) (execBlock_append_of e lea)
    refine ⟨_, _, Exec.block ex, ⟨?_, ?_, ?_, ⟨ac.lt, ac.mod⟩⟩, ?_, f.gpr _ (by decide), ?_⟩
    · exact advance d s t u j h.state
    · intro r hr
      have ne := hr
      rw [List.mem_cons, List.mem_cons, List.mem_cons, not_or, not_or, not_or] at ne
      change u.vg.gpr r = _
      simp only [u, gpr_decR, gpr_setReg, ne.1, ne.2.2.1, ↓reduceIte, f.gpr r ne.2.2.2, h.keep r hr]
    · change v.vg.gpr .rdi + BitVec.ofNat 64 (16 * rate d) = _
      rw [f.gpr _ (by decide), h.ptr, add_ofNat, Nat.mul_add]
      rfl
    · exact congrArg (· - 1) (f.gpr .rcx (by decide))
    · rw [← f.gpr .rcx (by decide)]
      rfl

/-- Ten rounds on the selected groups, hashing 10 + b or 20 + b blocks. -/
theorem correct {b : Nat} (k : Setup d s (s.vg.gpr .rdi) r0 r1 (rate d * 10 + b))
    (hb : 1 ≤ b ∧ b ≤ 10) (acc : Acc s a) (cnt : s.vg.gpr .rcx = BitVec.ofNat 64 b)
    (r8 : s.vg.gpr .r8 = BitVec.ofNat 64 (10 - b)) :
    ∃ u w, Exec I (.loop (schedule d s r0 r1 a).outer .ge) s w u ∧
      Inv d s r0 r1 a 10 (rate d * 10 + b) u ∧ u.vg.gpr .rcx = BitVec.ofNat 64 b - 10 ∧ u.vg.gpr .r8 = -1 :=
  SealLoop.correct (runs (a := a) k) hb
    ⟨rfl, fun _ _ => rfl, by simp, by simpa [hashed, VG.Spec.Poly1305.bytesAt] using acc⟩ cnt r8

end Seal
end rind.x86_64.chacha20poly1305asm.Interleave.Small

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal.correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb16._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb8._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12a._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12b._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7a._native.bv_decide.ax_1_45] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal.correct
