module
public import Rind.X86_64.ChaCha20Poly1305MainRounds
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad
open Rind.X86_64.ChaCha20Poly1305
open Rind.X86_64.PolyHashAd (addAt)

/-!
# The AVX2 main rounds

Open reads three blocks at `rsi + rcx`, seal at `rdi`. The first seal
round across the header skips the first hash and backs the pointer up
by 16 instead. All three paths advance by 48 before the last multiply.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave

/-- Both word loads are permitted and survive every vector spill. -/
structure Input (g : State) (p : Addr) : Prop where
  rd : InRegions (g.rd ++ g.wr) p 16
  lo : Safe .avx2 g p
  hi : Safe .avx2 g (p + 8#64)

private def trace (p kp : Addr) : List Leak := [.addr p, .addr (p + 8#64)] ++ mulxTrace kp

private theorem Input.clear {g : State} {p kp : Addr} (h : Input g p) (hb : g.gpr .rbp = kp) :
    Clear .avx2 g (trace p kp) := by
  subst kp
  intro x hx
  simp only [trace, mulxTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Leak.addr.injEq] at hx
  rcases hx with (rfl | rfl) | rfl | rfl
  · exact h.lo
  · exact h.hi
  all_goals simp only [Safe, spillAt, show BitVec.ofInt 64 128 = 128#64 from rfl]; bv_omega

private theorem Clear.append {g : State} {a b : List Leak} {slot : Slot} (ha : Clear slot g a)
    (hb : Clear slot g b) : Clear slot g (a ++ b) := by
  intro p hp
  exact (List.mem_append.mp hp).elim (ha p) (hb p)

private theorem Input.loads {s u : S} {p : Addr} (h : Input s.vg p) (f : Frame s u hashClobbers)
    {o : MemOp} (e : u.vg.ea o = p) :
    InRegions (u.vg.rd ++ u.vg.wr) (u.vg.ea o) 8 ∧
    InRegions (u.vg.rd ++ u.vg.wr) (u.vg.ea o + 8#64) 8 := by
  rw [f.rd, f.wr, e]
  exact ⟨by simpa using InRegions.sub h.rd 0 8 (by decide), InRegions.sub h.rd 8 8 (by decide)⟩

/-- The address of the first of three consecutive ciphertext blocks. -/
def start (isSeal : Bool) (g : State) : Addr :=
  if isSeal then g.gpr .rdi else g.gpr .rsi + g.gpr .rcx

/-- The register advanced by the AVX2 main loop. -/
def index (isSeal : Bool) : Reg := if isSeal then .rdi else .rcx

private def operand (isSeal : Bool) (d : Int) : MemOp :=
  if isSeal then m .rdi d else mi .rsi .rcx d

private theorem address (isSeal : Bool) (d : Int) {s u : S} (f : Frame s u hashClobbers) :
    u.vg.ea (operand isSeal d) = start isSeal s.vg + BitVec.ofInt 64 d := by
  cases isSeal <;> simp [operand, m, mi, State.ea, start, f.gpr .rsi (by decide),
    f.gpr .rcx (by decide), f.gpr .rdi (by decide)]

private def lastTwo (isSeal : Bool) : List Ins :=
  (addAt (operand isSeal 16) ++ polyMulx) ++
    (addAt (operand isSeal 32) ++ [.lea (index isSeal) (m (index isSeal) 48)] ++ polyMulx)

private theorem lastTwo_eq (isSeal : Bool) (s u : S) (f : Frame s u hashClobbers) (mu : u.vg.mem = s.vg.mem)
    (kp r0 r1 : Addr) (k : Key s kp r0 r1) (hr0 : r0.toNat < 2 ^ 60) (hr1 : r1.toNat < 2 ^ 60)
    (a : Nat) (acc : Acc u a) (i : Input s.vg (start isSeal s.vg + 16#64))
    (j : Input s.vg (start isSeal s.vg + 32#64)) :
    let p := start isSeal s.vg
    ∃ v t, execBlock I (lastTwo isSeal) u = some (v, t) ∧ Clear .avx2 s.vg t ∧
      Acc v (step s (p + 32#64) r0 r1 (step s (p + 16#64) r0 r1 a)) ∧
      v.vg.gpr (index isSeal) = s.vg.gpr (index isSeal) + 48#64 ∧
      Frame s v (index isSeal :: hashClobbers) := by
  intro p
  have hi : u.vg.ea (operand isSeal 16) = p + 16#64 := address isSeal 16 f
  obtain ⟨h0, h1⟩ := i.loads f hi
  obtain ⟨v, ev, av, mv, fv⟩ := hash_ok polyMulx_multiplies u (operand isSeal 16)
    (by cases isSeal <;> decide) (by cases isSeal <;> decide) h0 h1 kp r0 r1 (k.frame f (by decide) mu) hr0 hr1 a acc
  have g := f.trans fv
  have hj : v.vg.ea (operand isSeal 32) = p + 32#64 := address isSeal 32 g
  obtain ⟨h2, h3⟩ := j.loads g hj
  obtain ⟨w, ew, aw, pw, _, fw⟩ := hash_advance polyMulx_multiplies v (operand isSeal 32)
    (by cases isSeal <;> decide) (by cases isSeal <;> decide) (index isSeal) (by cases isSeal <;> decide) 48 h2 h3
    kp r0 r1 (k.frame g (by decide) (mv.trans mu)) hr0 hr1 _ av
  rw [hi] at ev
  rw [hj] at ew
  refine ⟨w, _, execBlock_append_of ev ew, (i.clear k.rbp).append (j.clear k.rbp), ?_, ?_,
    (g.mono (fun _ hr => List.mem_cons_of_mem _ hr)).trans fw⟩
  · simpa only [step, hi, hj, mv, mu] using aw
  · rw [pw, g.gpr _ (by cases isSeal <;> decide)]
    rfl

private def firstHash (isSeal : Bool) : List Ins :=
  addAt (operand isSeal 0) ++ polyMulx ++ if isSeal then SealAvx2.testqRcxRcx else []

private theorem firstHash_eq (isSeal : Bool) (s : S) (kp r0 r1 : Addr) (k : Key s kp r0 r1)
    (hr0 : r0.toNat < 2 ^ 60) (hr1 : r1.toNat < 2 ^ 60) (a : Nat) (acc : Acc s a)
    (i : Input s.vg (start isSeal s.vg)) :
    ∃ u, execBlock I (firstHash isSeal) s = some (u, trace (start isSeal s.vg) kp) ∧
      Acc u (step s (start isSeal s.vg) r0 r1 a) ∧ u.vg.mem = s.vg.mem ∧ Frame s u hashClobbers := by
  have h : s.vg.ea (operand isSeal 0) = start isSeal s.vg :=
    (address isSeal 0 (Frame.refl s _)).trans (BitVec.add_zero _)
  obtain ⟨h0, h1⟩ := i.loads (Frame.refl s _) h
  obtain ⟨u, eu, ac, mu, fu⟩ := hash_ok polyMulx_multiplies s (operand isSeal 0)
    (by cases isSeal <;> decide) (by cases isSeal <;> decide) h0 h1 kp r0 r1 k hr0 hr1 a acc
  rw [h] at eu ac
  cases isSeal
  · unfold firstHash
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
    exact ⟨u, eu, ac, mu, fu⟩
  · let n := u.vg.gpr .rcx
    let v : S := { u with vg := arithFlags u.vg (n &&& n) false false }
    have et : execBlock I SealAvx2.testqRcxRcx u = some (v, []) := rfl
    have e := execBlock_append_of eu et
    rw [List.append_nil] at e
    exact ⟨v, e, ⟨ac.lt, ac.mod⟩, mu, fu.gpr, fu.others, fu.wr, fu.xmm, fu.lo⟩

/-- Recover the machine state at a block boundary inside a straight-line run. -/
theorem cut {a b : List Ins} {s u : S} {tr : List Leak}
    (e : execBlock I (a ++ b) s = some (u, tr)) :
    ∃ v t w, execBlock I a s = some (v, t) ∧ execBlock I b v = some (u, w) := by
  rw [execBlock_append] at e
  obtain ⟨⟨v, t⟩, ev, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨⟨u', w⟩, eu, eq⟩ := Option.map_eq_some_iff.mp e
  cases eq
  exact ⟨v, t, w, ev, eu⟩

/-- The first 41 vector instructions and one hash preserve both the inner
loop count and the outer loop's remaining length. -/
theorem sealAvx2_prefix_keep (s : S) (kp r0 r1 : Addr) (k : Key s kp r0 r1)
    (hr0 : r0.toNat < 2 ^ 60) (hr1 : r1.toNat < 2 ^ 60) (a : Nat) (acc : Acc s a)
    (hm : MasksY s.vg) (hs : SpillY s.vg) (i : Input s.vg (s.vg.gpr .rdi))
    {u : S} {tr : List Leak} (e : execBlock I SealAvx2.mainLoopRounds s = some (u, tr)) :
    ∀ r ∉ hashClobbers, u.vg.gpr r = s.vg.gpr r := by
  have ec := col4Avx2_eq s hm hs
  rw [← List.take_append_drop 41 col4Avx2] at ec
  obtain ⟨_, _, _, ev, _⟩ := cut ec
  have x : s.vg.ea (m .rdi 0) = s.vg.gpr .rdi := BitVec.add_zero _
  obtain ⟨l, r⟩ := i.loads (Frame.refl s _) x
  obtain ⟨_, ew, _, _, fw⟩ := hash_ok polyMulx_multiplies s (m .rdi 0) (by decide) (by decide) l r
    kp r0 r1 k hr0 hr1 a acc
  rw [x] at ew
  obtain ⟨_, out⟩ := sealAvx2_next.exec ew ev (i.clear k.rbp)
  rw [out] at e
  cases e
  exact fw.gpr

/-- Seal counts down the rounds. Open checks the byte offset against 480. -/
def control (isSeal : Bool) (g : State) : State :=
  if isSeal then decR g .rcx else
    let n := g.gpr .rcx
    arithFlags g (n - 480) (n.toNat < 480) (subOverflow n 480 (n - 480))

private def check (isSeal : Bool) : List Ins :=
  if isSeal then [.dec .rcx] else [.vg (.alu .cmp .rcx (.imm 480))]

private theorem check_eq (isSeal : Bool) (s : S) :
    execBlock I (check isSeal) s = some ({ s with vg := control isSeal s.vg }, []) := by
  cases isSeal <;> rfl

/-- One complete AVX2 double round, crossing the seal's loop header. -/
def mainCode (isSeal : Bool) : List Ins :=
  if isSeal then (SealAvx2.mainLoopRounds ++ SealAvx2.testqRcxRcx) ++ SealAvx2.mainLoopRoundsEntry
  else OpenAvx2.mainLoopRounds

private theorem main_split (isSeal : Bool) :
    Split .avx2 (mainCode isSeal) (firstHash isSeal ++ (lastTwo isSeal ++ check isSeal)) (col4Avx2 ++ diag4Avx2) := by
  cases isSeal
  · exact openAvx2_main
  · exact sealAvx2_again

/-- The three RFC 8439 steps and cursor advance of an ordinary AVX2 round. -/
theorem avx2_main_round (isSeal : Bool) (s : S) (kp r0 r1 : Addr) (k : Key s kp r0 r1)
    (hr0 : r0.toNat < 2 ^ 60) (hr1 : r1.toNat < 2 ^ 60) (a : Nat) (acc : Acc s a)
    (hm : MasksY s.vg) (hs : SpillY s.vg) (i : Input s.vg (start isSeal s.vg))
    (j : Input s.vg (start isSeal s.vg + 16#64)) (l : Input s.vg (start isSeal s.vg + 32#64)) :
    let p := start isSeal s.vg
    ∃ u t, execBlock I (mainCode isSeal) s =
        some (mix { u with vg := control isSeal u.vg } { s with vg := half4OutY diagV (half4OutY colV s.vg) }, t) ∧
      Acc u (step s (p + 32#64) r0 r1 (step s (p + 16#64) r0 r1 (step s p r0 r1 a))) ∧
      u.vg.gpr (index isSeal) = s.vg.gpr (index isSeal) + 48#64 ∧ Frame s u (index isSeal :: hashClobbers) := by
  intro p
  obtain ⟨v, ev, av, mv, fv⟩ := firstHash_eq isSeal s kp r0 r1 k hr0 hr1 a acc i
  obtain ⟨u, _, eu, clear, au, ptr, fu⟩ := lastTwo_eq isSeal s v fv mv kp r0 r1 k hr0 hr1 _ av j l
  have e := execBlock_append_of eu (check_eq isSeal u)
  rw [List.append_nil] at e
  obtain ⟨_, et⟩ := (main_split isSeal).avx2 (execBlock_append_of ev e) hm hs ((i.clear k.rbp).append clear)
  exact ⟨u, _, et, au, ptr, fu⟩

/-- The seal's first split round starts after the setup's complete double
round. It reads just two blocks, advancing by 32 and leaving eight rounds. -/
theorem sealAvx2_first_round (s : S) (kp r0 r1 : Addr) (k : Key s kp r0 r1)
    (hr0 : r0.toNat < 2 ^ 60) (hr1 : r1.toNat < 2 ^ 60) (a : Nat) (acc : Acc s a)
    (hm : MasksY s.vg) (hs : SpillY s.vg) (i : Input s.vg (s.vg.gpr .rdi))
    (j : Input s.vg (s.vg.gpr .rdi + 16#64)) :
    let p := s.vg.gpr .rdi
    ∃ u t, execBlock I ((col4Avx2.take 41 ++ [.vg (.alu .sub .rdi (.imm 16)), .vg (.mov .rcx (.imm 9))]) ++
        SealAvx2.mainLoopRoundsEntry) s =
        some (mix { u with vg := decR u.vg .rcx } { s with vg := half4OutY diagV (half4OutY colV s.vg) }, t) ∧
      Acc u (step s (p + 16#64) r0 r1 (step s p r0 r1 a)) ∧
      u.vg.gpr .rdi = p + 32#64 ∧ u.vg.gpr .rcx = 9 ∧ Frame s u (.rcx :: .rdi :: hashClobbers) := by
  intro p
  let g := arithFlags s.vg (p - 16) (p.toNat < 16) (subOverflow p 16 (p - 16))
  let v : S := { s with vg := (g.setReg .rdi (p - 16)).setReg .rcx 9 }
  have ev : execBlock I [.vg (.alu .sub .rdi (.imm 16)), .vg (.mov .rcx (.imm 9))] s = some (v, []) := rfl
  have fv : Frame s v [.rcx, .rdi] := by
    refine ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩
    simp at hr
    simp [v, g, hr.1, hr.2]
  have ix : start true v.vg + 16#64 = p := BitVec.sub_add_cancel _ _
  have jx : start true v.vg + 32#64 = p + 16#64 := by
    change p - 16 + 32 = p + 16
    bv_omega
  have iv : Input v.vg (start true v.vg + 16#64) := by rw [ix]; exact ⟨i.rd, i.lo, i.hi⟩
  have jv : Input v.vg (start true v.vg + 32#64) := by rw [jx]; exact ⟨j.rd, j.lo, j.hi⟩
  obtain ⟨u, _, eu, clear, au, ptr, fu⟩ := lastTwo_eq true v v (Frame.refl v _) rfl kp r0 r1
    (k.frame fv (by decide) rfl) hr0 hr1 a ⟨acc.lt, acc.mod⟩ iv jv
  have e := execBlock_append_of eu (dec_eq u .rcx)
  rw [List.append_nil] at e
  have hc : ∀ x, Safe .avx2 v.vg x → Safe .avx2 s.vg x := fun _ h => h
  obtain ⟨_, et⟩ := sealAvx2_first.avx2 (execBlock_append_of ev e) hm hs (fun x hx => hc x (clear x hx))
  rw [ix, jx] at au
  refine ⟨u, _, et, au, ?_, fu.gpr .rcx (by decide), (fv.mono (by decide)).trans (fu.mono (by decide))⟩
  change u.vg.gpr .rdi = p - 16 + 48 at ptr
  rw [ptr]
  bv_omega

end rind.x86_64.chacha20poly1305asm.Interleave

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.avx2_main_round' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb16._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb8._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12b._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7b._native.bv_decide.ax_1_45] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.avx2_main_round
