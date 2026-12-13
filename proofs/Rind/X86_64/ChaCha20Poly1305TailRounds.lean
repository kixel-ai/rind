module
public import Rind.X86_64.ChaCha20Poly1305Schedule
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm
open Rind.X86_64.ChaCha20Poly1305
open rind.x86_64.polyhashad (execBlock_append_of)

/-!
# ChaCha20 double rounds in the x86_64 tails

The register-only tails use the same scratch register for each group.
The AVX2 open's 384-byte tail visits groups in reverse order and its
256-byte tail computes an extra diagonal on a group it never stores.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave

abbrev OnGroup (α : Type) := XReg → XReg → XReg → XReg → XReg → α

/-- Apply a half round to each group's rows, in program order. -/
def sweep (f : State → OnGroup State) (gs : List Group) (g : State) : State :=
  gs.foldl (fun g r => Group.apply (f g) r) g

private def HalfRun (P : State → Prop) (code : OnGroup (List Ins)) (f : State → OnGroup State) : Prop :=
  ∀ (s : S) (r : Group), P s.vg →
    execBlock I (Group.apply code r) s = some ({ s with vg := Group.apply (f s.vg) r }, maskTrace s.vg) ∧
    P (Group.apply (f s.vg) r)

private theorem sweep_eq {P : State → Prop} {code : OnGroup (List Ins)} {f : State → OnGroup State}
    (run : HalfRun P code f) (gs : List Group) (s : S) (hm : P s.vg) :
    ∃ t, execBlock I (gs.flatMap (Group.apply code)) s = some ({ s with vg := sweep f gs s.vg }, t) ∧
      P (sweep f gs s.vg) := by
  induction gs generalizing s with
  | nil => exact ⟨[], rfl, hm⟩
  | cons r rs ih =>
    obtain ⟨e, hm'⟩ := run s r hm
    obtain ⟨t, et, h⟩ := ih { s with vg := Group.apply (f s.vg) r } hm'
    exact ⟨_, execBlock_append_of e et, h⟩

private theorem run_rounds {P : State → Prop} {col diag : OnGroup (List Ins)} {f h : State → OnGroup State}
    (c : HalfRun P col f) (d : HalfRun P diag h) (gs : List Group) (s : S) (hm : P s.vg) :
    ∃ t, execBlock I (rounds gs col diag) s =
      some ({ s with vg := sweep h gs (sweep f gs s.vg) }, t) ∧ P (sweep h gs (sweep f gs s.vg)) := by
  obtain ⟨_, ec, hc⟩ := sweep_eq c gs s hm
  obtain ⟨_, ed, hd⟩ := sweep_eq d gs { s with vg := sweep f gs s.vg } hc
  exact ⟨_, execBlock_append_of ec ed, hd⟩

private theorem col_sse : HalfRun Masks colSse (halfOut colV) := by
  intro s r hm
  cases r <;> simp only [Group.apply, colSse_eq, ne_eq, reduceCtorEq, not_false_eq_true, masks_halfOut, hm, and_self]

private theorem diag_sse : HalfRun Masks diagSse (halfOut diagV) := by
  intro s r hm
  cases r <;> simp only [Group.apply, diagSse_eq, ne_eq, reduceCtorEq, not_false_eq_true, masks_halfOut, hm, and_self]

private theorem col_avx2 : HalfRun MasksY colAvx2 (halfOutY colV) := by
  intro s r hm
  cases r <;> simp only [Group.apply, colAvx2_eq, ne_eq, reduceCtorEq, not_false_eq_true, masksY_halfOutY, hm, and_self]

private theorem diag_avx2 : HalfRun MasksY diagAvx2 (halfOutY diagV) := by
  intro s r hm
  cases r <;> simp only [Group.apply, diagAvx2_eq, ne_eq, reduceCtorEq, not_false_eq_true, masksY_halfOutY, hm, and_self]

/-- One double round of the 64-, 128- and 192-byte SSE tails. -/
theorem Split.sse_tail {code hash : List Ins} {gs : List Group}
    (d : Split .regs code hash (rounds gs colSse diagSse)) {s u : S} {t : List Leak}
    (e : execBlock I hash s = some (u, t)) (hm : Masks s.vg) :
    ∃ w, execBlock I code s =
      some (mix u { s with vg := sweep (halfOut diagV) gs (sweep (halfOut colV) gs s.vg) }, w) := by
  obtain ⟨_, ev, _⟩ := run_rounds col_sse diag_sse gs s hm
  exact d.exec e ev (fun _ _ => trivial)

/-- One double round of the 128-, 256- and 384-byte AVX2 tails with matching halves. -/
theorem Split.avx2_tail {code hash : List Ins} {gs : List Group}
    (d : Split .regs code hash (rounds gs colAvx2 diagAvx2)) {s u : S} {t : List Leak}
    (e : execBlock I hash s = some (u, t)) (hm : MasksY s.vg) :
    ∃ w, execBlock I code s =
      some (mix u { s with vg := sweep (halfOutY diagV) gs (sweep (halfOutY colV) gs s.vg) }, w) := by
  obtain ⟨_, ev, _⟩ := run_rounds col_avx2 diag_avx2 gs s hm
  exact d.exec e ev (fun _ _ => trivial)

/-- Increment the AVX2 open's count, preserving carry as x86 `inc` does. -/
def incCount (g : State) : State :=
  let a := g.gpr .r8
  ({ arithFlags g (a + 1) false (addOverflow a 1 (a + 1)) with cf := g.cf }).setReg .r8 (a + 1)

/-- The 256-byte AVX2 open increments the hash count and runs the extra diagonal. -/
theorem openAvx2_tail256_eq (s : S) (hm : MasksY s.vg) :
    let gs := [Group.first, .second]
    let g := sweep (halfOutY diagV) gs (sweep (halfOutY colV) gs s.vg)
    ∃ w, execBlock I OpenAvx2.tail256Rounds s =
      some (mix { s with vg := incCount s.vg }
        { s with vg := Group.apply (halfOutY diagV g) .third }, w) := by
  intro gs g
  obtain ⟨_, ev, hv⟩ := run_rounds col_avx2 diag_avx2 gs s hm
  have ed := (diag_avx2 { s with vg := g } .third hv).1
  have ei : execBlock I [.inc .r8] s = some ({ s with vg := incCount s.vg }, []) := rfl
  exact openAvx2_tail256.exec ei (execBlock_append_of ev ed) (fun _ _ => trivial)

/-! ## The SSE open's four-block tail -/

private theorem masks_write {g : State} (hm : Masks g) (hs : Spill g) (x : BitVec 128) :
    Masks (g.withMem (g.mem.writeW (spillAt g 80) x)) := by
  obtain ⟨i8, r8⟩ := load128_some hm.ld8
  obtain ⟨i16, r16⟩ := load128_some hm.ld16
  refine ⟨hm.al8, hm.al16, ?_, ?_⟩
  · simp only [State.load128, State.withMem, i8, ↓reduceIte, readW_writeW_disj _ _ _ x 128 hs.sep8, r8]
  · simp only [State.load128, State.withMem, i16, ↓reduceIte, readW_writeW_disj _ _ _ x 128 hs.sep16, r16]

private abbrev Xmm := XReg → BitVec 128

/-- Save a scratch register in the slot, run a sequence that changes only
the XMM registers, and restore it. The slot still holds the saved value. -/
private def saved (r : XReg) (f : Xmm → Xmm) (g : State) : State :=
  { g with
    xmm := fun i => if i = r then g.xmm r else f g.xmm i
    mem := g.mem.writeW (spillAt g 80) (g.xmm r) }

private def around (r : XReg) (is : List Ins) : List Ins :=
  [.movdqaStore (m .rbp 80) r] ++ is ++ [.movdqaLoad r (m .rbp 80)]

private theorem around_eq (r : XReg) {is : List Ins} (f : Xmm → Xmm)
    (run : ∀ s : S, Masks s.vg → ∃ t, execBlock I is s = some ({ s with vg.xmm := f s.vg.xmm }, t))
    (s : S) (hm : Masks s.vg) (hs : Spill s.vg) :
    ∃ t, execBlock I (around r is) s = some ({ s with vg := saved r f s.vg }, t) := by
  let slot := spillAt s.vg 80
  let x := s.vg.xmm r
  let u : S := { s with vg := s.vg.withMem (s.vg.mem.writeW slot x) }
  have store : execBlock I [.movdqaStore (m .rbp 80) r] s = some (u, [.addr slot]) := by
    rw [execBlock_acc]
    simp only [execAcc_cons, Rind.X86_64.exec, ea_rbp, spillAt_fold, hs.al, ↓reduceIte,
      store128_ok _ hs.wr, Option.map_some, execAcc_nil]
    rfl
  obtain ⟨_, e⟩ := run u (masks_write hm hs x)
  let v : S := { u with vg.xmm := f u.vg.xmm }
  have hload : v.vg.load128 (spillAt v.vg 80) = some x := by
    change (s.vg.withMem (s.vg.mem.writeW slot x)).load128 slot = some x
    simp only [State.load128, State.withMem, slot, hs.rd, ↓reduceIte, readW_writeW_128]
  have load : execBlock I [.movdqaLoad r (m .rbp 80)] v = some ({ s with vg := saved r f s.vg }, [.addr slot]) := by
    have ha : (spillAt v.vg 80).toNat % 16 = 0 := hs.al
    rw [execBlock_acc]
    simp only [execAcc_cons, Rind.X86_64.exec, ea_rbp, spillAt_fold, ha, ↓reduceIte, hload, Option.map_some,
      execAcc_nil]
    rfl
  exact ⟨_, execBlock_append_of (execBlock_append_of store e) load⟩

private def three (op : OnGroup (List Ins)) : List Ins :=
  op .xmm0 .xmm4 .xmm8 .xmm12 .xmm11 ++ op .xmm1 .xmm5 .xmm9 .xmm13 .xmm11 ++
    op .xmm2 .xmm6 .xmm10 .xmm14 .xmm11

private def threeOut (h : Half) (x : Xmm) : Xmm :=
  halfX h qrT .xmm2 .xmm6 .xmm10 .xmm14 .xmm11
    (halfX h qrT .xmm1 .xmm5 .xmm9 .xmm13 .xmm11 (halfX h qrT .xmm0 .xmm4 .xmm8 .xmm12 .xmm11 x))

/-- Each half leaves the transformed second group's third row in the slot. -/
def tail4Out (h : Half) (g : State) : State :=
  { g with xmm := quad h g.xmm, mem := g.mem.writeW (spillAt g 80) (quad h g.xmm .xmm9) }

set_option maxHeartbeats 1000000 in
private theorem tail4_eq (op : OnGroup (List Ins)) (h : Half)
    (run : ∀ (s : S) (a b c d t : XReg), a ≠ b → a ≠ c → a ≠ d → a ≠ t →
      b ≠ c → b ≠ d → b ≠ t → c ≠ d → c ≠ t → d ≠ t → Masks s.vg →
      execBlock I (op a b c d t) s = some ({ s with vg := halfOut h s.vg a b c d t }, maskTrace s.vg))
    (s : S) (hm : Masks s.vg) (hs : Spill s.vg) :
    ∃ t, execBlock I (tail4 op) s = some ({ s with vg := tail4Out h s.vg }, t) := by
  obtain ⟨_, e⟩ := around_eq .xmm11 (is := three op) (threeOut h) (by
    intro u hu
    simp only [three, execBlock_append (M := I), run, ne_eq, reduceCtorEq, not_false_eq_true,
      masks_halfOut, hu, Option.bind_some, Option.map_some]
    exact ⟨_, rfl⟩) s hm hs
  let u : S := { s with vg := saved .xmm11 (threeOut h) s.vg }
  have hu : Masks u.vg := by
    have m' := masks_write hm hs (s.vg.xmm .xmm11)
    exact ⟨m'.al8, m'.al16, m'.ld8, m'.ld16⟩
  obtain ⟨_, e'⟩ := around_eq .xmm9 (is := op .xmm3 .xmm7 .xmm11 .xmm15 .xmm9)
    (halfX h qrT .xmm3 .xmm7 .xmm11 .xmm15 .xmm9)
    (by
      intro v hv
      simp only [run, ne_eq, reduceCtorEq, not_false_eq_true, hv]
      exact ⟨_, rfl⟩) u hu
    ⟨hs.al, hs.wr, hs.rd, hs.sep8, hs.sep16⟩
  have eq : saved .xmm9 (halfX h qrT .xmm3 .xmm7 .xmm11 .xmm15 .xmm9) u.vg = tail4Out h s.vg := by
    apply eq_of_vec
    · funext r; cases r <;> rfl
    · rfl
    · rfl
    · simp only [saved, u, spillAt, writeW_writeW, novec, tail4Out]
      rfl
  rw [eq] at e'
  have program : tail4 op = around .xmm11 (three op) ++ around .xmm9 (op .xmm3 .xmm7 .xmm11 .xmm15 .xmm9) := by
    simp only [tail4, around, three, List.append_assoc, List.cons_append, List.nil_append]
  rw [program]
  exact ⟨_, execBlock_append_of e e'⟩

/-- The SSE open's 256-byte tail also runs a full double round on all four groups. -/
theorem openSse_tail256_eq {s u : S} {t : List Leak}
    (e : execBlock I (Rind.X86_64.PolyHashAd.addAt (mi .rsi .r8 0) ++ Rind.X86_64.PolyHashAd.mul ++
      [.vg (.alu .add .r8 (.imm 16)), .vg (.alu .cmp .r8 (.imm 160))]) s = some (u, t))
    (hm : Masks s.vg) (hs : Spill s.vg) (hc : Clear .sse s.vg t) :
    ∃ w, execBlock I OpenSse.tail256RoundsAndX1hash s =
      some (mix u { s with vg := tail4Out diagV (tail4Out colV s.vg) }, w) := by
  obtain ⟨_, ec⟩ := tail4_eq colSse colV colSse_eq s hm hs
  have m' := masks_write hm hs (quad colV s.vg.xmm .xmm9)
  obtain ⟨_, ed⟩ := tail4_eq diagSse diagV diagSse_eq { s with vg := tail4Out colV s.vg }
    ⟨m'.al8, m'.al16, m'.ld8, m'.ld16⟩ ⟨hs.al, hs.wr, hs.rd, hs.sep8, hs.sep16⟩
  exact openSse_tail256.exec e (execBlock_append_of ec ed) hc

end rind.x86_64.chacha20poly1305asm.Interleave

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.openSse_tail256_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb16._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb8._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12a._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7a._native.bv_decide.ax_1_45] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.openSse_tail256_eq

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.openAvx2_tail256_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb16._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb8._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12b._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7a._native.bv_decide.ax_1_45] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.openAvx2_tail256_eq
