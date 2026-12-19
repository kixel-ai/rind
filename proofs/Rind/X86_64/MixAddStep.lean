module
public import Rind.X86_64.MixAddMemory
@[expose] public section

/-!
# One checked instruction of the mixed addition

The register check also tracks defined flags. Non-stores run with a
zero-length destination, so its frame lemma proves they leave all memory
alone. Stores have their own rule for updating the set of equal words.
-/

namespace rind.x86_64.mixAdd
open VG VG.X86_64 Rind.X86_64.MixAdd taint

def reads (w : Bool) : Layout :=
  ⟨⟨.rsp, 0, 0⟩, [⟨.rsp, 0, scratchSize w⟩, ⟨.rsi, 0, 3 * width w⟩,
    ⟨.rbp, 0, 2 * width w⟩, ⟨.rcx, 0, 2 * width w⟩]⟩

def reference (s u : S) : S := {s with vg := {s.vg with gpr := base s, mem := u.vg.mem}}

structure Ready (w : Bool) (s : S) (a : Facts) (u : S) : Prop where
  inv : Inv (reads w) (reference s u) a u
  spill₁ : w → wordAt u (s.vg.gpr .rsp) 288 = s.vg.gpr .rsi
  spill₂ : w → wordAt u (s.vg.gpr .rsp) 296 = s.vg.gpr .rdx
  frame : Frame [stack w s, output w s] s.vg.mem u.vg.mem

def recoverPtr (w : Bool) (i : Ins) (a : Facts) : Facts :=
  if w && i == load .rsi .rsp 288 then {a with regs := .rsi :: a.regs}
  else if w && i == load .rcx .rsp 296 then {a with regs := .rcx :: a.regs}
  else a

def knownWord (k : Known) (i : Ins) := match operand i with
  | none => false
  | some p => k.ptr.regs.contains p.base && k.words.contains p

def next (w : Bool) (k : Known) (i : Ins) : Option Known :=
  match i with
  | .vg (.store p r) =>
    if fits w p && writable p && k.ptr.regs.contains p.base then
      some { k with words := assign k.words p (k.regs.pub r) }
    else none
  | _ => do
    let a ← advance (reads w) k.ptr i
    guard (a.regs.contains .rsp)
    let b ← values k.regs (knownWord k i) i
    return ⟨recoverPtr w i a, b, k.words⟩

variable {w : Bool} {s t u v : S} {a b : Facts} {k l : Known} {p : MemOp} {i : Ins}

theorem CorePre.permitted (h : CorePre w s) (u : S) : Permitted (reads w) (reference s u) := by
  constructor
  · intro x hx
    simp [reads, Span.atState, Region.Contains] at hx
  · intro b hb x hx
    simp only [reads, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    all_goals simp only [Span.atState, reference, base, reduceCtorEq, or_self, or_true, true_or,
      ↓reduceIte, BitVec.add_zero] at hx
    · obtain ⟨r, hr, he⟩ := h.scratch _ hx
      exact ⟨r, List.mem_append_right _ hr, he⟩
    · exact h.src₁ _ hx
    · exact h.src₂ _ hx
    · exact h.src₂ _ hx

theorem Ready.ea (h : Ready w s a u) (hp : fits w p) (hr : a.regs.contains p.base) :
    u.vg.ea p = addr s p := by
  obtain ⟨hi, hd, -⟩ := of_decide_eq_true hp
  rw [State.ea, hi, h.inv.regs _ (by simpa using hr), addr]
  have e : BitVec.ofInt 64 p.disp = BitVec.ofNat 64 p.disp.toNat := by
    conv => lhs; rw [← Int.toNat_of_nonneg hd]
    rfl
  simp only [e]; rfl

theorem Ready.write (h : Ready w s a u) (hs : CorePre w s) (hp : fits w p)
    (hw : writable p) (hr : a.regs.contains p.base) (r : Reg) :
    Rind.X86_64.exec (.vg (.store p r)) u = some (store s u p r) ∧
    Ready w s a (store s u p r) := by
  have hd : InRegions u.vg.wr (addr s p) 8 ∧ InRegions [stack w s, output w s] (addr s p) 8 := by
    rw [h.inv.wr]
    rcases of_decide_eq_true hw with e | e
    · exact ⟨hs.scratch _ (inStack hp e s), stack w s, by simp, inStack hp e s⟩
    · exact ⟨hs.dest _ (inOut hp e s), output w s, by simp, inOut hp e s⟩
  obtain ⟨r', hm, hh⟩ := hd.2
  refine ⟨?_, ⟨h.inv.regs, fun _ _ => rfl, h.inv.rest, h.inv.rd, h.inv.wr,
    h.inv.cf, h.inv.zf, h.inv.of⟩, ?_, ?_, h.frame.writeW hm _ hh⟩
  · simp only [Rind.X86_64.exec, VG.X86_64.exec, State.store64, h.ea hp hr, hd.1, ↓reduceIte]
    rfl
  · intro e; subst w
    exact (saved_after_store hs hp hw (by decide) (by decide) r).trans (h.spill₁ rfl)
  · intro e; subst w
    exact (saved_after_store hs hp hw (by decide) (by decide) r).trans (h.spill₂ rfl)

private theorem reload {d : Nat} {r : Reg}
    (he : Rind.X86_64.exec (load r .rsp d) u = some v) (ha : b.regs.contains .rsp)
    (hi : Inv (reads true) (reference s u) b v) (hr : r ≠ .rsp) :
    v.vg.gpr r = wordAt u (s.vg.gpr .rsp) d := by
  simp only [load, Rind.X86_64.exec, VG.X86_64.exec, readSrc, State.load64,
    Option.map_eq_some_iff] at he
  obtain ⟨_, ⟨_, hh, rfl⟩, rfl⟩ := he
  obtain ⟨-, rfl⟩ := ite_some hh
  have hsp := hi.regs .rsp (by simpa using ha)
  simp only [State.setReg, Ne.symm hr, ↓reduceIte, reference, base, reduceCtorEq, or_self] at hsp
  simp only [State.setReg, ↓reduceIte, State.ea, m, hsp]
  rfl

theorem Ready.calc (h : Ready w s a u) (hs : CorePre w s)
    (hc : advance (reads w) a i = some b) (hb : b.regs.contains .rsp) :
    ∃ v, Rind.X86_64.exec i u = some v ∧ Ready w s (recoverPtr w i b) v ∧ v.vg.mem = u.vg.mem := by
  obtain ⟨v, he, hi⟩ := advance_sound (hs.permitted u) h.inv hc
  have hm : v.vg.mem = u.vg.mem := funext fun x => hi.mem _ (by simp [reads, Span.atState, Region.Contains])
  have h0 : Inv (reads w) (reference s v) b v := by
    unfold reference
    rw [hm]
    exact hi
  refine ⟨v, he, ⟨?_, ?_, ?_, ?_⟩, hm⟩
  · refine ⟨?_, h0.mem, h0.rest, h0.rd, h0.wr, ?_, ?_, ?_⟩
    · intro r hr
      unfold recoverPtr at hr
      split at hr
      · rename_i e
        obtain ⟨rfl, rfl⟩ := (show w = true ∧ i = load .rsi .rsp 288 by simpa using e)
        rcases List.mem_cons.mp hr with rfl | h'
        · exact (reload (d := 288) he hb hi (by decide)).trans (h.spill₁ rfl)
        · exact h0.regs _ h'
      split at hr
      · rename_i e
        obtain ⟨rfl, rfl⟩ := (show w = true ∧ i = load .rcx .rsp 296 by simpa using e)
        rcases List.mem_cons.mp hr with rfl | h'
        · exact (reload (d := 296) he hb hi (by decide)).trans (h.spill₂ rfl)
        · exact h0.regs _ h'
      exact h0.regs _ hr
    all_goals unfold recoverPtr; split <;> try split
    all_goals first | exact hi.cf | exact hi.zf | exact hi.of
  · unfold wordAt; rw [hm]; exact h.spill₁
  · unfold wordAt; rw [hm]; exact h.spill₂
  · rw [hm]; exact h.frame

theorem next_sound (hc : next w k i = some l) (hs : CorePre w s) (ht : CorePre w t)
    (hu : Ready w s k.ptr u) (hv : Ready w t k.ptr v) (eq : Equal w s t k u v) :
    ∃ u' v', Rind.X86_64.exec i u = some u' ∧ Rind.X86_64.exec i v = some v' ∧
      Ready w s l.ptr u' ∧ Ready w t l.ptr v' ∧ Equal w s t l u' v' := by
  unfold next at hc
  split at hc
  · rename_i p r
    obtain ⟨hh, rfl⟩ := ite_some hc
    obtain ⟨⟨hp, hw⟩, hr⟩ := and_pub hh |>.imp_left and_pub
    obtain ⟨he, hu'⟩ := hu.write hs hp hw hr r
    obtain ⟨hf, hv'⟩ := hv.write ht hp hw hr r
    exact ⟨_, _, he, hf, hu', hv', eq.write hs ht hp r⟩
  · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hc
    obtain ⟨b, hb, _, hg, b', hb', rfl⟩ := hc
    have hsp : b.regs.contains .rsp := by
      simp only [guard] at hg
      split at hg
      · assumption
      · contradiction
    obtain ⟨u', he, hu', hm⟩ := hu.calc hs hb hsp
    obtain ⟨v', hf, hv', hn⟩ := hv.calc ht hb hsp
    refine ⟨_, _, he, hf, hu', hv', values_sound hb' eq.regs ?_ he hf, ?_⟩
    · intro p hi hp
      simp only [knownWord, hi, Bool.and_eq_true, List.contains_iff_mem] at hp
      obtain ⟨fit, e⟩ := eq.mem _ hp.2
      rw [hu.ea fit (by simpa using hp.1), hv.ea fit (by simpa using hp.1)]
      exact e
    · intro p hp
      simp only [get, hm, hn]
      exact eq.mem _ hp

theorem together {xs : List Ins} (hc : xs.foldlM (next w) k = some l)
    (hs : CorePre w s) (ht : CorePre w t)
    (hu : Ready w s k.ptr u) (hv : Ready w t k.ptr v) (eq : Equal w s t k u v) :
    ∃ u' v' a b, execBlock I xs u = some (u', a) ∧ execBlock I xs v = some (v', b) ∧
      Ready w s l.ptr u' ∧ Ready w t l.ptr v' ∧ Equal w s t l u' v' := by
  induction xs generalizing u v k with
  | nil =>
    simp only [List.foldlM, pure, Option.some.injEq] at hc
    subst l
    exact ⟨u, v, [], [], rfl, rfl, hu, hv, eq⟩
  | cons i xs ih =>
    simp only [List.foldlM, bind, Option.bind_eq_some_iff] at hc
    obtain ⟨k', h, hc⟩ := hc
    obtain ⟨u', v', he, hf, hu', hv', eq'⟩ := next_sound h hs ht hu hv eq
    obtain ⟨u'', v'', a, b, hu'', hv'', rest⟩ := ih hc hu' hv' eq'
    refine ⟨u'', v'', (I.addrs i u).map Leak.addr ++ a, (I.addrs i v).map Leak.addr ++ b, ?_, ?_, rest⟩
    · rw [execBlock, show I.exec i u = some u' from he]; simp only [hu'', Option.map_some]
    · rw [execBlock, show I.exec i v = some v' from hf]; simp only [hv'', Option.map_some]

end rind.x86_64.mixAdd
