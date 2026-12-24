module
public import Rind.X86_64.ChaCha20Ssse3Tail
@[expose] public section

/-! Branch and address trace of the complete Linux four-way SSSE3 routine.
The graph has a back edge to the reload and forward edges to the shared
byte loop. Check a public-register invariant on each edge, using VG's
structured execution and the x86 taint theorem inside each piece. -/

open VG VG.X86_64 Rind.X86_64.ChaCha20Ssse3 rind.x86_64.taint rind.x86_64.asm

namespace rind.x86_64.chacha20ssse3

def names := [rotName, zeroName]

/-- The lengths and pointers are public. The vector registers and all memory
may differ. Only the three exact-block exits use flags from another piece. -/
def publicAt : Option Label → Taint
  | some .start => entry [.rcx, .rdx, .rsp, .rsi, .rdi, .r8]
  | some .done | none => entry [.r9, .rsp]
  | some .bytes => tailStart.set .r9 true
  | some l =>
    let a := entry [.rcx, .rdx, .rsp, .rsi, .rdi, .r9, .r10, .r11]
    match l with
    | .one | .two | .three => a.flags false true
    | _ => a

def edges (a : Taint) : Exit → Bool
  | .go dst => (publicAt (some dst)).le a
  | .branch c t f => condPub a c && (publicAt (some t)).le a && (publicAt (some f)).le a
  | .ret => (publicAt none).le a

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem checked (l : Label) :
    ((check names (piece l).1 (publicAt (some l))).map fun a => edges a (piece l).2) = some true := by
  cases l <;> decide +kernel

theorem next_agree {a : Taint} {s u : S} {e : Exit} {b : List Leak} {dst : Option Label}
    (h : edges a e = true) (ha : Agree names a s u) (hn : e.next s = some (b, dst)) :
    e.next u = some (b, dst) ∧ Agree names (publicAt dst) s u := by
  cases e with
  | go d =>
    simp only [Exit.next, Option.some.injEq, Prod.mk.injEq] at hn
    obtain ⟨rfl, rfl⟩ := hn
    exact ⟨rfl, ha.mono h⟩
  | ret =>
    simp only [Exit.next, Option.some.injEq, Prod.mk.injEq] at hn
    obtain ⟨rfl, rfl⟩ := hn
    exact ⟨rfl, ha.mono h⟩
  | branch c t f =>
    simp only [edges, Bool.and_eq_true] at h
    refine ⟨by rw [Exit.next, ← eval_eq h.1.1 ha]; exact hn, ?_⟩
    simp only [Exit.next, Option.map_eq_some_iff, Prod.mk.injEq] at hn
    obtain ⟨dir, -, rfl, rfl⟩ := hn
    cases dir
    · exact ha.mono h.2
    · exact ha.mono h.1.2

/-- Public entry observations, in System V argument order, followed by
the stack pointer and the addresses of the two tables. -/
def Pub (s t : S) : Prop :=
  s.vg.gpr .rdi = t.vg.gpr .rdi ∧ s.vg.gpr .rsi = t.vg.gpr .rsi ∧
  s.vg.gpr .rdx = t.vg.gpr .rdx ∧ s.vg.gpr .rcx = t.vg.gpr .rcx ∧
  s.vg.gpr .r8 = t.vg.gpr .r8 ∧ s.vg.gpr .rsp = t.vg.gpr .rsp ∧
  s.vg.syms rotName = t.vg.syms rotName ∧ s.vg.syms zeroName = t.vg.syms zeroName

theorem agree_entry {s t : S} (h : Pub s t) : Agree names (publicAt (some .start)) s t := by
  obtain ⟨di, si, dx, cx, r8, sp, rot, zero⟩ := h
  refine Agree.of_agreeV ⟨fun r hr => ?_, fun hf => absurd hf (by decide),
    fun hf => absurd hf (by decide), ?_⟩ rfl
  · cases r <;> first | assumption | exact absurd hr (by decide)
  · simp [names, rot, zero]

/-- The invariant at the shared byte loop implies the tail proof's
public-index hypothesis, including the zeroed R10. -/
theorem agree_bytes {s t : S} (h : Agree names (publicAt (some .bytes)) s t) : TailPub s t :=
  ⟨h.1.gpr (by decide), h.1.gpr (by decide), h.1.gpr (by decide), h.1.gpr (by decide), h.1.gpr (by decide)⟩

/-- Equal traces up to REP RET, including every direction of the inner,
outer and partial-block loops. -/
theorem trace_agree {l : Option Label} {s u : S} {t : List Leak} (run : Run l s t u)
    {s' u' : S} {t' : List Leak} (pub : Agree names (publicAt l) s s') (run' : Run l s' t' u') :
    t = t' ∧ Agree names (publicAt none) u u' := by
  induction run generalizing s' u' t' with
  | stop => cases run'; exact ⟨rfl, pub⟩
  | @step l s v u t b rest dst body next _ ih =>
    cases run' with
    | step body' next' rest' =>
      obtain ⟨a, hc, he⟩ := Option.map_eq_some_iff.mp (checked l)
      obtain ⟨rfl, ha⟩ := check_sound hc pub body body'
      obtain ⟨eq, hv⟩ := next_agree he ha next
      rw [eq] at next'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj next')
      obtain ⟨rfl, hu⟩ := ih hv rest'
      exact ⟨rfl, hu⟩

/-- Both executions agree on the return address's location, as well as all
previous addresses and branch directions. -/
theorem constant_time {s s' u u' : S} {t t' : List Leak}
    (pub : Pub s s')
    (run : Run (some .start) s t u) (run' : Run (some .start) s' t' u') :
    t ++ (I.retAddrs u).map Leak.addr = t' ++ (I.retAddrs u').map Leak.addr := by
  obtain ⟨rfl, hu⟩ := trace_agree run (agree_entry pub) run'
  change t ++ [.addr (u.vg.gpr .rsp)] = t ++ [.addr (u'.vg.gpr .rsp)]
  rw [hu.1.gpr (r := .rsp) (by decide)]

end rind.x86_64.chacha20ssse3

/-- info: 'rind.x86_64.chacha20ssse3.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20ssse3.constant_time
