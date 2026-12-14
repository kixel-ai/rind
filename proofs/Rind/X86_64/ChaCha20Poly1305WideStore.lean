module
public import Rind.X86_64.ChaCha20Poly1305WideGroups
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad
open rind.spec.chacha20stream (bump keyBlock ksOf)
open Rind.X86_64.ChaCha20Poly1305

/-!
# Writing the first three groups on the widest paths

Both SSE4.1 paths spill before their first store. Seal saves XMM14
twice. AVX2 uses the same store sequence in its two widest tails.
The final group remains in registers for the variable-length XOR.
-/

namespace rind.x86_64.chacha20poly1305asm.WideStore

open WideFeed (Block)
open Batch (At)
open Interleave.Small (get words)

variable {s t u : S} {b : Buffer} {st : Block} {i j n : Nat}
  {kp r0 r1 : Addr} {key aad : List VG.Byte} {rest : List Region}

def temp (isSeal : Bool) := if isSeal then XReg.xmm14 else XReg.xmm12

def saves (isSeal : Bool) : List Ins :=
  let op := save false (temp isSeal)
  if isSeal then [op,op] else [op]

def sse (isSeal : Bool) :=
  let load := [reload false (temp isSeal)]
  saves isSeal ++ (serial (temp isSeal) 0 freed ++
    (if isSeal then load ++ middle false else middle false ++ load))

def avx := [save true .xmm0] ++ ((packed ++ [reload true .xmm0]) ++ middle true)

example : (OpenSse.tail256Hash_1.drop 16).take 38 = sse false ∧
    (SealSse.mainRounds_2.drop 16).take 39 = sse true ∧
    (OpenAvx2.tail512Done.drop 16).take 38 = avx ∧
    (SealAvx2.tail512RoundsAnd2xhash_2.drop 16).take 38 = avx := ⟨rfl,rfl,rfl,rfl⟩

private theorem saves_eq (isSeal : Bool) (layout : Layout s) (frame : b.Frame s kp r0 r1 key aad rest) :
    ∃ w, execBlock I (saves isSeal) s = some (spilled false s (temp isSeal), w) := by
  have e := save_eq layout frame false (temp isSeal)
  cases isSeal
  · exact ⟨_, e⟩
  · let u := spilled false s .xmm14
    have f := scratch layout false .xmm14
    have run := save_eq (layout.after f.toControl) (frame.refresh f) false .xmm14
    have idem {w : Nat} (m : Mem) (a : Addr) (v : BitVec w) :
        (m.writeW a v).writeW a v = m.writeW a v := by
      funext x
      simp only [Mem.writeW, Mem.write]
      split <;> rfl
    have eq : spilled false u .xmm14 = u := by
      exact congrArg (fun mm => {s with vg := s.vg.withMem mm})
        (idem s.vg.mem (spillAt s.vg 80) (s.vg.xmm .xmm14))
    rw [show spilled false (spilled false s .xmm14) .xmm14 = _ from eq] at run
    exact ⟨_, execBlock_append_of e run⟩

private theorem sse_rows (rows : WideFeed.four s.vg st i keyBlock)
    (keep : ∀ x ≠ XReg.xmm12, t.vg.xmm x = s.vg.xmm x) :
    get false .third t.vg = words (keyBlock (bump st (i+2))) ∧
    get false .second t.vg = words (keyBlock (bump st (i+3))) := by
  obtain ⟨_, ⟨a,c,d,e⟩, ⟨f,g,h,k⟩, _⟩ := rows
  simp [Interleave.Small.get, Interleave.Small.lane, Interleave.Group.apply, words, keep, a,c,d,e,f,g,h,k]

private theorem finish_sse (isSeal : Bool) (h : At b (64*i) 0 s) (layout : Layout s)
    (frame : b.Frame s kp r0 r1 key aad rest) (slot : Saved false s (temp isSeal) s)
    (fit : 64*i+192 ≤ b.len) (len : st.length = 16) (ks : b.ks = ksOf st n)
    (rows : WideFeed.four s.vg st i keyBlock) :
    let load := [reload false (temp isSeal)]
    ∃ t w, execBlock I (serial (temp isSeal) 0 freed ++
      (if isSeal then load ++ middle false else middle false ++ load)) s = some (t,w) ∧
      At b (64*i) 192 t ∧ Buffer.Keeps s t ∧ OpenXor.GroupRows false t.vg st (i+3) := by
  intro load
  obtain ⟨u, _, e, hu, f, same⟩ := first_sse h (by omega) (temp isSeal) (by cases isSeal <;> decide) len ks rows.1
  cases isSeal
  · obtain ⟨a,c⟩ := sse_rows rows same
    obtain ⟨v, _, run, hv, g, unchanged⟩ := middle_sse hu fit len ks a c
    obtain ⟨t, _, last, ht, keep, saved, _, other⟩ := unspill slot layout frame h (f.trans g) hv
    refine ⟨t, _, execBlock_append_of e (execBlock_append_of run last), ht, keep, ?_⟩
    intro hi ok
    cases hi
    · apply Eq.trans _ (OpenXor.wide_sse rows false ok)
      simp only [Interleave.Small.get, Interleave.Small.lane, Interleave.Group.apply, Bool.false_eq_true,
        ↓reduceIte, Prod.mk.injEq] at unchanged ⊢
      exact ⟨(other _ (by decide)).1.trans (unchanged.1.trans (same _ (by decide))),
        (other _ (by decide)).1.trans (unchanged.2.1.trans (same _ (by decide))),
        (other _ (by decide)).1.trans (unchanged.2.2.1.trans (same _ (by decide))), saved⟩
    · contradiction
  · obtain ⟨v, _, last, hv, g, saved, _, other⟩ := unspill slot layout frame h f hu
    have eq : v.vg.xmm = s.vg.xmm := by
      funext x
      by_cases ne : x = temp true
      · rw [ne]; exact saved
      exact (other x ne).1.trans (same x ne)
    obtain ⟨a,c⟩ := sse_rows (t := v) rows (fun x _ => congrFun eq x)
    obtain ⟨t, _, run, ht, keep, unchanged⟩ := middle_sse hv fit len ks a c
    refine ⟨t, _, execBlock_append_of e (execBlock_append_of last run), ht, g.trans keep, ?_⟩
    intro hi ok
    cases hi
    · rw [unchanged, Interleave.Small.get, eq]; exact OpenXor.wide_sse rows false ok
    · contradiction

theorem sse_eq (isSeal : Bool) (h : b.Cursor (64*i) s) (layout : Layout s)
    (frame : b.Frame s kp r0 r1 key aad rest) (fit : 64*i+192 ≤ b.len) (len : st.length = 16)
    (ks : b.ks = ksOf st n) (rows : WideFeed.four s.vg st i keyBlock) :
    let u := spilled false s (temp isSeal)
    ∃ t w, execBlock I (sse isSeal) s = some (t,w) ∧ At (b.refresh s u) (64*i) 192 t ∧
      Buffer.Keeps u t ∧ OpenXor.GroupRows false t.vg st (i+3) := by
  intro u
  obtain ⟨_, e⟩ := saves_eq isSeal layout frame
  obtain ⟨f, atU, fu⟩ := borrow false (temp isSeal) h layout frame
  obtain ⟨t, _, run, out⟩ := finish_sse isSeal atU (layout.after f.toControl) fu
    (saved false s (temp isSeal)) fit len (n := n) ks rows
  exact ⟨t, _, execBlock_append_of e run, out⟩

theorem avx_eq (h : b.Cursor (64*i) s) (layout : Layout s) (frame : b.Frame s kp r0 r1 key aad rest)
    (fit : 64*i+384 ≤ b.len) (len : st.length = 16) (ks : b.ks = ksOf st n)
    (rows : WideFeed.eight s.vg st i keyBlock) :
    let u := spilled true s .xmm0
    ∃ t w, execBlock I avx s = some (t,w) ∧ At (b.refresh s u) (64*i) 384 t ∧
      Buffer.Keeps u t ∧ OpenXor.GroupRows true t.vg st (i+6) := by
  intro u
  have e := save_eq layout frame true .xmm0
  obtain ⟨f, atU, fu⟩ := borrow true .xmm0 h layout frame
  obtain ⟨v, _, run, hv, g, next⟩ := avx_pair atU (layout.after f.toControl) fu (saved true s .xmm0)
    (by change 64*i+128 ≤ b.len; omega) len (n := n) ks rows
  obtain ⟨t, _, more, ht, keep, live⟩ := Batch.run (p := true) (i := i+2) hv [.third,.second] (by simp)
    fit len (n := n) ks (by omega) next
  exact ⟨t, _, execBlock_append_of e (execBlock_append_of run more), ht, g.trans keep, live⟩

end rind.x86_64.chacha20poly1305asm.WideStore

/-- info: 'rind.x86_64.chacha20poly1305asm.WideStore.sse_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.WideStore.sse_eq

/-- info: 'rind.x86_64.chacha20poly1305asm.WideStore.avx_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.WideStore.avx_eq
