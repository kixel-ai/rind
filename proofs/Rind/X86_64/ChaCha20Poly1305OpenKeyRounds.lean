module
public import Rind.X86_64.ChaCha20Poly1305Entry
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec
open rind.spec.chacha20stream (bump keyBlock ksOf clampW)
open rind.spec.poly1305 (padBlocks leNum)
open VG.Spec.Poly1305 (bytesAt)
open rind.chacha20poly1305mem
open Rind.X86_64.ChaCha20Poly1305

namespace rind.x86_64.chacha20poly1305asm.Entry

open WideFeed (Block)

variable {s t u : S} {b : Buffer} {st : Block} {n : Nat} {kp r0 r1 : Addr}
  {key aad : List VG.Byte} {rest : List Region}

/-!
# Open's initial ChaCha20 loop

Only one register group is live here. The high AVX2 lane already
starts the data stream while the low lane derives the one-time key.
-/

def openRound (p : Bool) (g : State) :=
  let half := if p then halfOutY else halfOut
  decR (half diagV (half colV g .xmm0 .xmm4 .xmm8 .xmm12 .xmm3)
    .xmm0 .xmm4 .xmm8 .xmm12 .xmm3) .r10

def loopBody (p : Bool) := if p then OpenAvx2.initRounds else OpenSse.initRounds
def masks (p : Bool) := if p then MasksY else Masks
def leaks (g : State) := maskTrace g ++ maskTrace g

private theorem once (p : Bool) (s : S) (hm : masks p s.vg) :
    execBlock I (loopBody p) s = some ({s with vg := openRound p s.vg},leaks s.vg) := by
  cases p
  · change Masks _ at hm
    simp only [loopBody,Bool.false_eq_true,↓reduceIte,OpenSse.initRounds,execBlock_append (M := I),
      colSse_eq,diagSse_eq,ne_eq,reduceCtorEq,not_false_eq_true,masks_halfOut,hm,Option.bind_some,
      Option.map_some,maskTrace_halfOut,openRound,leaks]
    rw [dec_eq]; simp only [Option.map_some,List.append_nil]
  · change MasksY _ at hm
    simp only [loopBody,↓reduceIte,OpenAvx2.initRounds,execBlock_append (M := I),
      colAvx2_eq,diagAvx2_eq,ne_eq,reduceCtorEq,not_false_eq_true,masksY_halfOutY,hm,Option.bind_some,
      Option.map_some,maskTrace_halfOutY,openRound,leaks]
    rw [dec_eq]; simp only [Option.map_some,List.append_nil]

def first (p : Bool) (g : State) (st : Block) (f : Block → Block) :=
  Rows g .xmm0 .xmm4 .xmm8 .xmm12 (f st) ∧
  (p → g.ymmHi .xmm0 = row (f (bump st 1)) 0 ∧ g.ymmHi .xmm4 = row (f (bump st 1)) 1 ∧
    g.ymmHi .xmm8 = row (f (bump st 1)) 2 ∧ g.ymmHi .xmm12 = row (f (bump st 1)) 3)

private theorem iterate (p : Bool) (g : State) (len : st.length = 16) (init : first p g st id) (j : Nat) :
    first p ((openRound p)^[j] g) st (chacha20.innerBlock^[j]) := by
  induction j with
  | zero => exact init
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have h : (chacha20.innerBlock^[j] st).length = 16 := by rw [iterate_length,len]
    have k : (chacha20.innerBlock^[j] (bump st 1)).length = 16 := by
      rw [iterate_length,chacha20stream.bump_length,len]
    unfold first
    have left := quad_rows _ h _ _ _ _ ih.1
    constructor
    · rw [Function.iterate_succ_apply']
      cases p <;> exact left
    · intro hp
      have right := quad_rows _ k _ _ _ _ (ih.2 hp)
      subst p
      rw [Function.iterate_succ_apply']
      exact right

theorem count_frame {f : State → State} (hf : ∀ g, novec (f g) = decR (novec g) .r10) (s : S) :
    Setup s {s with vg := f^[10] s.vg} ∧ (f^[10] s.vg).mem = s.vg.mem := by
  have keep (r : Reg) (ne : r ≠ .r10) := frame_iter hf 10 s.vg r ne
  obtain ⟨bp,mem,syms⟩ := keep .rbp (by decide)
  refine ⟨Setup.same ⟨bp,(keep _ (by decide)).1,?_,?_,syms,rfl,?_⟩ (fun r h => (keep r h).1) mem,mem⟩
  · exact iter_eq_of (f := f) State.rd (fun g => by have z := congrArg State.rd (hf g); exact z) 10 s.vg
  · exact iter_eq_of (f := f) State.wr (fun g => by have z := congrArg State.wr (hf g); exact z) 10 s.vg
  · exact iter_eq_of (f := f) State.mxcsr (fun g => by have z := congrArg State.mxcsr (hf g); exact z) 10 s.vg

theorem open_rounds (p : Bool) (len : st.length = 16) (hm : masks p s.vg)
    (ten : s.vg.gpr .r10 = 10) (init : first p s.vg st id) :
    ∃ t, Runs (.loop (.block (loopBody p)) (.vg .ne)) s t ∧ Setup s t ∧ t.vg.mem = s.vg.mem ∧
      first p t.vg st (chacha20.innerBlock^[10]) := by
  have e := rounds_loop (f := openRound p) (tr := leaks) (P := masks p) (once p)
    (fun g h => by cases p <;> simp [masks,openRound] at h ⊢ <;> exact h)
    (fun g => by cases p <;> rfl) (fun g => by cases p <;> exact ⟨rfl,rfl⟩) s hm ten
  have frame := count_frame (f := openRound p) (fun g => by cases p <;> rfl) s
  exact ⟨_,⟨_,e⟩,frame.1,frame.2,iterate p s.vg len init 10⟩

end rind.x86_64.chacha20poly1305asm.Entry
