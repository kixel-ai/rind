module
public import Rind.X86_64.ChaCha20Poly1305SseOpen
public import Rind.X86_64.ChaCha20Poly1305WideFrame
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
# Initial SSE4.1 seal batch

The full-width batch lemmas start at i+1. To include counter zero
we use the predecessor modulo the 32-bit counter width. This index
is used only for the state words, never as a byte displacement.
-/

def base : Nat := 2^32-1

theorem offset (st : Block) (i : Nat) : bump st (base+(i+1)) = bump st i := by
  have eq : BitVec.ofNat 32 (base+(i+1)) = BitVec.ofNat 32 i := by unfold base; bv_omega
  rw [bump,eq]; rfl

theorem fixed (len : st.length = 16) (n j : Nat) (hj : j < 3) : row (bump st n) j = row st j := by
  simp only [row,chacha20stream.bump_get st len]
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]

theorem advance (len : st.length = 16) (i n : Nat) :
    XBinOp.eval .paddd (row (bump st i) 3) (ofDwords (BitVec.ofNat 32 n) 0 0 0) =
      row (bump st (i+n)) 3 := by
  simp only [row,Nat.reduceMul,Nat.reduceAdd,paddd_W,chacha20stream.bump_get st len,
    show (13 : Nat) ≠ 12 by decide,show (14 : Nat) ≠ 12 by decide,show (15 : Nat) ≠ 12 by decide,
    ↓reduceIte,show ∀ x : BitVec 32, x + 0 = x from BitVec.add_zero,BitVec.add_assoc,BitVec.ofNat_add]

def ssePrepare := (SealSse.entry0_1.drop 4).take 15

def sseSaves : List Slot := [(48,.xmm4),(64,.xmm8),(96,.xmm12),(112,.xmm13),(128,.xmm14),(144,.xmm15)]

def four (g : State) (st : Block) (f : Block → Block) :=
  Rows4 g (f st) (f (bump st 1)) (f (bump st 2)) (f (bump st 3))

theorem four_eq (g : State) (len : st.length = 16) (f : Block → Block) :
    WideFeed.four g st base f = four g st f := by
  rw [WideFeed.four,offset st 0,offset st 1,offset st 2,offset st 3,bump_zero _ len]; rfl

theorem sse_prepare (h : Start s b aad rest) (len : st.length = 16)
    (rows : Rows s.vg .xmm0 .xmm4 .xmm8 .xmm12 st) :
    ∃ t w, execBlock I ssePrepare s = some (t,w) ∧ Setup s t ∧ four t.vg st id := by
  have al := h.table.align 112 16 (.inl rfl) (by decide)
  have one : s.vg.load128 (kAt s.vg.syms 112) = some (ofDwords 1 0 0 0) := h.table.load 7 (by decide)
  have step (i : Nat) : XBinOp.eval .paddd (row (bump st i) 3) (ofDwords 1 0 0 0) =
      row (bump st (i+1)) 3 := advance len i 1
  have firstStep := step 0
  rw [bump_zero _ len] at firstStep
  obtain ⟨a,c,d,e⟩ := rows
  rw [execBlock_acc]
  vec_run [ssePrepare,SealSse.entry0_1,List.drop_succ_cons,List.drop_zero,List.take_succ_cons,
    List.take_zero,one,al,reduceCtorEq,a,c,d,e,firstStep,step 1,step 2]
  refine ⟨_,_,rfl,Setup.vec ?_ rfl,?_⟩
  · simp only [novec_setXmm]
  · simp only [four,Rows4,Rows,id_eq,xmm_setXmm,reduceCtorEq,↓reduceIte,a,c,d,
      fun n => fixed len n 0 (by decide),fun n => fixed len n 1 (by decide),
      fun n => fixed len n 2 (by decide),and_self]

theorem sse_slots (h : Start s b aad rest) (len : st.length = 16) (sigma : row st 0 = Table.lane 0)
    (saved : Saved false s.vg sseSaves) (rows : four s.vg st id) : WideFeed.SseSlots s.vg st base := by
  obtain ⟨w,x,y,z⟩ := rows
  refine ⟨by rw [sigma]; exact h.table.load 0 (by decide),h.table.align _ _ (.inl rfl) (by decide),
    h.load128 (by decide) ?_,h.load128 (by decide) ?_,h.load128 (by decide) ?_,
    h.load128 (by decide) ?_,h.load128 (by decide) ?_,h.load128 (by decide) ?_,?_⟩
  · exact (saved (48,.xmm4) (by decide)).trans (z.2.1.trans (fixed len 3 1 (by decide)))
  · exact (saved (64,.xmm8) (by decide)).trans (z.2.2.1.trans (fixed len 3 2 (by decide)))
  · rw [offset st 0,bump_zero _ len]
    exact (saved (144,.xmm15) (by decide)).trans w.2.2.2
  · rw [offset st 1]
    exact (saved (128,.xmm14) (by decide)).trans x.2.2.2
  · rw [offset st 2]
    exact (saved (112,.xmm13) (by decide)).trans y.2.2.2
  · rw [offset st 3]
    exact (saved (96,.xmm12) (by decide)).trans z.2.2.2
  · intro o ho
    apply h.layout.align _ _ (.inl rfl)
    simp at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem sse_start (h : Start s b aad rest) (d : Data s.vg st) :
    ∃ t, Runs (.block SealSse.entry0_1) s t ∧ Setup s t ∧ t.vg.gpr .r10 = 10 ∧
      four t.vg st id ∧ WideFeed.SseSlots t.vg st base := by
  obtain ⟨v,_,e,f,rows⟩ := sse_load h d
  obtain ⟨u,_,copy,g,live⟩ := sse_prepare (h.after f) d.len rows
  obtain ⟨t,_,run,k,ten,lo,_,saved,_⟩ := save (h.after (f.trans g)) false sseSaves
    (by unfold Valid; decide) (by decide)
  have out : four t.vg st id := by unfold four Rows4 Rows; rw [lo]; exact live
  have full := (f.trans g).trans k
  exact ⟨t,⟨_,Exec.block (execBlock_append_of (execBlock_append_of e copy) run)⟩,full,ten,out,
    sse_slots (h.after full) d.len d.sigma saved out⟩

theorem sse_rounds (h : Start s b aad rest) (len : st.length = 16) (ten : s.vg.gpr .r10 = 10)
    (rows : four s.vg st id) (slots : WideFeed.SseSlots s.vg st base) :
    ∃ t, Runs (.loop (.block SealSse.initRounds) (.vg .ne)) s t ∧ Setup s t ∧
      WideFeed.four t.vg st base (chacha20.innerBlock^[10]) ∧ WideFeed.SseSlots t.vg st base := by
  have wr : InRegions s.vg.wr (spillAt s.vg 80) 16 := h.slot _ _ (by decide)
  have spill : Spill s.vg :=
    ⟨h.layout.align _ _ (.inl rfl) (by decide),wr,inRegions_rw wr,
      h.layout.constant (by decide) (h.layout.stack (by decide)) (by decide),
      h.layout.constant (by decide) (h.layout.stack (by decide)) (by decide)⟩
  have e := initRoundsSse_loop s (h.table.masks .s64) spill ten
  let t := {s with vg := initRoundsSseOut^[10] s.vg}
  have gpr (r : Reg) (ne : r ≠ .r10) := (frame_initRoundsSseOut_iter 10 s.vg r ne).1
  obtain ⟨bp,syms,rd,wr',_⟩ := frame_initRoundsSseOut_iter 10 s.vg .rbp (by decide)
  obtain ⟨v,m⟩ := (frame_initRoundsSseOut_iter 9 s.vg .rbp (by decide)).2.2.2.2
  have changes : WideInit.Changes false s t :=
    ⟨⟨bp,gpr _ (by decide),rd,wr',syms,rfl,iter_eq_of (f := initRoundsSseOut) (·.mxcsr)
      (fun g => rfl) 10 s.vg⟩,.inr ⟨v,m⟩⟩
  refine ⟨t,⟨_,e⟩,Setup.of_scratch (changes.scratch h.layout) gpr,?_,
    changes.slots (st := st) (i := base) h.layout slots⟩
  rw [four_eq _ len]
  have size (i : Nat) := (chacha20stream.bump_length st i).trans len
  exact rows_initRoundsSseOut_iter s.vg _ _ _ _ len (size 1) (size 2) (size 3) rows 10

theorem sse_seal_feed (h : Start s b aad rest) (len : st.length = 16)
    (rows : WideFeed.four s.vg st base (chacha20.innerBlock^[10])) (slots : WideFeed.SseSlots s.vg st base) :
    ∃ t, Runs (.block SealSse.initRounds_1) s t ∧ Setup s t ∧ Stored t.vg.mem (t.vg.gpr .rbp) st ∧
      Previous false t.vg st 3 ∧ Interleave.Small.Blocks .s192 t.vg st 0 keyBlock := by
  obtain ⟨v,_,e,live,k,g,m⟩ := WideStore.add (p := false) (i := base) len slots rows
  have f := Setup.same k.control (fun r _ => congrFun g r) m
  change WideFeed.four v.vg st base keyBlock at live
  rw [four_eq _ len] at live
  obtain ⟨a,x,y,z⟩ := live
  obtain ⟨t,_,run,ft,stored,keep,outside⟩ := sse_clamp (h.after f) _ _ (by decide) a.1 a.2.1
  have prev : Previous false s.vg st 3 := by
    have last := slots.ctr4
    rw [offset st 3] at last
    exact ⟨slots.key0,slots.key1,last⟩
  refine ⟨t,⟨_,Exec.block (execBlock_append_of e run)⟩,f.trans ft,stored,
    previous (previous prev k.control (by intros; rw [m])) ft.toControl outside,?_⟩
  intro r _ hi ok
  cases hi
  · cases r
    · exact Prod.ext ((keep _ (by decide)).trans z.1) (Prod.ext ((keep _ (by decide)).trans z.2.1)
        (Prod.ext ((keep _ (by decide)).trans z.2.2.1) ((keep _ (by decide)).trans z.2.2.2)))
    · exact Prod.ext ((keep _ (by decide)).trans y.1) (Prod.ext ((keep _ (by decide)).trans y.2.1)
        (Prod.ext ((keep _ (by decide)).trans y.2.2.1) ((keep _ (by decide)).trans y.2.2.2)))
    · exact Prod.ext ((keep _ (by decide)).trans x.1) (Prod.ext ((keep _ (by decide)).trans x.2.1)
        (Prod.ext ((keep _ (by decide)).trans x.2.2.1) ((keep _ (by decide)).trans x.2.2.2)))
  · exact absurd (ok rfl) (by decide)

end rind.x86_64.chacha20poly1305asm.Entry
