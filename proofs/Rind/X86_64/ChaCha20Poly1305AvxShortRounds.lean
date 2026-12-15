module
public import Rind.X86_64.ChaCha20Poly1305AvxSeal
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
# Short AVX2 batches

Both directions run the same two or three pairs. Two pairs keep
their initial words in registers. Three spill only the counters.
-/

open Rind.X86_64.ChaCha20Poly1305.SealAvx2

def shortRows (three : Bool) (g : State) (st : Block) (f : Block → Block) :=
  Rows2 g .xmm0 .xmm4 .xmm8 .xmm12 (f (bump st 0)) (f (bump st 1)) ∧
  Rows2 g .xmm1 .xmm5 .xmm9 .xmm13 (f (bump st 2)) (f (bump st 3)) ∧
  (three → Rows2 g .xmm2 .xmm6 .xmm10 .xmm14 (f (bump st 4)) (f (bump st 5)))

def Initial192 (g : State) (st : Block) :=
  copies g st .xmm2 .xmm6 .xmm10 ∧
  g.xmm .xmm11 = row (bump st 0) 3 ∧ g.ymmHi .xmm11 = row (bump st 1) 3 ∧
  g.xmm .xmm15 = row (bump st 2) 3 ∧ g.ymmHi .xmm15 = row (bump st 3) 3

def Initial320 (g : State) (st : Block) :=
  g.xmm .xmm7 = row st 1 ∧ g.ymmHi .xmm7 = row st 1 ∧
  g.xmm .xmm11 = row st 2 ∧ g.ymmHi .xmm11 = row st 2

def ctrPair (st : Block) (i : Nat) := row (bump st (i+1)) 3 ++ row (bump st i) 3

def Stack320 (g : State) (st : Block) :=
  g.load256 (spillAt g 160) = some (ctrPair st 0) ∧
  g.load256 (spillAt g 192) = some (ctrPair st 2) ∧
  g.load256 (spillAt g 224) = some (ctrPair st 4)

def shortSaves : List Slot := [(160,.xmm12),(192,.xmm13),(224,.xmm14)]

theorem prepare192 (h : Start s b aad rest) (len : st.length = 16) (pair : Pair s.vg st) :
    ∃ t w, execBlock I (upTo192.take 9) s = some (t,w) ∧ Setup s t ∧
      shortRows false t.vg st id ∧ Initial192 t.vg st := by
  have two : s.vg.load256 (kAt s.vg.syms 128) = some (ofDwords 2 0 0 0 ++ ofDwords 2 0 0 0) :=
    h.table.pair 8 (by decide)
  obtain ⟨⟨a,c,d,e⟩,a',c',d',e'⟩ := pair
  rw [execBlock_acc]
  vec_run [upTo192,List.take_succ_cons,List.take_zero,two,append_lo,append_hi,reduceCtorEq,
    e,e',first_step len,high_step len]
  refine ⟨_,_,rfl,Setup.vec ?_ rfl,?_⟩
  · simp only [novec_setV]
  · simp only [shortRows,Initial192,copies,Rows2,Rows,id_eq,xmm_setV,ymmHi_setV256,reduceCtorEq,
      ↓reduceIte,a,a',c,c',d,d',e,e',bump_zero _ len,fun n => fixed len n 0 (by decide),
      fun n => fixed len n 1 (by decide),fun n => fixed len n 2 (by decide),and_self,
      Bool.false_eq_true,false_implies]

theorem prepare320 (h : Start s b aad rest) (len : st.length = 16) (pair : Pair s.vg st) :
    ∃ t w, execBlock I (upTo320.take 10) s = some (t,w) ∧ Setup s t ∧
      shortRows true t.vg st id ∧ Initial320 t.vg st := by
  have two : s.vg.load256 (kAt s.vg.syms 128) = some (ofDwords 2 0 0 0 ++ ofDwords 2 0 0 0) :=
    h.table.pair 8 (by decide)
  obtain ⟨⟨a,c,d,e⟩,a',c',d',e'⟩ := pair
  rw [execBlock_acc]
  vec_run [upTo320,List.take_succ_cons,List.take_zero,two,append_lo,append_hi,reduceCtorEq,
    e,e',first_step len,high_step len]
  refine ⟨_,_,rfl,Setup.vec ?_ rfl,?_⟩
  · simp only [novec_setV]
  · simp only [shortRows,Initial320,Rows2,Rows,id_eq,xmm_setV,ymmHi_setV256,reduceCtorEq,
      ↓reduceIte,a,a',c,c',d,d',e,e',bump_zero _ len,fun n => fixed len n 0 (by decide),
      fun n => fixed len n 1 (by decide),fun n => fixed len n 2 (by decide),and_self,
      true_implies]

theorem start192 (h : Start s b aad rest) (len : st.length = 16) (pair : Pair s.vg st) :
    ∃ t, Runs (.block upTo192) s t ∧ Setup s t ∧ t.vg.gpr .r10 = 10 ∧
      shortRows false t.vg st id ∧ Initial192 t.vg st := by
  obtain ⟨v,_,e,f,rows,init⟩ := prepare192 h len pair
  let t := {v with vg := v.vg.setReg .r10 10}
  have run : execBlock I count v = some (t,[]) := rfl
  refine ⟨t,⟨_,Exec.block (execBlock_append_of e run)⟩,
    f.trans (Setup.same ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ ?_ rfl),rfl,rows,init⟩
  intro r hr
  simp [t,hr]

theorem start320 (h : Start s b aad rest) (len : st.length = 16) (pair : Pair s.vg st) :
    ∃ t, Runs (.block upTo320) s t ∧ Setup s t ∧ t.vg.gpr .r10 = 10 ∧
      shortRows true t.vg st id ∧ Initial320 t.vg st ∧ Stack320 t.vg st := by
  obtain ⟨v,_,e,f,rows,init⟩ := prepare320 h len pair
  obtain ⟨t,_,run,k,ten,lo,hi,saved,_⟩ := save (h.after f) true shortSaves (by unfold Valid; decide) (by decide)
  have out : shortRows true t.vg st id := by unfold shortRows Rows2 Rows; rw [lo,hi]; exact rows
  have ht := h.after (f.trans k)
  refine ⟨t,⟨_,Exec.block (execBlock_append_of e run)⟩,f.trans k,ten,out,?_,
    ht.load256 (by decide) ?_,ht.load256 (by decide) ?_,ht.load256 (by decide) ?_⟩
  · unfold Initial320; rw [lo,hi]; exact init
  · exact (saved (160,.xmm12) (by decide)).trans
      (congrArg₂ (fun a b : BitVec 128 => a ++ b) out.1.2.2.2.2 out.1.1.2.2.2)
  · exact (saved (192,.xmm13) (by decide)).trans
      (congrArg₂ (fun a b : BitVec 128 => a ++ b) out.2.1.2.2.2.2 out.2.1.1.2.2.2)
  · exact (saved (224,.xmm14) (by decide)).trans
      (congrArg₂ (fun a b : BitVec 128 => a ++ b) (out.2.2 rfl).2.2.2.2 (out.2.2 rfl).1.2.2.2)


theorem rounds192 (h : Start s b aad rest) (len : st.length = 16) (pair : Pair s.vg st) :
    ∃ t, Runs (.seq (.block upTo192) (.loop (.block upTo192Rounds) (.vg .ne))) s t ∧ Setup s t ∧
      shortRows false t.vg st (chacha20.innerBlock^[10]) ∧ Initial192 t.vg st := by
  obtain ⟨v,setup,f,ten,rows,init⟩ := start192 h len pair
  have loop := upTo192Rounds_loop v ((h.after f).table.masks .a128) ten
  obtain ⟨g,_⟩ := count_frame novec_upTo192RoundsOut v
  have size (i : Nat) := (chacha20stream.bump_length st i).trans len
  have out := rows_upTo192RoundsOut_iter v.vg _ _ _ _ (size 0) (size 1) (size 2) (size 3)
    rows.1 rows.2.1 10
  have same := vec_upTo192RoundsOut_iter 10 v.vg
  refine ⟨_,setup.seq ⟨_,loop⟩,f.trans g,⟨out.1,out.2,by simp⟩,?_⟩
  · unfold Initial192 copies
    rw [(same .xmm2 (by decide)).1,(same .xmm2 (by decide)).2,
      (same .xmm6 (by decide)).1,(same .xmm6 (by decide)).2,
      (same .xmm10 (by decide)).1,(same .xmm10 (by decide)).2,
      (same .xmm11 (by decide)).1,(same .xmm11 (by decide)).2,
      (same .xmm15 (by decide)).1,(same .xmm15 (by decide)).2]
    exact init

theorem rounds320 (h : Start s b aad rest) (len : st.length = 16) (pair : Pair s.vg st) :
    ∃ t, Runs (.seq (.block upTo320) (.loop (.block upTo320Rounds) (.vg .ne))) s t ∧ Setup s t ∧
      shortRows true t.vg st (chacha20.innerBlock^[10]) ∧ Initial320 t.vg st ∧ Stack320 t.vg st := by
  obtain ⟨v,setup,f,ten,rows,init,ctr⟩ := start320 h len pair
  have loop := upTo320Rounds_loop v ((h.after f).table.masks .a128) ten
  obtain ⟨g,mem⟩ := count_frame novec_upTo320RoundsOut v
  have size (i : Nat) := (chacha20stream.bump_length st i).trans len
  have out := rows_upTo320RoundsOut_iter v.vg _ _ _ _ _ _ (size 0) (size 1) (size 2) (size 3)
    (size 4) (size 5) rows.1 rows.2.1 (rows.2.2 rfl) 10
  have same := vec_upTo320RoundsOut_iter 10 v.vg
  refine ⟨_,setup.seq ⟨_,loop⟩,f.trans g,⟨out.1,out.2.1,fun _ => out.2.2⟩,?_,?_⟩
  · unfold Initial320
    rw [(same .xmm7 (by decide)).1,(same .xmm7 (by decide)).2,
      (same .xmm11 (by decide)).1,(same .xmm11 (by decide)).2]
    exact init
  · have bp := g.bp
    have rd := g.rd
    have wr := g.wr
    dsimp only at bp rd wr
    unfold Stack320 State.load256 spillAt
    rw [mem,bp,rd,wr]
    exact ctr

end rind.x86_64.chacha20poly1305asm.Entry
