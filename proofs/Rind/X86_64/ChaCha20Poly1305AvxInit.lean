module
public import Rind.X86_64.ChaCha20Poly1305AvxOpen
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
# The first eight seal blocks

Key copies reach the stack before the counters are incremented.
The later counter stores start beyond both copies.
-/

def copies (g : State) (st : Block) (a b c : XReg) :=
  g.xmm a = row st 0 ∧ g.ymmHi a = row st 0 ∧
  g.xmm b = row st 1 ∧ g.ymmHi b = row st 1 ∧
  g.xmm c = row st 2 ∧ g.ymmHi c = row st 2

def Replicated (g : State) (st : Block) :=
  copies g st .xmm0 .xmm4 .xmm8 ∧ copies g st .xmm1 .xmm5 .xmm9 ∧
  copies g st .xmm2 .xmm6 .xmm10 ∧ copies g st .xmm3 .xmm7 .xmm11 ∧
  g.xmm .xmm12 = row st 3 ∧ g.ymmHi .xmm12 = row (bump st 1) 3

def KeySlots (g : State) (st : Block) :=
  g.mem.readW (spillAt g 64) 256 = row st 1 ++ row st 1 ∧
  g.mem.readW (spillAt g 96) 256 = row st 2 ++ row st 2

theorem replicate_pair (h : Start s b aad rest) (len : st.length = 16) (pair : Pair s.vg st) :
    ∃ t w, execBlock I (SealAvx2.begin_2.take 11) s = some (t,w) ∧
      Setup s t ∧ Replicated t.vg st ∧ KeySlots t.vg st := by
  have al := h.layout.align 64 32 (.inr rfl) (by decide)
  have al' := h.layout.align 96 32 (.inr rfl) (by decide)
  have wr : InRegions s.vg.wr (spillAt s.vg 64) 32 := h.slot _ _ (by decide)
  have wr' : InRegions s.vg.wr (spillAt s.vg 96) 32 := h.slot _ _ (by decide)
  obtain ⟨⟨a,c,d,e⟩,a',c',d',e'⟩ := pair
  rw [fixed len 1 0 (by decide)] at a'
  rw [fixed len 1 1 (by decide)] at c'
  rw [fixed len 1 2 (by decide)] at d'
  let mm := (s.vg.mem.writeW (spillAt s.vg 64) (row st 1 ++ row st 1)).writeW
    (spillAt s.vg 96) (row st 2 ++ row st 2)
  have run : ∃ t w, execBlock I (SealAvx2.begin_2.take 11) s = some (t,w) ∧
      novec t.vg = novec (s.vg.withMem mm) ∧ t.lo = s.lo ∧ Replicated t.vg st := by
    rw [execBlock_acc]
    vec_run [SealAvx2.begin_2,List.take_succ_cons,List.take_zero,ea_rbp,gpr_setV,gpr_withMem,
      spillAt_fold,al,al',store256_setV,store256_withMem,store256_ok,wr,wr',State.ymm,
      xmm_withMem,ymmHi_withMem,reduceCtorEq,a,a',c,c',d,d']
    refine ⟨_,_,rfl,?_,rfl,?_⟩
    · simp only [novec_setV,mm]
    simp only [Replicated,copies,xmm_setV,ymmHi_setV256,xmm_withMem,ymmHi_withMem,reduceCtorEq,
      ↓reduceIte,a,a',c,c',d,d',e,e',and_self]
  obtain ⟨t,_,e,nv,lo,live⟩ := run
  have f : Setup {s with vg := s.vg.withMem mm} t := Setup.vec nv lo
  have mem : t.vg.mem = mm := congrArg State.mem nv
  refine ⟨t,_,e,Setup.of_scratch ⟨⟨f.bp,f.sp,f.rd,f.wr,f.syms,f.lo,f.mxcsr⟩,?_⟩ f.gpr,live,?_⟩
  · intro x hx
    rw [mem]
    unfold mm
    refine Eq.trans (b := (s.vg.mem.writeW (spillAt s.vg 64) (row st 1 ++ row st 1)) x) ?_ ?_
    · exact Mem.write_apply (Nat.not_lt.mpr (WideInit.outside_stack (o := 96) (w := 32)
        h.layout.base (by decide) (by decide) (by decide) hx).1)
    exact Mem.write_apply (Nat.not_lt.mpr (WideInit.outside_stack (o := 64) (w := 32)
      h.layout.base (by decide) (by decide) (by decide) hx).1)
  · have bp : t.vg.gpr .rbp = s.vg.gpr .rbp := f.bp
    unfold KeySlots
    rw [mem]
    simp only [mm,spillAt,bp]
    rw [readW_writeW_disj _ _ _ _ 256 (by bv_omega),readW_writeW_256,readW_writeW_256]
    trivial


def eight (g : State) (st : Block) (f : Block → Block) :=
  Rows8 g (f st) (f (bump st 1)) (f (bump st 2)) (f (bump st 3))
    (f (bump st 4)) (f (bump st 5)) (f (bump st 6)) (f (bump st 7))

theorem eight_eq (g : State) (len : st.length = 16) (f : Block → Block) :
    WideFeed.eight g st base f = eight g st f := by
  rw [WideFeed.eight,offset st 0,offset st 1,offset st 2,offset st 3,offset st 4,
    offset st 5,offset st 6,offset st 7,bump_zero _ len]; rfl

theorem expand_pair (h : Start s b aad rest) (len : st.length = 16) (live : Replicated s.vg st) :
    ∃ t w, execBlock I ((SealAvx2.begin_2.drop 11).take 4) s = some (t,w) ∧
      Setup s t ∧ t.vg.mem = s.vg.mem ∧ eight t.vg st id := by
  have two : s.vg.load256 (kAt s.vg.syms 128) = some (ofDwords 2 0 0 0 ++ ofDwords 2 0 0 0) :=
    h.table.pair 8 (by decide)
  obtain ⟨⟨a,b,c,d,e,f⟩,⟨g,i,j,k,l,m⟩,⟨o,p,q,r,u,w⟩,⟨x,y,z,aa,ab,ac⟩,lo,hi⟩ := live
  rw [execBlock_acc]
  vec_run [SealAvx2.begin_2,List.drop_succ_cons,List.drop_zero,List.take_succ_cons,List.take_zero,
    two,append_lo,append_hi,reduceCtorEq,lo,hi,first_step len,high_step len]
  refine ⟨_,_,rfl,Setup.vec ?_ rfl,rfl,?_⟩
  · simp only [novec_setV]
  · simp only [eight,Rows8,Rows2,Rows,id_eq,xmm_setV,ymmHi_setV256,reduceCtorEq,↓reduceIte,
      a,b,c,d,e,f,g,i,j,k,l,m,o,p,q,r,u,w,x,y,z,aa,ab,ac,
      fun n => fixed len n 0 (by decide),fun n => fixed len n 1 (by decide),
      fun n => fixed len n 2 (by decide),and_self]


def counters : List Slot := [(160,.xmm12),(192,.xmm13),(224,.xmm14),(256,.xmm15)]

theorem avx_slots (h : Start s b aad rest) (len : st.length = 16) (sigma : row st 0 = Table.lane 0)
    (keys : KeySlots s.vg st) (saved : Saved true s.vg counters) (rows : eight s.vg st id) :
    WideFeed.AvxSlots s.vg st base := by
  obtain ⟨w,x,y,z⟩ := rows
  refine ⟨by rw [sigma]; exact h.table.pair 0 (by decide),h.load256 (by decide) keys.1,
    h.load256 (by decide) keys.2,h.load256 (by decide) ?_,h.load256 (by decide) ?_,
    h.load256 (by decide) ?_,h.load256 (by decide) ?_⟩
  · refine (saved (256,.xmm15) (by decide)).trans ?_
    rw [offset st 0,offset st 1,bump_zero _ len]
    exact congrArg₂ (fun a b : BitVec 128 => a ++ b) w.2.2.2.2 w.1.2.2.2
  · refine (saved (224,.xmm14) (by decide)).trans ?_
    rw [offset st 2,offset st 3]
    exact congrArg₂ (fun a b : BitVec 128 => a ++ b) x.2.2.2.2 x.1.2.2.2
  · refine (saved (192,.xmm13) (by decide)).trans ?_
    rw [offset st 4,offset st 5]
    exact congrArg₂ (fun a b : BitVec 128 => a ++ b) y.2.2.2.2 y.1.2.2.2
  · refine (saved (160,.xmm12) (by decide)).trans ?_
    rw [offset st 6,offset st 7]
    exact congrArg₂ (fun a b : BitVec 128 => a ++ b) z.2.2.2.2 z.1.2.2.2

theorem avx_start (h : Start s b aad rest) (len : st.length = 16) (sigma : row st 0 = Table.lane 0)
    (pair : Pair s.vg st) :
    ∃ t, Runs (.block SealAvx2.begin_2) s t ∧ Setup s t ∧ t.vg.gpr .r10 = 10 ∧
      eight t.vg st id ∧ WideFeed.AvxSlots t.vg st base := by
  obtain ⟨v,_,e,f,live,keys⟩ := replicate_pair h len pair
  obtain ⟨u,_,copy,g,mem,rows⟩ := expand_pair (h.after f) len live
  obtain ⟨t,_,run,k,ten,lo,hi,saved,out⟩ := save (h.after (f.trans g)) true counters
    (by unfold Valid; decide) (by decide)
  have full := (f.trans g).trans k
  have atT : eight t.vg st id := by unfold eight Rows8 Rows2 Rows; rw [lo,hi]; exact rows
  have read (o : Int) (ok : (BitVec.ofInt 64 o).toNat ≤ 96) :
      t.vg.mem.readW (spillAt t.vg o) 256 = v.vg.mem.readW (spillAt v.vg o) 256 := by
    rw [spillAt,k.bp,g.bp,← mem]
    apply Mem.readW_congr
    intro i bound
    apply out
    intro a ha
    have valid : ∀ a ∈ counters, 160 ≤ pos a ∧ pos a ≤ 256 := by decide
    have limits := valid a ha
    unfold pos at limits
    change 32 ≤ ( _ - spillAt u.vg a.1).toNat
    unfold spillAt
    rw [g.bp]
    bv_omega
  exact ⟨t,⟨_,Exec.block (execBlock_append_of (execBlock_append_of e copy) run)⟩,full,ten,atT,
    avx_slots (h.after full) len sigma ⟨(read 64 (by decide)).trans keys.1,
      (read 96 (by decide)).trans keys.2⟩ saved atT⟩

theorem avx_rounds (h : Start s b aad rest) (len : st.length = 16) (ten : s.vg.gpr .r10 = 10)
    (rows : eight s.vg st id) (slots : WideFeed.AvxSlots s.vg st base) :
    ∃ t, Runs (.loop (.block SealAvx2.initRounds) (.vg .ne)) s t ∧ Setup s t ∧
      WideFeed.eight t.vg st base (chacha20.innerBlock^[10]) ∧ WideFeed.AvxSlots t.vg st base := by
  have wr : InRegions s.vg.wr (spillAt s.vg 128) 32 := h.slot _ _ (by decide)
  have spill : SpillY s.vg :=
    ⟨h.layout.align _ _ (.inr rfl) (by decide),wr,inRegions_rw wr,
      h.layout.constant (by decide) (h.layout.stack (by decide)) (by decide),
      h.layout.constant (by decide) (h.layout.stack (by decide)) (by decide),
      h.table.align _ _ (.inr rfl) (by decide),h.table.align _ _ (.inr rfl) (by decide)⟩
  have e := initRoundsAvx2_loop s (h.table.masks .a128) spill ten
  let t := {s with vg := initRoundsAvx2Out^[10] s.vg}
  have gpr (r : Reg) (ne : r ≠ .r10) := (frame_initRoundsAvx2Out_iter 10 s.vg r ne).1
  obtain ⟨bp,syms,rd,wr',_⟩ := frame_initRoundsAvx2Out_iter 10 s.vg .rbp (by decide)
  obtain ⟨v,m⟩ := (frame_initRoundsAvx2Out_iter 9 s.vg .rbp (by decide)).2.2.2.2
  have changes : WideInit.Changes true s t :=
    ⟨⟨bp,gpr _ (by decide),rd,wr',syms,rfl,iter_eq_of (f := initRoundsAvx2Out) (·.mxcsr)
      (fun g => rfl) 10 s.vg⟩,.inr ⟨v,m⟩⟩
  refine ⟨t,⟨_,e⟩,Setup.of_scratch (changes.scratch h.layout) gpr,?_,
    changes.slots (st := st) (i := base) h.layout slots⟩
  rw [eight_eq _ len]
  have size (i : Nat) := (chacha20stream.bump_length st i).trans len
  exact rows_initRoundsAvx2Out_iter s.vg _ _ _ _ _ _ _ _ len (size 1) (size 2) (size 3) (size 4) (size 5) (size 6) (size 7) rows 10

end rind.x86_64.chacha20poly1305asm.Entry
