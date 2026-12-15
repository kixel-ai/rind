module
public import Rind.X86_64.ChaCha20Poly1305AvxShortRounds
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
# Short AVX2 feed-forward

Each path adds the first two rows before the last two. Keep the
intermediate state abstract between those halves.
-/

open Rind.X86_64.ChaCha20Poly1305.SealAvx2
open WideFeed (feed last)

private def HalfRows (g : State) (a b c d : XReg) (x y : Block) :=
  let f := chacha20.innerBlock^[10]
  (g.xmm a = row (keyBlock x) 0 ∧ g.xmm b = row (keyBlock x) 1 ∧
    g.xmm c = row (f x) 2 ∧ g.xmm d = row (f x) 3) ∧
  g.ymmHi a = row (keyBlock y) 0 ∧ g.ymmHi b = row (keyBlock y) 1 ∧
  g.ymmHi c = row (f y) 2 ∧ g.ymmHi d = row (f y) 3

private def Mixed (three : Bool) (g : State) (st : Block) :=
  HalfRows g .xmm0 .xmm4 .xmm8 .xmm12 (bump st 0) (bump st 1) ∧
  HalfRows g .xmm1 .xmm5 .xmm9 .xmm13 (bump st 2) (bump st 3) ∧
  (three → HalfRows g .xmm2 .xmm6 .xmm10 .xmm14 (bump st 4) (bump st 5))

private theorem addReg (s : S) (acc : List Leak) (xs : List Ins) (a b : XReg) :
    execAcc (some s) acc (v (.vbin .vpaddd .l256 a a b) :: xs) =
      execAcc (some ⟨
          s.vg.setV .l256 a (XBinOp.eval .paddd (s.vg.xmm a) (s.vg.xmm b))
            (XBinOp.eval .paddd (s.vg.ymmHi a) (s.vg.ymmHi b)),s.lo,s.k⟩) acc xs := by
  rw [execAcc_cons]
  change execAcc _ (acc ++ []) xs = _
  rw [List.append_nil]
  rfl

private theorem addSym (s : S) (acc : List Leak) (xs : List Ins) (a : XReg) :
    execAcc (some s) acc (.vbinSym .vpaddd .l256 a a (k 0) :: xs) =
      execAcc ((s.vg.load256 (kAt s.vg.syms 0)).map fun x =>
        ⟨
          s.vg.setV .l256 a (XBinOp.eval .paddd (s.vg.xmm a) (x.extractLsb' 0 128))
            (XBinOp.eval .paddd (s.vg.ymmHi a) (x.extractLsb' 128 128)),s.lo,s.k⟩)
        (acc ++ [.addr (kAt s.vg.syms 0)]) xs := by
  rw [execAcc_cons]
  simp only [Rind.X86_64.exec,Rind.X86_64.addrs,ea_k,List.map_cons,List.map_nil]
  cases s.vg.load256 (kAt s.vg.syms 0) <;> rfl

private theorem addCtr (s : S) (acc : List Leak) (xs : List Ins) (a : XReg) (o : Int) :
    execAcc (some s) acc (.vg (.vbinLoad .vpaddd .l256 a a (m .rbp o)) :: xs) =
      execAcc ((s.vg.load256 (spillAt s.vg o)).map fun x =>
        ⟨
          s.vg.setV .l256 a (XBinOp.eval .paddd (s.vg.xmm a) (x.extractLsb' 0 128))
            (XBinOp.eval .paddd (s.vg.ymmHi a) (x.extractLsb' 128 128)),s.lo,s.k⟩)
        (acc ++ [.addr (spillAt s.vg o)]) xs := by
  rw [execAcc_cons]
  simp only [Rind.X86_64.exec,Rind.X86_64.addrs,VG.X86_64.exec,VG.X86_64.addrs,ea_rbp,spillAt_fold,
    List.map_cons,List.map_nil,Option.map_map]
  rfl

private theorem top192 (len : st.length = 16)
    (rows : shortRows false s.vg st (chacha20.innerBlock^[10])) (init : Initial192 s.vg st) :
    ∃ t w, execBlock I (upTo192Rounds_1.take 4) s = some (t,w) ∧
      novec t.vg = novec s.vg ∧ t.lo = s.lo ∧ Mixed false t.vg st ∧ Initial192 t.vg st := by
  obtain ⟨⟨a,c,d,e⟩,a',c',d',e'⟩ := rows.1
  obtain ⟨⟨f,g,j,k⟩,f',g',j',k'⟩ := rows.2.1
  obtain ⟨⟨q,r,u,w,x,y⟩,z,aa,ab,ac⟩ := init
  simp only [upTo192Rounds_1,List.take_succ_cons,List.take_zero]
  rw [execBlock_acc]
  simp only [execAcc_nil,addReg,xmm_setV,ymmHi_setV256,reduceCtorEq,↓reduceIte]
  refine ⟨_,_,rfl,?_,rfl,?_⟩
  · simp only [novec_setV]
  · simp only [Mixed,HalfRows,Initial192,copies,xmm_setV,ymmHi_setV256,reduceCtorEq,↓reduceIte,
      fun n => feed len n 0 (by decide),fun n => feed len n 1 (by decide),
      a,c,d,e,f,g,j,k,a',c',d',e',f',g',j',k',q,r,u,w,x,y,z,aa,ab,ac,and_self,
      Bool.false_eq_true,false_implies]

private theorem bottom192 (len : st.length = 16)
    (rows : Mixed false s.vg st) (init : Initial192 s.vg st) :
    ∃ t w, execBlock I ((upTo192Rounds_1.drop 4).take 4) s = some (t,w) ∧
      novec t.vg = novec s.vg ∧ t.lo = s.lo ∧ shortRows false t.vg st keyBlock := by
  obtain ⟨⟨a,c,d,e⟩,a',c',d',e'⟩ := rows.1
  obtain ⟨⟨f,g,j,k⟩,f',g',j',k'⟩ := rows.2.1
  obtain ⟨⟨_,_,_,_,x,y⟩,z,aa,ab,ac⟩ := init
  simp only [upTo192Rounds_1,List.drop_succ_cons,List.drop_zero,List.take_succ_cons,List.take_zero]
  rw [execBlock_acc]
  simp only [execAcc_nil,addReg,xmm_setV,ymmHi_setV256,reduceCtorEq,↓reduceIte]
  refine ⟨_,_,rfl,?_,rfl,?_⟩
  · simp only [novec_setV]
  · simp only [shortRows,Rows2,Rows,xmm_setV,ymmHi_setV256,reduceCtorEq,↓reduceIte,
      fun n => feed len n 2 (by decide),last len,
      a,c,d,e,f,g,j,k,a',c',d',e',f',g',j',k',x,y,z,aa,ab,ac,and_self,
      Bool.false_eq_true,false_implies]

private theorem top320 (h : Start s b aad rest) (sigma : row st 0 = Table.lane 0) (len : st.length = 16)
    (rows : shortRows true s.vg st (chacha20.innerBlock^[10])) (init : Initial320 s.vg st) :
    ∃ t w, execBlock I (upTo320Rounds_1.take 6) s = some (t,w) ∧
      novec t.vg = novec s.vg ∧ t.lo = s.lo ∧ Mixed true t.vg st ∧ Initial320 t.vg st := by
  obtain ⟨⟨a,c,d,e⟩,a',c',d',e'⟩ := rows.1
  obtain ⟨⟨f,g,j,k⟩,f',g',j',k'⟩ := rows.2.1
  obtain ⟨⟨l,m,o,p⟩,l',m',o',p'⟩ := rows.2.2 rfl
  obtain ⟨q,r,x,y⟩ := init
  have constant : s.vg.load256 (kAt s.vg.syms 0) = some (row st 0 ++ row st 0) := by
    rw [sigma]; exact h.table.pair 0 (by decide)
  simp only [upTo320Rounds_1,List.take_succ_cons,List.take_zero]
  rw [execBlock_acc]
  simp only [execAcc_nil,addReg,xmm_setV,ymmHi_setV256,reduceCtorEq,↓reduceIte,
    addSym,syms_setV,load256_setV,Option.map_some,constant,append_lo,append_hi]
  refine ⟨_,_,rfl,?_,rfl,?_⟩
  · simp only [novec_setV]
  · simp only [Mixed,HalfRows,Initial320,xmm_setV,ymmHi_setV256,reduceCtorEq,↓reduceIte,
      fun n => feed len n 0 (by decide),fun n => feed len n 1 (by decide),
      a,c,d,e,f,g,j,k,l,m,o,p,a',c',d',e',f',g',j',k',l',m',o',p',q,r,x,y,and_self,
      true_implies]

private theorem bottom320 (len : st.length = 16)
    (rows : Mixed true s.vg st) (init : Initial320 s.vg st)
    (ctr : Stack320 s.vg st) :
    ∃ t w, execBlock I ((upTo320Rounds_1.drop 6).take 6) s = some (t,w) ∧
      novec t.vg = novec s.vg ∧ t.lo = s.lo ∧ shortRows true t.vg st keyBlock := by
  obtain ⟨⟨a,c,d,e⟩,a',c',d',e'⟩ := rows.1
  obtain ⟨⟨f,g,j,k⟩,f',g',j',k'⟩ := rows.2.1
  obtain ⟨⟨l,m,o,p⟩,l',m',o',p'⟩ := rows.2.2 rfl
  obtain ⟨_,_,x,y⟩ := init
  simp only [upTo320Rounds_1,List.drop_succ_cons,List.drop_zero,List.take_succ_cons,List.take_zero]
  rw [execBlock_acc]
  simp only [execAcc_nil,addReg,xmm_setV,ymmHi_setV256,reduceCtorEq,↓reduceIte,
    addCtr,spillAt_setV,load256_setV,Option.map_some,ctr.1,ctr.2.1,ctr.2.2,ctrPair,append_lo,append_hi]
  refine ⟨_,_,rfl,?_,rfl,?_⟩
  · simp only [novec_setV]
  · simp only [shortRows,Rows2,Rows,xmm_setV,ymmHi_setV256,reduceCtorEq,↓reduceIte,
      fun n => feed len n 2 (by decide),last len,
      a,c,d,e,f,g,j,k,l,m,o,p,a',c',d',e',f',g',j',k',l',m',o',p',x,y,and_self,
      true_implies]

theorem short192 (h : Start s b aad rest) (len : st.length = 16)
    (pair : Pair s.vg st) :
    ∃ v t w, Runs (.seq (.block upTo192) (.loop (.block upTo192Rounds) (.vg .ne))) s v ∧
      execBlock I (upTo192Rounds_1.take 8) v = some (t,w) ∧ Setup s t ∧ shortRows false t.vg st keyBlock := by
  obtain ⟨v,run,f,rows,init⟩ := rounds192 h len pair
  obtain ⟨u,_,e,nv,lo,mid,live⟩ := top192 len rows init
  obtain ⟨t,_,finish,k,l,out⟩ := bottom192 len mid live
  exact ⟨v,t,_,run,execBlock_append_of e finish,f.trans (Setup.vec (k.trans nv) (l.trans lo)),out⟩

theorem short320 (h : Start s b aad rest) (sigma : row st 0 = Table.lane 0) (len : st.length = 16)
    (pair : Pair s.vg st) :
    ∃ v t w, Runs (.seq (.block upTo320) (.loop (.block upTo320Rounds) (.vg .ne))) s v ∧
      execBlock I (upTo320Rounds_1.take 12) v = some (t,w) ∧ Setup s t ∧ shortRows true t.vg st keyBlock := by
  obtain ⟨v,run,f,rows,init,ctr⟩ := rounds320 h len pair
  obtain ⟨u,_,e,nv,lo,mid,live⟩ := top320 (h.after f) sigma len rows init
  have ctr' : Stack320 u.vg st := by
    change Stack320 (novec u.vg) st
    rw [nv]
    exact ctr
  obtain ⟨t,_,finish,k,l,out⟩ := bottom320 len mid live ctr'
  exact ⟨v,t,_,run,execBlock_append_of e finish,f.trans (Setup.vec (k.trans nv) (l.trans lo)),out⟩

end rind.x86_64.chacha20poly1305asm.Entry
