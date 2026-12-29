module
public import Rind.X86_64.ChaCha20Poly1305InitialSave
public import Rind.X86_64.ChaCha20Poly1305OpenKeyRounds
public import Rind.X86_64.ChaCha20Poly1305OpenOuter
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
# SSE4.1 open above 128 bytes

The initial loop computes only counter zero. Its first two rows supply
the Poly1305 key. The data loop restarts from the saved zero counter.
-/

theorem Setup.vec (nv : novec t.vg = novec s.vg) (lo : t.lo = s.lo) : Setup s t := by
  have g : t.vg.gpr = s.vg.gpr := by simpa only [gpr_novec] using congrArg State.gpr nv
  refine Setup.same ⟨congrFun g _,congrFun g _,?_,?_,?_,lo,?_⟩ (fun r _ => congrFun g r) ?_
  · have e := congrArg State.rd nv; exact e
  · have e := congrArg State.wr nv; exact e
  · have e := congrArg State.syms nv; exact e
  · have e := congrArg State.mxcsr nv; exact e
  · have e := congrArg State.mem nv; exact e

theorem bump_zero (st : Block) (len : st.length = 16) : bump st 0 = st := by
  have valid : 12 < st.length := by omega
  simp [bump,List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem valid]

theorem Start.load128 (h : Start s b aad rest) {o : Int} {v : BitVec 128}
    (bound : (BitVec.ofInt 64 o).toNat + 16 ≤ 288) (eq : s.vg.mem.readW (spillAt s.vg o) 128 = v) :
    s.vg.load128 (spillAt s.vg o) = some v := by
  have wr : InRegions s.vg.wr (spillAt s.vg o) 16 := h.slot _ _ bound
  rw [State.load128,ite_eq_left (inRegions_rw wr),eq]

def sseLoad := OpenSse.entry0_1.take 4

private theorem ea_data (g : State) (d : Int) : g.ea (m .r9 d) = g.gpr .r9 + BitVec.ofInt 64 d := rfl

theorem sse_load (h : Start s b aad rest) (d : Data s.vg st) :
    ∃ t w, execBlock I sseLoad s = some (t,w) ∧ Setup s t ∧ Rows t.vg .xmm0 .xmm4 .xmm8 .xmm12 st := by
  have sigma : s.vg.load128 (kAt s.vg.syms 0) = some (row st 0) := by
    rw [d.sigma]; exact h.table.load 0 (by decide)
  have al := h.table.align 0 16 (.inl rfl) (by decide)
  rw [execBlock_acc]
  vec_run [sseLoad,OpenSse.entry0_1,List.take_succ_cons,List.take_zero,sigma,al,ea_data,gpr_setXmm,
    show BitVec.ofInt 64 0 = 0 from rfl,show BitVec.ofInt 64 16 = 16 from rfl,
    show BitVec.ofInt 64 32 = 32 from rfl,show ∀ x : Addr, x + 0 = x from BitVec.add_zero,d.key0,d.key1,d.nonce]
  refine ⟨_,_,rfl,?_⟩
  exact ⟨Setup.vec rfl rfl,rfl,rfl,rfl,rfl⟩

def openSaves : List Slot := [(48,.xmm4),(64,.xmm8),(96,.xmm12)]

theorem sse_open_start (h : Start s b aad rest) (d : Data s.vg st) :
    ∃ t, Runs (.block OpenSse.entry0_1) s t ∧ Setup s t ∧ t.vg.gpr .r10 = 10 ∧
      first false t.vg st id ∧ Previous false t.vg st 0 := by
  obtain ⟨u,_,load,f,rows⟩ := sse_load h d
  let v : S := {u with vg := u.vg.setXmm .xmm7 (u.vg.xmm .xmm12)}
  have copy : execBlock I [x (.bin .movdqa .xmm7 .xmm12)] u = some (v,[]) := rfl
  have g : Setup s v := f.trans (Setup.vec rfl rfl)
  obtain ⟨t,_,e,ft,ten,lo,_,saved,_⟩ := save (h.after g) false openSaves (by unfold Valid; decide) (by decide)
  have same : Rows t.vg .xmm0 .xmm4 .xmm8 .xmm12 st := by unfold Rows; rw [lo]; exact rows
  have ht := h.after (g.trans ft)
  refine ⟨t,⟨_,Exec.block (execBlock_append_of (execBlock_append_of load copy) e)⟩,g.trans ft,ten,
    ⟨same,by simp⟩,ht.load128 (by decide) ?_,ht.load128 (by decide) ?_,ht.load128 (by decide) ?_⟩
  · exact (saved (48,.xmm4) (by decide)).trans same.2.1
  · exact (saved (64,.xmm8) (by decide)).trans same.2.2.1
  · rw [bump_zero st d.len]
    exact (saved (96,.xmm12) (by decide)).trans same.2.2.2

def sseClamp (a b : XReg) : List Ins :=
  [.xload .pand a (.sym (k 160)),.movdqaStore (m .rbp 0) a,.movdqaStore (m .rbp 16) b,
    .vg (.mov .r8 (.reg .r8))]

theorem sse_clamp (h : Start s b aad rest) (a c : XReg) (ne : c ≠ a)
    (low : s.vg.xmm a = row (keyBlock st) 0) (high : s.vg.xmm c = row (keyBlock st) 1) :
    ∃ t w, execBlock I (sseClamp a c) s = some (t,w) ∧ Setup s t ∧ Stored t.vg.mem (t.vg.gpr .rbp) st ∧
      (∀ r ≠ a, t.vg.xmm r = s.vg.xmm r) ∧
      ∀ q, 32 ≤ (q - s.vg.gpr .rbp).toNat → t.vg.mem q = s.vg.mem q := by
  have mask : s.vg.load128 (kAt s.vg.syms 160) = some clampW := h.table.load 10 (by decide)
  have al := h.table.align 160 16 (.inl rfl) (by decide)
  have a0 := h.layout.align 0 16 (.inl rfl) (by decide)
  have a16 := h.layout.align 16 16 (.inl rfl) (by decide)
  have w0 : InRegions s.vg.wr (spillAt s.vg 0) 16 := h.slot _ _ (by decide)
  have w16 : InRegions s.vg.wr (spillAt s.vg 16) 16 := h.slot _ _ (by decide)
  let bp := s.vg.gpr .rbp
  let mem := (s.vg.mem.writeW bp (r st)).writeW (bp+16#64) (pad st)
  let t : S := {s with vg := ((s.vg.setXmm a (r st)).withMem mem).setReg .r8 (s.vg.gpr .r8)}
  have run : ∃ w, execBlock I (sseClamp a c) s = some (t,w) := by
    rw [execBlock_acc]
    vec_run [sseClamp,mask,al,ea_rbp,gpr_setXmm,spillAt_fold,a0,a16,store128_setXmm,store128_ok,wr_setXmm,w0,
      store128_withMem,w16,gpr_withMem,xmm_withMem,mem_setXmm,ne,low,high,readSrc,srcAddrs]
    rw [show spillAt s.vg 0 = bp from BitVec.add_zero _]
    exact ⟨_,rfl⟩
  have outside (q : Addr) (hq : 32 ≤ (q-bp).toNat) : t.vg.mem q = s.vg.mem q :=
    (Mem.write_apply (by bv_omega)).trans (Mem.write_apply (by bv_omega))
  obtain ⟨_,e⟩ := run
  refine ⟨t,_,e,Setup.key_store ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ ?_ h.layout outside,?_,?_,outside⟩
  · intro x _
    by_cases eq : x = .r8 <;> simp [t,gpr_withMem,gpr_setXmm,eq]
  · exact sse_stored s.vg.mem bp st
  · intro x hx
    simp [t,xmm_withMem,xmm_setXmm,hx]

theorem previous {p : Bool} {i : Nat} (prev : Previous p s.vg st i) (ctrl : Buffer.Control s t)
    (outside : ∀ q, 32 ≤ (q - s.vg.gpr .rbp).toNat → t.vg.mem q = s.vg.mem q) :
    Previous p t.vg st i := by
  have eq (o : Int) : spillAt t.vg o = spillAt s.vg o := by rw [spillAt,ctrl.bp]; rfl
  have same (o : Int) (w : Nat) (lo : 32 ≤ (BitVec.ofInt 64 o).toNat)
      (hi : (BitVec.ofInt 64 o).toNat+w/8 ≤ 288) :
      t.vg.mem.readW (spillAt s.vg o) w = s.vg.mem.readW (spillAt s.vg o) w := by
    apply Mem.readW_congr
    intro j hj
    unfold spillAt
    apply outside
    bv_omega
  cases p
  · simp only [Previous,Bool.false_eq_true,↓reduceIte,State.load128,ctrl.rd,ctrl.wr,eq,
      same 48 128 (by decide) (by decide),same 64 128 (by decide) (by decide),
      same 96 128 (by decide) (by decide)]
    exact prev
  · simp only [Previous,↓reduceIte,State.load256,ctrl.rd,ctrl.wr,eq,
      same 64 256 (by decide) (by decide),same 96 256 (by decide) (by decide),
      same 160 256 (by decide) (by decide)]
    exact prev

theorem sse_open_feed (h : Start s b aad rest) (len : st.length = 16) (sigma : row st 0 = Table.lane 0)
    (prev : Previous false s.vg st 0) (rows : first false s.vg st (chacha20.innerBlock^[10])) :
    ∃ t, Runs (.block OpenSse.initRounds_1) s t ∧ Setup s t ∧ Stored t.vg.mem (t.vg.gpr .rbp) st ∧
      Previous false t.vg st 0 := by
  have constant : s.vg.load128 (kAt s.vg.syms 0) = some (row st 0) := by
    rw [sigma]; exact h.table.load 0 (by decide)
  have al := h.table.align 0 16 (.inl rfl) (by decide)
  have slot := h.layout.align 48 16 (.inl rfl) (by decide)
  have adds : ∃ v w, execBlock I (OpenSse.initRounds_1.take 2) s = some (v,w) ∧
      Setup s v ∧ v.vg.mem = s.vg.mem ∧ v.vg.xmm .xmm0 = row (keyBlock st) 0 ∧
      v.vg.xmm .xmm4 = row (keyBlock st) 1 := by
    have key : s.vg.load128 (spillAt s.vg 48) = some (row st 1) := prev.1
    rw [execBlock_acc]
    vec_run [OpenSse.initRounds_1,List.take_succ_cons,List.take_zero,ea_op_rbp,gpr_setXmm,spillAt_fold,
      al,slot,constant,key,rows.1.1,rows.1.2.1,reduceCtorEq,paddd_keyBlock _ len 0 (by decide),
      paddd_keyBlock _ len 1 (by decide)]
    refine ⟨_,_,rfl,?_⟩
    exact ⟨Setup.vec rfl rfl,rfl,rfl,rfl⟩
  obtain ⟨v,_,e,f,mem,a,c⟩ := adds
  obtain ⟨t,_,run,g,saved,_,outside⟩ := sse_clamp (h.after f) _ _ (by decide) a c
  have atV := previous prev f.toControl (by intros; rw [mem])
  exact ⟨t,⟨_,Exec.block (execBlock_append_of e run)⟩,f.trans g,saved,previous atV g.toControl outside⟩

def openLong : Prog I := seqs [.block OpenSse.entry0_1,.loop (.block OpenSse.initRounds) (.vg .ne),
  seqs [.block OpenSse.initRounds_1,Rind.X86_64.PolyHashAd.prog],Interleave.OpenExit.afterInit false]

theorem sse_open (h : Start s b aad rest) (d : Data s.vg st) (ks : b.ks = ksOf st n) :
    ∃ z, Runs (.seq openLong (Finish.code false false)) s z ∧ b.Returned false s z (otk st) aad rest := by
  obtain ⟨v,setup,f,ten,init,prev⟩ := sse_open_start h d
  obtain ⟨u,loop,g,mem,rows⟩ := open_rounds false d.len ((h.after f).table.masks .s64) ten init
  have atU := previous prev g.toControl (by intros; rw [mem])
  obtain ⟨t,feed,l,stored,atT⟩ := sse_open_feed (h.after (f.trans g)) d.len d.sigma atU rows
  have full := (f.trans g).trans l
  have ht := h.after full
  have frame := ht.frame stored d.len
  obtain ⟨w,ad,k,c,fr,a,_⟩ := hash_ad ht.cursor frame ht.ad
  have state : Interleave.OpenExit.StateAt false w (reset b t) st 0 _ _ _ (otk st) aad rest :=
    ⟨⟨ht.layout.after k.toControl,ht.table.after k.toControl ht.cursor.done c.done,fr,
      previous atT k.toControl (by intros; rw [k.mem]),d.sigma,d.len,Nat.zero_le _,c.src,c.len,c.done⟩,c.dst,a⟩
  obtain ⟨z,run,ret⟩ := Interleave.OpenExit.through_batches state ks
  obtain ⟨_,batches,finish⟩ := run.split
  exact ⟨z,(setup.seq (loop.seq ((feed.seq ad).seq batches))).seq finish,
    h.returned full (ret.before frame.stack ht.cursor.done c.done k.toControl)⟩

end rind.x86_64.chacha20poly1305asm.Entry
