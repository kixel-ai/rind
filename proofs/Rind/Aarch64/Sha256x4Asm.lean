module
public import Rind.Aarch64.Sha256x4Lane
@[expose] public section

/-! The four streams share only the round constants and scratch register.
The lane lemmas run instructions. Composition below uses their frames, so
the proof never symbolically executes the unrolled four-stream block. -/
open VG VG.AArch64 Rind.AArch64.Sha256x4 rind.spec rind.aarch64.asm
namespace rind.aarch64.sha256x4
open sha256hw (abcd efgh quad words8 msgOf TableAt)

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

abbrev L := Fin 4
abbrev R (l : L) := LaneRegs l

def base (a : Addr) (l : L) := a + BitVec.ofNat 64 (32*l.val)

theorem lane_nodup : ∀ (l r : L), (regs (R l)).Nodup ∧ Reg.x0 ≠ (R l).ptr ∧
    (R l).ptr ∈ [Reg.x1,.x2,.x3,.x4] ∧
    (l ≠ r → (R l).ptr ≠ (R r).ptr ∧ ∀ v ∈ regs (R l), v ∉ regs (R r)) ∧
    (∀ v ∈ regs (R l), v ≠ VReg.v28 ∧ v ≠ VReg.v29) := by decide

theorem msg_mem (l : L) (i : Nat) : (R l).msg i ∈ regs (R l) := by
  unfold Lane.msg
  exact (show ∀ l j : L, (R l).w j ∈ regs (R l) by decide) l _

theorem rotated (l : L) (i : Nat) :
    [(R l).a, (R l).e, (R l).temp, (R l).msg i, (R l).msg (i+1),
      (R l).msg (i+2), (R l).msg (i+3), .v28, .v29].Nodup := by
  have h : ∀ (l j : L), [(R l).a, (R l).e, (R l).temp, (R l).msg j.val, (R l).msg (j.val+1),
      (R l).msg (j.val+2), (R l).msg (j.val+3), .v28, .v29].Nodup := by decide
  simpa only [Lane.msg, Nat.mod_add_mod, Nat.mod_mod] using h l ⟨i%4, by omega⟩

structure LaneInv (l : L) (M H : Words) (i : Nat) (s : S) : Prop where
  a : s.vg.v (R l).a = abcd (s2n.compressRounds M H (4*i))
  e : s.vg.v (R l).e = efgh (s2n.compressRounds M H (4*i))
  w : ∀ j, i ≤ j → j < i+4 → j < 16 → s.vg.v ((R l).msg j) = quad (s2n.msgSchedule M) j

theorem LaneInv.of_frame {l M H i s u vs gs} (h : LaneInv l M H i s) (f : Frame s u vs gs)
    (dis : ∀ v ∈ regs (R l), v ∉ vs) : LaneInv l M H i u :=
  ⟨(f.v _ (dis _ (by simp [regs]))).trans h.a, (f.v _ (dis _ (by simp [regs]))).trans h.e,
    fun j hj h4 h16 => (f.v _ (dis _ (msg_mem l j))).trans (h.w j hj h4 h16)⟩

/-- Run the lanes in order, retaining the postconditions of earlier lanes
and the preconditions of later ones. -/
theorem across (code : L → List Ins) (tr : L → List Leak) (C : S → Prop)
    (P Q : L → S → Prop) (s : S) (hc : C s) (hp : ∀ l, P l s)
    (step : ∀ l u, C u → P l u → ∃ v, execBlock I (code l) u = some (v,tr l) ∧
      C v ∧ Q l v ∧ ∀ j, j ≠ l → (P j u → P j v) ∧ (Q j u → Q j v)) :
    ∃ u, execBlock I (lanes.flatMap code) s = some (u,lanes.flatMap tr) ∧ C u ∧ ∀ l, Q l u := by
  suffices run : ∀ (ls : List L), ls.Nodup → ∀ u, C u → (∀ l ∈ ls, P l u) →
      (∀ l ∉ ls, Q l u) → ∃ v, execBlock I (ls.flatMap code) u = some (v,ls.flatMap tr) ∧
        C v ∧ ∀ l, Q l v from
    run lanes (by decide) s hc (fun l _ => hp l) (fun l h => False.elim (h ((by decide : ∀ j : L, j ∈ lanes) l)))
  intro ls nd
  induction ls with
  | nil => exact fun u c _ q => ⟨u,rfl,c,fun l => q l (by simp)⟩
  | cons l ls ih =>
    obtain ⟨hn,nd⟩ := List.nodup_cons.mp nd
    intro u c p q
    obtain ⟨v,e,c',q',keep⟩ := step l u c (p l (by simp))
    obtain ⟨w,ew,cw,qw⟩ := ih nd v c'
      (fun j hj => (keep j (by rintro rfl; contradiction)).1 (p j (by simp [hj])))
      (fun j hj => by
        by_cases h : j = l
        · subst j; exact q'
        · exact (keep j h).2 (q j (by simp [h,hj])))
    exact ⟨w,execBlock_append_of e ew,cw,qw⟩

def allV : List VReg := [.v0,.v1,.v2,.v3,.v4,.v5,.v6,.v7,.v8,.v9,.v10,.v11,.v12,.v13,.v14,.v15,
  .v16,.v17,.v18,.v19,.v20,.v21,.v22,.v23,.v24,.v25,.v26,.v27,.v28,.v29,.v30,.v31]

theorem anyV (vs : List VReg) : ∀ v ∈ vs, v ∈ allV := by
  intro v _
  cases v <;> decide

def gs : List Reg := [.x1,.x2,.x3,.x4,.x5,.x16]

theorem group_ok (M H : L → Words) (i : Nat) (hi : i < 16) (k : Addr) (s : S)
    (hx : s.vg.gpr .x16 = k + BitVec.ofNat 64 (16*i))
    (hk : TableAt s.vg.mem k) (hr : InRegions (s.vg.rd ++ s.vg.wr) k 256)
    (h : ∀ l, LaneInv l (M l) (H l) i s) :
    ∃ u, execBlock I (group i) s = some (u,[.addr (k + BitVec.ofNat 64 (16*i))]) ∧
      (∀ l, LaneInv l (M l) (H l) (i+1) u) ∧ u.vg.gpr .x16 = k + BitVec.ofNat 64 (16*(i+1)) ∧
      u.vg.mem = s.vg.mem ∧ Frame s u allV [.x16] := by
  obtain ⟨t,et,vt,xt,mt,ft⟩ := ldrK_ok s (by rw [hx]; exact InRegions.sub hr _ _ (by omega))
  rw [hx] at et vt xt
  rw [sha256hw.table_quad hk hi] at vt
  have start (l : L) := (h l).of_frame ft (fun v hv => by
    simpa using ((lane_nodup l l).2.2.2.2 v hv).1)
  let C (u : S) := u.vg.v .v28 = quad (fun j => table[j]!) i ∧ u.vg.mem = t.vg.mem ∧ Frame t u allV []
  suffices done : ∃ u, execBlock I (lanes.flatMap (rounds i)) t = some (u,[]) ∧
      C u ∧ ∀ l, LaneInv l (M l) (H l) (i+1) u by
    obtain ⟨u,eu,⟨_,mu,fu⟩,hu⟩ := done
    refine ⟨u,execBlock_append_of et eu,hu,?_,mu.trans mt,
      (ft.mono (anyV _) (by decide)).trans (fu.mono (anyV _) (by decide))⟩
    rw [fu.gpr _ (by decide),xt]; bv_omega
  apply across (rounds i) (fun _ => []) C (fun l => LaneInv l (M l) (H l) i)
    (fun l => LaneInv l (M l) (H l) (i+1)) t ⟨vt,rfl,Frame.refl ..⟩ start
  rintro l u ⟨vk,mu,fu⟩ inv
  obtain ⟨v,ev,va,ve,vw,mv,fv⟩ := laneGroup_ok u (decide (i < 12)) _ _ _ _ _ _ _ _ _ (rotated l i)
  have sub : ∀ x ∈ [(R l).a,(R l).e,(R l).temp,(R l).msg i], x ∈ regs (R l) := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · simp [regs]
    · simp [regs]
    · simp [regs]
    · exact msg_mem l i
  have keep (x : VReg) (hne : x ≠ .v29) (hd : x ∉ [(R l).a,(R l).e,(R l).temp,(R l).msg i]) :
      x ∉ [(R l).a,(R l).e,(R l).temp,(R l).msg i,.v29] := by simpa [hne] using hd
  refine ⟨v,ev,⟨(fv.v _ (keep _ (by decide) fun hm =>
    ((lane_nodup l l).2.2.2.2 _ (sub _ hm)).1 rfl)).trans vk, mv.trans mu,
    fu.trans (fv.mono (anyV _) (by decide))⟩,?_,?_⟩
  · have wm := inv.w i le_rfl (by omega) hi
    refine ⟨?_,?_,fun j hj h4 h16 => ?_⟩
    · rw [va,wm,vk,inv.a,inv.e,map2_add_comm,sha256hw.rounds_eq]; rfl
    · rw [ve,wm,vk,inv.a,inv.e,map2_add_comm,sha256hw.rounds_eq]; rfl
    · by_cases e : j = i+4
      · subst j
        have eq : (R l).msg (i+4) = (R l).msg i := by simp [Lane.msg]
        rw [eq,vw (by simp; omega),wm,inv.w (i+1) (by omega) (by omega) (by omega),
          inv.w (i+2) (by omega) (by omega) (by omega),inv.w (i+3) (by omega) (by omega) (by omega),
          sha256hw.schedule_eq]
      · have aux : ∀ (l a b : L), a ≠ b → (R l).w a ∉ [(R l).a,(R l).e,(R l).temp,(R l).w b] := by decide
        rw [fv.v _ (keep _ ((lane_nodup l l).2.2.2.2 _ (msg_mem l j)).2
          (aux l _ _ (by intro he; have := congrArg Fin.val he; dsimp at this; omega)))]
        exact inv.w j (by omega) (by omega) h16
  · intro j hj
    have dis : ∀ x ∈ regs (R j), x ∉ [(R l).a,(R l).e,(R l).temp,(R l).msg i,.v29] :=
      fun x h => keep x ((lane_nodup j l).2.2.2.2 x h).2
        (fun m => ((lane_nodup j l).2.2.2.1 hj).2 x h (sub x m))
    exact ⟨fun h => h.of_frame fv dis,fun h => h.of_frame fv dis⟩

def groupTrace (k : Addr) (n : Nat) : List Leak :=
  (List.range n).map fun i => .addr (k + BitVec.ofNat 64 (16*i))

theorem groups_ok (M H : L → Words) (k : Addr) (s : S) (hx : s.vg.gpr .x16 = k)
    (hk : TableAt s.vg.mem k) (hr : InRegions (s.vg.rd ++ s.vg.wr) k 256)
    (h : ∀ l, LaneInv l (M l) (H l) 0 s) (n : Nat) (hn : n ≤ 16) :
    ∃ u, execBlock I ((List.range n).flatMap group) s = some (u,groupTrace k n) ∧
      (∀ l, LaneInv l (M l) (H l) n u) ∧ u.vg.gpr .x16 = k + BitVec.ofNat 64 (16*n) ∧
      u.vg.mem = s.vg.mem ∧ Frame s u allV [.x16] := by
  induction n with
  | zero => exact ⟨s,rfl,h,by simpa,rfl,Frame.refl ..⟩
  | succ n ih =>
    obtain ⟨t,et,it,xt,mt,ft⟩ := ih (by omega)
    obtain ⟨u,eu,iu,xu,mu,fu⟩ := group_ok M H n (by omega) k t xt
      (by rwa [mt]) (by rwa [ft.rd,ft.wr]) it
    refine ⟨u,?_,iu,xu,mu.trans mt,ft.trans fu⟩
    simpa only [List.range_succ,List.flatMap_append,List.flatMap_singleton,groupTrace,List.map_append,
      List.map_singleton] using execBlock_append_of et eu

def ptr (l : L) := [Reg.x1,.x2,.x3,.x4][l.val]!

theorem ptr_eq : ∀ l, ptr l = (R l).ptr := by decide

theorem ptr_ne (l : L) : ptr l ≠ .x16 := (by decide : ∀ j, ptr j ≠ .x16) l

theorem loads_ok (a : Addr) (p : L → Addr) (s : S)
    (ha : s.vg.gpr .x0 = a) (hp : ∀ l, s.vg.gpr (ptr l) = p l)
    (wa : InRegions s.vg.wr a 128) (rp : ∀ l, InRegions (s.vg.rd ++ s.vg.wr) (p l) 64) :
    ∃ u, execBlock I (lanes.flatMap load) s = some (u,lanes.flatMap fun l => loadTrace (base a l) (p l)) ∧
      (u.vg.mem = s.vg.mem ∧ Frame s u allV [.x1,.x2,.x3,.x4]) ∧
      ∀ l, u.vg.gpr (ptr l) = p l + 64 ∧
        LaneInv l (msgOf s.vg.mem (p l)) (words8 s.vg.mem (base a l)) 0 u := by
  apply across load _ (fun u => u.vg.mem = s.vg.mem ∧ Frame s u allV [.x1,.x2,.x3,.x4])
    (fun l u => u.vg.gpr (ptr l) = p l)
    (fun l u => u.vg.gpr (ptr l) = p l + 64 ∧
      LaneInv l (msgOf s.vg.mem (p l)) (words8 s.vg.mem (base a l)) 0 u) s ⟨rfl, Frame.refl ..⟩ hp
  rintro l u ⟨mu,fu⟩ pu
  have au := (fu.gpr .x0 (by decide)).trans ha
  rw [ptr_eq] at pu
  obtain ⟨hd,hx,hptr,_⟩ := lane_nodup l l
  obtain ⟨v,ev,va,ve,vw,pv,mv,fv⟩ := loadLane_ok u (R l) (32*l.val) hd hx (by omega) (by omega)
    (by rw [pu,fu.rd,fu.wr]; exact rp l) (by
      rw [au,fu.wr]; exact vpaes.readable_of_write (InRegions.sub wa _ _ (by omega)))
  rw [pu,au] at ev
  rw [pu,← ptr_eq] at pv
  rw [au,mu] at va ve
  rw [pu,mu] at vw
  have rd := sha256hw.read16_words8 s.vg.mem (base a l)
  refine ⟨v,ev,⟨mv.trans mu,fu.trans (fv.mono (anyV _) (by simpa using hptr))⟩,
    ⟨pv,va.trans rd.1,ve.trans rd.2,?_⟩,?_⟩
  · intro j _ hj _
    rw [sha256hw.quad_msg _ _ hj]
    simpa only [Lane.msg,Nat.mod_eq_of_lt hj] using vw ⟨j,hj⟩
  · intro j hj
    obtain ⟨ne,dis⟩ := (lane_nodup j l).2.2.2.1 hj
    have g := fv.gpr (ptr j) (by simpa [ptr_eq] using ne)
    exact ⟨fun h => g.trans h,fun h => ⟨g.trans h.1,h.2.of_frame fv dis⟩⟩

open rind.asm (read_in contains_of)
open sha256hw (off_le)

theorem words_congr {m m' : Mem} {a : Addr} (h : ∀ x, Region.Contains ⟨a,32⟩ x 1 → m' x = m x) :
    words8 m' a = words8 m a := by
  simp only [words8,List.map_inj_left,List.mem_range]
  intro j hj
  exact read_in (contains_of (off_le _ _) (by omega)) h

theorem inside {a x : Addr} {l : L} (h : Region.Contains ⟨base a l,32⟩ x 1) :
    Region.Contains ⟨a,128⟩ x 1 := by
  simp only [Region.Contains,base] at *
  bv_omega

theorem apart {a x : Addr} {l j : L} (ne : j ≠ l)
    (h : Region.Contains ⟨base a j,32⟩ x 1) : ¬ Region.Contains ⟨base a l,32⟩ x 1 := by
  have : j.val ≠ l.val := fun e => ne (Fin.ext e)
  simp only [Region.Contains,base] at *
  bv_omega

def unchanged (a : Addr) (m m' : Mem) : Prop :=
  ∀ x, ¬ Region.Contains ⟨a,128⟩ x 1 → m' x = m x

theorem feeds_ok (M : L → Words) (a : Addr) (s : S) (ha : s.vg.gpr .x0 = a)
    (wa : InRegions s.vg.wr a 128)
    (h : ∀ l, LaneInv l (M l) (words8 s.vg.mem (base a l)) 16 s) :
    ∃ u, execBlock I (lanes.flatMap feed) s = some (u,lanes.flatMap fun l => feedTrace (base a l)) ∧
      (unchanged a s.vg.mem u.vg.mem ∧ Frame s u allV []) ∧
      ∀ l, words8 u.vg.mem (base a l) = s2n.block (M l) (words8 s.vg.mem (base a l)) := by
  let H := fun l => words8 s.vg.mem (base a l)
  apply across feed _ (fun u => unchanged a s.vg.mem u.vg.mem ∧ Frame s u allV [])
    (fun l u => LaneInv l (M l) (H l) 16 u ∧ words8 u.vg.mem (base a l) = H l)
    (fun l u => words8 u.vg.mem (base a l) = s2n.block (M l) (H l)) s
    ⟨fun _ _ => rfl,Frame.refl ..⟩ (fun l => ⟨h l,rfl⟩)
  rintro l u ⟨mu,fu⟩ ⟨inv,hu⟩
  have au := (fu.gpr .x0 (by decide)).trans ha
  obtain ⟨v,ev,mv,fv⟩ := feedLane_ok u (R l) (32*l.val) (lane_nodup l l).1 (by omega) (by omega)
    (by rw [au,fu.wr]; exact InRegions.sub wa _ _ (by omega))
  rw [au] at ev mv
  have keep (x : Addr) (hx : ¬ Region.Contains ⟨base a l,32⟩ x 1) : v.vg.mem x = u.vg.mem x := by
    rw [mv]; exact sha256hw.state_other _ _ _ _ _ hx
  refine ⟨v,ev,⟨fun x hx => (keep x (fun e => hx (inside e))).trans (mu x hx),
    fu.trans (fv.mono (anyV _) (by decide))⟩,?_,?_⟩
  · obtain ⟨ra,re⟩ := sha256hw.read16_words8 u.vg.mem (base a l)
    rw [hu] at ra re
    unfold base at ra re ⊢
    rw [mv,sha256hw.words8_write,inv.a,inv.e,ra,re]
    simp [plus,sha256hw.map2_add,abcd,efgh,s2n.block]
  · intro j hj
    have eq := words_congr (m := u.vg.mem) (m' := v.vg.mem) (a := base a j)
      (fun x hx => keep x (apart hj hx))
    exact ⟨fun h => ⟨h.1.of_frame fv ((lane_nodup j l).2.2.2.1 hj).2,eq.trans h.2⟩,eq.trans⟩

theorem rewind_ok (s : S) :
    ∃ u, execBlock I [.vg (.subImm .x .x16 .x16 256), .vg (.subImm .x .x5 .x5 1)] s = some (u,[]) ∧
      u.vg.gpr .x16 = s.vg.gpr .x16 - 256 ∧ u.vg.gpr .x5 = s.vg.gpr .x5 - 1 ∧
      u.vg.mem = s.vg.mem ∧ Frame s u [] [.x16,.x5] := by
  apply ex_of_eq
  · rw [execBlock_acc]
    a64_run [BitVec.ofNat_eq_ofNat]
    rfl
  · rfl
  a64_out

def bodyTrace (a k : Addr) (p : L → Addr) :=
  (lanes.flatMap fun l => loadTrace (base a l) (p l)) ++ groupTrace k 16 ++
    (lanes.flatMap fun l => feedTrace (base a l))

theorem body_ok (s : S) (a k : Addr) (p : L → Addr)
    (ha : s.vg.gpr .x0 = a) (hp : ∀ l, s.vg.gpr (ptr l) = p l) (hx : s.vg.gpr .x16 = k)
    (wa : InRegions s.vg.wr a 128) (rp : ∀ l, InRegions (s.vg.rd ++ s.vg.wr) (p l) 64)
    (hk : TableAt s.vg.mem k) (rk : InRegions (s.vg.rd ++ s.vg.wr) k 256) :
    ∃ u, execBlock I body s = some (u,bodyTrace a k p) ∧
      (∀ l, words8 u.vg.mem (base a l) = s2n.block (msgOf s.vg.mem (p l)) (words8 s.vg.mem (base a l))) ∧
      (∀ l, u.vg.gpr (ptr l) = p l + 64) ∧ u.vg.gpr .x16 = k ∧ u.vg.gpr .x5 = s.vg.gpr .x5 - 1 ∧
      unchanged a s.vg.mem u.vg.mem ∧ Frame s u allV gs := by
  obtain ⟨t,et,⟨mt,ft⟩,ht⟩ := loads_ok a p s ha hp wa rp
  obtain ⟨v,ev,hv,xv,mv,fv⟩ := groups_ok _ _ k t ((ft.gpr _ (by decide)).trans hx)
    (by rwa [mt]) (by rwa [ft.rd,ft.wr]) (fun l => (ht l).2) 16 le_rfl
  obtain ⟨w,ew,⟨mw,fw⟩,hw⟩ := feeds_ok (fun l => msgOf s.vg.mem (p l)) a v
    (by rw [fv.gpr _ (by decide),ft.gpr _ (by decide),ha]) (by rwa [fv.wr,ft.wr])
    (by rw [mv,mt]; exact hv)
  obtain ⟨u,eu,xu,nu,mu,fu⟩ := rewind_ok w
  rw [mv,mt] at mw hw
  refine ⟨u,?_,by rwa [mu],fun l => ?_,?_,?_,by rwa [mu],
    (((ft.mono (anyV _) (by decide)).trans (fv.mono (anyV _) (by decide))).trans
      (fw.mono (anyV _) (by decide))).trans (fu.mono (anyV _) (by decide))⟩
  · simpa only [List.append_nil,body,bodyTrace] using execBlock_append_of
      (execBlock_append_of (execBlock_append_of et ev) ew) eu
  · rw [fu.gpr _ (by revert l; decide),fw.gpr _ (by simp),fv.gpr _ (by simp [ptr_ne]),(ht l).1]
  · rw [xu,fw.gpr _ (by decide),xv]; bv_omega
  · rw [nu,fw.gpr _ (by decide),fv.gpr _ (by decide),ft.gpr _ (by decide)]

open vpaes (putPair hasPair getPair putPair_other)
open Rind.AArch64 (dreg)

def save (s : S) (p : Addr) : Mem :=
  let d := dreg s.vg
  putPair (putPair (putPair (putPair s.vg.mem p (d .v8) (d .v9))
    (p+16) (d .v10) (d .v11)) (p+32) (d .v12) (d .v13)) (p+48) (d .v14) (d .v15)

def Saved (s : S) (p : Addr) (m : Mem) : Prop :=
  let d := dreg s.vg
  hasPair m p (d .v8) (d .v9) ∧ hasPair m (p+16) (d .v10) (d .v11) ∧
    hasPair m (p+32) (d .v12) (d .v13) ∧ hasPair m (p+48) (d .v14) (d .v15)

theorem saved (s : S) (p : Addr) : Saved s p (save s p) := by
  unfold Saved save
  let d := dreg s.vg
  let m1 := putPair s.vg.mem p (d .v8) (d .v9)
  let m2 := putPair m1 (p+16) (d .v10) (d .v11)
  refine ⟨(getPair s.vg.mem ..).keep ?_,(getPair m1 ..).keep ?_,(getPair m2 ..).keep ?_,getPair ..⟩
  all_goals
    intro i hi
    simp (disch := no_recover bv_omega) only [putPair_other]
  all_goals rfl

theorem save_other (s : S) (p x : Addr) (h : ¬ Region.Contains ⟨p,64⟩ x 1) : save s p x = s.vg.mem x := by
  simp only [Region.Contains] at h
  simp (disch := no_recover bv_omega) only [save,putPair_other]

def pairTrace (p : Addr) : List Leak := [.addr p,.addr (p+8)]
def pushTrace (p : Addr) := pairTrace p ++ pairTrace (p+16) ++ pairTrace (p+32) ++ pairTrace (p+48)
def popTrace (p : Addr) := pairTrace (p+48) ++ pairTrace (p+32) ++ pairTrace (p+16) ++ pairTrace p

theorem slots {rs : List Region} {p : Addr} (h : InRegions rs p 64) :
    InRegions rs p 8 ∧ InRegions rs (p+8) 8 ∧ InRegions rs (p+16) 8 ∧ InRegions rs (p+16+8) 8 ∧
    InRegions rs (p+32) 8 ∧ InRegions rs (p+32+8) 8 ∧ InRegions rs (p+48) 8 ∧ InRegions rs (p+48+8) 8 := by
  refine ⟨?_,InRegions.sub h 8 8 (by decide),InRegions.sub h 16 8 (by decide),?_,
    InRegions.sub h 32 8 (by decide),?_,InRegions.sub h 48 8 (by decide),?_⟩
  · simpa using InRegions.sub h 0 8 (by decide)
  · rw [BitVec.add_assoc]; exact InRegions.sub h 24 8 (by decide)
  · rw [BitVec.add_assoc]; exact InRegions.sub h 40 8 (by decide)
  · rw [BitVec.add_assoc]; exact InRegions.sub h 56 8 (by decide)

theorem prologue_ok (s : S) (al : s.vg.sp.toNat % 16 = 0) (wr : InRegions s.vg.wr (s.vg.sp-64) 64) :
    let p := s.vg.sp-64
    ∃ u, execBlock I prologue s = some (u,pushTrace p) ∧ u.vg.mem = save s p ∧ u.vg.sp = p ∧
      u.vg.gpr .x16 = s.vg.syms kName ∧ (∀ r, r ≠ .x16 → u.vg.gpr r = s.vg.gpr r) ∧
      u.vg.rd = s.vg.rd ∧ u.vg.wr = s.vg.wr ∧ u.x29 = s.x29 := by
  dsimp only
  have al' : (s.vg.sp - 64#64).toNat % 16 = 0 := by bv_omega
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := slots wr
  apply ex_of_eq
  · rw [execBlock_acc]
    a64_run [prologue,Rind.AArch64.stD,dreg,al,al',Nat.reduceLeDiff]
    rfl
  · rfl
  exact ⟨rfl,rfl,by simp; rfl,fun r hr => by simp [hr],rfl,rfl,rfl⟩

theorem epilogue_ok (s u : S) (al : u.vg.sp.toNat % 16 = 0)
    (rd : InRegions (u.vg.rd ++ u.vg.wr) u.vg.sp 64) (h : Saved s u.vg.sp u.vg.mem) :
    ∃ v, execBlock I epilogue u = some (v,popTrace u.vg.sp) ∧
      v.vg.mem = u.vg.mem ∧ v.vg.sp = u.vg.sp + 64 ∧ v.vg.gpr = u.vg.gpr ∧ v.x29 = u.x29 ∧
      ∀ r ∈ preservedV, (v.vg.v r).extractLsb' 0 64 = (s.vg.v r).extractLsb' 0 64 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := slots rd
  obtain ⟨⟨m0,m1⟩,⟨m2,m3⟩,⟨m4,m5⟩,⟨m6,m7⟩⟩ := h
  apply ex_of_eq
  · rw [execBlock_acc]
    a64_run [epilogue,Rind.AArch64.ldD,al]
    rfl
  · rfl
  refine ⟨rfl,rfl,rfl,rfl,fun r hr => ?_⟩
  simp only [preservedV,List.mem_cons,List.not_mem_nil,or_false] at hr
  have low (x : Vec) : ((x.setWidth 64).setWidth 128).extractLsb' 0 64 = x.extractLsb' 0 64 := by bv_decide
  have restore (p : Addr) (r : VReg) (hm : u.vg.mem.read p 8 = dreg s.vg r) :
      ((u.vg.mem.read p 8).setWidth 128).extractLsb' 0 64 = (s.vg.v r).extractLsb' 0 64 := by
    rw [hm]; exact low _
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [v_setV,reduceCtorEq,↓reduceIte]
  · exact restore _ _ m0
  · exact restore _ _ m1
  · exact restore _ _ m2
  · exact restore _ _ m3
  · exact restore _ _ m4
  · exact restore _ _ m5
  · exact restore _ _ m6
  · exact restore _ _ m7

def count (s : S) := (s.vg.gpr .x5).toNat
def key (s : S) := s.vg.syms kName
def stateR (s : S) : Region := ⟨s.vg.gpr .x0,128⟩
def frameR (s : S) : Region := ⟨s.vg.sp-64,64⟩
def tableR (s : S) : Region := ⟨key s,256⟩
def dataR (s : S) (l : L) : Region := ⟨s.vg.gpr (ptr l),64*count s⟩
def inputs (s : S) := lanes.map (dataR s) ++ [tableR s]

/-- Read-only lanes may alias, including the repeated final lane of a triple. -/
structure Pre (s : S) : Prop where
  n : s.vg.gpr .x5 ≠ 0
  sp : s.vg.sp.toNat % 16 = 0
  rd : s.vg.rd = inputs s
  wr : s.vg.wr = [frameR s,stateR s]
  stack : ∀ r ∈ stateR s :: inputs s, r.Disjoint (frameR s)
  state : ∀ r ∈ inputs s, r.Disjoint (stateR s)
  table : TableAt s.vg.mem (key s)

def statesAt (a : Addr) (m : Mem) (l : L) := words8 m (base a l)
def atBlock (s : S) (j : Nat) (l : L) := s.vg.gpr (ptr l) + BitVec.ofNat 64 (64*j)
def inputBlocks (s : S) (l : L) (j : Nat) : Words :=
  if j < count s then msgOf s.vg.mem (atBlock s j l) else []

def hashes (M : L → Nat → Words) (H : L → Words) (n : Nat) (l : L) := s2n.hashBlocks (M l) (H l) n

structure Post (s u : S) : Prop where
  state : statesAt (s.vg.gpr .x0) u.vg.mem =
    hashes (inputBlocks s) (statesAt (s.vg.gpr .x0) s.vg.mem) (s.vg.gpr .x5).toNat
  mem : ∀ x, ¬ (stateR s).Contains x 1 → ¬ (frameR s).Contains x 1 → u.vg.mem x = s.vg.mem x
  abi : abiPreserved s.vg u.vg
  x29 : u.x29 = s.x29
  dit : u.vg.dit = s.vg.dit

def Pub (s u : S) : Prop :=
  s.vg.gpr .x0 = u.vg.gpr .x0 ∧ s.vg.gpr .x1 = u.vg.gpr .x1 ∧ s.vg.gpr .x2 = u.vg.gpr .x2 ∧
  s.vg.gpr .x3 = u.vg.gpr .x3 ∧ s.vg.gpr .x4 = u.vg.gpr .x4 ∧ s.vg.gpr .x5 = u.vg.gpr .x5 ∧
  s.vg.sp = u.vg.sp ∧ s.vg.syms kName = u.vg.syms kName

def iteration (s : S) (j : Nat) := bodyTrace (s.vg.gpr .x0) (key s) (atBlock s j)
def trace (s : S) := pushTrace (s.vg.sp-64) ++
  (loopTrace (iteration s) 1 0 (count s - 1) ++ popTrace (s.vg.sp-64))

structure Inv (s t : S) (j : Nat) (u : S) : Prop where
  frame : Frame t u allV gs
  mem : unchanged (s.vg.gpr .x0) t.vg.mem u.vg.mem
  p : ∀ l, u.vg.gpr (ptr l) = atBlock s j l
  k : u.vg.gpr .x16 = key s
  n : u.vg.gpr .x5 = BitVec.ofNat 64 (count s - j)
  state : ∀ l, words8 u.vg.mem (base (s.vg.gpr .x0) l) =
    hashes (inputBlocks s) (statesAt (s.vg.gpr .x0) s.vg.mem) j l

theorem correct (s : S) (h : Pre s) : ∃ u, Exec I prog s (trace s) u ∧ Post s u := by
  have hn : count s ≠ 0 := fun e => h.n (BitVec.eq_of_toNat_eq e)
  have size : count s < 2^64 := BitVec.isLt _
  have wr : InRegions s.vg.wr (s.vg.sp-64) 64 := ⟨frameR s,by simp [h.wr],by simp [frameR,Region.Contains]⟩
  obtain ⟨t,et,mt,st,kt,gt,rt,wt,xt⟩ := prologue_ok s h.sp wr
  have init : Inv s t 0 t := by
    refine ⟨Frame.refl ..,fun _ _ => rfl,fun l => ?_,kt,?_,fun l => ?_⟩
    · simp [atBlock,gt _ (ptr_ne l)]
    · simp [gt _ (by decide : Reg.x5 ≠ .x16), count]
    · apply words_congr
      intro x hx
      rw [mt]
      exact save_other _ _ _ (h.stack (stateR s) (by simp) x (inside hx))
  have step (j : Nat) (u : S) (inv : Inv s t j u) (hj : j < count s) :
      ∃ v, Exec I (.block body) u (iteration s j) v ∧
        I.eval (.vg (.nonzero .x .x5)) v = some (decide (j+1 < count s)) ∧ Inv s t (j+1) v := by
    have rd : u.vg.rd = inputs s := inv.frame.rd.trans (rt.trans h.rd)
    have wu : u.vg.wr = s.vg.wr := inv.frame.wr.trans wt
    have read (r : Region) (hr : r ∈ inputs s) (x : Addr) (hx : r.Contains x 1) :
        u.vg.mem x = s.vg.mem x := by
      rw [inv.mem x (h.state _ hr x hx),mt]
      exact save_other _ _ _ (h.stack _ (by simp [hr]) x hx)
    have memData (l : L) : dataR s l ∈ inputs s :=
      List.mem_append_left _ (List.mem_map_of_mem ((by decide : ∀ i : L, i ∈ lanes) l))
    have memK : tableR s ∈ inputs s := by simp [inputs]
    have msg (l : L) : msgOf u.vg.mem (atBlock s j l) = inputBlocks s l j := by
      simp only [inputBlocks,hj,↓reduceIte,msgOf,List.map_inj_left,List.mem_range]
      intro i hi
      apply sha256hw.be_congr
      intro b hb
      apply read _ (memData l)
      rw [atBlock,add_ofNat,add_ofNat]
      exact contains_of (off_le _ _) (by omega)
    obtain ⟨v,ev,hv,pv,kv,nv,mv,fv⟩ := body_ok u (s.vg.gpr .x0) (key s) (atBlock s j)
      ((inv.frame.gpr _ (by decide)).trans (gt _ (by decide))) inv.p inv.k
      ⟨stateR s,by simp [wu,h.wr],by simp [stateR,Region.Contains]⟩
      (fun l => ⟨dataR s l,List.mem_append_left _ (rd.symm ▸ memData l),contains_of (off_le _ _) (by omega)⟩)
      (fun i hi => (read_in (contains_of (off_le _ _) (by omega)) (read _ memK)).trans (h.table i hi))
      ⟨tableR s,List.mem_append_left _ (rd.symm ▸ memK),by simp [tableR,Region.Contains]⟩
    rw [inv.n] at nv
    have dec : v.vg.gpr .x5 = BitVec.ofNat 64 (count s - (j+1)) := by rw [nv]; bv_omega
    refine ⟨v,.block ev,?_,inv.frame.trans fv,fun x hx => (mv x hx).trans (inv.mem x hx),
      fun l => ?_,kv,dec,fun l => ?_⟩
    · have eval : I.eval (.vg (.nonzero .x .x5)) v = some (v.vg.gpr .x5 != 0) := by
        simp [VG.AArch64.eval]
      rw [eval,dec]
      by_cases e : j+1 < count s
      · have ne : BitVec.ofNat 64 (count s - (j+1)) ≠ 0 := by bv_omega
        simp [e]; exact ne
      · simp [e,Nat.sub_eq_zero_of_le (by omega : count s ≤ j+1)]
    · rw [pv,atBlock,atBlock]; bv_omega
    · rw [hv,msg,inv.state]; rfl
  obtain ⟨u,eu,iu⟩ := loop_ok (body := .block body) (c := .vg (.nonzero .x .x5))
    (Inv s t) (· < count s) (fun j => decide (j+1 < count s)) (iteration s) 1 step
    (count s-1) 0 t init (by intros; omega) (by intros; simp; omega) (by simp; omega)
  rw [show 0 + 1*(count s-1+1) = count s by omega] at iu
  have su := iu.frame.sp.trans st
  have savedU : Saved s u.vg.sp u.vg.mem := by
    rw [su]
    obtain ⟨h1,h2,h3,h4⟩ := saved s (s.vg.sp-64)
    refine ⟨h1.keep ?_,h2.keep ?_,h3.keep ?_,h4.keep ?_⟩
    all_goals
      intro x hx
      rw [← mt]
      exact iu.mem x fun hs => h.stack (stateR s) (by simp) x hs (by simp only [frameR,Region.Contains]; bv_omega)
  obtain ⟨v,ev,mv,sv,gv,xv,vv⟩ := epilogue_ok s u (by rw [su]; have := h.sp; bv_omega)
    (by rw [iu.frame.wr,wt,su]; exact vpaes.readable_of_write wr) savedU
  rw [su] at ev sv
  have run := Exec.seq (.block et) (.seq eu (.block ev))
  refine ⟨v,run,?_,fun x hs hf => ?_,⟨fun r hr => ?_,by rw [sv,BitVec.sub_add_cancel],vv⟩,
    xv.trans (iu.frame.x29.trans xt),dit.kept (by decide +kernel) (by decide +kernel) run⟩
  · rw [mv]; funext l; exact iu.state l
  · rw [mv,iu.mem x hs,mt]; exact save_other _ _ _ hf
  · rw [gv,iu.frame.gpr _ (by revert r hr; decide),gt _ (by revert r hr; decide)]

theorem constant_time : ConstantTime I Pre Pub prog := by
  intro s u t t' v v' hs hu ⟨h0,h1,h2,h3,h4,h5,hsp,hk⟩ e e'
  obtain ⟨_,es,_⟩ := correct s hs
  obtain ⟨_,eu,_⟩ := correct u hu
  have eq : atBlock s = atBlock u := by
    funext i l
    fin_cases l <;> simp [atBlock,ptr,h1,h2,h3,h4]
  rw [(exec_det e es).1,(exec_det e' eu).1]
  have it : iteration s = iteration u := by funext j; simp only [iteration,key,h0,eq,hk]
  simp only [trace,it,count,h5,hsp]

/-- A single block shared by all four lanes. -/
def witness : S where
  vg := {gpr := fun r => if r = .x0 then 0 else if r = .x5 then 1 else 512,
         sp := 4096, mem := sha256hw.tableMem 1024, syms := fun _ => 1024,
         rd := [⟨512,64⟩,⟨512,64⟩,⟨512,64⟩,⟨512,64⟩,⟨1024,256⟩], wr := [⟨4032,64⟩,⟨0,128⟩]}
  x29 := 0

theorem pre_witness : Pre witness := by
  refine ⟨by decide,by decide,rfl,rfl,?_,?_,sha256hw.tableAt_tableMem _⟩
  all_goals
    intro r hr x hx hy
    rw [← show witness.vg.rd = inputs witness from rfl] at hr
    simp [witness,stateR] at hr
    rcases hr with rfl | rfl | rfl <;> simp [Region.Contains,frameR,stateR,witness] at hx hy <;> bv_omega

/-- Four independent s2n SHA-256 hashes, with AAPCS64 preservation and a public trace. -/
theorem sha256_compress_x4_correct :
    (∀ s, Pre s → ∃ t u, Exec I prog s t u ∧ Post s u) ∧ ConstantTime I Pre Pub prog ∧ ∃ s, Pre s :=
  ⟨fun s h => let ⟨u,e,p⟩ := correct s h; ⟨_,u,e,p⟩,constant_time,_,pre_witness⟩

end rind.aarch64.sha256x4
