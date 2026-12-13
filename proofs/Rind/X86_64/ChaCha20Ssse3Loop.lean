module
public import Rind.X86_64.ChaCha20Ssse3Dispatch
public import Rind.X86_64.ChaCha20Ssse3Init

@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.spec
open rind.x86_64.chacha20poly1305asm
open Rind.X86_64.ChaCha20Ssse3 hiding rot16

namespace rind.x86_64.chacha20ssse3

set_option linter.unusedSimpArgs false
set_option pp.deepTerms false

/-! One invocation may visit the shared core repeatedly. Only the first
visit skips the reload. Each back edge consumes 256 bytes. -/

def sp (s : S) := s.vg.gpr .rsp
def buf (s : S) := s.vg.gpr .rdi
def area (s : S) : Region := ⟨sp s,328⟩
def dataR (s : S) (n : Nat) : Region := ⟨buf s,n⟩
def tableR (s : S) (r : Reg) : Region := ⟨s.vg.gpr r,16⟩
def incR (s : S) : Region := ⟨s.vg.syms zeroName + 48,16⟩

theorem sep16 {a b : Addr} (h : Region.Disjoint ⟨a,16⟩ ⟨b,16⟩) : Sep 16 a b := by
  have ha := h a (by simp [Region.Contains])
  have hb : ¬ (⟨a,16⟩ : Region).Contains b 1 := fun h' => h b h' (by simp [Region.Contains])
  simp only [Region.Contains] at ha hb
  constructor <;> omega

theorem keep_read {mm mm' : Mem} {rs : List Region} (fr : VG.Frame rs mm mm') {p : Addr}
    (dis : ∀ r ∈ rs, r.Disjoint ⟨p,16⟩) : mm'.readW p 128 = mm.readW p 128 := by
  apply Mem.readW_congr
  intro i hi
  apply fr
  intro r hr hx
  apply dis r hr _ hx
  simp only [Region.Contains,add_sub_left,BitVec.toNat_ofNat]; omega

def masks := [Reg.r10,.r11]

structure Context (s : S) (n : Nat) : Prop where
  slots : Slots s.vg
  stack : InRegions s.vg.wr (sp s) 328
  write : InRegions s.vg.wr (buf s) n
  sep : (area s).Disjoint (dataR s n)
  src : s.vg.gpr .rsi = buf s
  len : (s.vg.gpr .rdx).toNat = n
  mask : ∀ r ∈ masks, (s.vg.gpr r).toNat % 16 = 0 ∧
    InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr r) 16 ∧
    s.vg.mem.readW (s.vg.gpr r) 128 = (if r = .r10 then rot16 else rot8)
  dis : ∀ r ∈ masks, (area s).Disjoint (tableR s r) ∧ (dataR s n).Disjoint (tableR s r)
  inc : Static s.vg zeroName 48 (copies 4)
  disInc : (area s).Disjoint (incR s) ∧ (dataR s n).Disjoint (incR s)

variable {s u v : S} {n j : Nat} {x : Words} {p : Nat → V}

theorem Context.ready (a : Context s n) (regs : s.vg.xmm = initial p)
    (saved : ∀ d : Addr, 64 ≤ d.toNat ∧ d.toNat ≤ 304 ∧ d.toNat % 16 = 0 → d ≠ 256 →
      s.vg.mem.readW (sp s + d) 128 = p (d.toNat / 16 - 4)) : Ready s.vg p := by
  have dis (d : Addr) (hd : d.toNat ≤ 304) (r : Reg) (hr : r ∈ masks) :
      Sep 16 (sp s+d) (s.vg.gpr r) := by
    apply sep16
    apply (a.dis r hr).1.sub_left
    intro y hy
    exact Region.Contains.byte (b := sp s+d) (n := 16)
      (by simp [area,Region.Contains]; omega) (by simp only [Region.Contains] at hy; omega)
  refine ⟨a.slots,⟨a.mask,?_,?_⟩,dis 256 (by decide),regs,saved⟩
  · intro d hd
    have : d.toNat % 16 = 0 ∧ d.toNat ≤ 304 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl|rfl|rfl <;> decide
    exact ⟨a.slots.aligned d this.1,a.slots.write d this.2,a.slots.read d this.2⟩
  · intro d hd
    apply dis
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl <;> decide

/-- A change to the scratch and a prefix of the message. Only the pointers,
the length and the round counter can change between groups. -/
structure Change (s u : S) (k : Nat) : Prop where
  regs : ∀ r ∉ [Reg.rax,.rsi,.rdi,.rdx], u.vg.gpr r = s.vg.gpr r
  rest : others u.vg = others s.vg
  wr : u.vg.wr = s.vg.wr
  lo : u.lo = s.lo
  frame : VG.Frame [area s,dataR s k] s.vg.mem u.vg.mem

theorem Change.stack {k : Nat} (h : Change s u k) : sp u = sp s := h.regs .rsp (by decide)
theorem Change.rd {k : Nat} (h : Change s u k) : u.vg.rd = s.vg.rd :=
  congrArg (fun x => x.2.2.2.2.2.1) h.rest
theorem Change.syms {k : Nat} (h : Change s u k) : u.vg.syms = s.vg.syms :=
  congrArg (fun x => x.2.2.2.2.2.2.2) h.rest

theorem Context.advance {k : Nat} (a : Context s n) (h : Change s u k) (hk : k ≤ n)
    (dst : buf u = buf s + BitVec.ofNat 64 k) (src : u.vg.gpr .rsi = buf u)
    (len : (u.vg.gpr .rdx).toNat = n-k) : Context u (n-k) := by
  have sub : Region.Sub (dataR u (n-k)) (dataR s n) := by
    rw [dataR,dst]; exact subRegion (by omega)
  have stack : area u = area s := by rw [area,h.stack]; rfl
  have unchanged (r : Region) (d : (area s).Disjoint r ∧ (dataR s n).Disjoint r) :
      ∀ t ∈ [area s,dataR s k], t.Disjoint r := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact d.1
    obtain rfl := List.mem_singleton.mp ht
    exact d.2.sub_left (Region.sub_prefix hk)
  have mask (r : Reg) (hr : r ∈ masks) : u.vg.gpr r = s.vg.gpr r := by
    apply h.regs
    simp [masks] at hr; rcases hr with rfl|rfl <;> decide
  refine ⟨?_,by rw [h.wr,h.stack]; exact a.stack,?_,by rw [stack]; exact a.sep.sub_right sub,
    src,len,?_,?_,?_,?_⟩
  · constructor <;> rw [h.regs .rsp (by decide)]
    · rw [h.regs .rcx (by decide),a.slots.base]
    · exact a.slots.aligned
    · rw [h.rd,h.wr]; exact a.slots.read
    · rw [h.wr]; exact a.slots.write
  · rw [h.wr,dst]; exact in_sub a.write _ (by rw [BitVec.toNat_ofNat]; omega)
  · intro r hr
    rw [mask r hr,h.rd,h.wr,keep_read h.frame (unchanged _ (a.dis r hr))]
    exact a.mask r hr
  · intro r hr
    rw [stack,tableR,mask r hr]
    exact ⟨(a.dis r hr).1,(a.dis r hr).2.sub_left sub⟩
  · constructor <;> rw [h.syms]
    · exact a.inc.aligned
    · rw [h.rd,h.wr]; exact a.inc.read
    · rw [keep_read h.frame (unchanged _ a.disInc)]; exact a.inc.val
  · rw [stack,incR,h.syms]; exact ⟨a.disInc.1,a.disInc.2.sub_left sub⟩

theorem Context.same (a : Context s n) (h : Change s u 0)
    (regs : ∀ r, r ≠ .rax → u.vg.gpr r = s.vg.gpr r) : Context u n :=
  a.advance h (Nat.zero_le _) (by simp [buf,regs]) (by rw [regs .rsi (by decide),a.src,buf,buf,regs .rdi (by decide)])
    (by rw [regs .rdx (by decide),a.len,Nat.sub_zero])

theorem Context.site (a : Context s n) {f : Four} (ho : Output s.vg f) : Site s f n :=
  ⟨ho,a.slots,a.src,a.write,a.sep.sub_left (Region.sub_prefix (by decide))⟩

theorem Context.scratch (a : Context s n) : InRegions s.vg.wr (sp s) 64 := by
  have h := in_sub a.stack 0 (k := 64) (by decide)
  rwa [add_zero] at h

theorem core_change (fr : RoundFrame (entered s p) u) :
    Change s u 0 ∧ (∀ r, r ≠ .rax → u.vg.gpr r = s.vg.gpr r) := by
  have regs (r : Reg) (hr : r ≠ .rax) : u.vg.gpr r = s.vg.gpr r := by
    rw [fr.regs r hr]; simp only [entered,gpr_setReg,hr,↓reduceIte]
  refine ⟨⟨fun r hr => regs r (by intro e; simp [e] at hr),fr.rest,fr.wr,fr.lo,?_⟩,regs⟩
  have init : VG.Frame [area s,dataR s 0] s.vg.mem (entered s p).vg.mem := by
    change VG.Frame _ _ (entryMem s.vg p)
    unfold entryMem
    repeat' apply VG.Frame.writeW (r := area s) _ (by simp) _ (by simp [area,sp,Region.Contains])
    exact VG.Frame.refl _ _
  apply init.trans
  intro y hy
  apply fr.mem
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact fun h => hy _ (List.mem_cons_self ..) (Region.sub_prefix (by decide : 64 ≤ 328) y h)

/-- The caller-visible result up to the common stack release. -/
structure Complete (s u : S) (f : Four) (n : Nat) : Prop where
  regs : ∀ r ∉ [Reg.rax,.rcx,.rdi,.rsi,.rdx,.r10], u.vg.gpr r = s.vg.gpr r
  rest : others u.vg = others s.vg
  wr : u.vg.wr = s.vg.wr
  lo : u.lo = s.lo
  frame : VG.Frame [area s,dataR s n] s.vg.mem u.vg.mem
  data : Xored s.vg.mem u.vg.mem (buf s) f n

theorem Complete.of_end {f : Four} (h : EndGroup s u f n) : Complete s u f n := by
  refine ⟨h.regs,h.rest,h.wr,h.lo,?_,h.data⟩
  intro y hy
  apply h.frame
  intro r hr
  rcases List.mem_cons.mp hr with rfl|hr
  · exact fun e => hy _ (List.mem_cons_self ..) (Region.sub_prefix (by decide : 64 ≤ 328) y e)
  obtain rfl := List.mem_singleton.mp hr
  exact hy (dataR s n) (by simp)

theorem Complete.before {f : Four} (res : Complete u v f n) (a : Context s n)
    (h : Change s u 0) (hb : buf u = buf s) : Complete s v f n := by
  have eq : area u = area s := by rw [area,h.stack]; rfl
  have data : dataR u n = dataR s n := by rw [dataR,hb]; rfl
  refine ⟨?_,res.rest.trans h.rest,res.wr.trans h.wr,res.lo.trans h.lo,?_,?_⟩
  · intro r hr
    rw [res.regs r hr,h.regs]
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at *
    tauto
  · intro y hy
    rw [res.frame y (by rwa [eq,data])]
    apply h.frame
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact hy _ (List.mem_cons_self ..)
    · simp [dataR,Region.Contains]
  · intro i hi
    have out := res.data i hi
    rw [hb] at out
    rw [out]
    congr 1
    apply h.frame
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · intro ha
      apply a.sep _ ha
      simp only [dataR,Region.Contains,add_sub_left,BitVec.toNat_ofNat]; omega
    · obtain rfl := List.mem_singleton.mp hr
      simp [dataR,Region.Contains]

theorem back_edge (a : Context s n) (hn : 256 < n) (hx : x.length = 16)
    (hp : Progress s u (series x j) 4 256 256) (len : ((reduced u).vg.gpr .rdx).toNat = n-256)
    (saved : Saved s.vg (packed (series x j))) :
    ∃ v, Path .outer .core (reduced u) v ∧ Context v (n-256) ∧ Ready v.vg (packed (series x (j+4))) ∧
      Change s v 256 ∧ buf v = buf s + 256 ∧ v.vg.mem = u.vg.mem := by
  have change : Change s (reduced u) 256 := by
    refine ⟨?_,hp.rest,hp.wr,hp.lo,hp.done.frame.mono ?_⟩
    · intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
      simp only [reduced,compareLen,gpr_setReg,hr.2.2.2,↓reduceIte,gpr_arithFlags,hp.regs r hr.2.2.1 hr.2.1]
    · intro r hr
      obtain rfl := List.mem_singleton.mp hr
      exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
  have ctx := a.advance change (by omega) hp.dst (hp.src.trans hp.dst.symm) len
  have keep : Saved (reduced u).vg (packed (series x j)) := by
    intro d hd
    rw [change.regs .rsp (by decide),← saved d hd]
    apply keep_read hp.done.frame
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    apply (a.sep.symm.sub_left (Region.sub_prefix (by omega : 256 ≤ n))).sub_right
    intro y hy
    exact Region.Contains.byte (b := sp s+d) (n := 16)
      (by simp [area,sp,Region.Contains]; omega) (by simp only [sp,Region.Contains] at hy ⊢; omega)
  obtain ⟨t,run⟩ := reload_run (reduced u) x hx j ctx.slots keep ctx.inc
  let v := reloaded (reduced u) (packed (series x (j+4)))
  have c : Context v (n-256) := ctx.same ⟨fun _ _ => rfl,rfl,rfl,rfl,VG.Frame.refl _ _⟩ (fun _ _ => rfl)
  have ex : Exec I (piece .outer).1 (reduced u) t v := .block run
  refine ⟨v,edge ex (b := []) rfl,c,c.ready rfl ?_,⟨change.regs,change.rest,change.wr,change.lo,
    change.frame⟩,hp.dst,rfl⟩
  intro d hd ne
  have hne : d.toNat / 16 - 4 ≠ 12 := by
    rw [ne_eq,← BitVec.toNat_inj,show (256 : Addr).toNat = 256 by decide] at ne
    omega
  rw [columns x hx _ _ hne,← columns x hx j _ hne]
  exact keep d hd

theorem Complete.append (a : Context s n) (hn : 256 < n) (h : Change s u 256)
    (b : buf u = buf s + 256) (first : Xored s.vg.mem u.vg.mem (buf s) (series x j) 256)
    (rest : Complete u v (series x (j+4)) (n-256)) : Complete s v (series x j) n := by
  have eq : area u = area s := by rw [area,h.stack]; rfl
  have sub : Region.Sub (dataR u (n-256)) (dataR s n) := by
    rw [dataR,b]; exact subRegion (i := 256) (by omega)
  have short : Region.Sub (dataR s 256) (dataR s n) := Region.sub_prefix (by omega)
  refine ⟨?_,rest.rest.trans h.rest,rest.wr.trans h.wr,rest.lo.trans h.lo,?_,?_⟩
  · intro r hr
    rw [rest.regs r hr,h.regs]
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at *
    tauto
  · intro y hy
    rw [rest.frame y,h.frame y] <;> intro r hr <;> rcases List.mem_cons.mp hr with rfl|hr
    · exact hy _ (List.mem_cons_self ..)
    · obtain rfl := List.mem_singleton.mp hr; exact fun e => hy _ (by simp) (short y e)
    · rw [eq]; exact hy _ (List.mem_cons_self ..)
    · obtain rfl := List.mem_singleton.mp hr; exact fun e => hy _ (by simp) (sub y e)
  · intro i hi
    have bound : n < 2^64 := a.len ▸ (s.vg.gpr .rdx).isLt
    have outside : ¬ (area s).Contains (buf s + BitVec.ofNat 64 i) 1 := by
      intro ha; apply a.sep _ ha
      simp only [dataR,Region.Contains,add_sub_left,BitVec.toNat_ofNat]; omega
    by_cases e : i < 256
    · rw [rest.frame _,first i e]
      intro r hr
      rcases List.mem_cons.mp hr with rfl|hr
      · rwa [eq]
      obtain rfl := List.mem_singleton.mp hr
      simp only [dataR,Region.Contains,b,show (256 : Addr) = BitVec.ofNat 64 256 from rfl,
        add_sub_add_left_eq_sub,BitVec.toNat_sub,BitVec.toNat_ofNat]
      omega
    · have hx := rest.data (i-256) (by omega)
      have addr : buf u + BitVec.ofNat 64 (i-256) = buf s + BitVec.ofNat 64 i := by
        rw [b,BitVec.add_assoc,show (256 : Addr) = BitVec.ofNat 64 256 from rfl,← BitVec.ofNat_add,
          Nat.add_sub_of_le (by omega)]
      rw [addr] at hx
      rw [hx,h.frame _,show (i-256)%64 = i%64 by omega]
      · simp only [stream,streamRow,series,show j+4+(i-256)/64 = j+i/64 by omega]
      intro r hr
      rcases List.mem_cons.mp hr with rfl|hr
      · exact outside
      obtain rfl := List.mem_singleton.mp hr
      simp only [dataR,Region.Contains,add_sub_left,BitVec.toNat_ofNat]; omega


/-- From any visit to the core through the final output store. -/
theorem loop_run (a : Context s n) (hn : 0 < n) (hx : x.length = 16)
    (h : Ready s.vg (packed (series x j))) :
    ∃ w, Path .core .done s w ∧ Complete s w (series x j) n := by
  induction n using Nat.strong_induction_on generalizing s j with
  | ind n ih =>
    obtain ⟨u,t,run,fr,saved,out,flag⟩ := core_run s _ (fun i => by
      rw [series,chacha20stream.bump_length,hx]) h
    obtain ⟨change,regs⟩ := core_change fr
    have next := a.same change regs
    have site := next.site out
    have branch : Path .core (if n < 256 then .test3 else .group) s u := by
      apply edge run (b := [.branch (decide (n < 256))])
      change (Exit.branch (.vg .b) .test3 .group).next u = _
      change Rind.X86_64.eval (.vg .b) u.vg = _ at flag
      rw [a.len] at flag
      simp only [Exit.next,flag,Option.map_some,decide_eq_true_iff]
    have hb : buf u = buf s := regs .rdi (by decide)
    by_cases small : n < 256
    · rw [ite_eq_left small] at branch
      obtain ⟨w,path,done⟩ := test3_run site next.len next.scratch hn small
      exact ⟨w,branch.trans path,(Complete.of_end done).before a change hb⟩
    rw [ite_eq_right small] at branch
    obtain ⟨v,path,hp,len⟩ := group_run site next.len (by omega)
    by_cases exactGroup : n = 256
    · subst n
      rw [ite_eq_left rfl] at path
      have done := Complete.of_end hp.endGroup
      have endGroup : Complete u (reduced v) (series x j) 256 := by
        refine ⟨?_,done.rest,done.wr,done.lo,done.frame,done.data⟩
        intro r hr
        have ne : r ≠ .rdx := by intro e; simp [e] at hr
        simp only [reduced,compareLen,gpr_setReg,ne,↓reduceIte,gpr_arithFlags,done.regs r hr]
      exact ⟨_,branch.trans path,endGroup.before a change hb⟩
    rw [ite_eq_right exactGroup] at path
    obtain ⟨z,reload,ctx,ready,c,b,mem⟩ := back_edge next (by omega) hx hp len saved
    obtain ⟨w,tail,done⟩ := ih (n-256) (by omega) ctx (by omega) ready
    have first : Xored u.vg.mem z.vg.mem (buf u) (series x j) 256 := by
      rw [mem]; exact hp.done.xored
    exact ⟨w,branch.trans (path.trans (reload.trans tail)),
      (Complete.append next (by omega) c b first done).before a change hb⟩

end rind.x86_64.chacha20ssse3

/-- info: 'rind.x86_64.chacha20ssse3.loop_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20ssse3.loop_run
