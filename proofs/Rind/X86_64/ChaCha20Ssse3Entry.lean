module
public import Rind.X86_64.ChaCha20Ssse3Loop
public import Rind.VgChaCha20

@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.spec
open rind.x86_64.chacha20poly1305asm
open Rind.X86_64.ChaCha20Ssse3 hiding rot16

namespace rind.x86_64.chacha20ssse3

set_option linter.unusedSimpArgs false
set_option pp.deepTerms false

/-! System V entry conditions. The two statics need not occupy different
sections. Only the buffer and stack must stay clear of the table reads. -/

def len (s : S) := (s.vg.gpr .rdx).toNat
def stack (s : S) : Region := ⟨sp s - 328,336⟩
def keyLo (s : S) := s.vg.mem.readW (s.vg.gpr .rcx) 128
def keyHi (s : S) := s.vg.mem.readW (s.vg.gpr .rcx + 16) 128
def ctrNonce (s : S) := s.vg.mem.readW (s.vg.gpr .r8) 128
def fourWords (v : V) : Words := [dword v 0,dword v 1,dword v 2,dword v 3]
def keyWords (s : S) := fourWords (keyLo s) ++ fourWords (keyHi s)
def nonceWords (s : S) := (fourWords (ctrNonce s)).drop 1
def counter (s : S) := dword (ctrNonce s) 0
def initialWords (s : S) := chacha20stream.sigma ++ keyWords s ++ fourWords (ctrNonce s)

theorem repack (v : V) : ofDwords (dword v 0) (dword v 1) (dword v 2) (dword v 3) = v := by
  simp only [ofDwords,dword]; bv_decide

def Literal (s : S) (sym : String) (d : Addr) (v : V) : Prop :=
  let p := s.vg.syms sym + d
  p.toNat % 16 = 0 ∧ ⟨p,16⟩ ∈ s.vg.rd ∧ s.vg.mem.readW p 128 = v ∧
    (stack s).Disjoint ⟨p,16⟩ ∧ (dataR s (len s)).Disjoint ⟨p,16⟩

structure Pre (s : S) : Prop where
  pos : 0 < len s
  bound : len s < 2^64
  src : s.vg.gpr .rsi = buf s
  wr : ∃ rest, s.vg.wr = ⟨sp s,8⟩ :: rest ∧ dataR s (len s) ∈ rest
  key : ⟨s.vg.gpr .rcx,32⟩ ∈ s.vg.rd
  nonce : ⟨s.vg.gpr .r8,16⟩ ∈ s.vg.rd
  room : s.lo.toNat + 328 ≤ (sp s).toNat
  align : (sp s).toNat % 16 = 8
  sep : (stack s).Disjoint (dataR s (len s))
  mask16 : Literal s rotName 0 rot16
  mask8 : Literal s rotName 16 rot8
  sigma : Literal s rotName 32 (ofDwords 0x61707865 0x3320646e 0x79622d32 0x6b206574)
  start : Literal s zeroName 32 (ofDwords 0 1 2 3)
  inc : Literal s zeroName 48 (copies 4)

def base (s : S) := fetched (allocated s) (initialWords s)

variable {s : S}

theorem stack_eq (rest : List Region) (hw : s.vg.wr = ⟨sp s,8⟩ :: rest) :
    (base s).vg.wr = stack s :: rest := by
  change stack s :: s.vg.wr.tail = _
  rw [hw]; rfl

theorem from_rd {r : Region} (h : r ∈ s.vg.rd) (wr : List Region) :
    InRegions (s.vg.rd ++ wr) r.base r.len :=
  ⟨r,List.mem_append_left _ h,Region.contains_self _ _⟩

theorem Pre.inputs (h : Pre s) : Inputs (allocated s).vg (initialWords s) := by
  exact ⟨⟨h.sigma.1,from_rd h.sigma.2.1 _,h.sigma.2.2.1⟩,from_rd h.key _,from_rd h.nonce _,
    (repack (keyLo s)).symm,(repack (keyHi s)).symm,(repack (ctrNonce s)).symm⟩

theorem Pre.context (h : Pre s) : Context (base s) (len s) := by
  obtain ⟨rest,hw,mem⟩ := h.wr
  have frame : InRegions (base s).vg.wr (sp (base s)) 336 :=
    ⟨stack s,by rw [stack_eq rest hw]; simp,Region.contains_self _ _⟩
  have sub : Region.Sub (area (base s)) (stack s) := Region.sub_prefix (by decide : 320 ≤ 336)
  have slots : Slots (base s).vg := by
    refine ⟨rfl,?_,fun d hd => @readable (base s).vg _ _ (in_sub frame d (by omega)),
      fun d hd => in_sub frame d (by omega)⟩
    intro d hd
    change (sp s - 328 + d).toNat % 16 = 0
    have ha := h.align
    rw [BitVec.toNat_add, BitVec.toNat_sub, show (328 : Addr).toNat = 328 by decide]
    omega
  have m16 := h.mask16
  simp only [Literal,add_zero] at m16
  refine ⟨slots,?_,?_,h.sep.sub_left sub,h.src,rfl,?_,?_,
    ⟨h.inc.1,from_rd h.inc.2.1 _,h.inc.2.2.1⟩,h.inc.2.2.2.1.sub_left sub,h.inc.2.2.2.2⟩
  · have h := in_sub frame 0 (k := 320) (by decide)
    rwa [add_zero] at h
  · exact ⟨dataR s (len s),by rw [stack_eq rest hw]; exact List.mem_cons_of_mem _ mem,
      Region.contains_self _ _⟩
  · intro r hr
    simp [masks] at hr
    rcases hr with rfl|rfl
    · exact ⟨m16.1,from_rd m16.2.1 _,m16.2.2.1⟩
    · exact ⟨h.mask8.1,from_rd h.mask8.2.1 _,h.mask8.2.2.1⟩
  · intro r hr
    simp [masks] at hr
    rcases hr with rfl|rfl
    · exact ⟨m16.2.2.2.1.sub_left sub,m16.2.2.2.2⟩
    · exact ⟨h.mask8.2.2.2.1.sub_left sub,h.mask8.2.2.2.2⟩

/-- Keep the saved vectors abstract while carrying the scratch frame
through the first iteration. -/
theorem expanded_loop {b : S} {x : Words} {n : Nat} (ctx : Context b n)
    (pos : 0 < n) (size : x.length = 16) :
    ∃ w, Path .core .done (expanded b (packed (series x 0))) w ∧ Complete b w (series x 0) n := by
  let u := expanded b (packed (series x 0))
  have change : Change b u 0 := by
    refine ⟨fun _ _ => rfl,rfl,rfl,rfl,(bank_frame _ _ _).mono ?_⟩
    intro r hr; obtain rfl := List.mem_singleton.mp hr; exact List.mem_cons_self ..
  have c := ctx.same change (fun _ _ => rfl)
  have ready := c.ready (p := packed (series x 0)) rfl (bank_read _ _ _)
  obtain ⟨w,path,done⟩ := loop_run c pos size ready
  exact ⟨w,path,done.before ctx change rfl⟩

theorem start_edge {u : S} (h : Steps init s u) : Path .start .core s u := by
  obtain ⟨t,hr⟩ := h
  exact edge (t := t) (.block hr) (b := []) rfl

theorem start_run (h : Pre s) :
    ∃ w, Path .start .done s w ∧ Complete (base s) w (series (initialWords s) 0) (len s) := by
  obtain ⟨rest,hw,_⟩ := h.wr
  have hp := allocate_run s rest hw h.room
  have hf := fetch_run _ _ h.inputs
  have ctx := h.context
  have loaded : Loaded (base s).vg (initialWords s) := ⟨rfl,rfl,rfl,rfl⟩
  have size : (initialWords s).length = 16 := rfl
  have hs := spread_run (base s) _ size loaded ctx.slots
    ⟨h.start.1,from_rd h.start.2.1 _,h.start.2.2.1⟩ (by
      intro d hd
      apply sep16
      apply h.start.2.2.2.1.sub_left
      intro y hy
      change (⟨sp s-328+d,16⟩ : Region).Contains y 1 at hy
      exact Region.Contains.byte (b := sp s-328+d) (n := 16)
        (by simp [stack,Region.Contains]; omega) (by simp only [Region.Contains] at hy; omega))
  have initPath := start_edge ((hp.append hf).append hs)
  obtain ⟨w,path,done⟩ := expanded_loop ctx h.pos size
  exact ⟨w,initPath.trans path,done⟩

end rind.x86_64.chacha20ssse3

/-- info: 'rind.x86_64.chacha20ssse3.start_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20ssse3.start_run
