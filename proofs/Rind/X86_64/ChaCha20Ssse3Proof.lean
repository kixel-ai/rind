module
public import Rind.MemoryBytes
public import Rind.X86_64.ChaCha20Ssse3Entry
public import VerifiedGarbage.TCB.X86_64.Target
public import RindIsa.Proven

@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.spec
open rind.x86_64.chacha20poly1305asm
open Rind.X86_64.ChaCha20Ssse3 hiding rot16

namespace rind.x86_64.chacha20ssse3

set_option linter.unusedSimpArgs false
set_option pp.deepTerms false

variable {s : S}

def released (u : S) : S :=
  let g := u.vg
  {u with vg := {g.setReg .rsp (g.gpr .r9) with
    wr := ⟨g.gpr .r9,8⟩ :: g.wr.tail
    mem := lose g.mem (sp u) 328 g.unknowns
    unknowns := fun i => g.unknowns (i+82)}}

structure Restored (s u : S) : Prop where
  /-- Stores use 320 bytes. Moving RSP back makes the entire 328-byte allocation unknown. -/
  stores : ∃ w, Path .start .done s w ∧ Exec I (piece .done).1 w [] u ∧
    VG.Frame [area (base s),dataR s (len s)] s.vg.mem w.vg.mem
  frame : VG.Frame [⟨sp s - 328,328⟩,dataR s (len s)] s.vg.mem u.vg.mem
  abi : abiPreserved s.vg u.vg
  wr : u.vg.wr = s.vg.wr
  rd : u.vg.rd = s.vg.rd

theorem release_run {u : S} (h : Pre s) (path : Path .start .done s u)
    (done : Complete (base s) u (series (initialWords s) 0) (len s)) :
    (∃ t, Run (some .done) u t (released u)) ∧ Restored s (released u) ∧
    Xored s.vg.mem (released u).vg.mem (buf s) (series (initialWords s) 0) (len s) := by
  obtain ⟨rest,hw,_⟩ := h.wr
  have w := done.wr.trans (stack_eq rest hw)
  have sav : u.vg.gpr .r9 = sp s := done.regs .r9 (by decide)
  have ptr : sp u = sp s - 328 := done.regs .rsp (by decide)
  have dealloc : (sp u).toNat + 328 = (u.vg.gpr .r9).toNat := by
    have := h.room
    rw [sav,ptr,BitVec.toNat_sub,show (328 : Addr).toNat = 328 by decide]; omega
  have body : Exec I (piece .done).1 u [] (released u) := by
    apply Exec.block
    change execBlock I [.leaRsp (m .r9 0)] u = _
    rw [execBlock_acc,execAcc_cons]
    have ea : u.vg.ea (m .r9 0) = u.vg.gpr .r9 := BitVec.add_zero _
    have claimed : Rind.X86_64.claimed u.vg = some 336 := by
      simp only [Rind.X86_64.claimed,w,stack,show u.vg.gpr .rsp = sp s - 328 from ptr,↓reduceIte]
    have lt : (sp u).toNat < (u.vg.gpr .r9).toNat := by omega
    have eq : (u.vg.gpr .r9).toNat - (sp u).toNat = 328 := by omega
    simp only [Rind.X86_64.exec,ea,Rind.X86_64.moveSp,claimed,Option.bind_some,
      show u.vg.gpr .rsp = sp u from rfl,not_le.mpr lt,and_false,lt,eq,↓reduceIte,
      show (328 : Nat) ≤ 336 by decide,Nat.reduceSub,execAcc_nil]
    rfl
  have keep (y : Addr) (hy : ¬ (⟨sp s - 328,328⟩ : Region).Contains y 1) : (released u).vg.mem y = u.vg.mem y := by
    change lose u.vg.mem (sp u) 328 u.vg.unknowns y = _
    change ¬ (y - (sp s-328)).toNat + 1 ≤ 328 at hy
    rw [lose,ptr,ite_eq_right (by omega)]
  have fr : VG.Frame [⟨sp s - 328,328⟩,dataR s (len s)] s.vg.mem (released u).vg.mem := by
    intro y hy
    rw [keep y (hy _ (List.mem_cons_self ..))]
    apply done.frame
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact fun e => hy _ (List.mem_cons_self ..) (Region.sub_prefix (by decide : 320 ≤ 328) y e)
    exact hy _ (List.mem_cons_of_mem _ hr)
  refine ⟨⟨_,.step body (b := []) (dst := none) rfl .stop⟩,⟨⟨u,path,body,done.frame⟩,fr,⟨?_,?_,?_⟩,?_,?_⟩,?_⟩
  · intro r hr
    cases r <;> first | exact sav | exact done.regs _ (by decide) | exact absurd hr (by decide)
  · apply Mem.readW_congr
    intro i hi
    have addr : (sp s + BitVec.ofNat 64 i - (sp s-328)).toNat = 328+i := by
      rw [show sp s + BitVec.ofNat 64 i - (sp s-328) = 328 + BitVec.ofNat 64 i by bv_omega,
        BitVec.toNat_add,show (328 : Addr).toNat = 328 by decide,BitVec.toNat_ofNat]
      omega
    apply fr
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · change ¬ (sp s + BitVec.ofNat 64 i - (sp s-328)).toNat + 1 ≤ 328
      omega
    obtain rfl := List.mem_singleton.mp hr
    apply h.sep _
    change (sp s + BitVec.ofNat 64 i - (sp s-328)).toNat + 1 ≤ 336
    omega
  · exact congrArg (fun z => z.2.2.2.2.1.extractLsb' 6 10) done.rest
  · change ⟨u.vg.gpr .r9,8⟩ :: u.vg.wr.tail = s.vg.wr
    rw [w,sav,hw]; rfl
  · exact congrArg (fun z => z.2.2.2.2.2.1) done.rest
  · intro i hi
    rw [keep]
    · exact done.data i hi
    · intro ha
      apply h.sep _ (Region.sub_prefix (by decide : 328 ≤ 336) _ ha)
      change (buf s + BitVec.ofNat 64 i - buf s).toNat + 1 ≤ len s
      rw [add_sub_left,BitVec.toNat_ofNat]; have := h.bound; omega

open VG.Spec.Poly1305 (bytesAt)
open chacha20stream (ksOf stateOf)

def keyBytes (s : S) := (keyWords s).flatMap BitVec.toLEBytes
def nonceBytes (s : S) := (nonceWords s).flatMap BitVec.toLEBytes

theorem vec_byte (v : V) (j : Nat) (hj : j < 16) :
    v.toLEBytes[j]! = v.extractLsb' (8*j) 8 := by
  have hi : j < v.toLEBytes.length := by simp [BitVec.toLEBytes_length,hj]
  rw [chacha20stream.getElem!_lt' _ _ hi]
  apply BitVec.eq_of_getElem_eq
  intro k hk
  rw [BitVec.getElem_toLEBytes_eq_getElem _ _ _ hi hk (by omega), BitVec.getElem_extractLsb',
    BitVec.getLsbD_eq_getElem (by omega)]

theorem stream_byte (x : Words) (hx : x.length = 16) (n i : Nat) (hi : i < 64*n) :
    (ksOf x n)[i]! = (stream (fun j => chacha20stream.bump x (j+1)) (i/64)).byte (i%64) := by
  let b := i/64
  let r := i%64/16
  let j := i%64%16
  have hb : b < n := by unfold b; omega
  have hr : r < 4 := by unfold r; omega
  have hj : j < 16 := by unfold j; omega
  have addr : 64*b + 16*r + j = i := by unfold b r j; omega
  have eq := congrArg (fun l : List (BitVec 8) => l[j]!) (chacha20stream.ksOf_chunk x hx n b r hb hr)
  simp only [List.getElem!_eq_getElem?_getD,List.getElem?_take,hj,↓reduceIte,List.getElem?_drop,addr] at eq
  let f := fun j => chacha20stream.bump x (j+1)
  have er : (stream f b).row r = chacha20stream.row (chacha20stream.keyBlock (f b)) r := by
    interval_cases r <;> rfl
  change _ = ((stream f b).row r).extractLsb' (8*j) 8
  rw [er,← vec_byte _ _ hj]
  simp only [List.getElem!_eq_getElem?_getD]
  exact eq

theorem encryption {v : S} (out : Xored s.vg.mem v.vg.mem (buf s) (series (initialWords s) 0) (len s)) :
    bytesAt v.vg.mem (buf s) (len s) = chacha20.encrypt (keyBytes s) (counter s) (nonceBytes s)
      (bytesAt s.vg.mem (buf s) (len s)) := by
  let x := stateOf (keyBytes s) (counter s - 1) (nonceBytes s)
  have key : (keyBytes s).length = 32 := by rw [keyBytes,vg.length_flatMap_toLEBytes]; rfl
  have nonce : (nonceBytes s).length = 12 := by rw [nonceBytes,vg.length_flatMap_toLEBytes]; rfl
  have sz := chacha20stream.stateOf_length _ _ (counter s-1) key nonce
  have eq : initialWords s = stateOf (keyBytes s) (counter s) (nonceBytes s) := by
    rw [stateOf,keyBytes,nonceBytes,vg.words_flatMap,vg.words_flatMap]; rfl
  have seriesEq : series (initialWords s) 0 = fun i => chacha20stream.bump x (i+1) := by
    funext i
    rw [series,eq,chacha20stream.bump_stateOf _ _ _ key]
    unfold x
    rw [chacha20stream.bump_stateOf _ _ _ key,chacha20stream.ctr_succ,Nat.zero_add,sub_add_cancel]
  have enc := chacha20stream.ksOf_encrypt _ _ (bytesAt s.vg.mem (buf s) (len s)) (counter s-1)
    key nonce (len s) (by rw [poly1305.bytesAt_length]; omega)
  rw [sub_add_cancel] at enc
  rw [← enc]
  apply List.ext_getElem
  · rw [List.length_zipWith,poly1305.bytesAt_length,poly1305.bytesAt_length,chacha20stream.length_ksOf _ sz]
    omega
  intro i hi hi'
  have h : i < len s := by rwa [poly1305.bytesAt_length] at hi
  have h' : i < (ksOf x (len s)).length := by rw [chacha20stream.length_ksOf _ sz]; omega
  have e := out i h
  rw [seriesEq,← stream_byte x sz (len s) i (by omega),chacha20stream.getElem!_lt' _ _ h'] at e
  simp only [List.getElem_zipWith,bytesAt,List.getElem_map,List.getElem_range]
  exact e

structure Post (s u : S) : Prop where
  output : rind.memoryBytes u.vg.mem (buf s) (len s) = chacha20.encrypt (keyBytes s) (counter s) (nonceBytes s)
    (rind.memoryBytes s.vg.mem (buf s) (len s))
  preserved : Restored s u

theorem correct (s : S) (h : Pre s) : ∃ t u, Run (some .start) s t u ∧ Post s u := by
  obtain ⟨w,path,done⟩ := start_run h
  obtain ⟨⟨_,release⟩,rest,out⟩ := release_run h path done
  obtain ⟨t,run⟩ := path.run release
  exact ⟨t,_,run,encryption out,rest⟩

/-- A concrete layout with the two statics adjacent and nonempty input. -/
def witness : S where
  vg := {
    gpr := fun r => match r with
      | .rdi | .rsi => 4096 | .rdx => 129 | .rcx => 8192 | .r8 => 8224 | .rsp => 16392 | _ => 0
    cf := none, zf := none, sf := none, of := none
    syms := fun sym => if sym = rotName then 12288 else 12336
    mem := fun a => ((Rind.X86_64.ChaCha20Ssse3.rot16 ++ zero).flatMap BitVec.toLEBytes)[(a-12288).toNat]!
    rd := [⟨8192,32⟩,⟨8224,16⟩,⟨12288,16⟩,⟨12304,16⟩,⟨12320,16⟩,⟨12368,16⟩,⟨12384,16⟩]
    wr := [⟨16392,8⟩,⟨4096,129⟩]}
  lo := 0

theorem apart (a b : Addr) (m n : Nat) (ha : a.toNat+m ≤ 2^64) (hb : b.toNat+n ≤ 2^64)
    (h : a.toNat+m ≤ b.toNat ∨ b.toNat+n ≤ a.toNat) : Region.Disjoint ⟨a,m⟩ ⟨b,n⟩ := by
  intro y h₁ h₂
  simp only [Region.Contains,BitVec.toNat_sub] at h₁ h₂
  omega

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
theorem pre_witness : Pre witness := by
  refine ⟨by decide,by decide,rfl,⟨_,rfl,by decide⟩,by decide,by decide,by decide,by decide,
    apart _ _ _ _ (by decide) (by decide) (by decide),?_,?_,?_,?_,?_⟩
  all_goals
    refine ⟨by decide,by decide,by decide +kernel,apart _ _ _ _ (by decide) (by decide) (by decide),
      apart _ _ _ _ (by decide) (by decide) (by decide)⟩

/-- The Linux four-way routine computes RFC 8439 encryption in place, preserves
the System V frame and leaks only its public arguments and table addresses. -/
theorem chacha20_ctr32_ssse3_4x_correct :
    (∀ s, Pre s → ∃ t u, Run (some .start) s t u ∧ Post s u) ∧ GraphCT Pre Pub ∧ ∃ s, Pre s :=
  ⟨correct,fun _ _ _ _ _ _ _ _ => constant_time,witness,pre_witness⟩

end rind.x86_64.chacha20ssse3

/-- info: 'rind.x86_64.chacha20ssse3.chacha20_ctr32_ssse3_4x_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20ssse3.chacha20_ctr32_ssse3_4x_correct
