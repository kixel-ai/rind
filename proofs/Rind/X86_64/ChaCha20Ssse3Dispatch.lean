module
public import Rind.X86_64.ChaCha20Ssse3Prepare

@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.spec
open rind.x86_64.chacha20poly1305asm
open Rind.X86_64.ChaCha20Ssse3 hiding rot16

namespace rind.x86_64.chacha20ssse3

set_option linter.unusedSimpArgs false
set_option pp.deepTerms false

/-! Length tests and the graph edges out of the four-way core. -/

variable {s u : S} {f : Four} {n k : Nat} {di : Addr}

theorem Progress.endGroup (h : Progress s u f k di di) : EndGroup s u f (64*k) := by
  refine ⟨?_,h.rest,h.wr,h.lo, h.done.frame.mono ?_,h.done.xored⟩
  · intro r hr
    apply h.regs <;> intro e <;> simp [e] at hr
  · intro r hr; simp [List.mem_singleton.mp hr]

theorem finish_blocks {l next : Label} {is : List Ins} (a : Site s f n)
    (hc : (s.vg.gpr .rdx).toNat = n) (hw : InRegions s.vg.wr (s.vg.gpr .rsp) 64)
    (lo : 64*k ≤ n) (hi : n < 64*(k+1)) (hz : s.vg.zf = some (decide (n = 64*k)))
    (pieceEq : piece l = (.block is, .branch (.vg .e) .done next))
    (run : Steps is s u) (hp : Progress s u f k di di)
    (prep : ∃ v t step, Exec I (piece next).1 u t v ∧ (piece next).2 = .go .bytes ∧
      Prepared u v (stream f k) step (BitVec.ofNat 64 (64*k)) ∧ di + step = BitVec.ofNat 64 (64*k)) :
    ∃ w, Path l .done s w ∧ EndGroup s w f n := by
  obtain ⟨t,ht⟩ := run
  have body : Exec I (piece l).1 s t u := by rw [pieceEq]; exact .block ht
  have flag : Rind.X86_64.eval (.vg .e) u.vg = some (decide (n = 64*k)) := hp.zf.trans hz
  by_cases eq : n = 64*k
  · refine ⟨u,edge body (b := [.branch true]) ?_, eq.symm ▸ hp.endGroup⟩
    rw [pieceEq]; simp only [Exit.next,flag,eq,decide_true,eq_self_iff_true,Option.map_some,↓reduceIte]
  obtain ⟨v,t,step,he,go,pr,hd⟩ := prep
  obtain ⟨w,path,done⟩ := partial_run a hc hw hp pr hd (by omega) hi
  refine ⟨w,Path.trans (edge body (dst := next) (b := [.branch false]) ?_)
    (Path.trans (edge he (dst := .bytes) (b := []) (by rw [go]; rfl)) path),done⟩
  rw [pieceEq]; simp [Exit.next,flag,eq]

def compared (s : S) (x : Addr) : S := {s with vg := compareLen s.vg x}

theorem compare_edge {l yes no : Label} {x : BitVec 32}
    (pieceEq : piece l = (.block [cmpLen x],.branch (.vg .ae) yes no))
    (hc : (s.vg.gpr .rdx).toNat = n) :
    Path l (if (x.signExtend 64).toNat ≤ n then yes else no) s (compared s (x.signExtend 64)) := by
  have body : Exec I (piece l).1 s [] (compared s (x.signExtend 64)) := by
    rw [pieceEq]; exact .block rfl
  have flag : Rind.X86_64.eval (.vg .ae) (compared s (x.signExtend 64)).vg =
      some (!decide ((s.vg.gpr .rdx).toNat < (x.signExtend 64).toNat)) := rfl
  apply edge body (b := [.branch (!decide (n < (x.signExtend 64).toNat))])
  rw [pieceEq]; simp only [Exit.next,flag,hc,Option.map_some,Bool.not_eq_true',decide_eq_false_iff_not,not_lt]

theorem compared_zf (x : Addr) (hc : (s.vg.gpr .rdx).toNat = n) :
    (compared s x).vg.zf = some (decide (n = x.toNat)) := by
  change some ((s.vg.gpr .rdx - x) == 0) = _
  rw [← hc, Option.some.injEq, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, BitVec.toNat_inj, sub_eq_zero]

theorem Site.compared (a : Site s f n) (x : Addr) : Site (compared s x) f n :=
  ⟨⟨a.out.rows,a.out.first⟩,⟨a.slots.base,a.slots.aligned,a.slots.read,a.slots.write⟩,a.src,a.write,a.sep⟩

theorem EndGroup.of_compare {x : Addr} (h : EndGroup (compared s x) u f n) :
    EndGroup s u f n := ⟨h.regs,h.rest,h.wr,h.lo,h.frame,h.data⟩


theorem test1_run (a : Site s f n) (hc : (s.vg.gpr .rdx).toNat = n)
    (hw : InRegions s.vg.wr (s.vg.gpr .rsp) 64) (lo : 0 < n) (hi : n < 128) :
    ∃ w, Path .test1 .done s w ∧ EndGroup s w f n := by
  let v := compared s 64
  have path : Path .test1 (if 64 ≤ n then .one else .short) s v :=
    compare_edge (x := 64) (yes := .one) (no := .short) rfl hc
  have site : Site v f n := a.compared _
  by_cases he : 64 ≤ n
  · rw [ite_eq_left he] at path
    obtain ⟨u,run,hp,hq⟩ := first_run site he
    obtain ⟨z,store,hz⟩ := hp.last site (by decide) he hq 0 (by decide) rfl
    obtain ⟨y,⟨t,pr⟩,hy⟩ := prepare_block z f 1 (by decide) (hz.slots site)
      (hz.output site he) 64 64 .xmm13 .xmm5 .xmm1 ⟨rfl,rfl,rfl⟩
    obtain ⟨w,p,done⟩ := finish_blocks (l := .one) (next := .after1) site hc hw he hi
      (compared_zf 64 hc) rfl (run.append store) hz ⟨y,t,64,.block pr,rfl,hy,rfl⟩
    exact ⟨w,path.trans p,done.of_compare⟩
  · rw [ite_eq_right he] at path
    obtain ⟨u,t,hr,hp⟩ := short_run v f site.slots site.out
    obtain ⟨w,p,done⟩ := partial_run site hc hw site.start hp rfl lo (by omega)
    exact ⟨w,path.trans (Path.trans (edge hr (b := []) (dst := .bytes) rfl) p),done.of_compare⟩

theorem test2_run (a : Site s f n) (hc : (s.vg.gpr .rdx).toNat = n)
    (hw : InRegions s.vg.wr (s.vg.gpr .rsp) 64) (lo : 0 < n) (hi : n < 192) :
    ∃ w, Path .test2 .done s w ∧ EndGroup s w f n := by
  let v := compared s 128
  have path : Path .test2 (if 128 ≤ n then .two else .test1) s v :=
    compare_edge (x := 128) (yes := .two) (no := .test1) rfl hc
  have site : Site v f n := a.compared _
  by_cases he : 128 ≤ n
  · rw [ite_eq_left he] at path
    obtain ⟨u,run,hp,hq⟩ := second_run site he false
    obtain ⟨z,store,hz⟩ := hp.last site (by decide) he hq 64 (by decide) rfl
    obtain ⟨y,⟨t,pr⟩,hy⟩ := prepare_block z f 2 (by decide) (hz.slots site)
      (hz.output site he) 128 128 .xmm10 .xmm14 .xmm8 ⟨rfl,rfl,rfl⟩
    obtain ⟨w,p,done⟩ := finish_blocks (l := .two) (next := .after2) site hc hw he hi
      (compared_zf 128 hc) rfl (run.append store) hz ⟨y,t,128,.block pr,rfl,hy,rfl⟩
    exact ⟨w,path.trans p,done.of_compare⟩
  · rw [ite_eq_right he] at path
    obtain ⟨w,p,done⟩ := test1_run site hc hw lo (by omega)
    exact ⟨w,path.trans p,done.of_compare⟩

theorem test3_run (a : Site s f n) (hc : (s.vg.gpr .rdx).toNat = n)
    (hw : InRegions s.vg.wr (s.vg.gpr .rsp) 64) (lo : 0 < n) (hi : n < 256) :
    ∃ w, Path .test3 .done s w ∧ EndGroup s w f n := by
  let v := compared s 192
  have path : Path .test3 (if 192 ≤ n then .three else .test2) s v :=
    compare_edge (x := 192) (yes := .three) (no := .test2) rfl hc
  have site : Site v f n := a.compared _
  by_cases he : 192 ≤ n
  · rw [ite_eq_left he] at path
    obtain ⟨u,run,hp,hq⟩ := third_run site he
    obtain ⟨z,store,hz⟩ := hp.last site (by decide) he hq 0 (by decide) rfl
    obtain ⟨y,⟨t,pr⟩,hy⟩ := prepare_block z f 3 (by decide) (hz.slots site)
      (hz.output site he) 64 192 .xmm15 .xmm9 .xmm3 ⟨rfl,rfl,rfl⟩
    obtain ⟨w,p,done⟩ := finish_blocks (l := .three) (next := .after3) site hc hw he hi
      (compared_zf 192 hc) rfl (run.append store) hz ⟨y,t,64,.block pr,rfl,hy,rfl⟩
    exact ⟨w,path.trans p,done.of_compare⟩
  · rw [ite_eq_right he] at path
    obtain ⟨w,p,done⟩ := test2_run site hc hw lo (by omega)
    exact ⟨w,path.trans p,done.of_compare⟩

def reduced (s : S) : S :=
  {s with vg := (compareLen s.vg 256).setReg .rdx (s.vg.gpr .rdx - 256)}

theorem group_run (a : Site s f n) (hc : (s.vg.gpr .rdx).toNat = n) (hn : 256 ≤ n) :
    ∃ v, Path .group (if n = 256 then .done else .outer) s (reduced v) ∧
      Progress s v f 4 256 256 ∧ ((reduced v).vg.gpr .rdx).toNat = n-256 := by
  obtain ⟨v,h,hp⟩ := full_stores a hn
  have sub : Steps [.vg (.alu .sub .rdx (.imm 256))] v (reduced v) := ⟨[],rfl⟩
  obtain ⟨t,ht⟩ := h.append sub
  have body : Exec I (piece .group).1 s t (reduced v) := .block ht
  have len := (congrArg BitVec.toNat (hp.regs .rdx (by decide) (by decide))).trans hc
  have flag : Rind.X86_64.eval (.vg .ne) (reduced v).vg = some (!decide (n = 256)) := by
    change (compared v 256).vg.zf.map (!·) = _
    rw [compared_zf _ len]; rfl
  refine ⟨v,edge body (b := [.branch (!decide (n = 256))]) ?_,hp,?_⟩
  · change (Exit.branch (.vg .ne) .outer .done).next _ = _
    by_cases hn : n = 256 <;> simp [Exit.next,flag,hn]
  · change (v.vg.gpr .rdx - 256).toNat = _
    rw [BitVec.toNat_sub, show (256 : Addr).toNat = 256 by decide]; omega

end rind.x86_64.chacha20ssse3

/-- info: 'rind.x86_64.chacha20ssse3.test3_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20ssse3.test3_run

/-- info: 'rind.x86_64.chacha20ssse3.group_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20ssse3.group_run

