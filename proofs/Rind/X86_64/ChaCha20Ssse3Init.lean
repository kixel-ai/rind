module
public import Rind.X86_64.ChaCha20Ssse3Stores

@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.spec
open rind.x86_64.chacha20poly1305asm
open Rind.X86_64.ChaCha20Ssse3 hiding rot16

namespace rind.x86_64.chacha20ssse3

set_option linter.unusedSimpArgs false
set_option pp.deepTerms false

/-! The first group broadcasts the original words. Later groups read
the saved columns, adding four in each lane of the counter column. -/

open chacha20stream (bump bump_get bump_length)

def series (x : Words) (j : Nat) : Four := fun i => bump x (j+i)
def copies (w : chacha20.Word) := ofDwords w w w w

theorem columns (x : Words) (hx : x.length = 16) (j i : Nat) (hi : i ≠ 12) :
    packed (series x j) i = copies x[i]! := by
  simp only [packed,series,bump_get x hx,hi,↓reduceIte,copies]

theorem counters (x : Words) (hx : x.length = 16) :
    XBinOp.eval .paddd (copies x[12]!) (ofDwords 0 1 2 3) = packed (series x 0) 12 := by
  simp only [packed,series,bump_get x hx,↓reduceIte,copies,paddd_W]
  rfl

theorem next_counters (x : Words) (hx : x.length = 16) (j : Nat) :
    XBinOp.eval .paddd (packed (series x j) 12) (copies 4) = packed (series x (j+4)) 12 := by
  simp only [packed,series,bump_get x hx,↓reduceIte,copies,paddd_W]
  congr 1 <;> bv_omega

theorem splat0 (a b c d : chacha20.Word) :
    shufDwords (ofDwords a b c d) 0 = copies a := by
  change copies (dword (ofDwords a b c d) 0) = _
  rw [dword_W0]

theorem splat1 (a b c d : chacha20.Word) :
    shufDwords (ofDwords a b c d) 85 = copies b := by
  change copies (dword (ofDwords a b c d) 1) = _
  rw [dword_W1]

theorem splat2 (a b c d : chacha20.Word) :
    shufDwords (ofDwords a b c d) 170 = copies c := by
  change copies (dword (ofDwords a b c d) 2) = _
  rw [dword_W2]

theorem splat3 (a b c d : chacha20.Word) :
    shufDwords (ofDwords a b c d) 255 = copies d := by
  change copies (dword (ofDwords a b c d) 3) = _
  rw [dword_W3]

/-- The sixteen saved columns, with the counter slot left to `enter`. -/
def bank (mm : Mem) (sp : Addr) (p : Nat → V) : Mem :=
  let mm := mm.writeW (sp + 64) (p 0)
  let mm := mm.writeW (sp + 80) (p 1)
  let mm := mm.writeW (sp + 96) (p 2)
  let mm := mm.writeW (sp + 112) (p 3)
  let mm := mm.writeW (sp + 128) (p 4)
  let mm := mm.writeW (sp + 144) (p 5)
  let mm := mm.writeW (sp + 160) (p 6)
  let mm := mm.writeW (sp + 176) (p 7)
  let mm := mm.writeW (sp + 192) (p 8)
  let mm := mm.writeW (sp + 208) (p 9)
  let mm := mm.writeW (sp + 224) (p 10)
  let mm := mm.writeW (sp + 240) (p 11)
  let mm := mm.writeW (sp + 272) (p 13)
  let mm := mm.writeW (sp + 288) (p 14)
  mm.writeW (sp + 304) (p 15)

theorem bank_frame (mm : Mem) (sp : Addr) (p : Nat → V) :
    VG.Frame [⟨sp,328⟩] mm (bank mm sp p) := by
  simp only [bank]
  repeat' apply VG.Frame.writeW (r := ⟨sp,328⟩) _ (by simp) _ (by simp [Region.Contains])
  exact VG.Frame.refl _ _

set_option maxHeartbeats 1600000 in
theorem bank_read (mm : Mem) (sp : Addr) (p : Nat → V) (d : Addr)
    (hd : 64 ≤ d.toNat ∧ d.toNat ≤ 304 ∧ d.toNat % 16 = 0) (ne : d ≠ 256) :
    (bank mm sp p).readW (sp+d) 128 = p (d.toNat / 16 - 4) := by
  let i := d.toNat / 16 - 4
  have hi : i < 16 := by unfold i; omega
  have he : d = BitVec.ofNat 64 (64+16*i) := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat]; unfold i; omega
  change _ = p i
  rw [he] at ne ⊢
  interval_cases i <;>
    first | exact absurd (by decide) ne |
      simp (disch := unfold chacha20poly1305asm.Sep; decide) only [bank,Nat.reduceMul,Nat.reduceAdd,
        ← BitVec.ofNat_eq_ofNat,skip_slot,readW_writeW_128]

structure Static (g : State) (sym : String) (d : Addr) (v : V) : Prop where
  aligned : (g.syms sym + d).toNat % 16 = 0
  read : InRegions (g.rd ++ g.wr) (g.syms sym + d) 16
  val : g.mem.readW (g.syms sym + d) 128 = v

structure Loaded (g : State) (x : Words) : Prop where
  sigma : g.xmm .xmm11 = chacha20poly1305asm.row x 0
  keyLo : g.xmm .xmm15 = chacha20poly1305asm.row x 1
  keyHi : g.xmm .xmm7 = chacha20poly1305asm.row x 2
  ctr : g.xmm .xmm3 = chacha20poly1305asm.row x 3

def expanded (s : S) (p : Nat → V) : S :=
  {s with vg := {s.vg with xmm := initial p, mem := bank s.vg.mem (s.vg.gpr .rsp) p}}

def spread : List Ins :=
  splat .xmm8 .xmm9 .xmm10 .xmm11 .rsp 64 ++
  splat .xmm12 .xmm13 .xmm14 .xmm15 .rcx (-128) ++
  splat .xmm4 .xmm5 .xmm6 .xmm7 .rcx (-64) ++
  [x (.pshufd .xmm0 .xmm3 0), x (.pshufd .xmm1 .xmm3 0x55),
   .xload .paddd .xmm0 (.sym ⟨zeroName, 32⟩),
   x (.pshufd .xmm2 .xmm3 0xaa), .movdqaStore (m .rcx 16) .xmm1,
   x (.pshufd .xmm3 .xmm3 0xff), .movdqaStore (m .rcx 32) .xmm2, .movdqaStore (m .rcx 48) .xmm3]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem spread_run (s : S) (words : Words) (hx : words.length = 16)
    (h : Loaded s.vg words) (hs : Slots s.vg) (hz : Static s.vg zeroName 32 (ofDwords 0 1 2 3))
    (sep : ∀ d : Addr, d.toNat ≤ 304 → Sep 16 (s.vg.gpr .rsp + d) (s.vg.syms zeroName + 32)) :
    Steps spread s (expanded s (packed (series words 0))) := by
  have skip (d : Addr) (hd : d.toNat ≤ 304) := skip_store (sep d hd)
  obtain ⟨al,rd,hz⟩ := hz
  simp only [BitVec.ofNat_eq_ofNat] at al rd hz skip
  unfold Steps
  simp only [execBlock_acc]
  have wr := hs.write 64#64 (by decide)
  frame_run [wr,spread,splat,hs.base,hs.aligned,hs.write,al,rd,hz,skip,h.sigma,h.keyLo,h.keyHi,h.ctr]
  simp only [Option.some.injEq,Prod.mk.injEq,exists_eq_right,and_true,expanded,Rind.X86_64.State.mk.injEq]
  refine ⟨_,?_,rfl⟩
  apply eq_of_vec
  · funext r
    cases r <;> simp (disch := decide) only [xmm_setXmm,xmm_withMem,initial,work,reduceCtorEq,
      ↓reduceIte, chacha20poly1305asm.row,Nat.reduceMul,Nat.reduceAdd,← BitVec.ofNat_eq_ofNat,
      splat0,splat1,splat2,splat3,columns words hx,counters words hx]
  · simp only [ymmHi_setXmm,ymmHi_withMem]
  · simp only [zmmHi_setXmm,zmmHi_withMem]
  · simp (disch := decide) only [novec_setXmm,bank,← BitVec.ofNat_eq_ofNat,chacha20poly1305asm.row,
      Nat.reduceMul,Nat.reduceAdd,splat0,splat1,splat2,splat3,columns words hx]
    rfl

def reloaded (s : S) (p : Nat → V) : S := {s with vg := {s.vg with xmm := initial p}}

set_option maxHeartbeats 900000 in
theorem reload_run (s : S) (x : Words) (hx : x.length = 16) (j : Nat) (hs : Slots s.vg)
    (saved : Saved s.vg (packed (series x j))) (hz : Static s.vg zeroName 48 (copies 4)) :
    Steps reload s (reloaded s (packed (series x (j+4)))) := by
  obtain ⟨al,rd,hz⟩ := hz
  simp only [BitVec.ofNat_eq_ofNat] at al rd hz
  unfold Saved at saved
  unfold Steps
  simp only [execBlock_acc]
  frame_run [reload,hs.base,hs.aligned,hs.read,al,rd,hz,saved]
  simp only [Option.some.injEq,Prod.mk.injEq,reloaded,Rind.X86_64.State.mk.injEq,and_true]
  refine ⟨_,?_,rfl⟩
  apply eq_of_vec
  · funext r
    cases r <;> simp (disch := decide) only [xmm_setXmm,initial,work,reduceCtorEq,↓reduceIte,
      ← BitVec.ofNat_eq_ofNat, columns x hx,next_counters x hx]
  · simp only [ymmHi_setXmm]
  · simp only [zmmHi_setXmm]
  · simp only [novec_setXmm]
    rfl

def prologue : List Ins := [.vg (.mov .r9 (.reg .rsp)), .aluRsp .sub 328]

def allocated (s : S) : S :=
  let sp := s.vg.gpr .rsp
  let p := sp - 328
  let g := arithFlags (s.vg.setReg .r9 sp) p (decide (sp.toNat < 328)) (subOverflow sp 328 p)
  {s with vg := {g.setReg .rsp p with wr := ⟨p,336⟩ :: s.vg.wr.tail}}

theorem allocate_run (s : S) (wr : List Region) (hw : s.vg.wr = ⟨s.vg.gpr .rsp,8⟩ :: wr)
    (hlo : s.lo.toNat + 328 ≤ (s.vg.gpr .rsp).toNat) : Steps prologue s (allocated s) := by
  let sp := s.vg.gpr .rsp
  have h : (sp-328).toNat = sp.toNat - 328 := by
    unfold sp
    rw [BitVec.toNat_sub,show (328 : Addr).toNat = 328 by decide]; omega
  have ok : s.lo.toNat ≤ (sp-328).toNat ∧ (sp-328).toNat ≤ sp.toNat := by
    change s.lo.toNat + 328 ≤ sp.toNat at hlo
    omega
  have eq : sp.toNat - (sp-328).toNat = 328 := by
    change s.lo.toNat + 328 ≤ sp.toNat at hlo
    omega
  let g := arithFlags (s.vg.setReg .r9 sp) (sp-328) (decide (sp.toNat < 328)) (subOverflow sp 328 (sp-328))
  have first : Steps [.vg (.mov .r9 (.reg .rsp))] s {s with vg := s.vg.setReg .r9 sp} := ⟨[],rfl⟩
  apply first.append (b := [.aluRsp .sub 328])
  refine ⟨[],?_⟩
  rw [execBlock_acc,execAcc_cons]
  change execAcc (Rind.X86_64.moveSp {s with vg := g} (sp-328)) [] [] = _
  have claim : Rind.X86_64.claimed g = some 8 := by
    simp [Rind.X86_64.claimed,g,hw]
  simp only [Rind.X86_64.moveSp,claim,Option.bind_some,show g.gpr .rsp = sp from rfl,ok,↓reduceIte,eq,
    Nat.zero_add, execAcc_nil]
  rfl

def fetch : List Ins :=
  [.xload .movdqa .xmm11 (.sym ⟨rotName, 32⟩),
   .vg (.movdquLoad .xmm15 (m .rcx 0)), .vg (.movdquLoad .xmm7 (m .rcx 16)),
   .vg (.movdquLoad .xmm3 (m .r8 0)), .lea .rcx (m .rsp 256),
   .leaSym .r10 ⟨rotName, 0⟩, .leaSym .r11 ⟨rotName, 16⟩]

def pointers (g : State) : State :=
  ((g.setReg .rcx (g.gpr .rsp + 256)).setReg .r10 (g.syms rotName)).setReg .r11 (g.syms rotName + 16)

def fetched (s : S) (x : Words) : S :=
  let g := pointers s.vg
  let g := g.setXmm .xmm11 (chacha20poly1305asm.row x 0)
  let g := g.setXmm .xmm15 (chacha20poly1305asm.row x 1)
  let g := g.setXmm .xmm7 (chacha20poly1305asm.row x 2)
  {s with vg := g.setXmm .xmm3 (chacha20poly1305asm.row x 3)}

structure Inputs (g : State) (x : Words) : Prop where
  sigma : Static g rotName 32 (chacha20poly1305asm.row x 0)
  key : InRegions (g.rd ++ g.wr) (g.gpr .rcx) 32
  nonce : InRegions (g.rd ++ g.wr) (g.gpr .r8) 16
  lo : g.mem.readW (g.gpr .rcx) 128 = chacha20poly1305asm.row x 1
  hi : g.mem.readW (g.gpr .rcx + 16) 128 = chacha20poly1305asm.row x 2
  ctr : g.mem.readW (g.gpr .r8) 128 = chacha20poly1305asm.row x 3

theorem fetch_run (s : S) (x : Words) (h : Inputs s.vg x) : Steps fetch s (fetched s x) := by
  obtain ⟨⟨al,rd,val⟩,key,nonce,lo,hi,ctr⟩ := h
  have k0 := in_sub key 0 (k := 16) (by decide)
  have k1 := in_sub key 16 (k := 16) (by decide)
  simp only [BitVec.ofNat_eq_ofNat,BitVec.add_zero,add_zero] at k0 k1 al rd val hi
  unfold Steps
  simp only [execBlock_acc]
  frame_run [fetch,al,rd,val,k0,k1,nonce,lo,hi,ctr,gpr_setReg]
  exact ⟨_,rfl⟩

end rind.x86_64.chacha20ssse3

/-- info: 'rind.x86_64.chacha20ssse3.spread_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20ssse3.spread_run

/-- info: 'rind.x86_64.chacha20ssse3.reload_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20ssse3.reload_run
