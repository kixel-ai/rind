module
public import Rind.X86_64.ChaCha20Poly1305SealAvxOuter
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec
open rind.spec.chacha20stream (ksOf)
open Rind.X86_64.ChaCha20Poly1305

/-!
# AVX2 seal's initial stores

The first data block shares a vector group with the one-time key.
The next four blocks are whole pairs. After storing these five blocks
the code advances only the input and tests the size of the sixth and
seventh blocks together.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal.Pipeline

open WideFeed (Block)
open OpenXor (data)
open OpenTail (test)

variable {s t : S} {b : Buffer} {st : Block} {n : Nat}
  {kp r0 r1 : Addr} {key aad : List VG.Byte} {rest : List Region}

def firstRegs : List XReg := [.xmm3,.xmm11]
def firstFive := (Batch.loads 0 firstRegs ++ Batch.stores true 0 firstRegs) ++
  Batch.avx .third 64 true ++ Batch.avx .second 192 true

def order := (SealAvx2.initRoundsAfterAd_1.drop 28).take 5

def advanceFive : List Ins :=
  [.lea .rsi (m .rsi 320),.vg (.alu .sub .rbx (.imm 320)),.vg (.mov .rcx (.imm 320)),
   .vg (.alu .cmp .rbx (.imm 128))]

theorem first_eq : SealAvx2.initRoundsAfterAd_1 = firstFive ++ order ++ advanceFive := rfl

private theorem five (h : Batch.At b 0 0 s) (fit : 320 < b.len) (len : st.length = 16)
    (ks : b.ks = ksOf st n) (one : Batch.Chunks true b.ks 0 (data true s.vg) 0 firstRegs)
    (rows : Batch.Available true s.vg st 1 [.third,.second]) :
    ∃ t w, execBlock I firstFive s = some (t,w) ∧ Batch.At b 0 320 t ∧ Buffer.Keeps s t ∧
      OpenXor.GroupRows true t.vg st 5 := by
  obtain ⟨u, _, run, hu, f, same⟩ := Batch.packed_store h firstRegs (by decide)
    (by change 64 ≤ b.len; omega) one
  have keep (r : Group) (hi : Bool) : get hi r u.vg = get hi r s.vg := by
    cases r <;> cases hi <;> simp [get,lane,Group.apply,fun x hx => (same x hx).1,
      fun x hx => (same x hx).2,firstRegs]
  rw [Batch.Available, Batch.Available] at rows
  obtain ⟨v, _, e, hv, g, other⟩ := Batch.avx_eq (i := 1) (r := .third) hu
    (by change 192 ≤ b.len; omega) len ks rfl (fun hi => (keep _ hi).trans (rows.1 hi (by simp))) true
  obtain ⟨t, _, last, ht, k, rest⟩ := Batch.avx_eq (i := 3) (r := .second) hv
    fit.le len ks rfl (fun hi => (other _ (by simp) hi).trans ((keep _ hi).trans (rows.2.1 hi (by simp)))) true
  exact ⟨t,_,execBlock_append_of (execBlock_append_of run e) last,ht,(f.trans g).trans k,
    fun hi ok => (rest _ (by simp) hi).trans ((other _ (by simp) hi).trans
      ((keep _ hi).trans (rows.2.2 hi ok)))⟩

private theorem arrange (h : Batch.At b 0 320 s) (last : OpenXor.GroupRows true s.vg st 5)
    (len : st.length = 16) (ks : b.ks = ksOf st n) :
    ∃ t, execBlock I order s = some (t,[]) ∧ Batch.At b 0 320 t ∧ Buffer.Keeps s t ∧
      OpenXor.Rows true b 320 t.vg := by
  refine ⟨?_,?_,?_⟩
  pick_goal 2
  · rfl
  exact ⟨⟨h.src,h.dst,h.len,h.wr,h.done⟩,⟨fun _ _ => rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    OpenXor.avx_rows last len ks rfl rfl rfl rfl⟩

theorem initial (h : Batch.At b 0 0 s) (fit : 320 < b.len) (len : st.length = 16)
    (ks : b.ks = ksOf st n) (one : Batch.Chunks true b.ks 0 (data true s.vg) 0 firstRegs)
    (rows : Batch.Available true s.vg st 1 [.third,.second]) :
    ∃ t, Runs (.block SealAvx2.initRoundsAfterAd_1) s t ∧ Batch.At b 0 320 t 320 ∧ Buffer.Control s t ∧
      (∀ a, Acc s a → Acc t a) ∧
      OpenXor.Rows true b 320 t.vg ∧ t.vg.gpr .rcx = 320 ∧ I.eval .be t = some (decide (b.len ≤ 448)) := by
  obtain ⟨u,_,e,hu,f,live⟩ := five h fit len ks one rows
  obtain ⟨v,order,hv,g,packed⟩ := arrange hu live len ks
  have adv : ∃ w, execBlock I (advanceFive.take 3) v = some (w,[]) ∧ Buffer.Control v w ∧ (∀ a, Acc v a → Acc w a) ∧
      w.vg.gpr .rsi = v.vg.gpr .rsi + 320 ∧ w.vg.gpr .rdi = v.vg.gpr .rdi ∧
      w.vg.gpr .rbx = v.vg.gpr .rbx - 320 ∧ w.vg.gpr .rcx = 320 ∧ w.vg.mem = v.vg.mem ∧
      OpenXor.Rows true b 320 w.vg := by
    refine ⟨?_,?_,?_⟩
    pick_goal 2
    · rfl
    exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,fun _ a => ⟨a.lt,a.mod⟩,rfl,rfl,rfl,rfl,rfl,fun k hk a => packed k hk a⟩
  obtain ⟨w,move,k,keep,src,dst,rem,cnt,mem,live⟩ := adv
  let t := test w 128
  have cmp : execBlock I (advanceFive.drop 3) w = some (t,[]) := rfl
  have left : (w.vg.gpr .rbx).toNat = b.len - 320 := by
    rw [rem,BitVec.toNat_sub_of_le (by change 320 ≤ (v.vg.gpr .rbx).toNat; rw [hv.len]; omega),hv.len]
    rfl
  have flag := below w 128 (by decide)
  simp only [left,show b.len - 320 ≤ 128 ↔ b.len ≤ 448 by omega] at flag
  rw [first_eq]
  exact ⟨t,⟨_,Exec.block (execBlock_append_of (execBlock_append_of e order) (execBlock_append_of move cmp))⟩,
    ⟨by change w.vg.gpr .rsi = _; rw [src,hv.src,Buffer.atByte,BitVec.add_zero]; rfl,
      dst.trans hv.dst,left,by change InRegions w.vg.wr _ _; rw [k.wr]; exact hv.wr,
      by change b.Done w.vg.mem _; rw [mem]; exact hv.done⟩,
    ((f.trans g).control.trans k).trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    fun a ha => ⟨(keep a ((f.trans g).acc ha)).lt,(keep a ((f.trans g).acc ha)).mod⟩,
    fun i hi a => live i hi a,cnt,flag⟩

end rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal.Pipeline
