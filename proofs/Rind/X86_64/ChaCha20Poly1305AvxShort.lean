module
public import Rind.X86_64.ChaCha20Poly1305AvxShortPack
public import Rind.X86_64.ChaCha20Poly1305Sse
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
# Both AVX2 directions up to 320 bytes

The short paths agree through the call to the AAD hash. The compare
at 192 bytes chooses how many register pairs supply the keystream.
-/

open Rind.X86_64.ChaCha20Poly1305.SealAvx2
open Interleave.Small.OpenTail (test returned_test)
open Interleave.Small.Seal (below)
open Interleave.Small.Seal.Pipeline (suffix)

def shortCode (three : Bool) : Prog I :=
  if three then seqs [.block upTo320,.loop (.block upTo320Rounds) (.vg .ne),.block upTo320Rounds_1]
  else seqs [.block upTo192,.loop (.block upTo192Rounds) (.vg .ne),.block upTo192Rounds_1]

theorem short_key (three : Bool) (h : Start s b aad rest) (sigma : row st 0 = Table.lane 0)
    (len : st.length = 16) (pair : Pair s.vg st) :
    ∃ t, Runs (shortCode three) s t ∧ Setup s t ∧ Stored t.vg.mem (t.vg.gpr .rbp) st ∧ Packed three t.vg st := by
  cases three
  · obtain ⟨v,u,_,run,e,f,rows⟩ := short192 h len pair
    obtain ⟨t,_,pack,key,live⟩ := short_pack false (h.after f) len rows
    obtain ⟨_,setup,loop⟩ := run.split
    exact ⟨t,setup.seq (loop.seq ⟨_,Exec.block (execBlock_append_of e pack)⟩),
      f.trans key.toSetup,key.stored,live⟩
  · obtain ⟨v,u,_,run,e,f,rows⟩ := short320 h sigma len pair
    obtain ⟨t,_,pack,key,live⟩ := short_pack true (h.after f) len rows
    obtain ⟨_,setup,loop⟩ := run.split
    exact ⟨t,setup.seq (loop.seq ⟨_,Exec.block (execBlock_append_of e pack)⟩),
      f.trans key.toSetup,key.stored,live⟩

def shortSuffix (isSeal : Bool) : Prog I :=
  if isSeal then suffix else Finish.code false true

def shortAd (isSeal : Bool) : Prog I :=
  if isSeal then seqs [.block short,Rind.X86_64.PolyHashAd.prog,.block shortAfterAd]
  else .seq (.seq (.block short) Rind.X86_64.PolyHashAd.prog) (Interleave.ShortOpen.code true)

def shortAvx (isSeal : Bool) : Prog I :=
  seqs [.block cmpq192Rbx,.ite .be (shortCode false) (shortCode true),shortAd isSeal]

theorem short_case (isSeal three : Bool) (h : Start s b aad rest) (len : st.length = 16)
    (sigma : row st 0 = Table.lane 0) (pair : Pair s.vg st) (ks : b.ks = ksOf st n)
    (limit : b.len ≤ if three then 320 else 192) :
    ∃ z, Runs (.seq (shortCode three) (.seq (shortAd isSeal) (shortSuffix isSeal))) s z ∧
      b.Returned isSeal s z (otk st) aad rest := by
  obtain ⟨v,setup,f,stored,live⟩ := short_key three h sigma len pair
  obtain ⟨t,e,g,mem,lo,hi⟩ := move_size v
  have move : Runs (.block short) v t := ⟨_,Exec.block e⟩
  have full := f.trans g
  have ht := h.after full
  have frame := ht.frame (st := st) (by rw [mem,g.bp]; exact stored) len
  obtain ⟨w,ad,k,c,fr,op,se⟩ := hash_ad ht.cursor frame ht.ad
  have out : Packed three w.vg st := by
    unfold Packed State.ymm
    rw [k.loVec,k.hiVec,lo,hi]
    exact live
  have stream := avx_stream (b := reset b t) out len ks limit
  have before {p : Bool} {z : S} (ret : (reset b t).Returned p w z (otk st) aad rest) :
      b.Returned p s z (otk st) aad rest :=
    h.returned full (ret.before frame.stack ht.cursor.done c.done k.toControl)
  cases isSeal
  · obtain ⟨z,run,ret⟩ := Interleave.ShortOpen.after_ad true c fr op stream
    obtain ⟨_,vectors,finish⟩ := run.split
    exact ⟨z,setup.seq (((move.seq ad).seq vectors).seq finish),before ret⟩
  · have table := ht.table.after k.toControl ht.cursor.done c.done
    obtain ⟨_,z,step,finish,ret⟩ := Interleave.Small.Seal.Pipeline.short_after_ad c fr
      (fun pos => (table.mask (ht.layout.after k.toControl) pos).toMask) se stream
    exact ⟨z,setup.seq ((move.seq (ad.seq step)).seq finish),before ret⟩


theorem avx_short (isSeal : Bool) (h : Start s b aad rest) (len : st.length = 16)
    (sigma : row st 0 = Table.lane 0) (pair : Pair s.vg st) (ks : b.ks = ksOf st n) (limit : b.len ≤ 320) :
    ∃ z, Runs (.seq (shortAvx isSeal) (shortSuffix isSeal)) s z ∧ b.Returned isSeal s z (otk st) aad rest := by
  have e : execBlock I cmpq192Rbx s = some (test s 192,[]) := rfl
  have flag := below s 192 (by decide)
  rw [h.cursor.len,Nat.sub_zero] at flag
  by_cases small : b.len ≤ 192
  · rw [decide_eq_true small] at flag
    obtain ⟨z,run,ret⟩ := short_case isSeal false (h.tested 192) len sigma pair ks small
    obtain ⟨_,⟨_,a⟩,rest⟩ := run.split
    obtain ⟨_,ad,finish⟩ := rest.split
    exact ⟨z,(Runs.seq ⟨_,Exec.block e⟩ (Runs.seq ⟨_,Exec.iteT flag a⟩ ad)).seq finish,returned_test ret⟩
  rw [decide_eq_false small] at flag
  obtain ⟨z,run,ret⟩ := short_case isSeal true (h.tested 192) len sigma pair ks limit
  obtain ⟨_,⟨_,a⟩,rest⟩ := run.split
  obtain ⟨_,ad,finish⟩ := rest.split
  exact ⟨z,(Runs.seq ⟨_,Exec.block e⟩ (Runs.seq ⟨_,Exec.iteF flag a⟩ ad)).seq finish,returned_test ret⟩

open Interleave.Small.Seal.Pipeline (longPath)

def avxBody (isSeal : Bool) : Prog I :=
  seqs [.block SealAvx2.begin,.block SealAvx2.cmpq320Rbx,
    .ite .be (shortAvx isSeal) (if isSeal then longPath else avxOpenLong),shortSuffix isSeal]

theorem avx_eq (isSeal : Bool) : (if isSeal then sealAvx2 else openAvx2) =
    .seq (.block SealSse.prologue) (avxBody isSeal) := by cases isSeal <;> rfl

theorem avx
    (isSeal : Bool) (h : Start s b aad rest) (d : Data s.vg st) (ks : b.ks = ksOf st n)
    (bound : b.len < 2^63) :
    ∃ z, Runs (avxBody isSeal) s z ∧ b.Returned isSeal s z (otk st) aad rest := by
  obtain ⟨v,setup,f,_,pair⟩ := avx_load h d
  have e : execBlock I SealAvx2.cmpq320Rbx v = some (test v 320,[]) := rfl
  have flag := below v 320 (by decide)
  have hv := h.after f
  rw [hv.cursor.len,Nat.sub_zero] at flag
  change I.eval .be _ = some (decide (b.len ≤ 320)) at flag
  have ht := hv.tested 320
  by_cases small : b.len ≤ 320
  · rw [decide_eq_true small] at flag
    obtain ⟨z,run,ret⟩ := avx_short isSeal ht d.len d.sigma pair ks small
    exact ⟨z,setup.seq (choose e flag run),h.returned f (returned_test ret)⟩
  rw [decide_eq_false small] at flag
  have large : 320 < b.len := Nat.lt_of_not_ge small
  cases isSeal
  · obtain ⟨z,run,ret⟩ := avx_open ht d.len d.sigma pair ks (by change 64 ≤ b.len; omega)
    exact ⟨z,setup.seq (skip (x := shortAvx false) e flag run),h.returned f (returned_test ret)⟩
  · obtain ⟨z,run,ret⟩ := avx_seal ht d.len d.sigma pair ks large bound
    exact ⟨z,setup.seq (skip (x := shortAvx true) e flag run),h.returned f (returned_test ret)⟩

end rind.x86_64.chacha20poly1305asm.Entry

/-- info: 'rind.x86_64.chacha20poly1305asm.Entry.avx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr12_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr4_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr8_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb16._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb8._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pxor_W._native.bv_decide.ax_1_43,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12a._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12b._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7a._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7b._native.bv_decide.ax_1_45] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Entry.avx
