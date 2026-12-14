module
public import Rind.X86_64.ChaCha20Poly1305SealOuter
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec
open rind.spec.chacha20stream (ksOf keyBlock)
open Rind.X86_64.ChaCha20Poly1305

/-!
# The first three SSE4.1 data blocks

The first register group supplied the Poly1305 key. The other three
encrypt data. Two are always written on this path. A third full store
enters the batch loop with 192 bytes of pending ciphertext.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal

open WideFeed (Block)
open SealHash (value)
open OpenTail (test)

variable {s t : S} {b : Buffer} {st : Block} {n : Nat}
  {kp r0 r1 : Addr} {key aad : List VG.Byte} {rest : List Region}

def initialBranch : Prog I :=
  .ite .a (.seq (.block SealSse.mainInit) afterInit) (.block SealSse.initRounds_2)

def initialCode : Prog I := .seq (.block SealSse.initRoundsAfterAd_1) initialBranch

private theorem first_full (atT : Batch.At b 0 128 t) (keep : Buffer.Keeps s t)
    (last : OpenXor.GroupRows false t.vg st 2) (c : b.Cursor 0 s)
    (layout : Layout s) (table : Table s b) (frame : b.Frame s kp r0 r1 key aad rest)
    (prev : Previous false s.vg st 3) (sigma : row st 0 = Table.lane 0)
    (len : st.length = 16) (ks : b.ks = ksOf st n) (acc : Acc s (value b r0 r1 aad 0))
    (big : 192 < b.len) (limit : b.len < 2^63) :
    ∃ z, Runs (.seq (.seq (.block SealSse.mainInit) afterInit) (SealHash.suffix false)) t z ∧
      b.Returned true s z key aad rest := by
  obtain ⟨v, _, e, hv, f, _⟩ := Batch.sse_eq (i := 2) (r := .first) atT (by omega) len ks rfl
    (last false (by simp))
  obtain ⟨u, run, g, mem, src, rem, q⟩ := Advance.finish (s := v) (b := b) (i := 3) (j := 0)
    .firstSse hv.src hv.dst hv.len (by omega) rfl ((keep.trans f).acc acc)
  have ctrl := (keep.trans f).control.trans g
  have done : b.Done u.vg.mem 192 := by rw [mem]; exact hv.done
  have batch : Boundary false u b st 3 kp r0 r1 key aad rest :=
    ⟨layout.after ctrl, table.after ctrl c.done done, frame.after c.done done ctrl,
      prev.after layout frame.stack ctrl c.done done, sigma, len, by omega, src, rem, done⟩
  obtain ⟨z, path, ret⟩ := through_batches batch q ks limit
  obtain ⟨_, loop, suffix⟩ := path.split
  have start : Runs (.block SealSse.mainInit) t u := ⟨_, Exec.block (execBlock_append_of e run)⟩
  exact ⟨z, (start.seq loop).seq suffix, ret.before frame.stack c.done done ctrl⟩

theorem after_ad (c : b.Cursor 0 s) (layout : Layout s) (table : Table s b)
    (frame : b.Frame s kp r0 r1 key aad rest) (prev : Previous false s.vg st 3)
    (sigma : row st 0 = Table.lane 0) (len : st.length = 16) (ks : b.ks = ksOf st n)
    (rows : Blocks .s192 s.vg st 0 keyBlock) (acc : Acc s (value b r0 r1 aad 0))
    (lo : 128 < b.len) (limit : b.len < 2^63) :
    ∃ z, Runs (.seq initialCode (SealHash.suffix false)) s z ∧ b.Returned true s z key aad rest := by
  obtain ⟨v, _, e, hv, f, last⟩ := Batch.leading_eq (i := 0) c frame.writable
    (by change 128 ≤ b.len; omega) len ks rows
  let t := test v 192
  have cmp : execBlock I SealSse.cmpq192Rbx v = some (t,[]) := rfl
  have start : Runs (.block SealSse.initRoundsAfterAd_1) s t := ⟨_,Exec.block (execBlock_append_of e cmp)⟩
  have rem : (v.vg.gpr .rbx).toNat = b.len := hv.len
  have flag := OpenTail.compare v 192 (by decide)
  rw [rem] at flag
  have atT : Batch.At b 0 128 t := ⟨hv.src,hv.dst,hv.len,hv.wr,hv.done⟩
  have keep : Buffer.Keeps s t := f.trans ⟨fun _ _ => rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have live : OpenXor.GroupRows false t.vg st 2 := last
  by_cases big : 192 < b.len
  · rw [decide_eq_true big] at flag
    obtain ⟨z, run, ret⟩ := first_full atT keep live c layout table frame prev sigma len ks acc big limit
    obtain ⟨_, ⟨_, body⟩, finish⟩ := run.split
    exact ⟨z, (start.seq ⟨_, Exec.iteT flag body⟩).seq finish, ret⟩
  · rw [decide_eq_false big] at flag
    obtain ⟨u, _, move, pending⟩ := after_groups (i := 0) (k := 2) (by decide) atT keep live
      (by omega) (by change b.len ≤ 128+16*4; omega) len ks acc
    obtain ⟨z, _, run, ret⟩ := pending.finish frame c.done (by omega) (by decide) (by decide) (fun pos => (table.mask layout pos).toMask)
    exact ⟨z, (start.seq ⟨_, Exec.iteF flag (Exec.block move)⟩).seq ⟨_, run⟩, ret⟩

def shortSse : Prog I :=
  seqs [.block SealSse.upTo128, .loop (.block SealSse.upTo128Rounds) (.vg .ne),
    seqs [.block SealSse.upTo128Rounds_1, Rind.X86_64.PolyHashAd.prog]]

def longSse : Prog I :=
  seqs [.block SealSse.entry_2, .loop (.block SealSse.initRounds) (.vg .ne),
    seqs [.block SealSse.initRounds_1, Rind.X86_64.PolyHashAd.prog, .block SealSse.initRoundsAfterAd_1],
    initialBranch, SealHash.Pending.code false]

def finishSse : Prog I :=
  .seq (OpenXor.vectorLoop false (SealHash.body false)) (Finish.code true false)

theorem sealSse_eq : sealSse = seqs [.block SealSse.prologue, .block SealSse.entry_1,
    .ite .be shortSse longSse, finishSse] := rfl

/-- The generated long branch puts the first stores in the AAD block
and joins the short branch just before the vector loop. -/
theorem finish_sse {z : S} (xor : Runs (SealHash.xorCode false) s t)
    (final : Runs (Finish.code true false) t z) : Runs finishSse s z := by
  obtain ⟨_, vectors, ⟨_, empty⟩⟩ := Runs.split (a := OpenXor.vectorLoop false (SealHash.body false))
    (b := .block []) xor
  cases empty with
  | block e =>
    simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, _⟩ := e
    exact vectors.seq final

theorem short_after_ad (c : b.Cursor 0 s) (frame : b.Frame s kp r0 r1 key aad rest)
    (mask : 0 < b.len % 16 → SealHash.Mask b s) (acc : Acc s (value b r0 r1 aad 0))
    (rows : SealHash.Stream false b s 0 (.xmm0 :: SealHash.rest false)) :
    ∃ z, Runs finishSse s z ∧ b.Returned true s z key aad rest := by
  have h : SealHash.Inv false b s r0 r1 aad 0 s := ⟨.refl _,c,rfl,acc,rows⟩
  obtain ⟨z,_,run,ret⟩ := SealHash.through_return h frame c.done (Nat.zero_le _) mask
  obtain ⟨_,xor,final⟩ := Runs.split ⟨_,run⟩
  exact ⟨z,finish_sse xor final,ret⟩

theorem rejoin {u v w z : S} (setup : Runs (.block SealSse.entry_2) s t)
    (rounds : Runs (.loop (.block SealSse.initRounds) (.vg .ne)) t u)
    (feed : Runs (.block SealSse.initRounds_1) u v) (ad : Runs Rind.X86_64.PolyHashAd.prog v w)
    (run : Runs (.seq initialCode (SealHash.suffix false)) w z) :
    Runs (.seq longSse finishSse) s z := by
  obtain ⟨_, start, suffix⟩ := run.split
  obtain ⟨_, first, branch⟩ := Runs.split (a := .block SealSse.initRoundsAfterAd_1) (b := initialBranch) start
  obtain ⟨_, pending, last⟩ := Runs.split (a := SealHash.Pending.code false)
    (b := .seq (SealHash.xorCode false) (Finish.code true false)) suffix
  obtain ⟨_, xor, final⟩ := last.split
  exact (setup.seq (rounds.seq ((feed.seq (ad.seq first)).seq (branch.seq pending)))).seq (finish_sse xor final)

end rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal.after_ad' depends on axioms: [propext,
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
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal.after_ad
