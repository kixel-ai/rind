module
public import Rind.X86_64.ChaCha20Poly1305WideSeal
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec
open rind.spec.chacha20stream (ksOf)
open Rind.X86_64.ChaCha20Poly1305

/-!
# A full SSE4.1 seal iteration

More than 256 bytes remain. The last store completes a batch whose
entire ciphertext will be authenticated in the next iteration or tail.
The loop back edge uses a signed length comparison.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal

open WideFeed (Block)
open SealHash (value)
open OpenTail (test)

variable {s t u : S} {b : Buffer} {st : Block} {i j n : Nat} {initial : Bool}
  {kp r0 r1 : Addr} {key aad : List VG.Byte} {rest : List Region}

/-- The stored prefix and reference scratch may both change. A return
from the new boundary is a return with the original caller's bytes. -/
def Back (isSeal : Bool) (b : Buffer) (s : S) (b' : Buffer) (t : S)
    (key aad : List VG.Byte) (rest : List Region) : Prop :=
  ∀ z, b'.Returned isSeal t z key aad rest → b.Returned isSeal s z key aad rest

private theorem fourth (h : Batch.At b (64*i) 192 s) (frame : b.Frame u kp r0 r1 key aad rest)
    (done : b.Done u.vg.mem (64*i)) (keep : Buffer.Keeps u s)
    (layout : Layout u) (table : Table u b) (prev : Previous false u.vg st (i+4))
    (sigma : row st 0 = Table.lane 0) (len : st.length = 16) (ks : b.ks = ksOf st n)
    (acc : Acc u (value b r0 r1 aad (64*i))) (live : OpenXor.GroupRows false s.vg st (i+3))
    (fit : 64*i+256 < b.len) (limit : b.len < 2^63) :
    ∃ t, Runs (.block SealSse.mainLoopXor) s t ∧ Boundary false t b st (i+4) kp r0 r1 key aad rest ∧
      Queued false false t b (i+4) (64*i) r0 r1 aad ∧ Buffer.Control u t ∧
      I.eval .g t = some (decide (192 < (t.vg.gpr .rbx).toNat)) := by
  obtain ⟨v, _, e, hv, f, _⟩ := Batch.sse_eq (i := i+3) (r := .first) h (by omega) len ks
    (by omega) (live false (by simp))
  obtain ⟨w, run, g, mem, src, rem, q⟩ := Advance.finish (s := v) (b := b) (i := i+4) (j := 64*i)
    .nextSse hv.src hv.dst hv.len (by omega) (by change 64*i+256 = 64*(i+4); omega) ((keep.trans f).acc acc)
  let t := test w 192
  have cmp : execBlock I SealSse.cmpq192Rbx w = some (t,[]) := rfl
  have ctrl : Buffer.Control u t := (keep.trans f).control.trans (g.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩)
  have out : b.Done t.vg.mem (64*(i+4)) := by
    change b.Done w.vg.mem _
    rw [mem, Nat.mul_add]; exact hv.done
  have flag := (Cursor.signed (w.vg.gpr .rbx) 192 (by omega) (by decide)).1
  refine ⟨t, ⟨_, Exec.block (execBlock_append_of (execBlock_append_of e run) cmp)⟩, ?_,
    ⟨q.dst,q.bytes,⟨q.acc.lt,q.acc.mod⟩,q.cnt,q.r8⟩, ctrl, congrArg some flag⟩
  exact ⟨layout.after ctrl, table.after ctrl done out, frame.after done out ctrl,
    prev.after layout frame.stack ctrl done out, sigma, len, by omega, src, rem, out⟩

theorem store_four (c : b.Cursor (64*i) s) (layout : Layout s)
    (frame : b.Frame s kp r0 r1 key aad rest) (table : Table s b)
    (fit : 64*i+256 < b.len) (limit : b.len < 2^63) (sigma : row st 0 = Table.lane 0)
    (len : st.length = 16) (ks : b.ks = ksOf st n) (slots : WideFeed.SseSlots s.vg st i)
    (rows : WideFeed.four s.vg st i (chacha20.innerBlock^[10])) (acc : Acc s (value b r0 r1 aad (64*i))) :
    ∃ b' t, Runs WideStore.lastSse s t ∧ Boundary false t b' st (i+4) kp r0 r1 key aad rest ∧
      Queued false false t b' (i+4) (64*i) r0 r1 aad ∧ b'.ks = b.ks ∧ b'.len = b.len ∧
      Back true b s b' t key aad rest ∧ I.eval .g t = some (decide (192 < (t.vg.gpr .rbx).toNat)) := by
  obtain ⟨u, v, _, e, h, f, write, atV, g, live⟩ := WideStore.prefix_eq (p := false) true c layout frame
    (by change 64*(i+3) ≤ _; omega) len ks slots rows
  let w := test v 256
  have cmp : execBlock I [.vg (.alu .cmp .rbx (.imm 256))] v = some (w,[]) := rfl
  have rem : (v.vg.gpr .rbx).toNat = b.len - 64*i := atV.len
  have flag := below v 256 (by decide)
  rw [decide_eq_false (by omega)] at flag
  have atW : Batch.At (b.refresh s u) (64*i) 192 w := ⟨atV.src,atV.dst,atV.len,atV.wr,atV.done⟩
  have keep : Buffer.Keeps u w := g.trans ⟨fun _ _ => rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have ch : WideInit.Changes false s u := ⟨h.toControl,.inr write⟩
  have prev := Previous.sse (s := u) (ch.slots layout slots)
  have done := c.done.refresh frame.stack h
  have a : Acc u (value (b.refresh s u) r0 r1 aad (64*i)) := by
    rw [value, Buffer.refresh_output frame.stack]; exact f.acc acc
  have fr := frame.refresh h
  obtain ⟨t, ⟨_, store⟩, next, q, ctrl, back⟩ := fourth atW fr done keep (layout.after h.toControl)
    (table.refresh layout h) prev sigma len (n := n) ks a live fit limit
  exact ⟨_, t, ⟨_, Exec.seq (Exec.block (execBlock_append_of e cmp)) (Exec.iteF flag store)⟩, next, q,
    rfl, rfl, fun _ ret => (ret.before fr.stack done next.done ctrl).refresh frame.stack h, back⟩

end rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal
