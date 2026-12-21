module
public import Rind.X86_64.ChaCha20Poly1305OpenBatch
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec
open rind.spec.chacha20stream (ksOf)
open rind.spec.poly1305 (padBlocks_append bytesAt_add bytesAt_length)
open Rind.X86_64.ChaCha20Poly1305

/-!
# A full open iteration

SSE4.1 consumes all sixteen ciphertext blocks during the rounds.
AVX2 consumes thirty then hashes the last two during the stores.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave.OpenExit

open WideFeed (Block)
open WideInit (Ready Changes)

variable {s u t : S} {p : Bool} {b : Buffer} {st : Block} {i n : Nat} {kp r0 r1 : Addr}
  {key aad : List VG.Byte} {rest : List Region}

def setup (p : Bool) := if p then OpenAvx2.mainLoop_1 else OpenSse.mainLoop_1

def mainRounds (p : Bool) : Prog I :=
  if p then .loop (.block OpenAvx2.mainLoopRounds) (.vg .ne) else Sse.main false

def batch (p : Bool) := seqs [.block (setup p), mainRounds p, .block (post p)]

def Start (p : Bool) (s : S) :=
  if p then s.vg.gpr .rcx = 0 else s.vg.gpr .rcx = 4 ∧ s.vg.gpr .r8 = s.vg.gpr .rsi

private theorem start (h : Ready p s b st i kp r0 r1 key aad rest)
    (dst : s.vg.gpr .rdi = b.atByte (64*i)) (acc : Acc s (b.openPrefix (64*i) r0 r1 aad)) :
    ∃ u, execBlock I ((setup p).drop (WideInit.code p).length) s = some (u,[]) ∧
      Ready p u b st i kp r0 r1 key aad rest ∧ b.Cursor (64*i) u ∧
      Acc u (b.openPrefix (64*i) r0 r1 aad) ∧ Buffer.Control s u ∧ Start p u := by
  cases p
  all_goals
    refine ⟨?_, ?_, ?_⟩
    pick_goal 2
    · rfl
    refine ⟨⟨⟨h.layout.base,h.layout.aligned,h.layout.table⟩, ?frame, ?table, h.len, h.rows, ?slots,
      h.src,h.left,h.done,h.le⟩, ⟨h.src,dst,h.left,h.done⟩, ⟨acc.lt,acc.mod⟩, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, ?_⟩
    case frame => exact h.frame.after h.done h.done ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    case table => exact h.table.after ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ h.done h.done
    case slots => exact Changes.slots (s := s) ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,.inl rfl⟩ h.layout h.slots
  · exact ⟨rfl,rfl⟩
  · exact BitVec.xor_self

private theorem main (h : Ready p s b st i kp r0 r1 key aad rest)
    (acc : Acc s (b.openPrefix (64*i) r0 r1 aad)) (init : Start p s)
    (fit : 64*(i+blocks p) ≤ b.len) :
    ∃ u, Runs (mainRounds p) s u ∧ Changes p s u ∧
      WideStore.Rows p u.vg st i (chacha20.innerBlock^[10]) ∧ u.vg.gpr .rsi = s.vg.gpr .rsi ∧
      u.vg.gpr .rdi = s.vg.gpr .rdi ∧ u.vg.gpr .rbx = s.vg.gpr .rbx ∧
      Acc u (b.openPrefix (64*i+16*hashes p) r0 r1 aad) := by
  have eq : hashed s (s.vg.gpr .rsi) r0 r1 (b.openPrefix (64*i) r0 r1 aad) (hashes p) =
      b.openPrefix (64*i+16*hashes p) r0 r1 aad := by
    unfold hashed Buffer.openPrefix
    rw [h.src, h.done.read (hash_fit fit), ← padBlocks_append _ (4*i) _ _ _ (by rw [bytesAt_length]; omega),
      Buffer.atByte, ← bytesAt_add]
  rw [← eq]
  have k := h.frame.slots
  have rd := hash_fit fit
  cases p
  · change s.vg.gpr .rcx = 4 ∧ s.vg.gpr .r8 = s.vg.gpr .rsi at init
    have ptr : s.vg.gpr (cursor false) = s.vg.gpr .rsi := init.2
    have ready : Sse.Setup false s r0 r1 4 := ⟨by decide,fun _ => rfl,by rw [k.r.rbp]; exact k.r,
      k.lo,k.hi,h.table.masks .s192,WideStore.spill h.layout h.frame,
      by rw [ptr,h.src]; exact h.sse_input rd⟩
    obtain ⟨u, _, e, f, keep, _, _, _, a⟩ := Sse.main_loop ready acc init.1 (by simp)
    rw [ptr] at a
    exact ⟨u, ⟨_,e⟩, WideInit.sse_changes f (keep _ (by decide)), WideFeed.sse_rows h.len h.rows f,
      keep _ (by decide), keep _ (by decide), keep _ (by decide), a⟩
  · obtain ⟨u, _, e, vec, keep, _, a⟩ := openAvx2_main_loop s kp r0 r1 k.r k.lo k.hi _ acc
      (h.table.masks .a384) (WideStore.spillY h.layout h.frame h.table) init
      (by rw [h.src]; exact h.avx_input rd)
    exact ⟨u, ⟨_,e⟩, WideInit.avx_changes ⟨vec,keep _ (by decide)⟩ (keep _ (by decide)),
      WideFeed.avx_rows h.len h.rows vec,keep _ (by decide),keep _ (by decide),keep _ (by decide),a⟩

theorem iteration (h : StateAt p s b st i kp r0 r1 key aad rest) (ks : b.ks = ksOf st n)
    (fit : 64*(i+blocks p) ≤ b.len) :
    ∃ t b', Runs (batch p) s t ∧ Next p s b t b' st i kp r0 r1 key aad rest := by
  obtain ⟨u, _, e, scratch, regs, hu⟩ := WideInit.setup h.batch
  have stack := h.batch.frame.stack
  have a : Acc u ((b.refresh s u).openPrefix (64*i) r0 r1 aad) := by
    rw [refresh_prefix stack u h.batch.le]
    constructor <;> rw [regs]
    · exact h.acc.lt
    · exact h.acc.mod
  obtain ⟨v, prep, hv, cv, av, ctrl, init⟩ := start hu (by rw [regs]; exact h.dst) a
  obtain ⟨w, run, f, rows, src, dst, rem, acc⟩ := main hv av init fit
  have sw := f.scratch hv.layout
  have cw : ((b.refresh s u).refresh v w).Cursor (64*i) w :=
    ⟨src.trans cv.src, dst.trans cv.dst, by rw [rem]; exact cv.len, cv.done.refresh hv.frame.stack sw⟩
  have aw : Acc w (((b.refresh s u).refresh v w).openPrefix (64*i+16*hashes p) r0 r1 aad) := by
    rw [refresh_prefix hv.frame.stack w (hash_fit fit)]
    exact acc
  obtain ⟨t, b', _, last, next⟩ := store_batch cw (hv.layout.after f.toControl) (hv.frame.refresh sw)
    (hv.table.refresh hv.layout sw) h.batch.sigma hv.len fit (n := n) ks (f.slots hv.layout hv.slots) rows aw
  have first : Runs (.block (setup p)) s v := by
    have eq : setup p = WideInit.code p ++ (setup p).drop (WideInit.code p).length := by cases p <;> rfl
    rw [eq]
    exact ⟨_, Exec.block (execBlock_append_of e prep)⟩
  refine ⟨t,b',first.seq (run.seq ⟨_,Exec.block last⟩),next.state,next.ks,next.len,?_⟩
  intro z ret
  have back := ((next.back z ret).refresh hv.frame.stack sw).before hu.frame.stack hu.done hv.done ctrl
  exact back.refresh stack scratch

end rind.x86_64.chacha20poly1305asm.Interleave.OpenExit
