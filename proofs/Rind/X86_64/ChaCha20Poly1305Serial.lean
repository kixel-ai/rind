module
public import Rind.X86_64.ChaCha20Poly1305Spill
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad
open rind.spec.chacha20stream (bump keyBlock ksOf ksOf_chunk length_ksOf)
open rind.chacha20poly1305mem
open Rind.X86_64.ChaCha20Poly1305

/-!
# The first four stores in a full SSE4.1 batch

One temporary holds each successive 16-byte input and its XOR. The
four stores free the registers needed by the remaining groups.
-/

namespace rind.x86_64.chacha20poly1305asm.WideStore

open Batch (At Chunks)
open WideFeed (Block)

def serial (tmp : XReg) : Nat → List XReg → List Ins
  | _, [] => []
  | o, x :: xs => [.vg (.movdquLoad tmp (m .rsi o)), Rind.X86_64.ChaCha20Poly1305.x (.bin .pxor tmp x),
      .vg (.movdquStore (m .rdi o) tmp)] ++ serial tmp (o+16) xs

def freed : List XReg := [.xmm3, .xmm7, .xmm11, .xmm15]

variable {s t : S} {b : Buffer} {tmp r : XReg} {j o i n : Nat} {st : Block}

private theorem one (h : At b j o s) (fit : j+o+16 ≤ b.len) (ne : r ≠ tmp)
    (row : (s.vg.xmm r).toLEBytes = (b.ks.drop (j+o)).take 16) :
    ∃ t w, execBlock I (serial tmp o [r]) s = some (t,w) ∧ At b j (o+16) t ∧
      Buffer.Keeps s t ∧ ∀ x ≠ tmp, t.vg.xmm x = s.vg.xmm x := by
  have wr := Buffer.access h.wr fit
  have rd := inRegions_rw (rd := s.vg.rd) wr
  let input := s.vg.mem.readW (b.atByte (j+o)) 128
  let out := input ^^^ s.vg.xmm r
  let u := (s.vg.setXmm tmp input).setXmm tmp out
  let mm := s.vg.mem.writeW (b.atByte (j+o)) out
  have done : b.Done mm (j+(o+16)) := by
    rw [← Nat.add_assoc]
    unfold mm out input
    rw [BitVec.xor_comm]
    exact h.done.xor (n := 16) fit _ row
  refine ⟨{s with vg := u.withMem mm}, [.addr (b.atByte (j+o)), .addr (b.atByte (j+o))], ?_,
    ⟨h.src,h.dst,h.len,h.wr,done⟩, ⟨fun _ _ => rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, ?_⟩
  · have addr : u.ea (m .rdi o) = b.atByte (j+o) := Batch.ea h.dst o
    have op : execBlock I [.vg (.movdquLoad tmp (m .rsi o)), x (.bin .pxor tmp r)] s =
        some ({s with vg := u}, [.addr (b.atByte (j+o))]) := by
      simp [execBlock, I, Rind.X86_64.isa, Rind.X86_64.exec, VG.X86_64.exec, x, XOp.exec, XBinOp.eval,
        State.load128, Batch.ea h.src, rd, Rind.X86_64.addrs, VG.X86_64.addrs, xmm_setXmm, ne]
      rfl
    have w : InRegions u.wr (b.atByte (j+o)) 16 := wr
    have val : u.xmm tmp = out := by simp [u, xmm_setXmm]
    have put : execBlock I [.vg (.movdquStore (m .rdi o) tmp)] {s with vg := u} =
        some ({s with vg := u.withMem mm}, [.addr (b.atByte (j+o))]) := by
      simp [execBlock, I, Rind.X86_64.isa, Rind.X86_64.exec, VG.X86_64.exec, State.store128,
        addr, w, val, Rind.X86_64.addrs, VG.X86_64.addrs]
      rfl
    exact execBlock_append_of op put
  · intro x hne
    simp [u, xmm_withMem, xmm_setXmm, hne]

private theorem all_rows (h : At b j o s) (rs : List XReg) (miss : tmp ∉ rs)
    (fit : j+o+16*rs.length ≤ b.len) (rows : Chunks false b.ks j (OpenXor.data false s.vg) o rs) :
    ∃ t w, execBlock I (serial tmp o rs) s = some (t,w) ∧ At b j (o+16*rs.length) t ∧
      Buffer.Keeps s t ∧ ∀ x ≠ tmp, t.vg.xmm x = s.vg.xmm x := by
  induction rs generalizing o s with
  | nil => exact ⟨s, [], rfl, by simpa using h, .refl _, fun _ _ => rfl⟩
  | cons r rs ih =>
    rw [Chunks] at rows
    rw [List.length_cons, Nat.mul_succ] at fit ⊢
    obtain ⟨ne, outside⟩ := not_or.mp (mt List.mem_cons.mpr miss)
    obtain ⟨u, _, e, hu, f, same⟩ := one h (by omega) (Ne.symm ne) rows.1
    have rest : Chunks false b.ks j (OpenXor.data false u.vg) (o+16) rs := by
      apply rows.2.congr
      intro x hx
      exact same x (by rintro rfl; contradiction)
    obtain ⟨t, _, run, ht, g, keep⟩ := ih hu outside (by omega) rest
    rw [show o+(16*rs.length+16) = o+16+16*rs.length by omega]
    exact ⟨t, _, execBlock_append_of e run, ht, f.trans g, fun x a => (keep x a).trans (same x a)⟩

theorem first_sse (h : At b (64*i) 0 s) (fit : 64*i + 64 ≤ b.len) (tmp : XReg) (miss : tmp ∉ freed)
    (len : st.length = 16) (ks : b.ks = ksOf st n)
    (rows : Rows s.vg .xmm3 .xmm7 .xmm11 .xmm15 (keyBlock (bump st (i+1)))) :
    ∃ t w, execBlock I (serial tmp 0 freed) s = some (t,w) ∧ At b (64*i) 64 t ∧
      Buffer.Keeps s t ∧ ∀ x ≠ tmp, t.vg.xmm x = s.vg.xmm x := by
  have bound := b.enough
  rw [ks, length_ksOf _ len] at bound
  apply all_rows h freed miss fit
  have chunk (k : Nat) (hk : k < 4) := ksOf_chunk st len n i k (by omega) hk
  simp only [Chunks, freed, OpenXor.width, OpenXor.data, Bool.false_eq_true, ↓reduceIte, ks, rows.1, rows.2.1,
    rows.2.2.1, rows.2.2.2]
  exact ⟨(chunk 0 (by decide)).symm, (chunk 1 (by decide)).symm, (chunk 2 (by decide)).symm,
    (chunk 3 (by decide)).symm, trivial⟩

end rind.x86_64.chacha20poly1305asm.WideStore
