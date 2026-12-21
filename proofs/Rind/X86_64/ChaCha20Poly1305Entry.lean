module
public import Rind.X86_64.ChaCha20Poly1305InitialKey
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
# Frame at the first length test

The setup can change scratch or write the one-time key. It preserves
the two lengths, AAD, caller's memory and all six saved registers.
The reference memory for the XOR proof starts after these writes.
-/

structure Start (s : S) (b : Buffer) (aad : List VG.Byte) (rest : List Region) : Prop where
  layout : Layout s
  table : Table s b
  cursor : b.Cursor 0 s
  ad : Ad s aad
  lengths : Lengths s.vg.mem (s.vg.gpr .rbp) aad.length b.len
  writable : InRegions s.vg.wr b.ptr b.len
  wr : s.vg.wr = ⟨s.vg.gpr .rsp,376⟩ :: rest
  stack : Mem.Sep (s.vg.gpr .rsp) 376 b.ptr b.len
  adSep : Mem.Sep (s.vg.gpr .rsp) 376 (s.vg.gpr .rcx) aad.length
  bound : (s.vg.gpr .rsp).toNat + 368 < 2^64

structure Data (g : State) (st : Block) : Prop where
  len : st.length = 16
  sigma : row st 0 = Table.lane 0
  key0 : g.load128 (g.gpr .r9) = some (row st 1)
  key1 : g.load128 (g.gpr .r9 + 16) = some (row st 2)
  nonce : g.load128 (g.gpr .r9 + 32) = some (row st 3)

structure Setup (s t : S) : Prop extends Buffer.Control s t where
  gpr : ∀ r ≠ Reg.r10, t.vg.gpr r = s.vg.gpr r
  mem : ∀ x, 320 ≤ (x - s.vg.gpr .rsp).toNat → t.vg.mem x = s.vg.mem x
  lengths : ∀ o : Addr, o = 32#64 ∨ o = 40#64 →
    t.vg.mem.readW (s.vg.gpr .rbp+o) 64 = s.vg.mem.readW (s.vg.gpr .rbp+o) 64

theorem Setup.trans (h : Setup s t) (g : Setup t u) : Setup s u := by
  refine ⟨h.toControl.trans g.toControl,fun r ne => (g.gpr r ne).trans (h.gpr r ne),?_,?_⟩
  · intro x hx
    exact (g.mem x (by rw [h.sp]; exact hx)).trans (h.mem x hx)
  · intro o ho
    have e := g.lengths o ho
    rw [h.bp] at e
    exact e.trans (h.lengths o ho)

theorem Setup.same (ctrl : Buffer.Control s t) (g : ∀ r ≠ Reg.r10, t.vg.gpr r = s.vg.gpr r)
    (m : t.vg.mem = s.vg.mem) : Setup s t :=
  ⟨ctrl,g,by intros; rw [m],by intros; rw [m]⟩

theorem Setup.of_scratch (f : Buffer.Scratch s t)
    (g : ∀ r ≠ Reg.r10, t.vg.gpr r = s.vg.gpr r) : Setup s t := by
  refine ⟨f.toControl,g,fun x hx => f.mem x (.inr hx),?_⟩
  intro o ho
  apply Mem.readW_congr
  intro i hi
  exact f.mem _ (.inl (by bv_omega))

theorem Setup.key_store (ctrl : Buffer.Control s t) (g : ∀ r ≠ Reg.r10, t.vg.gpr r = s.vg.gpr r)
    (layout : Layout s) (m : ∀ x, 32 ≤ (x - s.vg.gpr .rbp).toNat → t.vg.mem x = s.vg.mem x) :
    Setup s t := by
  refine ⟨ctrl,g,?_,?_⟩
  · intro x hx
    have base := layout.base
    exact m _ (by bv_omega)
  · intro o ho
    apply Mem.readW_congr
    intro i hi
    exact m _ (by bv_omega)

def reset (b : Buffer) (t : S) : Buffer := { b with mem := t.vg.mem }

theorem Start.after (h : Start s b aad rest) (f : Setup s t) : Start t (reset b t) aad rest := by
  have adLen := (s.vg.gpr .r8).isLt
  rw [h.ad.size] at adLen
  have rcx := f.gpr .rcx (by decide)
  refine ⟨h.layout.after f.toControl,?_,⟨(f.gpr _ (by decide)).trans h.cursor.src,
    (f.gpr _ (by decide)).trans h.cursor.dst,by rw [f.gpr _ (by decide)]; exact h.cursor.len,
    (reset b t).zero⟩,⟨by rw [f.gpr _ (by decide),h.ad.size],?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · refine ⟨by rw [f.syms]; exact h.table.aligned,by rw [f.rd,f.wr,f.syms]; exact h.table.read,
      ?_,by rw [f.syms]; exact h.table.sep⟩
    intro k hk
    rw [f.syms,← h.table.word k hk]
    apply Mem.readW_congr
    intro i hi
    apply f.mem
    by_contra! lt
    apply h.layout.table _ (lt.trans (by decide : 320 < 376))
    rw [BitVec.add_assoc,← BitVec.ofNat_add,Mem.sub_ofNat_toNat _ (by change k < 56 at hk; omega)]
    omega
  · rw [f.rd,f.wr,rcx]; exact h.ad.read
  · rw [rcx]
    refine Eq.trans (bytesAt_agree ?_) h.ad.bytes
    intro i hi
    apply f.mem
    by_contra! lt
    apply h.adSep _ (lt.trans (by decide : 320 < 376))
    rw [Mem.sub_ofNat_toNat _ (by omega)]; exact hi
  · rw [f.bp]
    unfold Lengths
    rw [f.lengths _ (.inl rfl),f.lengths _ (.inr rfl)]
    exact h.lengths
  · rw [f.wr]; exact h.writable
  · rw [f.wr,f.sp]; exact h.wr
  · rw [f.sp]; exact h.stack
  · rw [f.sp,rcx]; exact h.adSep
  · rw [f.sp]; exact h.bound

theorem Start.slot (h : Start s b aad rest) (o : Addr) (n : Nat) (endAt : o.toNat+n ≤ 288) :
    InRegions s.vg.wr (s.vg.gpr .rbp+o) n := by
  rw [h.wr]
  exact inR (List.mem_cons_self ..) (le_trans (h.layout.stack endAt) (by decide : 320 ≤ 376))

theorem Start.frame (h : Start s b aad rest) (stored : Stored s.vg.mem (s.vg.gpr .rbp) st)
    (len : st.length = 16) :
    b.Frame s (s.vg.gpr .rbp) ((r st).extractLsb' 0 64) ((r st).extractLsb' 64 64) (otk st) aad rest := by
  have read : InRegions s.vg.wr (s.vg.gpr .rbp) 48 := by simpa using h.slot 0 48 (by decide)
  refine ⟨h.ad.size ▸ (s.vg.gpr .r8).isLt,slots stored len rfl (inRegions_rw read) h.lengths,?_,
    h.writable,h.wr,h.stack,h.bound⟩
  intro x hx
  have base := h.layout.base
  exact h.stack x (by bv_omega)

theorem Start.returned {isSeal : Bool} (h : Start s b aad rest) (f : Setup s t)
    (ret : (reset b t).Returned isSeal t u key aad rest) : b.Returned isSeal s u key aad rest := by
  have agree (x : Addr) (hx : 320 ≤ (x-s.vg.gpr .rsp).toNat) : t.vg.mem x = b.mem x := by
    rw [f.mem x hx,h.cursor.done]; simp
  have input : bytesAt t.vg.mem b.ptr b.len = bytesAt b.mem b.ptr b.len := by
    apply bytesAt_agree
    intro i hi
    apply agree
    by_contra! lt
    apply h.stack _ (lt.trans (by decide : 320 < 376))
    rw [Mem.sub_ofNat_toNat _ (hi.trans b.bound)]; exact hi
  have output : (reset b t).output = b.output := by simp only [Buffer.output,reset,input]
  have ct : (reset b t).ciphertext isSeal = b.ciphertext isSeal := by cases isSeal <;> assumption
  refine ⟨by rw [← ct]; exact ret.tag,ret.bytes.trans output,?_,ret.saved.before f.sp ?_,
    by rw [ret.sp,f.sp],ret.wr,ret.rd.trans f.rd,ret.lo.trans f.lo,ret.mxcsr.trans f.mxcsr⟩
  · intro x hx ho
    exact (ret.mem _ (by rw [f.sp]; exact hx) ho).trans (agree _ (by omega))
  · intro o lower bound
    apply Mem.readW_congr
    intro i hi
    exact f.mem _ (by bv_omega)

end rind.x86_64.chacha20poly1305asm.Entry
