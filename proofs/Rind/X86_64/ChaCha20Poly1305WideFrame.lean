module
public import Rind.X86_64.ChaCha20Poly1305WideInit
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec
open Rind.X86_64.ChaCha20Poly1305

/-!
# Memory across the ten interleaved rounds

Only the temporary slot may change. The initial key and four counter
rows on either side of it survive for the feed-forward additions.
-/

namespace rind.x86_64.chacha20poly1305asm.WideInit

open WideFeed (Block)
open WideStore (disp)
open OpenXor (width)
open Interleave (SseFrame AvxFrame)

structure Changes (p : Bool) (s t : S) : Prop extends Buffer.Control s t where
  mem : t.vg.mem = s.vg.mem ∨ ∃ v : BitVec (8 * width p),
    t.vg.mem = s.vg.mem.writeW (spillAt s.vg (disp p)) v

variable {s t : S} {p : Bool} {i : Nat} {st : Block} {b : Buffer} {kp r0 r1 : Addr}
  {key aad : List VG.Byte} {rest : List Region}

theorem sse_changes (h : SseFrame s 10 t) (sp : t.vg.gpr .rsp = s.vg.gpr .rsp) : Changes false s t :=
  ⟨⟨h.bp, sp, h.rd, h.wr, congrArg (fun x => x.2.2.2.2.2.2.2) h.others, h.lo,
    congrArg (fun x => x.2.2.2.2.1) h.others⟩, h.mem⟩

theorem avx_changes (h : AvxFrame s 10 t) (sp : t.vg.gpr .rsp = s.vg.gpr .rsp) : Changes true s t := by
  obtain ⟨_, syms, rd, wr, _⟩ := frame_initRoundsAvx2Out_iter 10 s.vg .rbp (by decide)
  obtain ⟨v, mem⟩ := (frame_initRoundsAvx2Out_iter 9 s.vg .rbp (by decide)).2.2.2.2
  refine ⟨⟨h.bp, sp, ?_, ?_, ?_, ?_, ?_⟩, .inr ⟨v, ?_⟩⟩
  all_goals rw [h.vec]
  · exact rd
  · exact wr
  · exact syms
  · rfl
  · exact iter_eq_of (f := initRoundsAvx2Out) (·.mxcsr) (fun g => rfl) 10 s.vg
  · exact mem

theorem Changes.scratch (f : Changes p s t) (layout : Layout s) : Buffer.Scratch s t := by
  refine ⟨f.toControl, ?_⟩
  intro x hx
  rcases f.mem with eq | ⟨v, eq⟩
  · rw [eq]
  rw [eq]
  apply Mem.write_apply
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
  exact Nat.not_lt.mpr (outside_stack (o := disp p) (w := width p) layout.base (by cases p <;> decide)
    (by cases p <;> decide) (by cases p <;> decide) hx).1

private theorem Changes.read (f : Changes p s t) (a : Addr)
    (sep : Sep (width p) (spillAt s.vg (disp p)) a) :
    t.vg.mem.readW a (8 * width p) = s.vg.mem.readW a (8 * width p) := by
  rcases f.mem with eq | ⟨v, eq⟩
  · rw [eq]
  rw [eq]
  apply readW_writeW_disj
  simpa only [Sep, Nat.mul_div_cancel_left _ (by decide : 0 < 8)] using sep

theorem Changes.slots (f : Changes p s t) (layout : Layout s) (h : WideStore.Slots p s.vg st i) :
    WideStore.Slots p t.vg st i := by
  have constant : Sep (width p) (spillAt s.vg (disp p)) (kAt s.vg.syms 0) :=
    layout.constant (by cases p <;> decide +kernel) (layout.stack (by cases p <;> decide +kernel))
      (by cases p <;> decide)
  have align (o : Int) : spillAt t.vg o = spillAt s.vg o := by rw [spillAt, f.bp]; rfl
  have sep (o : Int) (ho : o ∈ (if p then [64,96,160,192,224,256] else [48,64,96,112,128,144])) :
      Sep (width p) (spillAt s.vg (disp p)) (spillAt s.vg o) := by
    unfold Sep spillAt
    have cancel (a b c : Addr) : a+b-(a+c) = b-c := by bv_omega
    rw [cancel, cancel]
    cases p <;> simp at ho
    all_goals rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  cases p
  · have load (a : Addr) (safe : Sep 16 (spillAt s.vg 80) a) : t.vg.load128 a = s.vg.load128 a := by
      have eq : t.vg.mem.readW a 128 = s.vg.mem.readW a 128 := f.read a safe
      rw [State.load128, State.load128, f.rd, f.wr, eq]
    obtain ⟨sigma, al, k0, k1, a,c,d,e,aligned⟩ := h
    refine ⟨by rw [f.syms,load _ constant]; exact sigma, by rw [f.syms]; exact al,
      ?_, ?_, ?_, ?_, ?_, ?_, fun o ho => by rw [align]; exact aligned o ho⟩
    all_goals rw [align, load _ (sep _ (by decide))]
    · exact k0
    · exact k1
    · exact a
    · exact c
    · exact d
    · exact e
  · have load (a : Addr) (safe : Sep 32 (spillAt s.vg 128) a) : t.vg.load256 a = s.vg.load256 a := by
      have eq : t.vg.mem.readW a 256 = s.vg.mem.readW a 256 := f.read a safe
      rw [State.load256, State.load256, f.rd, f.wr, eq]
    obtain ⟨sigma, k0, k1, a,c,d,e⟩ := h
    refine ⟨by rw [f.syms,load _ constant]; exact sigma, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [align, load _ (sep _ (by decide))]
    · exact k0
    · exact k1
    · exact a
    · exact c
    · exact d
    · exact e

private theorem safe (layout : Layout s) (frame : b.Frame s kp r0 r1 key aad rest)
    {j n : Nat} (fit : j + 16*n ≤ b.len) (p : Bool) (k : Nat) (hk : k < n) (d : Nat) (hd : d ≤ 8) :
    let a := b.atByte j + BitVec.ofNat 64 (16*k) + BitVec.ofNat 64 d
    width p ≤ (a - spillAt s.vg (disp p)).toNat ∧ 8 ≤ (spillAt s.vg (disp p) - a).toNat := by
  intro a
  apply Layout.apart frame.stack _ _ (by cases p <;> decide) (by decide)
  · exact le_trans (layout.stack (by cases p <;> decide +kernel)) (by decide : 320 ≤ 376)
  · have bound := b.bound
    unfold a Buffer.atByte
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add,
      Mem.sub_ofNat_toNat _ (by omega)]
    omega

theorem Ready.sse_input (h : Ready false s b st i kp r0 r1 key aad rest)
    {j n : Nat} (fit : j + 16*n ≤ b.len) (k : Nat) (hk : k < n) :
    Interleave.SseInput s.vg (b.atByte j + BitVec.ofNat 64 (16*k)) := by
  have a := safe h.layout h.frame fit false k hk 0 (by decide)
  dsimp only at a
  rw [show ∀ x : Addr, x + BitVec.ofNat 64 0 = x from BitVec.add_zero] at a
  exact ⟨Interleave.Small.Init.readable h.frame fit k hk, a, safe h.layout h.frame fit false k hk 8 (by decide)⟩

theorem Ready.avx_input (h : Ready true s b st i kp r0 r1 key aad rest)
    {j n : Nat} (fit : j + 16*n ≤ b.len) (k : Nat) (hk : k < n) :
    Interleave.Input s.vg (b.atByte j + BitVec.ofNat 64 (16*k)) := by
  have a := safe h.layout h.frame fit true k hk 0 (by decide)
  dsimp only at a
  rw [show ∀ x : Addr, x + BitVec.ofNat 64 0 = x from BitVec.add_zero] at a
  exact ⟨Interleave.Small.Init.readable h.frame fit k hk, a, safe h.layout h.frame fit true k hk 8 (by decide)⟩

theorem Ready.avx_setup (h : Ready true s b st i kp r0 r1 key aad rest)
    {j n : Nat} {isSeal : Bool} (ptr : s.vg.gpr (Interleave.cursor isSeal) = b.atByte j)
    (fit : j + 16*n ≤ b.len) : Interleave.AvxTail.Setup isSeal s r0 r1 n := by
  have k := h.frame.slots
  refine ⟨by rw [k.r.rbp]; exact k.r, k.lo, k.hi, h.table.masks .a384,
    WideStore.spillY h.layout h.frame h.table, ?_⟩
  rw [ptr]
  exact h.avx_input fit

end rind.x86_64.chacha20poly1305asm.WideInit
