module
public import Rind.X86_64.Sha2Input
public import Rind.X86_64.Sha2Exit
import VerifiedGarbage.Proof.Framework.AddrArith
@[expose] public section

/-! # Establish the loop invariant from the System V call -/

open VG VG.X86_64 Rind.X86_64.Sha2 rind.x86_64.asm

namespace rind.x86_64.sha2asm

def count (s : S) := (s.vg.gpr .rdx).toNat
def dst (p : Path) (s : S) := stateRegion (s.vg.gpr .rdi) (8*p.bytes)
def src (p : Path) (s : S) := buffer p (s.vg.gpr .rsi) (count s)
def tab (p : Path) (s : S) := tableRegion p (s.vg.syms p.name)
def fp (p : Path) (s : S) := bottom p (s.vg.gpr .rsp)
def stack (p : Path) (s : S) := scratch (s.vg.gpr .rsp) (fp p s)
def ret (s : S) : Region := ⟨s.vg.gpr .rsp, 8⟩

structure Pre (p : Path) (s : S) : Prop where
  pos : count s ≠ 0
  bound : (s.vg.gpr .rsi).toNat + 16*p.bytes*count s < 2^64
  /-- The caller may lend the slot its return address is in, but need not. -/
  wr : ∃ n, s.vg.wr = [⟨s.vg.gpr .rsp, n⟩, dst p s]
  rd : s.vg.rd = [src p s, tab p s]
  lo : s.lo.toNat + 16*p.bytes+143 ≤ (s.vg.gpr .rsp).toNat
  top : (s.vg.gpr .rsp).toNat + 8 ≤ 2^64
  align : (s.vg.syms p.name).toNat % 16 = 0
  keys : TableAt p s.vg.mem (s.vg.syms p.name)
  state : (dst p s).Disjoint (stack p s)
  input : (src p s).Disjoint (stack p s)
  table : (tab p s).Disjoint (stack p s)
  data : (src p s).Disjoint (dst p s)
  constants : (tab p s).Disjoint (dst p s)
  returnAddr : (ret s).Disjoint (dst p s)

def inputBlocks (p : Path) (s : S) (i : Nat) : Block p :=
  if i < count s then message p s.vg.mem (cursor p (s.vg.gpr .rsi) i) else []

def blocks (p : Path) (s : S) := (List.range (count s)).map (inputBlocks p s)
def initialState (p : Path) (s : S) := snapshot (8*p.bytes) s.vg.mem (s.vg.gpr .rdi)
def finalState (p : Path) (s : S) := (blocks p s).foldl (compress p) (initialState p s)

variable {p : Path} {s u v : S} {n : Nat}

theorem Pre.space (h : Pre p s) : Space p s.lo (s.vg.gpr .rsp) (fp p s) :=
  space_of _ _ _ h.lo h.top

theorem Pre.masks (h : Pre p s) (v : S) (hv : Prepared p s v (fp p s) n [dst p s]) :
    entryMasks p v.vg := by
  intro eq
  subst p
  have env := hv.env
  simp only [fixed, entryEnv, Prod.mk.injEq] at env
  have hf : VG.Frame [stack .avx s] s.vg.mem v.vg.mem := by rw [hv.mem]; exact setup_frame h.space
  have k := h.keys.keep hf (by simpa [tab] using h.table)
  have t : tab .avx s ∈ v.vg.rd := by rw [env.2.1, h.rd]; simp
  rw [env.2.2.2.1]
  exact ⟨aligned_pair h.align 17, aligned_pair h.align 18,
    (k.load t 17 (by decide)).trans (congrArg some masks.2.1),
    (k.load t 18 (by decide)).trans (congrArg some masks.2.2)⟩

theorem Pre.endPtr (h : Pre p s) :
    (s.vg.gpr .rsi).toNat + 16*p.bytes*count s = (limit p s).toNat := by
  have b := h.bound
  simp only [limit, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, count] at b ⊢
  cases p <;> simp [Path.bytes] at b ⊢ <;> omega

abbrev Started (p : Path) (s u : S) (n : Nat) := Entry p s u (fp p s) n [dst p s]

theorem Started.sp (e : Started p s u n) : u.vg.gpr .rsp = fp p s :=
  congrArg Prod.fst e.env

theorem Started.frame (e : Started p s u n) (h : Pre p s)
    (f : VG.Frame (changes p (u.vg.gpr .rsp) (s.vg.gpr .rdi)) u.vg.mem v.vg.mem) :
    VG.Frame [dst p s, stack p s] s.vg.mem v.vg.mem ∧ Saved p s (fp p s) v.vg.mem := by
  rw [e.sp, e.mem] at f
  refine ⟨((setup_frame h.space).mono (by simp [stack])).trans (f.sub ?_),
    (setup_saved h.space).keep h.space h.state f⟩
  simp only [changes, List.mem_cons, List.not_mem_nil, or_false]
  intro r hr
  rcases hr with rfl | rfl
  · exact ⟨_, .inr rfl, h.space.ring⟩
  · exact ⟨_, .inl rfl, fun _ => id⟩

theorem Started.ready (e : Started p s u n) (h : Pre p s) (i : Nat) (hi : i < count s)
    (hv : At p u (s.vg.gpr .rdi) i v) :
    Data p (inputBlocks p s i) v ∧ FeedData p v (s.vg.gpr .rdi) (limit p s) := by
  have env := hv.env.trans e.env
  simp only [fixed, entryEnv, Prod.mk.injEq] at env
  obtain ⟨sp, rd, wr, sym, _⟩ := env
  obtain ⟨f, saved⟩ := e.frame h hv.mem
  have msg := hv.msg
  rw [e.si] at msg
  have sub : (src p s).Contains (v.vg.gpr .rsi) (16*p.bytes) := by
    have k := Nat.mul_le_mul_left (16*p.bytes) hi
    rw [Nat.mul_succ] at k
    rw [msg]
    simp only [src, buffer, Region.Contains, cursor, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
    exact Nat.add_le_add_right (Nat.mod_le _ _) _ |>.trans k
  rw [inputBlocks, ite_eq_left hi, ← msg]
  constructor
  · apply View.data (src := src p s)
    refine ⟨by rw [rd, h.rd]; simp, sub, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hv.masks⟩
    · intro x hx
      apply f
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro r (rfl | rfl)
      · exact h.data _ hx
      · exact h.input _ hx
    · rw [sp]; exact h.input.sub_right h.space.ring
    · rw [rd, h.rd, sym]; exact .tail _ (.head _)
    · rw [sym]; exact h.keys.keep f (by simp [show (tableRegion p (s.vg.syms p.name)).Disjoint (dst p s) from h.constants,
        show (tableRegion p (s.vg.syms p.name)).Disjoint (stack p s) from h.table])
    · rw [sym, sp]; exact h.table.sub_right h.space.ring
    · rw [sym]; exact h.align
    · rw [sp, wr]
      intro a n ha
      exact ⟨_, .head _, writable (by
        have := h.space.size
        simp only [ring, scratch, Region.Contains] at ha ⊢
        omega)⟩
    · rw [sp]; exact h.space.align
  · constructor
    · intro j hj
      rw [wr]
      refine ⟨dst p s, .tail _ (.head _), ?_⟩
      have m := state_in (width p) (s.vg.gpr .rdi) j hj
      rwa [show 8*p.bytes/8 = p.bytes by omega] at m
    · rw [sp, wr]; exact ⟨_, List.mem_append_right _ (.head _), writable (h.space.meta (by decide))⟩
    · rw [sp, wr]; exact ⟨_, List.mem_append_right _ (.head _), writable (h.space.meta (by decide))⟩
    · rw [sp]; exact saved.addr
    · rw [sp]; exact saved.stop

theorem Started.loop (e : Started p s u n) (h : Pre p s) :
    LoopInput p (blocks p s) (initialState p s) u (s.vg.gpr .rdi) (limit p s) := by
  have len : (blocks p s).length = count s := by simp [blocks]
  have same : snapshot (8*p.bytes) u.vg.mem (s.vg.gpr .rdi) = initialState p s := by
    rw [e.mem]
    exact snapshot_keep (width p) (setup_frame h.space) (by simpa [dst, stack] using h.state)
  refine ⟨by rw [len, e.si]; exact h.endPtr, e.regs.trans same, same,
    by rw [e.sp]; exact h.state.sub_right h.space.ring, e.masks, ?_⟩
  intro i hi v hv
  simp only [blocks, List.getElem_map, List.getElem_range]
  exact e.ready h i (by omega) hv

end rind.x86_64.sha2asm
