module
public import Rind.X86_64.ChaCha20Poly1305TailInit
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec
open rind.spec.chacha20stream (bump)
open Rind.X86_64.ChaCha20Poly1305

/-!
# Saving counters before the register-only rounds

The last block or pair goes to the lowest address. Every later store
misses all earlier slots, and the key and constant remain available.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave.Small.Init

open WideFeed (Block)

def bytes (p : Bool) : Nat := if p then 32 else 16

def addr (p : Bool) (g : State) (r : Group) := spillAt g (offset p r)

def store (p : Bool) (r : Group) : Ins :=
  let op := m .rbp (offset p r)
  let x := r.apply fun _ _ _ d _ => d
  if p then .vmovdqaStore .l256 op x else .movdqaStore op x

theorem save_eq (d : Width) : save d = (groups d).map (store (paired d)) := by cases d <;> rfl

/-- The frame has a writable, aligned slot for each live group. -/
structure Dest (d : Width) (g : State) : Prop where
  align : ∀ r ∈ groups d, (addr (paired d) g r).toNat % bytes (paired d) = 0
  wr : ∀ r ∈ groups d, InRegions g.wr (addr (paired d) g r) (bytes (paired d))
  sigma : ∀ r ∈ groups d, Sep (bytes (paired d)) (addr (paired d) g r) (kAt g.syms 0)

def ctr (d : Width) (st : Block) (i : Nat) (r : Group) (hi : Bool) := row (bump st (counter d i r hi)) 3

private def write (d : Width) (g : State) (st : Block) (i : Nat) (mm : Mem) (r : Group) : Mem :=
  if paired d then mm.writeW (addr true g r) (ctr d st i r true ++ ctr d st i r false)
  else mm.writeW (addr false g r) (ctr d st i r false)

private def stored (d : Width) (g : State) (st : Block) (i : Nat) (mm : Mem) (r : Group) : Prop :=
  if paired d then mm.readW (addr true g r) 256 = ctr d st i r true ++ ctr d st i r false
  else mm.readW (addr false g r) 128 = ctr d st i r false

variable {d : Width} {s t : S} {st : Block} {i : Nat} {r : Group} {mm : Mem}

private theorem save_one (dest : Dest d s.vg) (rows : Blocks d t.vg st i id) (nv : novec t.vg = novec s.vg)
    (live : r ∈ groups d) (mem : Mem) :
    execBlock I [store (paired d) r] {t with vg := t.vg.withMem mem} =
      some ({t with vg := t.vg.withMem (write d s.vg st i mem r)}, [.addr (addr (paired d) s.vg r)]) := by
  let x := r.apply fun _ _ _ d _ => d
  have reg (hi : Bool) (valid : hi = true → paired d = true) :
      (if hi then t.vg.ymmHi else t.vg.xmm) x = ctr d st i r hi := by
    have e := congrArg (fun q : Quad => q.2.2.2) (rows r live hi valid)
    cases r <;> exact e
  have a := dest.align r live
  have w := dest.wr r live
  have bp : t.vg.gpr = s.vg.gpr := by have e := congrArg State.gpr nv; exact e
  have wr : t.vg.wr = s.vg.wr := by have e := congrArg State.wr nv; exact e
  have lo : t.vg.xmm x = ctr d st i r false := reg false (by simp)
  unfold x at lo
  unfold addr at a w
  rw [execBlock_acc]
  cases p : paired d <;> rw [p] at a w
  · change _ % 16 = 0 at a
    change InRegions _ _ 16 at w
    vec_run [store, write, addr, p, ea_rbp, gpr_withMem, bp, spillAt_fold, a, store128_withMem,
      wr, w, xmm_withMem, lo, Bool.false_eq_true]
  · have hi : t.vg.ymmHi x = ctr d st i r true := reg true (fun _ => p)
    unfold x at hi
    change _ % 32 = 0 at a
    change InRegions _ _ 32 at w
    vec_run [store, write, addr, p, ea_rbp, gpr_withMem, bp, spillAt_fold, a, store256_withMem,
      wr, w, State.ymm, xmm_withMem, ymmHi_withMem, lo, hi]

private theorem separate (p : Bool) (g : State) (r q : Group) (hne : q ≠ r) :
    Sep (bytes p) (addr p g r) (addr p g q) := by
  unfold Sep addr spillAt
  have cancel (a b c : Addr) : a + b - (a + c) = b - c := by bv_omega
  rw [cancel, cancel]
  cases p <;> cases r <;> cases q <;> first | exact (hne rfl).elim | decide +kernel

private theorem outside (d : Width) (g : State) (st : Block) (i : Nat) (mem : Mem) (r : Group)
    (a : Addr) (w : Nat)
    (safe : bytes (paired d) ≤ (a - addr (paired d) g r).toNat ∧ w / 8 ≤ (addr (paired d) g r - a).toNat) :
    (write d g st i mem r).readW a w = mem.readW a w := by
  unfold write
  split <;> rename_i p
  · rw [p] at safe
    exact readW_writeW_disj _ _ _ _ _ safe
  · rw [Bool.eq_false_iff.mpr p] at safe
    exact readW_writeW_disj _ _ _ _ _ safe

/-- A read at any width outside the saved slots sees the original memory. -/
def Unchanged (d : Width) (g : State) (rs : List Group) (before after : Mem) : Prop :=
  ∀ a w, (∀ r ∈ rs, bytes (paired d) ≤ (a - addr (paired d) g r).toNat ∧
    w / 8 ≤ (addr (paired d) g r - a).toNat) → after.readW a w = before.readW a w

private theorem save_all (dest : Dest d s.vg) (rows : Blocks d t.vg st i id) (nv : novec t.vg = novec s.vg)
    (rs : List Group) (live : ∀ r ∈ rs, r ∈ groups d) (unique : rs.Nodup) (mem : Mem) :
    ∃ mm w, execBlock I (rs.map (store (paired d))) {t with vg := t.vg.withMem mem} =
      some ({t with vg := t.vg.withMem mm}, w) ∧ (∀ r ∈ rs, stored d s.vg st i mm r) ∧
      Unchanged d s.vg rs mem mm := by
  induction rs generalizing mem with
  | nil => exact ⟨mem, [], rfl, by simp, fun _ _ _ => rfl⟩
  | cons r rs ih =>
    obtain ⟨miss, nodup⟩ := List.nodup_cons.mp unique
    have e := save_one dest rows nv (live r (by simp)) mem
    obtain ⟨mm, _, run, saved, rest⟩ := ih (fun q h => live q (List.mem_cons_of_mem _ h)) nodup
      (write d s.vg st i mem r)
    refine ⟨mm, _, execBlock_append_of e run, ?_, ?_⟩
    · intro q h
      rcases List.mem_cons.mp h with h | h
      · subst q
        have sep (q : Group) (hq : q ∈ rs) := separate (paired d) s.vg q r (by rintro rfl; contradiction)
        unfold stored
        unfold write at rest
        cases p : paired d <;> simp only [p, Bool.false_eq_true, ↓reduceIte] at sep rest
        · exact (rest (addr false s.vg r) 128 (by rw [p]; exact sep)).trans (readW_writeW_128 _ _ _)
        · exact (rest (addr true s.vg r) 256 (by rw [p]; exact sep)).trans (readW_writeW_256 _ _ _)
      · exact saved _ h
    · intro a w safe
      exact (rest a w (fun q h => safe q (List.mem_cons_of_mem _ h))).trans
        (outside _ _ _ _ _ _ _ _ (safe r (by simp)))

private theorem key_sep (p : Bool) (g : State) (r : Group) (second : Bool) :
    Sep (bytes p) (addr p g r) (spillAt g (if p then (if second then 96 else 64) else (if second then 64 else 48))) := by
  unfold Sep addr spillAt
  have cancel (a b c : Addr) : a + b - (a + c) = b - c := by bv_omega
  rw [cancel, cancel]
  cases p <;> cases r <;> cases second <;> decide +kernel

private theorem saved_slots (dest : Dest d s.vg) (source : Source d s.vg st i)
    (saved : ∀ r ∈ groups d, stored d s.vg st i mm r)
    (rest : Unchanged d s.vg (groups d) s.vg.mem mm) :
    Slots d (s.vg.withMem mm) st i := by
  intro r live
  have seen := saved r live
  have al := dest.align r live
  have rd : InRegions (s.vg.rd ++ s.vg.wr) (addr (paired d) s.vg r) (bytes (paired d)) := by
    obtain ⟨z, hz, h⟩ := dest.wr r live
    exact ⟨z, List.mem_append_right _ hz, h⟩
  have key := key_sep (paired d) s.vg
  have sym := dest.sigma
  unfold stored at seen
  unfold Source at source
  cases p : paired d <;> simp only [p, Bool.false_eq_true, ↓reduceIte, bytes] at source seen al rd key sym ⊢
  · have keep (a : Addr) (sep : ∀ q ∈ groups d, Sep 16 (addr false s.vg q) a) :
        (s.vg.withMem mm).load128 a = s.vg.load128 a := by
      have e := rest a 128 (by rw [p]; exact sep)
      simp only [State.load128, rd_withMem, wr_withMem, mem_withMem, e]
    refine ⟨(keep _ sym).trans source.sigma, source.aligned, (keep _ (fun q _ => key q false)).trans source.key0,
      (keep _ (fun q _ => key q true)).trans source.key1, ?_, ?_⟩
    · change (s.vg.withMem mm).load128 (addr false s.vg r) = _
      simp only [State.load128, rd_withMem, wr_withMem, mem_withMem, rd, ↓reduceIte, seen, ctr]
    · intro o ho
      rw [spillAt_withMem]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl
      · exact source.align 48 (by decide)
      · exact source.align 64 (by decide)
      · exact al
  · have keep (a : Addr) (sep : ∀ q ∈ groups d, Sep 32 (addr true s.vg q) a) :
        (s.vg.withMem mm).load256 a = s.vg.load256 a := by
      have e := rest a 256 (by rw [p]; exact sep)
      simp only [State.load256, rd_withMem, wr_withMem, mem_withMem, e]
    refine ⟨(keep _ sym).trans source.sigma, (keep _ (fun q _ => key q false)).trans source.key0,
      (keep _ (fun q _ => key q true)).trans source.key1, ?_⟩
    change (s.vg.withMem mm).load256 (addr true s.vg r) = _
    simp only [State.load256, rd_withMem, wr_withMem, mem_withMem, rd, ↓reduceIte, seen, ctr]

/-- The shared setup supplies the live register rows and every later feed-forward load. -/
theorem correct (h : st.length = 16) (source : Source d s.vg st i) (dest : Dest d s.vg) :
    ∃ u w, execBlock I (setup d) s = some (u, w) ∧ Input d u st i ∧
      novec u.vg = novec (s.vg.withMem u.vg.mem) ∧ u.lo = s.lo ∧ u.k = s.k ∧
      Unchanged d s.vg (groups d) s.vg.mem u.vg.mem := by
  obtain ⟨t, _, et, rows, nv, lo, k⟩ := loaded d h source
  have unique : (groups d).Nodup := by cases d <;> simp [groups]
  obtain ⟨mem, _, e, saved, rest⟩ := save_all dest rows nv (groups d) (fun _ h => h) unique s.vg.mem
  have mt : s.vg.mem = t.vg.mem := by have a := congrArg State.mem nv.symm; exact a
  rw [mt] at e
  have eq : novec (t.vg.withMem mem) = novec (s.vg.withMem mem) := by
    have a := congrArg (fun g => State.withMem g mem) nv
    exact a
  rw [split, save_eq]
  refine ⟨_, _, execBlock_append_of et e, ⟨h, rows, ?_⟩, eq, lo, k, rest⟩
  have slots := saved_slots dest source saved rest
  have bp : t.vg.gpr = s.vg.gpr := by have a := congrArg State.gpr nv; exact a
  apply slots_at (s := {s with vg := s.vg.withMem mem}) (t := {t with vg := t.vg.withMem mem}) slots (congrFun bp .rbp)
  exact eq.trans (by
    have a := congrArg (fun g => novec (mix {t with vg := g} {s with vg := s.vg.withMem mem}).vg) eq.symm
    exact a)

end rind.x86_64.chacha20poly1305asm.Interleave.Small.Init

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.Small.Init.correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.Small.Init.correct
