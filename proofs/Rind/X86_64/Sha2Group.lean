module
public import Rind.X86_64.Sha2Quad
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.AddrArith
@[expose] public section

/-! # Four interleaved SHA-256 rounds, including the schedule ring -/

open VG VG.X86_64 Rind.X86_64.Sha2 rind.x86_64.asm rind.spec

namespace rind.x86_64.sha2asm

abbrev Words := List (BitVec 32)

def rounds (W H : Words) (t : Nat) := (List.range t).foldl (sha256_rounds.sha256Round W) H

/-- The part of the block's environment that survives every round. -/
def context (s : S) := (s.vg.gpr .rsp, s.vg.gpr .rsi, s.vg.rd, s.vg.wr, s.vg.syms, s.lo)

structure Live (W H : Words) (t i : Nat) (s : S) : Prop where
  work : vectorWorking s i = rounds W H t
  e : word 32 s .r13 = word 32 s (r i 4)
  xor : word 32 s (tmp i) = word 32 s (r i 1) ^^^ word 32 s (r i 2)

def wk (W : Words) (t : Nat) := W[t]! + k256 t

/-- The same argument also covers the drain, when all sixteen slots are consumed. -/
theorem rounds_run (p : Path) (hp : p = .avx ∨ p = .ssse3) {W H : Words} {t i : Nat} {s : S}
    (h : Live W H t i s) (n : Nat) (hi : i+n ≤ 16) (ht : t+n ≤ 64)
    (hs : ∀ d < n, InRegions (s.vg.rd ++ s.vg.wr) (slot s 4 (i+d)) 4)
    (hw : ∀ d < n, s.vg.mem.readW (slot s 4 (i+d)) 32 = wk W (t+d)) :
    ∃ u, Runs ((List.range n).flatMap fun d => vectorRound p (i+d)) s u ∧
      Live W H (t+n) (i+n) u ∧ context u = context s ∧ u.vg.mem = s.vg.mem ∧
      u.vg.gpr .rbp = s.vg.gpr .rbp ∧ u.vg.xmm = s.vg.xmm := by
  induction n with
  | zero => exact ⟨s, runs_nil.mpr rfl, h, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨u, hu, hl, hc, hm, hb, xmm⟩ := ih (by omega) (by omega)
      (fun d hd => hs d (by omega)) (fun d hd => hw d (by omega))
    have hctx := hc
    simp only [context, Prod.mk.injEq] at hctx
    obtain ⟨sp, _, rd, wr, _⟩ := hctx
    have hslot : slot u 4 (i+n) = slot s 4 (i+n) := by rw [slot, sp]; rfl
    obtain ⟨v, hv, hr, he, hx, mem, rsp, rsi, rbp, rrd, wwr, sym, lo, vx⟩ :=
      coreVector p hp u ⟨i+n, by omega⟩ (t+n) W (by omega) hl.e hl.xor
        (by rw [hslot, rd, wr]; exact hs n (by omega)) (by rw [hm, hslot]; exact hw n (by omega))
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine ⟨v, hu.append ⟨_, hv⟩, ⟨?_, he, hx⟩, ?_, mem.trans hm, rbp.trans hb, vx.trans xmm⟩
    · change vectorWorking v (i+n+1) = rounds W H (t+n+1)
      dsimp only at hr
      rw [hr, hl.work, rounds, rounds, List.range_succ, List.foldl_append]; rfl
    · rw [← hc, context, rsp, rsi, rrd, wwr, sym, lo]; rfl

def pack (f : Nat → BitVec 32) (t : Nat) := ofDwords (f t) (f (t+1)) (f (t+2)) (f (t+3))

def quadAddr (sp : Addr) (j : Nat) := sp + BitVec.ofNat 64 (16*j)

/-- The four word loads of the scalar stream read the previous aligned store. -/
theorem read_lane (mem : Mem) (sp : Addr) (j : Nat) (f : Nat → BitVec 32) (t : Nat)
    (h : mem.readW (quadAddr sp j) 128 = pack f t) (d : Nat) (hd : d < 4) :
    mem.readW (atWord sp 32 (4*j+d)) 32 = f (t+d) := by
  have e : atWord sp 32 (4*j+d) = quadAddr sp j + BitVec.ofNat 64 (4*d) := by
    rw [atWord, quadAddr, show 32 / 8 * (4*j+d) = 16*j+4*d by omega,
      BitVec.ofNat_add, BitVec.add_assoc]
  rw [e]
  have lane := readW_extract mem (quadAddr sp j) (w := 128) (k := 4*d) (n := 4) (by omega)
  rw [h, show 8 * (4*d) = 32*d by omega] at lane
  refine lane.symm.trans ?_
  change dword (pack f t) d = _
  interval_cases d <;> simp only [pack, Nat.add_zero, dword_ofDwords_0, dword_ofDwords_1,
    dword_ofDwords_2, dword_ofDwords_3]

def Ring (W : Words) (t j : Nat) (sp : Addr) (mem : Mem) : Prop :=
  ∀ k < 4, mem.readW (quadAddr sp k) 128 = pack (wk W) (t + 4*k + if k < j then 16 else 0)

theorem Ring.write {W : Words} {t j : Nat} {sp : Addr} {mem : Mem}
    (h : Ring W t j sp mem) (hj : j < 4) :
    Ring W t (j+1) sp (mem.writeW (quadAddr sp j) (pack (wk W) (t+4*j+16))) := by
  intro k hk
  by_cases he : k = j
  · subst k
    rw [ite_eq_left (Nat.lt_succ_self j)]
    exact Mem.readW_writeW_self _ _ 16 _ (by decide)
  rw [readW_writeW_disj, h k hk]
  · congr 2; split_ifs <;> omega
  · simp only [quadAddr, VG.Offset.add_sub_add_left, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reduceDiv]; omega

/-- The SIMD registers hold a moving window, always starting at the group being consumed. -/
def Quads (W : Words) (t j : Nat) (s : S) : Prop :=
  ∀ d < 4, s.vg.xmm (msg (j+d)) = quad W (t+4*d)

theorem nextQuad_eq (p : Path) {M : Words} (hm : M.length = 16) {t j : Nat} {s : S}
    (h : Quads (sha256.schedule M) t j s) (ht : t+3 < 48) :
    nextQuad p s j = quad (sha256.schedule M) (t+16) := by
  unfold nextQuad
  have h₀ := h 0 (by decide)
  simp only [Nat.add_zero, Nat.mul_zero] at h₀
  rw [h₀, h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  exact update_eq _ M hm t ht


def ringRegion (sp : Addr) : Region := ⟨sp, 64⟩

structure Stack (s : S) : Prop where
  read : ∀ i < 16, InRegions (s.vg.rd ++ s.vg.wr) (slot s 4 i) 4
  write : ∀ j < 4, InRegions s.vg.wr (quadAddr (s.vg.gpr .rsp) j) 16
  aligned : ∀ j < 4, (quadAddr (s.vg.gpr .rsp) j).toNat % 16 = 0

structure Pass (p : Path) (W H : Words) (t j : Nat) (s : S) : Prop where
  live : Live W H (t+4*j) (4*j) s
  quads : Quads W (t+4*j) j s
  ring : Ring W t j (s.vg.gpr .rsp) s.vg.mem
  masks : MaskRegs p s

def writeQuad (s : S) (j : Nat) (x : BitVec 128) : S :=
  { s with vg := setMem s.vg (s.vg.mem.writeW (quadAddr (s.vg.gpr .rsp) j) x) }

theorem save_run (p : Path) (j : Fin 4) (s : S) (hs : Stack s) :
    Runs [saveQuad p j] s (writeQuad s j (s.vg.xmm .xmm6)) := by
  have h : s.vg.ea (m .rsp (16*j.val)) = quadAddr (s.vg.gpr .rsp) j := by
    simp only [State.ea, m, quadAddr, BitVec.ofInt_natCast]
  rw [runs_cons]
  refine ⟨_, ?_, runs_nil.mpr rfl⟩
  unfold saveQuad
  split <;> simp only [Rind.X86_64.exec, h, hs.aligned _ j.isLt, ↓reduceIte,
    State.store128, hs.write _ j.isLt, Option.map_some] <;> rfl

theorem Stack.of_context {s u : S} (hs : Stack s) (hc : context u = context s) : Stack u := by
  simp only [context, Prod.mk.injEq] at hc
  obtain ⟨sp, _, rd, wr, _⟩ := hc
  constructor <;> simp only [slot, sp, rd, wr]
  · exact hs.read
  · exact hs.write
  · exact hs.aligned

theorem vectorGroup_run (p : Path) (hp : p = .avx ∨ p = .ssse3)
    {M H : Words} (hm : M.length = 16) {t : Nat} (ht : t ≤ 32) (j : Fin 4)
    {s : S} (h : Pass p (sha256.schedule M) H t j s) (hs : Stack s)
    (hk : s.vg.load128 (s.vg.ea (m .rbp (32*j.val))) = some (pack k256 (t+4*j.val+16)))
    (hal : (s.vg.ea (m .rbp (32*j.val))).toNat % 16 = 0) :
    ∃ u, Runs (vectorGroup p j) s u ∧ Pass p (sha256.schedule M) H t (j.val+1) u ∧
      context u = context s ∧ u.vg.gpr .rbp = s.vg.gpr .rbp ∧
      Frame [ringRegion (s.vg.gpr .rsp)] s.vg.mem u.vg.mem := by
  let W := sha256.schedule M
  have old : s.vg.mem.readW (quadAddr (s.vg.gpr .rsp) j) 128 = pack (wk W) (t+4*j.val) := by
    simpa using h.ring j j.isLt
  obtain ⟨a, ha, live, ctx, mem, bp, _⟩ := rounds_run p hp h.live 4 (by omega) (by omega)
    (fun d hd => hs.read _ (by omega)) (fun d hd => read_lane _ _ _ _ _ old d hd)
  obtain ⟨b, hb, new, val, h₁, h₂, h₃, masks⟩ := vectorOps_run p hp j s _ h.masks hk hal
  have hn := nextQuad_eq p hm h.quads (by omega)
  rw [hn] at new val
  rw [quad, pack, paddd_Q] at val
  let u := writeQuad (combine a b) j (b.vg.xmm .xmm6)
  have sp : a.vg.gpr .rsp = s.vg.gpr .rsp := congrArg Prod.fst ctx
  have store : u.vg.mem = s.vg.mem.writeW (quadAddr (s.vg.gpr .rsp) j)
      (pack (wk W) (t+4*j.val+16)) := by
    change a.vg.mem.writeW (quadAddr (a.vg.gpr .rsp) j) (b.vg.xmm .xmm6) = _
    rw [sp, mem, val]; rfl
  have hc : context (combine a b) = context s := ctx
  refine ⟨u, group_run p hp j ha hb (save_run p j _ (hs.of_context hc)), ⟨?_, ?_, ?_, masks⟩, ctx, bp, ?_⟩
  · rw [Nat.mul_succ, ← Nat.add_assoc]
    exact ⟨live.work, live.e, live.xor⟩
  · intro d hd
    change b.vg.xmm _ = _
    have wrap : ∀ k : Fin 4, msg (k.val+1+3) = msg k := by decide +kernel
    interval_cases d
    · rw [h₁, h.quads 1 (by decide)]; congr 1
    · rw [show j.val+1+1 = j.val+2 by omega, h₂, h.quads 2 (by decide)]; congr 1
    · rw [show j.val+1+2 = j.val+3 by omega, h₃, h.quads 3 (by decide)]; congr 1
    · rw [wrap j, new]; congr 1
  · rw [store, show u.vg.gpr .rsp = s.vg.gpr .rsp from sp]
    exact h.ring.write j.isLt
  · rw [store]
    apply (VG.Frame.refl _ _).writeW (List.mem_singleton_self _)
    simp only [ringRegion, Region.Contains, quadAddr, Mem.sub_ofNat_toNat _ (show 16*j.val < 2^64 by omega)]
    omega

end rind.x86_64.sha2asm
