module
public import Rind.Aarch64.BnSqr8xSub
@[expose] public section

/-! Final borrow, masked copy and scratch clearing on the long path. -/

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
namespace rind.aarch64.bn.sqr
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 512
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {p : Args} {u : S} {i j r c : Nat}

private theorem suffix_of_prefix {m : Mem} {f : Digits} {k n : Nat} {a : Addr} (e : n = k)
    (h : Prefix m a f n) : Suffix m a f i k := fun j _ hj => h j (by omega)

theorem clear_prefix {m : Mem} {f : Digits} (l : Layout p) (hi : i ≤ p.k)
    (hj : j < 2*p.k) (h : Prefix m p.z f i) :
    Prefix (m.write (ptr (low p) j) 8 0) p.z f i :=
  fun _ ht => (l.readZ (by omega) (by omega)).trans (h _ ht)

theorem prefix_end {m : Mem} {f : Digits} {k n : Nat} {a : Addr} (e : n = k)
    (h : Prefix m a f n) : Prefix m a f k := e ▸ h

theorem Target.push {m : Mem} (d : Target p) (h : Prefix m p.z d.result i) (hi : i < 2^58) :
    Prefix (m.write (ptr p.z i) 8 (if !(noBorrow d.t d.n p.k) then d.t i else d.delta i))
      p.z d.result (i+1) := h.push hi

theorem copy_head (v : Width p) (hk : 16 ≤ p.k) :
    Effect .sqrCopyHead .sqrCopy (Sub p (p.k/8-1)) (Copy p 0)
      (Carries (α := Target p) (fun d => d.SubData (8*(p.k/8-1))) (fun d => d.CopyData 0)) := by
  apply Effect.block (b := [])
  rintro u ⟨h, z, _, _, a, _⟩
  have acc := h.access
  have := v.eight
  have := v.small
  have dec : bytes p.k - 32#64 = bytes (p.k-4) := dec_bytes (by omega : 4 ≤ p.k)
  apply ex_of_eq
  · sqr_run [sqrCopyHead, z, a, h.sp, h.fp, v.af, h.width, dec]
  · rfl
  · refine ⟨rfl, ?_, fun d hd => ?_⟩
    · sqr_out [z,a,dec]
    obtain ⟨⟨vec,oth,keep⟩,upper,top,out,regs⟩ := hd
    have last : 8*(p.k/8-1)+8 = p.k := by omega
    have loadT (j : Nat) (hj : j < p.k) := upper j (Nat.zero_le j) hj
    have loadZ (j : Nat) (hj : j < 8*(p.k/8-1)) : u.vg.mem.read (ptr p.z j) 8 = d.delta j := out j hj
    have big := v.big
    refine ⟨⟨vec,oth,?_⟩, ?_, ?_, fun _ h => by omega, ?_, ?_⟩
    all_goals four_out [z,a,regs,top,h.width,h.sp,ptr40,ptr56,Target.delta,sbc]
    · iterate 8 refine Protected.write ?_ d.layout (by omega) _
      exact keep
    · simp (disch := omega) only [d.layout.readScratch]
      exact keep.saved 1 (by decide)
    · intro j _ hj
      simp (disch := omega) only [d.layout.readScratch]
      exact loadT j hj
    · apply suffix_of_prefix last
      repeat' refine Prefix.push ?_ (by omega)
      exact out
    · simp (disch := omega) only [d.layout.readScratch, dst_read v, loadZ, loadT, last,
        Target.delta, noBorrow, and_self]
      exact ⟨trivial, loadT 0 (by omega), trivial⟩

theorem copy_step (v : Width p) (hi : i < p.k/4-1) :
    Effect .sqrCopy (atLoop .sqrCopy .sqrCopyEnd (4*(i+1)) (p.k-4)) (Copy p i) (Copy p (i+1))
      (Carries (α := Target p) (fun d => d.CopyData (4*i)) (fun d => d.CopyData (4*(i+1)))) := by
  apply Effect.block (b := [.branch (decide (4*(i+1) < p.k-4))])
  rintro u ⟨h, x, t, z, n⟩
  have acc := h.access
  have := v.big
  have dec : bytes (p.k-4-4*i) - 32#64 = bytes (p.k-4-4*(i+1)) := by
    rw [show 32#64 = bytes 4 from rfl, dec_bytes (by omega), show p.k-4-4*i-4 = p.k-4-4*(i+1) by omega]
  apply ex_of_eq
  · sqr_run [sqrCopy, x, t, z, n, dec]
  · rfl
  · refine ⟨nz_exit (n := .x27) (by omega) (by omega) ?_, ?_, ?_⟩
    · four_out [n,dec]
    · sqr_out [x,t,z,n,dec]
    · intro d hd
      obtain ⟨⟨vec,oth,keep⟩,ret,upper,out,rest,regs⟩ := hd
      have loadZ (j : Nat) (hj : 4*i+4 ≤ j) (hk : j < p.k) :
          u.vg.mem.read (ptr p.z j) 8 = d.delta j := rest j hj hk
      have loadT (j : Nat) (hj : 4*i+4 ≤ j) (hk : j < p.k) := upper j hj hk
      rw [show 4*(i+1) = 4*i+4 by omega]
      refine ⟨⟨vec,oth,?_⟩, ret, ?_, ?_, ?_, ?_⟩
      all_goals four_out [x,t,z,regs,ptr40,ptr56,CondCode.holds]
      · iterate 4 refine Protected.store v (by omega) ?_
        iterate 4 refine Protected.write ?_ d.layout (by omega) _
        iterate 4 refine Protected.store v (by omega) ?_
        exact keep
      · intro j hj hk
        simp (disch := omega) only [scratch_read v, d.layout.readScratch]
        exact loadT j (by omega) hk
      · iterate 4 refine clear_prefix d.layout (by omega) (by omega) ?_
        iterate 4 refine d.push ?_ (by omega)
        iterate 4 refine clear_prefix d.layout (by omega) (by omega) ?_
        exact out
      · intro j hj hk
        simp (disch := omega) only [words,d.layout.readZ,dst_read v]
        exact loadZ j (by omega) hk
      · simp (disch := omega) only [scratch_read v, d.layout.readZ, loadZ, loadT,
          Nat.add_assoc, Nat.reduceAdd, and_self]

theorem copy_end (v : Width p) :
    Effect .sqrCopyEnd .sqrDone (Copy p (p.k/4-1)) (Base p)
      (Carries (α := Target p) (fun d => d.CopyData (4*(p.k/4-1))) Target.Ready) := by
  apply Effect.block (b := [])
  rintro u ⟨h, _, t, z, _⟩
  have acc := h.access
  have := v.small
  apply ex_of_eq
  · sqr_run [sqrCopyEnd, t, z]
  · rfl
  · refine ⟨rfl, ?_, fun d hd => ?_⟩
    · sqr_out [t,z]
    obtain ⟨⟨vec,oth,keep⟩,ret,_,out,_,regs⟩ := hd
    have := v.big
    have := v.eight
    refine ⟨⟨vec,oth,?_⟩, ret, ?_⟩
    all_goals four_out [t,z,regs,CondCode.holds]
    · iterate 4 refine Protected.write ?_ d.layout (by omega) _
      iterate 4 refine Protected.store v (by omega) ?_
      exact keep
    · apply prefix_end (show 4*(p.k/4-1)+4 = p.k by omega)
      iterate 4 refine d.push ?_ (by omega)
      iterate 4 refine clear_prefix d.layout (by omega) (by omega) ?_
      exact out

theorem long (v : Width p) (hk : 16 ≤ p.k) :
    Effect .sqrSubHead .sqrDone (Red p p.k 0) (Base p) (Carries (α := Target p) Target.Long Target.Ready) := by
  have := v.eight
  have sub := passes (fun i => atLoop .sqrSub .sqrCopyHead (8*i) (p.k-8))
    (Sub p) (fun i (d : Target p) => d.SubData (8*i)) (p.k/8-1) (by
      intro i hi
      rw [show atLoop .sqrSub .sqrCopyHead (8*i) (p.k-8) = .sqrSub from ite_eq_left (by omega)]
      exact sub_step v hi)
  have copy := passes (fun i => atLoop .sqrCopy .sqrCopyEnd (4*i) (p.k-4))
    (Copy p) (fun i (d : Target p) => d.CopyData (4*i)) (p.k/4-1) (by
      intro i hi
      rw [show atLoop .sqrCopy .sqrCopyEnd (4*i) (p.k-4) = .sqrCopy from ite_eq_left (by omega)]
      exact copy_step v hi)
  simp only [atLoop, ite_eq_left (by omega : 8*0 < p.k-8), ite_eq_right (by omega : ¬8*(p.k/8-1) < p.k-8)] at sub
  simp only [atLoop, ite_eq_left (by omega : 4*0 < p.k-4), ite_eq_right (by omega : ¬4*(p.k/4-1) < p.k-4)] at copy
  exact chain (sub_head v) (chain sub (chain (copy_head v hk) (chain copy (copy_end v))))

end rind.aarch64.bn.sqr
