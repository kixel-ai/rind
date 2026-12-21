module
public import Rind.Aarch64.BnMontPass
@[expose] public section

/-! The first two limbs are fetched together, even at the minimum width.
Both heads cancel limb zero and preload the products for limb one. -/

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
namespace rind.aarch64.bn
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {p : Args} {s u : S} {i : Nat} {t : Digits}

theorem init_c (r : Pass) (h : ((r.n 0).toNat * r.w.toNat + 1) % 2^64 = 0) :
    r.c 0 = (r.low.2, mulHi (r.n 0) r.q + bit (carry r.low.1 (~~~1#64) true)) := by
  change r.init = _
  rw [Pass.init, omitted _ _ _ (r.cancel h)]

theorem head_reads (v : Valid p s) (safe : Safe p s u.vg.mem) (rd : u.vg.rd = s.vg.rd)
    (wr : u.vg.wr = s.vg.wr) (hi : i < p.k) :
    let rs := u.vg.rd ++ u.vg.wr
    InRegions rs p.x 8 ∧ InRegions rs (p.x + 8) 8 ∧
    InRegions rs p.m 8 ∧ InRegions rs (p.m + 8) 8 ∧ InRegions rs (ptr p.y i) 8 ∧
    u.vg.mem.read p.x 8 = p.a s 0 ∧ u.vg.mem.read (p.x + 8#64) 8 = p.a s 1 ∧
    u.vg.mem.read p.m 8 = p.n s 0 ∧ u.vg.mem.read (p.m + 8#64) 8 = p.n s 1 ∧
    u.vg.mem.read (ptr p.y i) 8 = p.b s i := by
  have h0 : 0 < p.k := by have := v.small; omega
  have h1 : 1 < p.k := v.small
  have e0 := rd_slot v.rx h0
  have e1 := rd_slot v.rx h1
  have e2 := rd_slot v.rm h0
  have e3 := rd_slot v.rm h1
  have e4 := rd_slot v.ry hi
  have a0 := safe.read v v.sx (slot _ h0)
  have a1 := safe.read v v.sx (slot _ h1)
  have n0 := safe.read v v.sm (slot _ h0)
  have n1 := safe.read v v.sm (slot _ h1)
  simp only [ptr_succ, ptr_zero] at e0 e1 e2 e3 a0 a1 n0 n1
  simp only [rd, wr, Args.a, Args.n, words, ptr_succ, ptr_zero]
  exact ⟨e0, e1, e2, e3, e4, a0, a1, n0, n1, safe.read v v.sy (slot _ hi)⟩

theorem bytes_sub16 {k : Nat} (hk : 2 ≤ k) : bytes k - 16 = bytes (k-2) := by
  have eq : bytes k = bytes (k-2) + 16 := by
    rw [bytes, bytes, ← show BitVec.ofNat 64 16 = (16 : W) from rfl, ← BitVec.ofNat_add, show 8*(k-2)+16=8*k by omega]
  rw [eq]; exact BitVec.add_sub_cancel _ _

theorem ptr_two (a : Addr) : ptr a 2 = a + 16 := rfl

def outerTrace (p : Args) (i : Nat) : List Leak :=
  [.addr (ptr p.y i), .addr p.x, .addr (p.x+8), .addr p.tp, .addr p.m, .addr (p.m+8),
   .branch (decide (p.k-2 = 0))]

theorem outer_head (v : Valid p s) (hi : i ≠ 0) (hi' : i < p.k) (h : Outer p s i t u) :
    ∃ u', Walk .outer u (atLoop .inner .innerEnd 0 (p.k-2)) u' (outerTrace p i) ∧
      Pipe p s i (p.pass s i t) 0 u' := by
  let r := p.pass s i t
  have hk := v.small
  have hb := v.big
  obtain ⟨rx, rx1, rn, rn1, ry, ax, ax1, nn, nn1, byy⟩ := head_reads v h.live.mem h.live.rd h.live.wr hi'
  have rt := readable (rd_slot v.wt (show 0 < p.k by omega)) s.vg.rd
  rw [ptr_zero, ← h.live.rd, ← h.live.wr] at rt
  have tt := h.tmp 0 (by omega)
  rw [words, ptr_zero] at tt
  have hc := init_c r (low_inv (p.n s) p.k (p.w s) (by omega) v.inverse)
  have hr : ∃ u', execBlock I outer u = some (u', [.addr (ptr p.y i), .addr p.x, .addr (p.x+8), .addr p.tp,
      .addr p.m, .addr (p.m+8)]) ∧ Pipe p s i r 0 u' := by
    apply ex_of_eq
    · mont_run [outer, h.x, h.y, h.m, h.live.sp, v.align_tp, h.width, h.count, h.w,
        ax, ax1, nn, nn1, byy, tt, show (0 : Fin 4096).val = 0 from rfl]
    · rfl
    · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        by intro _ hj; omega, fun _ => ⟨?_, ?_, ?_⟩⟩
      all_goals mont_out [h.x, h.m, h.live.fp, h.live.sp, h.z, h.y, h.w, h.width, h.count, h.top,
        hi, hc, Pass.q, Pass.low, mac_arm, Nat.sub_zero, Nat.zero_add]
      all_goals first
        | exact h.live.regs
        | exact h.live.mem
        | exact ptr_add _ _
        | exact bytes_sub16 hk
        | exact decCount hi'
        | exact fun a _ ha => h.tmp a ha
  obtain ⟨u', hx, hu⟩ := hr
  exact ⟨u', Walk.one (l := .outer) hx (zero_exit (l := .inner) (r := .innerEnd) (by omega : p.k-2 < 2^58)
    hu.count), hu⟩

/-- State just after saving the register pairs and before allocating tp. -/
structure Prepared (p : Args) (s u : S) : Prop where
  regs : Preserved s u
  fp : u.x29 = p.fp
  sp : u.vg.sp = p.fp
  mem : u.vg.mem = spills p s
  z : u.vg.gpr .x0 = p.z
  x : u.vg.gpr .x1 = p.x
  y : u.vg.gpr .x2 = p.y
  m : u.vg.gpr .x3 = p.m
  inv : u.vg.gpr .x4 = p.inv
  width : u.vg.gpr .x5 = BitVec.ofNat 64 p.k

theorem sh_width (k : Nat) : BitVec.ofNat 64 k <<< 3 = bytes k := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, bytes, Nat.mul_comm, BitVec.ofNat_mul]; rfl

def headTrace (p : Args) : List Leak :=
  [.addr p.y, .addr p.x, .addr (p.x+8), .addr p.inv, .addr p.m, .addr (p.m+8),
    .branch (decide (p.k-2 = 0))]

theorem first_head (v : Valid p s) (h : Prepared p s u) :
    ∃ u', Walk .firstHead u (atLoop .first .firstEnd 0 (p.k-2)) u' (headTrace p) ∧
      Pipe p s 0 (p.pass s 0 (fun _ => 0)) 0 u' := by
  let r := p.pass s 0 (fun _ => 0)
  have hk := v.small
  have hb := v.big
  have safe : Safe p s u.vg.mem := by rw [h.mem]; exact fun _ _ _ => rfl
  have rd : u.vg.rd = s.vg.rd := congrArg (fun o => o.2.1) h.regs.2.2.2.2.2.2
  have wr : u.vg.wr = s.vg.wr := congrArg (fun o => o.2.2.1) h.regs.2.2.2.2.2.2
  obtain ⟨rx, rx1, rn, rn1, ry, ax, ax1, nn, nn1, byy⟩ := head_reads v safe rd wr (show 0 < p.k by omega)
  rw [ptr_zero] at ry byy
  have ri := v.ri
  rw [← rd, ← wr] at ri
  have wi : u.vg.mem.read p.inv 8 = p.w s := safe.read v v.si (by simp [Region.Contains])
  have hc := init_c r (low_inv (p.n s) p.k (p.w s) (by omega) v.inverse)
  have lo : r.low = (r.a 0 * r.b, mulHi (r.a 0) r.b) := mac_zero _ _
  have hr : ∃ u', execBlock I firstHead u = some (u', [.addr p.y, .addr p.x, .addr (p.x+8),
      .addr p.inv, .addr p.m, .addr (p.m+8)]) ∧ Pipe p s 0 r 0 u' := by
    apply ex_of_eq
    · mont_run [firstHead, h.x, h.y, h.m, h.sp, h.inv, h.width, ax, ax1, nn, nn1, byy, wi,
        sh_width, show (3 : Fin 5).val = 3 from rfl]
    · rfl
    · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        by intro _ hj; omega, by simp⟩
      all_goals mont_out [h.x, h.m, h.fp, h.sp, h.z, h.y, h.inv, h.width, hc, Pass.q, lo, sh_width,
        show (3 : Fin 5).val = 3 from rfl, Nat.sub_zero, Nat.zero_add, ptr_zero]
      all_goals first
        | exact h.regs
        | exact safe
        | exact bytes_sub16 hk
  obtain ⟨u', hx, hu⟩ := hr
  exact ⟨u', Walk.one (l := .firstHead) hx (zero_exit (l := .first) (r := .firstEnd) (by omega : p.k-2 < 2^58)
    hu.count), hu⟩

end rind.aarch64.bn
