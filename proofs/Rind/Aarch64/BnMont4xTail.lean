module
public import Rind.Aarch64.BnMont4xProduct
public import Rind.Aarch64.BnMontReturn
@[expose] public section

/-! The last subtraction, the masked copy, which clears the frame's working
words except the top two accumulator words when `k >= 8`, and the epilogue.
Width four has its own straight-line copy. -/

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
namespace rind.aarch64.bn
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {p : Args} {s u u' : S} {i j c : Nat} {t T Z : Digits} {m : Mem}

theorem sbc_at (t n : Digits) {j j' : Nat} (h : j' = j+1) :
    adcV (t j) (~~~n j) (!(borrow t n j)) = diff t n j ∧
    carry (t j) (~~~n j) (!(borrow t n j)) = !(borrow t n j') := by subst h; exact sbc t n j

theorem count_dec {E : Nat} (h : c < E) : bytes (4*(E-c)) - 32#64 = bytes (4*(E-(c+1))) := by
  rw [show E-c = E-(c+1)+1 by omega]; exact bytes_sub4 _

theorem width_dec (v : Valid4 p s) : bytes p.k - 32#64 = bytes (4*(p.k/4-1-0)) := by
  have := v.four
  have := v.small
  rw [show p.k = 4*(p.k/4-1-0+1) by omega, show 4*(p.k/4-1-0+1)/4-1-0 = p.k/4-1-0 by omega]
  exact bytes_sub4 _

/-- The frame and output with the save area intact. -/
structure Kept (p : Args) (s : S) (m : Mem) (T Z : Digits) : Prop where
  held : Held p s m T Z
  saved : Saved p s T

theorem Kept.put (h : Kept p s m T Z) (v : Valid4 p s) (hi : i < p.k+4) (x : W) :
    Kept p s (m.write (ptr p.low i) 8 x) (upd T i x) Z :=
  ⟨h.held.put v (by omega) x, h.saved.put hi x⟩

theorem Kept.putZ (h : Kept p s m T Z) (v : Valid4 p s) (hi : i < p.k) (x : W) :
    Kept p s (m.write (ptr p.z i) 8 x) T (upd Z i x) := ⟨h.held.putZ v hi x, h.saved⟩

theorem Kept.four(h : Kept p s m T Z) (v : Valid4 p s) (hi : i+4 ≤ p.k+4) (a b d e : W) :
    Kept p s ((((m.write (ptr p.low i) 8 a).write (ptr p.low (i+1)) 8 b).write (ptr p.low (i+2)) 8 d).write
      (ptr p.low (i+3)) 8 e) (put4 T i a b d e) Z :=
  (((h.put v (by omega) a).put v (by omega) b).put v (by omega) d).put v (by omega) e

theorem Kept.fourZ(h : Kept p s m T Z) (v : Valid4 p s) (hi : i+4 ≤ p.k) (a b d e : W) :
    Kept p s ((((m.write (ptr p.z i) 8 a).write (ptr p.z (i+1)) 8 b).write (ptr p.z (i+2)) 8 d).write
      (ptr p.z (i+3)) 8 e) T (put4 Z i a b d e) :=
  (((h.putZ v (by omega) a).putZ v (by omega) b).putZ v (by omega) d).putZ v (by omega) e

theorem put4_fill {f : Digits} (h : ∀ j, j < i → Z j = f j) :
    ∀ j, j < i+4 → put4 Z i (f i) (f (i+1)) (f (i+2)) (f (i+3)) j = f j := by
  intro j hj
  by_cases hlt : j < i
  · rw [put4_ne (.inl hlt)]; exact h j hlt
  · obtain ⟨e0, e1, e2, e3⟩ := put4_four Z i (f i) (f (i+1)) (f (i+2)) (f (i+3))
    obtain rfl | rfl | rfl | rfl : j = i ∨ j = i+1 ∨ j = i+2 ∨ j = i+3 := by omega
    · exact e0.symm
    · exact e1.symm
    · exact e2.symm
    · exact e3.symm

/-! ## Subtraction

The subtraction keeps two differences in registers while it loads ahead. -/

structure SubInv4 (p : Args) (s : S) (t : Digits) (c : Nat) (u : S) : Prop where
  base : Base p s u
  width : u.vg.gpr .x5 = bytes p.k
  top : u.vg.gpr .x30 = t p.k
  dst : u.vg.gpr .x0 = ptr p.z (4*c)
  z : u.vg.gpr .x27 = ptr p.z 0
  m : u.vg.gpr .x3 = ptr p.m (4*c+4)
  tmp : u.vg.gpr .x26 = ptr p.low (4*c+8)
  count : u.vg.gpr .x28 = bytes (4*(p.k/4-1-c))
  d0 : u.vg.gpr .x10 = diff t (p.n s) (4*c)
  d1 : u.vg.gpr .x11 = diff t (p.n s) (4*c+1)
  t2 : u.vg.gpr .x21 = t (4*c+2)
  t3 : u.vg.gpr .x22 = t (4*c+3)
  n2 : u.vg.gpr .x16 = p.n s (4*c+2)
  n3 : u.vg.gpr .x17 = p.n s (4*c+3)
  cy : u.vg.c =!(borrow t (p.n s) (4*c+2))
  kept : ∃ T Z, Kept p s u.vg.mem T Z ∧ (∀ j, 4 ≤ j → j < p.k+4 → T j = t (j-4)) ∧
    ∀ j, j < 4*c → Z j = diff t (p.n s) j

theorem post_step (v : Valid4 p s) (h : Between p s p.k t u) :
    ∃ u', Walk .mulPost u .mulSub u' [] ∧ SubInv4 p s t 0 u' := by
  obtain ⟨T, H, sv, old⟩ := h.held
  have b := h.row.base
  have sp := b.sp
  have z : u.vg.gpr .x12 = ptr p.z 0 := h.z.trans (ptr_zero _).symm
  have width := h.row.width
  have wd := width_dec v
  obtain ⟨t0, t1, t2, t3⟩ := h.acc
  obtain ⟨n0, n1, n2, n3⟩ := h.n
  have s0 : adcV (t 0) (~~~p.n s 0) true = diff t (p.n s) 0 ∧
    carry (t 0) (~~~p.n s 0) true = !(borrow t (p.n s) 1) := sbc t (p.n s) 0
  have s1 := sbc_at t (p.n s) (j := 1) (j' := 2) rfl
  have run : ∃ u', execBlock I mulPost u = some (u', []) ∧ SubInv4 p s t 0 u' := by
    apply ex_of_eq
    · four_run [mulPost, z, width, sp, t0, t1, n0, n1, wd]
    · rfl
    · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, T, out0 p s, ?_, old,
        fun j hj => absurd hj (by omega)⟩
      · four_out [z]; exact b.v
      · four_out [z]; exact b.oth
      · four_out [z]; exact b.fp
      · four_out [sp]
      · four_out [width]
      · four_out [z]; exact h.row.top rfl
      · four_out [z]
      · four_out [z]
      · four_out [z]; exact h.m
      · four_out [sp]
      · four_out [wd, width]
      · four_out [s0.1]
      · four_out [s0.2, s1.1]
      · four_out [t2]
      · four_out [t3]
      · four_out [n2]
      · four_out [n3]
      · four_out [s0.2, s1.2]
      · four_out [z]; exact ⟨H, sv⟩
  obtain ⟨u', hx, hu⟩ := run
  exact ⟨u', Walk.go (l := .mulPost) hx rfl, hu⟩

def sub4Addrs (p : Args) (c : Nat) : List Leak :=
  pair p.m (4*c+4) ++ pair p.low (4*c+8) ++ pair p.m (4*c+6) ++ pair p.low (4*c+10) ++ pair p.z (4*c) ++
    pair p.z (4*c+2)

def sub4Trace (p : Args) (c : Nat) : List Leak := sub4Addrs p c ++ [.branch (decide (c+1 < p.k/4-1))]

theorem sub4_step (v : Valid4 p s) (hc : c < p.k/4-1) (h : SubInv4 p s t c u) :
    ∃ u', Walk .mulSub u (atLoop .mulSub .mulCopyHead (c+1) (p.k/4-1)) u' (sub4Trace p c) ∧
      SubInv4 p s t (c+1) u' := by
  obtain ⟨T, Z, H, old, out⟩ := h.kept
  have b := h.base
  have big := v.big
  have acc := b.access v
  have cnt := count_dec hc
  have m4 : u.vg.mem.read (ptr p.m (4*c+4)) 8 = p.n s (4*c+4) := H.held.readN v (by omega)
  have m5 : u.vg.mem.read (ptr p.m (4*c+5)) 8 = p.n s (4*c+5) := H.held.readN v (by omega)
  have m6 : u.vg.mem.read (ptr p.m (4*c+6)) 8 = p.n s (4*c+6) := H.held.readN v (by omega)
  have m7 : u.vg.mem.read (ptr p.m (4*c+7)) 8 = p.n s (4*c+7) := H.held.readN v (by omega)
  have l4 : u.vg.mem.read (ptr p.low (4*c+8)) 8 = t (4*c+4) :=
    (H.held.tmp _ (by omega)).trans (old (4*c+8) (by omega) (by omega))
  have l5 : u.vg.mem.read (ptr p.low (4*c+9)) 8 = t (4*c+5) :=
    (H.held.tmp _ (by omega)).trans (old (4*c+9) (by omega) (by omega))
  have l6 : u.vg.mem.read (ptr p.low (4*c+10)) 8 = t (4*c+6) :=
    (H.held.tmp _ (by omega)).trans (old (4*c+10) (by omega) (by omega))
  have l7 : u.vg.mem.read (ptr p.low (4*c+11)) 8 = t (4*c+7) :=
    (H.held.tmp _ (by omega)).trans (old (4*c+11) (by omega) (by omega))
  have s2 := sbc_at t (p.n s) (j := 4*c+2) (j' := 4*c+3) rfl
  have s3 := sbc_at t (p.n s) (j := 4*c+3) (j' := 4*c+4) rfl
  have s4 := sbc_at t (p.n s) (j := 4*c+4) (j' := 4*c+5) rfl
  have s5 := sbc_at t (p.n s) (j := 4*c+5) (j' := 4*c+6) rfl
  have H' := H.fourZ v (i := 4*c) (by omega) (diff t (p.n s) (4*c)) (diff t (p.n s) (4*c+1))
    (diff t (p.n s) (4*c+2)) (diff t (p.n s) (4*c+3))
  have run : ∃ u', execBlock I mulSub u = some (u', sub4Addrs p c) ∧ SubInv4 p s t (c+1) u' := by
    apply ex_of_eq
    · four_run [mulSub, h.dst, h.m, h.tmp, h.count, h.d0, h.d1, h.t2, h.t3, h.n2, h.n3, h.cy, cnt,
        m4, m5, m6, m7, l4, l5, l6, l7, s2.1, s2.2, s3.1, s3.2, s4.1, s4.2, s5.1, s5.2]
    · rfl
    · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, T, _, ?_, old,
        put4_fill out⟩
      · four_out [h.dst]; exact b.v
      · four_out [h.dst]; exact b.oth
      · four_out [h.dst]; exact b.fp
      · four_out [h.dst]; exact b.sp
      · four_out [h.dst]; exact h.width
      · four_out [h.dst]; exact h.top
      · four_out [h.dst]; rfl
      · four_out [h.dst]; exact h.z
      · four_out [h.m]; rfl
      · four_out [h.tmp]; rfl
      · four_out [h.count, cnt]
      · four_out [h.dst]; exact s4.1
      · four_out [h.dst]; exact s5.1
      · four_out [h.dst]; rfl
      · four_out [h.dst]; rfl
      · four_out [h.dst]; rfl
      · four_out [h.dst]; rfl
      · four_out [h.dst]; exact s5.2
      · four_out [h.dst]; exact H'
  obtain ⟨u', hx, hu⟩ := run
  exact ⟨u', Walk.one (l := .mulSub) hx (nz4_exit (l := .mulSub) (r := .mulCopyHead)
    (by omega : p.k/4-1 < 2^56) (by omega) hu.count), hu⟩

/-! ## Copy -/

structure CopyInv4 (p : Args) (s : S) (t : Digits) (c : Nat) (u : S) : Prop where
  base : Base p s u
  ret : u.vg.gpr .x30 = s.vg.gpr .x30
  dst : u.vg.gpr .x27 = ptr p.z (4*c)
  clear : u.vg.gpr .x26 = ptr p.low (4*c)
  tmp : u.vg.gpr .x1 = ptr p.low (4*c+4)
  count : u.vg.gpr .x28 = bytes (4*(p.k/4-1-c))
  d : Four (high (diff t (p.n s)) (4*c)) (u.vg.gpr .x6) (u.vg.gpr .x7) (u.vg.gpr .x8) (u.vg.gpr .x9)
  acc : Four (high t (4*c)) (u.vg.gpr .x19) (u.vg.gpr .x20) (u.vg.gpr .x21) (u.vg.gpr .x22)
  cy : u.vg.c =noBorrow t (p.n s) p.k
  kept : ∃ T Z, Kept p s u.vg.mem T Z ∧ (∀ j, 4*c+4 ≤ j → j < p.k+4 → T j = t (j-4)) ∧
    (∀ j, j < 4*c → Z j = chosen t (p.n s) p.k j) ∧ ∀ j, 4*c ≤ j → j < p.k → Z j = diff t (p.n s) j

def copyHeadTrace (p : Args) : List Leak :=
  pair p.z 0 ++ pair p.z (p.k-4) ++ pair p.z 2 ++ pair p.z (p.k-4+2) ++ pair p.low 4 ++ pair p.low 6 ++
    [.addr (ptr p.low (p.k+5))]

theorem copy_head (v : Valid4 p s) (hk : 8 ≤ p.k) (h : SubInv4 p s t (p.k/4-1) u) :
    ∃ u', Walk .mulCopyHead u .mulCopy u' (copyHeadTrace p) ∧ CopyInv4 p s t 0 u' := by
  obtain ⟨T, Z, H, old, out⟩ := h.kept
  have four := v.four
  obtain ⟨e, he⟩ : ∃ e, 4*(p.k/4-1) = e := ⟨_, rfl⟩
  have hd := h.dst
  have d0 := h.d0
  have d1 := h.d1
  have t2 := h.t2
  have t3 := h.t3
  have n2 := h.n2
  have n3 := h.n3
  have hc := h.cy
  rw [he] at hd d0 d1 t2 t3 n2 n3 hc out
  have ek : e+4 = p.k := by omega
  have b := h.base
  have big := v.big
  have acc := b.access v
  have sp := b.sp
  have fp := b.fp
  have wd := width_dec v
  have s2 := sbc_at t (p.n s) (j := e+2) (j' := e+3) rfl
  have s3 := sbc_at t (p.n s) (j := e+3) (j' := p.k) (by omega)
  have fin : carry (t p.k) (~~~0#64) (!(borrow t (p.n s) p.k)) = noBorrow t (p.n s) p.k := rfl
  have H1 := (H.putZ v (i := e) (by omega) (diff t (p.n s) e)).putZ v (i := e+1) (by omega)
    (diff t (p.n s) (e+1))
  have H2 := H.fourZ v (i := e) (by omega) (diff t (p.n s) e) (diff t (p.n s) (e+1)) (diff t (p.n s) (e+2))
    (diff t (p.n s) (e+3))
  have z0 := (H.held.dst 0 (by omega)).trans (out 0 (by omega))
  have z1 := (H.held.dst 1 (by omega)).trans (out 1 (by omega))
  have z2 := (H1.held.dst 2 (by omega)).trans (((upd_ne (by omega)).trans (upd_ne (by omega))).trans (out 2 (by omega)))
  have z3 := (H1.held.dst 3 (by omega)).trans (((upd_ne (by omega)).trans (upd_ne (by omega))).trans (out 3 (by omega)))
  have l0 := (H2.held.tmp 4 (by omega)).trans (old 4 (by omega) (by omega))
  have l1 := (H2.held.tmp 5 (by omega)).trans (old 5 (by omega) (by omega))
  have l2 := (H2.held.tmp 6 (by omega)).trans (old 6 (by omega) (by omega))
  have l3 := (H2.held.tmp 7 (by omega)).trans (old 7 (by omega) (by omega))
  have r30 := H2.held.saved H2.saved (i := 1) (by decide)
  have fill := put4_fill out
  rw [ek] at fill
  have eq : p.k-4 = e := by omega
  have run : ∃ u', execBlock I mulCopyHead u = some (u', copyHeadTrace p) ∧ CopyInv4 p s t 0 u' := by
    apply ex_of_eq
    · four_run [mulCopyHead, hd, h.z, d0, d1, t2, t3, n2, n3, hc, h.width, h.top, sp, fp, wd,
        s2.1, s2.2, s3.1, s3.2, fin]
    · rw [copyHeadTrace, eq]; rfl
    · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, T, _, ?_,
        fun j hj hk => old j (by omega) hk, fun j hj => absurd hj (by omega), fun j _ hj => fill j hj⟩
      · four_out [hd]; exact b.v
      · four_out [hd]; exact b.oth
      · four_out [fp]
      · four_out [sp]
      · four_out [hd]; exact r30
      · four_out [h.z]
      · four_out [sp]
      · four_out [sp]
      · four_out [wd, h.width]
      · four_out [hd]; exact ⟨z0, z1, z2, z3⟩
      · four_out [hd]; exact ⟨l0, l1, l2, l3⟩
      · four_out [fin]
      · four_out [hd]; exact H2
  obtain ⟨u', hx, hu⟩ := run
  exact ⟨u', Walk.go (l := .mulCopyHead) hx rfl, hu⟩

def copy4Addrs (p : Args) (c : Nat) : List Leak :=
  pair p.low (4*c) ++ pair p.z (4*c+4) ++ pair p.low (4*c+8) ++ pair p.low (4*c+2) ++ pair p.z (4*c+6) ++
    pair p.low (4*c+10) ++ pair p.z (4*c) ++ pair p.z (4*c+2)

def copy4Trace (p : Args) (c : Nat) : List Leak := copy4Addrs p c ++ [.branch (decide (c+1 < p.k/4-1))]

theorem chosen_fill {k : Nat} {n : Digits} (b : Bool) (hb : b = noBorrow t n k)
    (h : ∀ j, j < i → Z j = chosen t n k j) :
    ∀ j, j < i+4 → put4 Z i (if (!b) = true then t i else diff t n i)
      (if (!b) = true then t (i+1) else diff t n (i+1)) (if (!b) = true then t (i+2) else diff t n (i+2))
      (if (!b) = true then t (i+3) else diff t n (i+3)) j = chosen t n k j := by
  subst hb; exact put4_fill h

theorem copy4_step (v : Valid4 p s) (hc : c < p.k/4-1) (h : CopyInv4 p s t c u) :
    ∃ u', Walk .mulCopy u (atLoop .mulCopy .mulCopyEnd (c+1) (p.k/4-1)) u' (copy4Trace p c) ∧
      CopyInv4 p s t (c+1) u' := by
  obtain ⟨T, Z, H, old, out, dif⟩ := h.kept
  have b := h.base
  have big := v.big
  have acc := b.access v
  have cnt := count_dec hc
  obtain ⟨d0, d1, d2, d3⟩ := h.d
  obtain ⟨t0, t1, t2, t3⟩ := h.acc
  have H1 := (H.put v (i := 4*c) (by omega) 0).put v (i := 4*c+1) (by omega) 0
  have H2 := H.four v (i := 4*c) (by omega) 0 0 0 0
  have H3 := H2.fourZ v (i := 4*c) (by omega)
    (if (!noBorrow t (p.n s) p.k) = true then t (4*c) else diff t (p.n s) (4*c))
    (if (!noBorrow t (p.n s) p.k) = true then t (4*c+1) else diff t (p.n s) (4*c+1))
    (if (!noBorrow t (p.n s) p.k) = true then t (4*c+2) else diff t (p.n s) (4*c+2))
    (if (!noBorrow t (p.n s) p.k) = true then t (4*c+3) else diff t (p.n s) (4*c+3))
  have z0 := (H1.held.dst (4*c+4) (by omega)).trans (dif _ (by omega) (by omega))
  have z1 := (H1.held.dst (4*c+5) (by omega)).trans (dif _ (by omega) (by omega))
  have z2 := (H2.held.dst (4*c+6) (by omega)).trans (dif _ (by omega) (by omega))
  have z3 := (H2.held.dst (4*c+7) (by omega)).trans (dif _ (by omega) (by omega))
  have l0 := (H1.held.tmp (4*c+8) (by omega)).trans
    (((upd_ne (by omega)).trans (upd_ne (by omega))).trans (old _ (by omega) (by omega)))
  have l1 := (H1.held.tmp (4*c+9) (by omega)).trans
    (((upd_ne (by omega)).trans (upd_ne (by omega))).trans (old _ (by omega) (by omega)))
  have l2 := (H2.held.tmp (4*c+10) (by omega)).trans ((put4_ne (by omega)).trans (old _ (by omega) (by omega)))
  have l3 := (H2.held.tmp (4*c+11) (by omega)).trans ((put4_ne (by omega)).trans (old _ (by omega) (by omega)))
  have run : ∃ u', execBlock I mulCopy u = some (u', copy4Addrs p c) ∧ CopyInv4 p s t (c+1) u' := by
    apply ex_of_eq
    · four_run [mulCopy, h.dst, h.clear, h.tmp, h.count, d0, d1, d2, d3, t0, t1, t2, t3, h.cy, cnt]
    · rfl
    · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · four_out [h.dst]; exact b.v
      · four_out [h.dst]; exact b.oth
      · four_out [h.dst]; exact b.fp
      · four_out [h.dst]; exact b.sp
      · four_out [h.dst]; exact h.ret
      · four_out [h.dst]; rfl
      · four_out [h.clear]; rfl
      · four_out [h.tmp]; rfl
      · four_out [h.count, cnt]
      · four_out [h.dst]; exact ⟨z0, z1, z2, z3⟩
      · four_out [h.dst]; exact ⟨l0, l1, l2, l3⟩
      · four_out [h.dst]; exact h.cy
      · four_out [h.dst]
        refine ⟨_, _, H3, fun j hj hk => ?_, chosen_fill _ rfl out, fun j hj hk => ?_⟩
        · exact (put4_ne (by omega)).trans (old j (by omega) hk)
        · exact (put4_ne (by omega)).trans (dif j (by omega) hk)
  obtain ⟨u', hx, hu⟩ := run
  exact ⟨u', Walk.one (l := .mulCopy) hx (nz4_exit (l := .mulCopy) (r := .mulCopyEnd)
    (by omega : p.k/4-1 < 2^56) (by omega) hu.count), hu⟩

/-! ## Return -/

structure Copied (p : Args) (s : S) (t : Digits) (u : S) : Prop where
  base : Base p s u
  ret : u.vg.gpr .x30 = s.vg.gpr .x30
  kept : ∃ T Z, Kept p s u.vg.mem T Z ∧ ∀ j, j < p.k → Z j = chosen t (p.n s) p.k j

def copyEndTrace (p : Args) : List Leak :=
  pair p.low (p.k-4) ++ pair p.low (p.k-4+2) ++ pair p.low (p.k-4+3) ++ pair p.low (p.k-4+4) ++
    pair p.z (p.k-4) ++ pair p.z (p.k-4+2)

theorem copy_end (v : Valid4 p s) (h : CopyInv4 p s t (p.k/4-1) u) :
    ∃ u', Walk .mulCopyEnd u .mulDone u' (copyEndTrace p) ∧ Copied p s t u' := by
  obtain ⟨T, Z, H, _, out, _⟩ := h.kept
  have four := v.four
  have small := v.small
  obtain ⟨e, he⟩ : ∃ e, 4*(p.k/4-1) = e := ⟨_, rfl⟩
  obtain ⟨d0, d1, d2, d3⟩ := h.d
  obtain ⟨t0, t1, t2, t3⟩ := h.acc
  have dst := h.dst
  have clear := h.clear
  simp only [he, high, Nat.add_zero] at d0 d1 d2 d3 t0 t1 t2 t3 dst clear
  rw [he] at out
  have ek : e+4 = p.k := by omega
  have eq : p.k-4 = e := by omega
  have b := h.base
  have acc := b.access v
  have H1 := ((((H.four v (i := e) (by omega) 0 0 0 0).put v (i := e+3) (by omega) 0).put v (i := e+4)
    (by omega) 0).put v (i := e+4) (by omega) 0).put v (i := e+5) (by omega) 0
  have H2 := H1.fourZ v (i := e) (by omega)
    (if (!noBorrow t (p.n s) p.k) = true then t e else diff t (p.n s) e)
    (if (!noBorrow t (p.n s) p.k) = true then t (e+1) else diff t (p.n s) (e+1))
    (if (!noBorrow t (p.n s) p.k) = true then t (e+2) else diff t (p.n s) (e+2))
    (if (!noBorrow t (p.n s) p.k) = true then t (e+3) else diff t (p.n s) (e+3))
  have fill := chosen_fill _ rfl out
  rw [ek] at fill
  have run : ∃ u', execBlock I mulCopyEnd u = some (u', copyEndTrace p) ∧ Copied p s t u' := by
    apply ex_of_eq
    · four_run [mulCopyEnd, dst, clear, d0, d1, d2, d3, t0, t1, t2, t3, h.cy, off3]
    · rw [copyEndTrace, eq]; rfl
    · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · four_out [dst]; exact b.v
      · four_out [dst]; exact b.oth
      · four_out [dst]; exact b.fp
      · four_out [dst]; exact b.sp
      · four_out [dst]; exact h.ret
      · four_out [dst]; exact ⟨_, _, H2, fill⟩
  obtain ⟨u', hx, hu⟩ := run
  exact ⟨u', Walk.go (l := .mulCopyEnd) hx rfl, hu⟩

/-- The five words that width four leaves in registers. -/
def five (a b d e top : W) : Digits := upd (put4 (fun _ => 0) 0 a b d e) 4 top

theorem five_val (a b d e top : W) : val (five a b d e top) 5 = quad a b d e + 2^256 * top.toNat := by
  rw [val_succ, five, val_upd le_rfl, upd_same]
  exact congrArg (· + 2^256 * top.toNat) (put4_four (fun _ => 0) 0 a b d e).quad.symm

theorem short_result {a b n t T : Digits} {w : Nat} (ht : val t 5 = w)
    (eq : RedEq a b n (fun _ => 0) T 0 4 w) : Result a b n t 4 4 := by
  refine ⟨val T 4, ?_, ?_⟩
  · rw [val_four, show 2^(64*4) = 2^256 from by norm_num]; exact quad_lt _ _ _ _
  · rw [RedEq, val_zero, high_zero] at eq
    rw [ht, eq]
    ring

def shortTrace (p : Args) : List Leak :=
  [.branch true, .addr (ptr p.low (p.k+16)), .addr (ptr p.low (p.k+5))] ++ limbs p.low 0 ++ limbs p.low 4 ++
    limbs p.z 0

theorem short (v : Valid4 p s) (hk : p.k = 4) (h : RedInv p s true 0 (fun _ => 0) 4 u) :
    ∃ u' t, Walk .mulTestPost u .mulDone u' (shortTrace p) ∧ Copied p s t u' ∧
      Result (p.a s) (p.b s) (p.n s) t p.k p.k := by
  obtain ⟨T, H, sv, _, eq⟩ := h.held
  have rest := h.rest rfl (by decide)
  rw [hk] at rest
  have ex := z4_exit (l := .mulShort) (r := .mulFirstTailHead) (E := 0) (by decide) rest
  have b := h.row.base
  have acc := b.access v
  have al := v.align_low
  have sp := b.sp
  have fp := b.fp
  obtain ⟨n0, n1, n2, n3⟩ := h.n
  have small := h.small
  let top := u.vg.gpr .x0 + bit u.vg.c
  let t := five (u.vg.gpr .x19) (u.vg.gpr .x20) (u.vg.gpr .x21) (u.vg.gpr .x22) top
  have t0 : u.vg.gpr .x19 = t 0 := rfl
  have t1 : u.vg.gpr .x20 = t 1 := rfl
  have t2 : u.vg.gpr .x21 = t 2 := rfl
  have t3 : u.vg.gpr .x22 = t 3 := rfl
  have t4 : u.vg.gpr .x0 + bit u.vg.c = t 4 := rfl
  have ht : val t 5 = win u.vg := by
    rw [win_top _ (by omega)]; exact five_val _ _ _ _ _
  clear_value t
  have z : u.vg.mem.read (ptr p.low (p.k+16)) 8 = ptr p.z 0 :=
    (H.saved sv (i := 12) (by decide)).trans (ptr_zero _).symm
  have r30 : u.vg.mem.read (ptr p.low (p.k+5)) 8 = s.vg.gpr .x30 := H.saved sv (i := 1) (by decide)
  have s0 : adcV (t 0) (~~~p.n s 0) true = diff t (p.n s) 0 ∧
    carry (t 0) (~~~p.n s 0) true = !(borrow t (p.n s) 1) := sbc t (p.n s) 0
  have s1 := sbc_at t (p.n s) (j := 1) (j' := 2) rfl
  have s2 := sbc_at t (p.n s) (j := 2) (j' := 3) rfl
  have s3 := sbc_at t (p.n s) (j := 3) (j' := 4) rfl
  have fin : carry (t 4) (~~~0#64) (!(borrow t (p.n s) 4)) = noBorrow t (p.n s) 4 := rfl
  have H0 : Kept p s u.vg.mem T (out0 p s) := ⟨H, sv⟩
  have H1 := (H0.four v (i := 0) (by omega) 0 0 0 0).four v (i := 4) (by omega) 0 0 0 0
  have H2 := H1.fourZ v (i := 0) (by omega)
    (if (!noBorrow t (p.n s) 4) = true then t 0 else diff t (p.n s) 0)
    (if (!noBorrow t (p.n s) 4) = true then t 1 else diff t (p.n s) 1)
    (if (!noBorrow t (p.n s) 4) = true then t 2 else diff t (p.n s) 2)
    (if (!noBorrow t (p.n s) 4) = true then t 3 else diff t (p.n s) 3)
  have fill := chosen_fill (Z := out0 p s) (i := 0) (t := t) (n := p.n s) (k := 4) _ rfl
    (fun j hj => absurd hj (by omega))
  simp only [Nat.zero_add, Nat.reduceAdd] at H2 fill
  have run : ∃ u', execBlock I mulShort u = some (u', (shortTrace p).tail) ∧ Copied p s t u' := by
    apply ex_of_eq
    · four_run [mulShort, t0, t1, t2, t3, t4, n0, n1, n2, n3, sp, fp, al, z, r30, s0.1, s0.2, s1.1, s1.2,
        s2.1, s2.2, s3.1, s3.2, fin]
    · rfl
    · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · four_out [z]; exact b.v
      · four_out [z]; exact b.oth
      · four_out [fp]
      · four_out [sp]
      · four_out [r30]
      · four_out [z]
        refine ⟨_, _, H2, ?_⟩
        rw [hk]; exact fill
  obtain ⟨u', hx, hu⟩ := run
  refine ⟨u', t, Walk.trans (Walk.one (l := .mulTestPost) (t := []) rfl ex) (Walk.go (l := .mulShort) hx rfl),
    hu, ?_⟩
  rw [hk]
  exact short_result ht eq

def restore4Trace (p : Args) : List Leak :=
  limbs p.low (p.k+6) ++ limbs p.low (p.k+10) ++ pair p.low (p.k+14) ++ [.addr (ptr p.low (p.k+4))]

theorem restore4 (v : Valid4 p s) (h : Copied p s t u) :
    ∃ u', Run (some .mulDone) u (restore4Trace p) u' ∧ Returned p s u' ∧
      (∀ x, ¬p.region4.Contains x 1 → ¬p.dst.Contains x 1 → u'.vg.mem x = s.vg.mem x) ∧
      Prefix u'.vg.mem p.z (chosen t (p.n s) p.k) p.k := by
  obtain ⟨T, Z, H, out⟩ := h.kept
  have b := h.base
  have acc := b.access v
  have fp := b.fp
  have al := v.align_fp
  have rd (i : Nat) (hi : i < 14) := H.held.saved H.saved hi
  have r0 : u.vg.mem.read (ptr p.low (p.k+4)) 8 = s.x29 := rd 0 (by decide)
  have r2 : u.vg.mem.read (ptr p.low (p.k+6)) 8 = s.vg.gpr .x19 := rd 2 (by decide)
  have r3 : u.vg.mem.read (ptr p.low (p.k+7)) 8 = s.vg.gpr .x20 := rd 3 (by decide)
  have r4 : u.vg.mem.read (ptr p.low (p.k+8)) 8 = s.vg.gpr .x21 := rd 4 (by decide)
  have r5 : u.vg.mem.read (ptr p.low (p.k+9)) 8 = s.vg.gpr .x22 := rd 5 (by decide)
  have r6 : u.vg.mem.read (ptr p.low (p.k+10)) 8 = s.vg.gpr .x23 := rd 6 (by decide)
  have r7 : u.vg.mem.read (ptr p.low (p.k+11)) 8 = s.vg.gpr .x24 := rd 7 (by decide)
  have r8 : u.vg.mem.read (ptr p.low (p.k+12)) 8 = s.vg.gpr .x25 := rd 8 (by decide)
  have r9 : u.vg.mem.read (ptr p.low (p.k+13)) 8 = s.vg.gpr .x26 := rd 9 (by decide)
  have r10 : u.vg.mem.read (ptr p.low (p.k+14)) 8 = s.vg.gpr .x27 := rd 10 (by decide)
  have r11 : u.vg.mem.read (ptr p.low (p.k+15)) 8 = s.vg.gpr .x28 := rd 11 (by decide)
  have up : ptr p.low (p.k+4) + 128#64 = p.sp := (ptr_bytes p.low (p.k+4) 16).trans (sp_eq p)
  have run : ∃ u', execBlock I mulDone u = some (u', restore4Trace p) ∧ Returned p s u' ∧
      u'.vg.mem = u.vg.mem := by
    apply ex_of_eq
    · four_run [mulDone, fp, al, r0, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, up,
        show (8 : Fin 16).val = 8 from rfl]
    · rfl
    · refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · four_out [r8]
      · four_out [r9]
      · four_out [r10]
      · four_out [r11]
      · four_out [r0]; exact h.ret
      · four_out [r0]; exact b.v
      · four_out [r0]; exact b.oth
      · four_out [up]
      · four_out [r0]
      · four_out [r2]
      · four_out [r3]
      · four_out [r4]
      · four_out [r5]
      · four_out [r6]
      · four_out [r7]
      · four_out [r0]; rfl
      · four_out [r0]
  obtain ⟨u', hx, ret, mem⟩ := run
  refine ⟨u', ?_, ret, ?_, ?_⟩
  · have r := Run.step (l := .mulDone) (b := []) (rest := []) hx rfl .stop
    rwa [List.append_nil, List.append_nil] at r
  · rw [mem]; exact H.held.ext
  · rw [mem]; exact fun j hj => (H.held.dst j hj).trans (out j hj)

/-- From the last row to the return. -/
def finishTrace (p : Args) : List Leak :=
  traces (sub4Trace p) 0 (p.k/4-1) ++ (copyHeadTrace p ++ (traces (copy4Trace p) 0 (p.k/4-1) ++ copyEndTrace p))

theorem finish4 (v : Valid4 p s) (hk : 8 ≤ p.k) (h : Between p s p.k t u) :
    ∃ u', Walk .mulPost u .mulDone u' (finishTrace p) ∧ Copied p s t u' := by
  obtain ⟨a, ha, ia⟩ := post_step v h
  obtain ⟨b, hb, ib⟩ := walk_loop .mulSub .mulCopyHead (SubInv4 p s t) (sub4Trace p) (p.k/4-1)
    (fun _ _ hc h => sub4_step v hc h) 0 (Nat.zero_le _) ia
  rw [atLoop, ite_eq_left (by omega)] at hb
  obtain ⟨d, hd, id⟩ := copy_head v hk ib
  obtain ⟨e, he, ie⟩ := walk_loop .mulCopy .mulCopyEnd (CopyInv4 p s t) (copy4Trace p) (p.k/4-1)
    (fun _ _ hc h => copy4_step v hc h) 0 (Nat.zero_le _) id
  rw [atLoop, ite_eq_left (by omega)] at he
  obtain ⟨f, hf, if'⟩ := copy_end v ie
  exact ⟨f, Walk.trans ha (Walk.trans hb (Walk.trans hd (Walk.trans he hf))), if'⟩

end rind.aarch64.bn
