module
public import Rind.Aarch64.BnMontRun
@[expose] public section

/-! The two inner loops. The first reads no accumulator. Later iterations
fetch t[j+1] before overwriting t[j], and leave the last ADC pending. -/

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
open rind.word64 (mac acc)
namespace rind.aarch64.bn
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {p : Args} {s u : S} {i j : Nat} {t : Digits}

structure Outer (p : Args) (s : S) (i : Nat) (t : Digits) (u : S) : Prop where
  live : Live p s u
  z : u.vg.gpr .x0 = p.z
  x : u.vg.gpr .x1 = p.x
  y : u.vg.gpr .x2 = ptr p.y i
  m : u.vg.gpr .x3 = p.m
  w : u.vg.gpr .x4 = p.w s
  width : u.vg.gpr .x5 = bytes p.k
  top : u.vg.gpr .x19 = t p.k
  count : u.vg.gpr .x20 = bytes (p.k-i)
  tmp : Prefix u.vg.mem p.tp t p.k

structure Pipe (p : Args) (s : S) (i : Nat) (r : Pass) (j : Nat) (u : S) : Prop where
  live : Live p s u
  z : u.vg.gpr .x0 = p.z
  x : u.vg.gpr .x1 = ptr p.x (j+2)
  y : u.vg.gpr .x2 = ptr p.y (i+1)
  m : u.vg.gpr .x3 = ptr p.m (j+2)
  w : u.vg.gpr .x4 = p.w s
  width : u.vg.gpr .x5 = bytes p.k
  b : u.vg.gpr .x9 = r.b
  q : u.vg.gpr .x15 = r.q
  al : u.vg.gpr .x10 = r.a (j+1) * r.b
  ah : u.vg.gpr .x11 = mulHi (r.a (j+1)) r.b
  nl : u.vg.gpr .x16 = r.n (j+1) * r.q
  nh : u.vg.gpr .x17 = mulHi (r.n (j+1)) r.q
  ac : u.vg.gpr .x7 = (r.c j).1
  nc : (if i = 0 then u.vg.gpr .x13 else u.vg.gpr .x13 + bit u.vg.c) = (r.c j).2
  addr : u.vg.gpr .x22 = ptr p.tp (if i = 0 then j else j+1)
  count : u.vg.gpr .x21 = bytes (p.k-2-j)
  out : Prefix u.vg.mem p.tp (r.out p.k) j
  prev : i ≠ 0 → u.vg.gpr .x19 = r.t p.k ∧ u.vg.gpr .x20 = bytes (p.k-(i+1)) ∧
    Suffix u.vg.mem p.tp r.t j p.k

def rowTrace (p : Args) (i j : Nat) : List Leak :=
  [.addr (ptr p.x (j+2))] ++ (if i = 0 then [] else [.addr (ptr p.tp (j+1))]) ++
    [.addr (ptr p.m (j+2)), .addr (ptr p.tp j), .branch (decide (j+1 < p.k-2))]

theorem decCount {k j : Nat} (hj : j < k) : bytes (k-j) - 8 = bytes (k-(j+1)) := by
  rw [show k-j = k-(j+1)+1 by omega, bytes_dec]

theorem Live.input {a : Addr} (h : Live p s u) (v : Valid p s)
    (sep : p.input a (8*p.k)) (hj : j < p.k) :
    u.vg.mem.read (ptr a j) 8 = words s.vg.mem a j :=
  h.mem.read v sep (slot _ hj)

theorem first_f (r : Pass) (j : Nat) (hz : r.t (j+1) = 0) (c : C) :
    r.f j c = step0 (r.a (j+1)) (r.n (j+1)) r.b r.q c := by
  simp only [Pass.f, step, hz, acc_zero, step0]

theorem first_step (v : Valid p s) (hj : j < p.k-2)
    (h : Pipe p s 0 (p.pass s 0 (fun _ => 0)) j u) :
    ∃ u', Walk .first u (atLoop .first .firstEnd (j+1) (p.k-2)) u' (rowTrace p 0 j) ∧
      Pipe p s 0 (p.pass s 0 (fun _ => 0)) (j+1) u' := by
  let r := p.pass s 0 (fun _ => 0)
  change Pipe p s 0 r j u at h
  have hb := v.big
  have rx := rd_slot v.rx (show j+2 < p.k by omega)
  have rn := rd_slot v.rm (show j+2 < p.k by omega)
  have wt := rd_slot v.wt (show j < p.k by omega)
  rw [← h.live.rd, ← h.live.wr] at rx rn
  rw [← h.live.wr] at wt
  have ax : u.vg.mem.read (ptr p.x (j+2)) 8 = r.a (j+2) := h.live.input v v.sx (by omega)
  have nn : u.vg.mem.read (ptr p.m (j+2)) 8 = r.n (j+2) := h.live.input v v.sm (by omega)
  have nc : u.vg.gpr .x13 = (r.c j).2 := h.nc
  have atp : u.vg.gpr .x22 = ptr p.tp j := h.addr
  have mem := h.live.mem.put (.inl (slot p.tp (show j < p.k by omega))) (r.out p.k j)
  have fs := first_f r j rfl
  have prefix' := h.out.push (by omega)
  rw [r.store j p.k (by omega)] at mem prefix'
  have hr : ∃ u', execBlock I first u = some (u', [.addr (ptr p.x (j+2)), .addr (ptr p.m (j+2)), .addr (ptr p.tp j)]) ∧
      Pipe p s 0 r (j+1) u' := by
    apply ex_of_eq
    · mont_run [first, h.x, h.m, atp, ax, nn, h.ac, nc, h.al, h.ah, h.nl, h.nh, h.b, h.q]
    · rfl
    · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩
      all_goals mont_out [h.x, h.m, atp, h.live.fp, h.live.sp, h.z, h.y, h.w, h.width, h.b, h.q, h.count,
        h.ac, nc, h.al, h.ah, h.nl, h.nh, ptr_add, decCount hj, Pass.next, fs, step0, mac_arm, acc_arm]
      · exact h.live.regs
      · simpa only [fs, step0, mac_arm, acc_arm] using mem
      all_goals first
        | exact ptr_add _ _
        | exact decCount hj
        | simpa only [fs, step0, mac_arm, acc_arm] using prefix'
  obtain ⟨u', hx, hu⟩ := hr
  exact ⟨u', Walk.one (l := .first) hx (nz_exit (l := .first) (r := .firstEnd) (by omega : p.k-2 < 2^58)
    (by omega : j+1 ≤ p.k-2) hu.count), hu⟩

theorem inner_step (v : Valid p s) (hi : i ≠ 0) (hj : j < p.k-2)
    (h : Pipe p s i (p.pass s i t) j u) :
    ∃ u', Walk .inner u (atLoop .inner .innerEnd (j+1) (p.k-2)) u' (rowTrace p i j) ∧
      Pipe p s i (p.pass s i t) (j+1) u' := by
  let r := p.pass s i t
  change Pipe p s i r j u at h
  have hb := v.big
  have rx := rd_slot v.rx (show j+2 < p.k by omega)
  have rn := rd_slot v.rm (show j+2 < p.k by omega)
  have wt := rd_slot v.wt (show j < p.k by omega)
  have rt := readable (rd_slot v.wt (show j+1 < p.k by omega)) s.vg.rd
  rw [← h.live.rd, ← h.live.wr] at rx rn rt
  rw [← h.live.wr] at wt
  have ax : u.vg.mem.read (ptr p.x (j+2)) 8 = r.a (j+2) := h.live.input v v.sx (by omega)
  have nn : u.vg.mem.read (ptr p.m (j+2)) 8 = r.n (j+2) := h.live.input v v.sm (by omega)
  obtain ⟨top, cnt, old⟩ := h.prev hi
  have tt : u.vg.mem.read (ptr p.tp (j+1)) 8 = r.t (j+1) := old _ (by omega) (by omega)
  have nc := h.nc
  have atp := h.addr
  rw [ite_eq_right hi] at nc atp
  unfold bit at nc
  have back : ptr p.tp (j+1) + BitVec.ofNat 64 (8 : Fin 256).val - BitVec.ofNat 64 (16 : Fin 257).val =
      ptr p.tp j := ptr_back _ _
  have mem := h.live.mem.put (.inl (slot p.tp (show j < p.k by omega))) (r.out p.k j)
  have prefix' := h.out.push (by omega)
  have suffix' := old.push hb (by omega) (r.out p.k j)
  rw [r.store j p.k (by omega)] at mem prefix' suffix'
  have hr : ∃ u', execBlock I inner u = some (u', [.addr (ptr p.x (j+2)), .addr (ptr p.tp (j+1)),
      .addr (ptr p.m (j+2)), .addr (ptr p.tp j)]) ∧ Pipe p s i r (j+1) u' := by
    apply ex_of_eq
    · mont_run [Rind.AArch64.BnMulMont.inner, h.x, h.m, atp, ax, nn, tt, h.ac, nc, h.al, h.ah, h.nl, h.nh, h.b, h.q, back]
    · rfl
    · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        fun _ => ⟨?_, ?_, ?_⟩⟩
      all_goals mont_out [h.x, h.m, atp, h.live.fp, h.live.sp, h.z, h.y, h.w, h.width, h.b, h.q, h.count,
        h.ac, nc, h.al, h.ah, h.nl, h.nh, hi, back, Pass.next, Pass.f, step, mac_arm, acc_arm, top, cnt]
      · exact h.live.regs
      all_goals first
        | exact ptr_add _ _
        | exact decCount hj
        | simpa only [Pass.f, step, mac_arm, acc_arm] using mem
        | simpa only [Pass.f, step, mac_arm, acc_arm] using prefix'
        | simpa only [Pass.f, step, mac_arm, acc_arm] using suffix'
  obtain ⟨u', hx, hu⟩ := hr
  refine ⟨u', ?_, hu⟩
  simp only [rowTrace, hi, ↓reduceIte, List.cons_append, List.nil_append]
  exact
    Walk.one (l := .inner) hx (nz_exit (l := .inner) (r := .innerEnd) (by omega : p.k-2 < 2^58)
      (by omega : j+1 ≤ p.k-2) hu.count)

end rind.aarch64.bn
