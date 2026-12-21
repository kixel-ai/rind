module
public import Rind.X86_64.MontNohwLoop
public import Rind.X86_64.Mul4xOuter
@[expose] public section

/-! Each scalar pass has the same word recurrence as the four-way
multiplier. The scalar code also keeps the output pointer in rdi throughout. -/

open VG VG.X86_64 Rind.X86_64.MontNohw rind.x86_64.asm rind.x86_64.mul4x
namespace rind.x86_64.montNohw

abbrev passRegs : List Reg := [.rax, .rdx, .rbx, .rbp, .r8, .r10, .r11, .r12, .r13, .r14, .r15]

def startTrace (ap bp np n0p : Addr) : List Leak :=
  [.addr n0p, .addr bp, .addr ap, .addr np, .addr (wa ap 1)]

set_option maxHeartbeats 1000000 in
theorem firstPass_ok (s : S) (k : Nat) (ap bp np n0p tp n0' : Addr) (a bw n : Nat → Addr)
    (h2 : 2 ≤ k) (ar : Arrays s k ap bp np n0p tp)
    (hrsi : s.vg.gpr .rsi = ap) (hrdx : s.vg.gpr .rdx = bp) (hrcx : s.vg.gpr .rcx = np)
    (hr8 : s.vg.gpr .r8 = n0p) (hrsp : s.vg.gpr .rsp = tp) (hr9 : s.vg.gpr .r9 = BitVec.ofNat 64 k)
    (hA : ∀ i < k, s.vg.mem.readW (wa ap i) 64 = a i) (hN : ∀ i < k, s.vg.mem.readW (wa np i) 64 = n i)
    (hB : ∀ i < k, s.vg.mem.readW (wa bp i) 64 = bw i) (hinv : s.vg.mem.readW n0p 64 = n0')
    (hn0 : ((n 0).toNat * n0'.toNat + 1) % 2 ^ 64 = 0) (hn : 0 < val n k) :
    ∃ u v, Exec I (.block start) s (startTrace ap bp np n0p) u ∧
      Exec I (chain true) u (chainTrace true ap np tp 0 (k - 2)) v ∧
      v.vg.gpr .r12 = bp ∧ v.vg.gpr .r8 = n0' ∧ Agree s.vg.mem v.vg.mem tp (k + 1) ∧
      Frame s v passRegs ∧ OuterInv v v k tp a bw n 1 := by
  obtain ⟨u, hu, ax, r11, r13, r15, r14, bx, bp', r12, r8, um, uf⟩ :=
    start_ok s k ap bp np n0p tp (bw 0) n0' a n h2 ar hrsi hrdx hrcx hr8
      (by simpa only [wa_zero] using hA 0 (by omega)) (hA 1 (by omega))
      (by simpa only [wa_zero] using hN 0 (by omega)) (by simpa only [wa_zero] using hB 0 (by omega)) hinv
  let q := n0' * mulLo (a 0) (bw 0)
  let c := (mulHi (a 0) (bw 0), (mac (n 0) q (mulLo (a 0) (bw 0))).2)
  obtain ⟨v, hv, vx, vi, vw, va, vf, -⟩ :=
    chain_ok true u k 0 ap bp np n0p tp (bw 0) q a n (fun _ => 0) c (by omega) (ar.frame uf)
      ((uf.gpr .rsi (by decide)).trans hrsi) ((uf.gpr .rcx (by decide)).trans hrcx)
      ((uf.gpr .rsp (by decide)).trans hrsp) bx bp' ((uf.gpr .r9 (by decide)).trans hr9) r14
      (um ▸ hA) (um ▸ hN) (by simp) (k - 2) 0 u (by omega)
      ⟨Frame.refl _ _, r15, r11, r13, ax, by simp, Agree.refl _ _ _, by simp⟩
  let t := passOut0 (f0 a n (bw 0) q) c k
  refine ⟨u, v, Exec.block hu, hv, (vf.gpr .r12 (by decide)).trans r12, (vf.gpr .r8 (by decide)).trans r8,
    by rw [um] at va; exact va, uf.trans (vf.mono (by decide)), Frame.refl _ _, vx, vi, Agree.refl _ _ _,
    t, vw, ?_⟩
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  have hP := pass0_nat a n (bw 0) q K (mac_q (n 0) n0' _ hn0)
  obtain ⟨h1, h2⟩ := mont_step (val a (K + 1)) (val n (K + 1)) 0 (val t (K + 2)) 0 0
    (bw 0).toNat q.toNat 0 (bw 0).isLt q.isLt (by simpa [t, c, f0] using hP) (by omega) (by simp)
  exact ⟨h1, q.toNat, by simpa [val, gsum] using h2⟩

def passTrace (ap bp np tp : Addr) (k i : Nat) : List Leak :=
  [.addr (wa bp i), .addr tp, .addr np, .addr (wa ap 1), .addr (wa tp 1)] ++ chainTrace false ap np tp 0 (k - 2)

set_option maxHeartbeats 1500000 in
theorem outer_ok (s₁ : S) (k : Nat) (ap bp np n0p tp n0' : Addr) (a bw n : Nat → Addr)
    (h2 : 2 ≤ k) (ar : Arrays s₁ k ap bp np n0p tp)
    (hrsi : s₁.vg.gpr .rsi = ap) (hrcx : s₁.vg.gpr .rcx = np) (hrsp : s₁.vg.gpr .rsp = tp)
    (hr12 : s₁.vg.gpr .r12 = bp) (hr8 : s₁.vg.gpr .r8 = n0') (hr9 : s₁.vg.gpr .r9 = BitVec.ofNat 64 k)
    (hA : ∀ i < k, s₁.vg.mem.readW (wa ap i) 64 = a i) (hN : ∀ i < k, s₁.vg.mem.readW (wa np i) 64 = n i)
    (hB : ∀ i < k, s₁.vg.mem.readW (wa bp i) 64 = bw i)
    (hn0 : ((n 0).toNat * n0'.toNat + 1) % 2 ^ 64 = 0) (hI : OuterInv s₁ s₁ k tp a bw n 1) :
    ∃ s', Exec I (.loop outer (Rind.X86_64.Cond.vg .b)) s₁ (loopTrace (passTrace ap bp np tp k) 1 1 (k - 2)) s' ∧
      OuterInv s₁ s' k tp a bw n k ∧ s'.vg.gpr .rdi = s₁.vg.gpr .rdi := by
  let inv := fun i s => OuterInv s₁ s k tp a bw n i ∧ s.vg.gpr .rdi = s₁.vg.gpr .rdi
  have step : ∀ i s, inv i s → i < k → ∃ v, Exec I outer s (passTrace ap bp np tp k i) v ∧
      I.eval (Rind.X86_64.Cond.vg .b) v = some (decide (i + 1 < k)) ∧ inv (i + 1) v := by
    rintro i s ⟨⟨F, x, idx, ag, t, hT, hV, Q, hQ⟩, di⟩ hi
    have g := F.gpr
    have A : ∀ l < k, s.vg.mem.readW (wa ap l) 64 = a l := fun l hl =>
      (ag.arr (by omega) ar.htp ar.hap ar.sepA hl).trans (hA l hl)
    have N : ∀ l < k, s.vg.mem.readW (wa np l) 64 = n l := fun l hl =>
      (ag.arr (by omega) ar.htp ar.hnp ar.sepN hl).trans (hN l hl)
    obtain ⟨u, hu, ax, r11, r13, r15, bx, bp', r10, um, uf⟩ :=
      outerStart_ok s k i ap bp np n0p tp (bw i) n0' a n t h2 hi (ar.frame F)
        ((g .rsi (by decide)).trans hrsi) ((g .r12 (by decide)).trans hr12) ((g .rcx (by decide)).trans hrcx)
        ((g .r8 (by decide)).trans hr8) ((g .rsp (by decide)).trans hrsp) x idx (A 1 (by omega))
        (by simpa only [wa_zero] using N 0 (by omega)) ((ag.arr (by omega) ar.htp ar.hbp ar.sepB hi).trans (hB i hi))
        (by simpa only [wa_zero] using hT 0 (by omega)) (hT 1 (by omega))
    let A0 := mac (a 0) (bw i) (t 0)
    let q := n0' * A0.1
    let c := (A0.2, (mac (n 0) q A0.1).2)
    have U := F.trans (uf.mono (by decide))
    obtain ⟨v, hv, vx, vi, vw, va, vf, cf⟩ :=
      chain_ok false u k i ap bp np n0p tp (bw i) q a n t c hi (ar.frame U)
        ((U.gpr .rsi (by decide)).trans hrsi) ((U.gpr .rcx (by decide)).trans hrcx)
        ((U.gpr .rsp (by decide)).trans hrsp) bx bp' ((U.gpr .r9 (by decide)).trans hr9)
        ((uf.gpr .r14 (by decide)).trans idx) (um ▸ A) (um ▸ N) (fun _ => um ▸ hT)
        (k - 2) 0 u (by omega) ⟨Frame.refl _ _, r15, r11, r13, ax, fun _ => r10, Agree.refl _ _ _, by simp⟩
    rw [um] at va
    let t' := passOut (f1 a n t (bw i) q) c k (t k)
    refine ⟨v, Exec.seq (Exec.block hu) hv, cf rfl, ⟨U.trans (vf.mono (by decide)), vx, vi,
      ag.trans va le_rfl, t', vw, ?_⟩, (vf.gpr .rdi (by decide)).trans ((uf.gpr .rdi (by decide)).trans di)⟩
    obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
    have hP := pass_nat a n t (bw i) q K (mac_q (n 0) n0' A0.1 hn0)
    obtain ⟨h1, h2⟩ := mont_step (val a (K + 1)) (val n (K + 1)) (val t (K + 2)) (val t' (K + 2)) (val bw i) Q
      (bw i).toNat q.toNat i (bw i).isLt q.isLt hP hV hQ
    exact ⟨h1, Q + 2 ^ (64 * i) * q.toNat, by rw [h2]; rfl⟩
  obtain ⟨v, hv, post⟩ := loop_ok inv (fun i => i < k) (fun i => decide (i + 1 < k)) (passTrace ap bp np tp k) 1
    step (k - 2) 1 s₁ ⟨hI, rfl⟩ (fun i hi => by omega) (fun i hi => by simp; omega) (by simp; omega)
  rw [show 1 + 1 * (k - 2 + 1) = k by omega] at post
  exact ⟨v, hv, post⟩

end rind.x86_64.montNohw
