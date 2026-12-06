module
public import Rind.X86_64.Powerx5Tail
public import Rind.X86_64.Sqrx8xInternal
public import Rind.X86_64.Postx4xProof
@[expose] public section

/-! # One of bn_powerx5's squares

`square_ok`: a call of `bn_sqrx8x_internal` and one of `bn_postx4x_internal` leave `rp` the Montgomery square
of the `k` words at `ap`, below `2^(64k)`, and the state as the next square or the multiplication takes it
(`SqInv`): the frame's slots, the scratch words after the product zero, `rp`, `np`, `-8k`, and the table in XMM
registers, and memory outside the frame's first `16k + 328` bytes and `rp` as it was. -/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.mul4x rind.x86_64.mulx4x rind.x86_64.sqrx8xmont

set_option linter.unusedSimpArgs false

namespace rind.x86_64.powerx5

theorem others_syms {g g' : VG.X86_64.State} (h : others g' = others g) : g'.syms = g.syms :=
  congrArg (fun x => x.2.2.2.2.2.2.2) h

/-- What every square takes, fixed across them: the width; the frame at `wsp`, 64-byte aligned, `16k + 368` bytes
or more below the stack pointer `sp0`, which is below `2^63`; `np`'s and `rp`'s `k` words, apart from the frame's
first `16k + 328` bytes from `wsp - 8` and from each other; and `n0 = -n⁻¹ mod 2^64`. -/
structure Ctx (g0 : S) (k : Nat) (wsp sp0 np rp : Addr) (n : Nat → BitVec 64) (n0' : BitVec 64)
    (rest : List Region) : Prop where
  k8 : 8 ≤ k
  k0 : k % 8 = 0
  k29 : k < 2 ^ 29
  w1 : wsp.toNat + 16 * k + 368 ≤ sp0.toNat
  sp : sp0.toNat + 8 ≤ 2 ^ 63
  al : wsp.toNat % 64 = 0
  lo : g0.lo.toNat + 8 ≤ wsp.toNat
  hnp : np.toNat + 8 * k ≤ 2 ^ 64
  oN : np.toNat + 8 * k ≤ wsp.toNat - 8 ∨ wsp.toNat + 16 * k + 320 ≤ np.toNat
  rN : ⟨np, 8 * k⟩ ∈ g0.vg.rd
  hrp : rp.toNat + 8 * k ≤ 2 ^ 64
  oP : rp.toNat + 8 * k ≤ wsp.toNat - 8 ∨ wsp.toNat + 16 * k + 320 ≤ rp.toNat
  rP : ⟨rp, 8 * k⟩ ∈ rest
  sepPN : rp.toNat + 8 * k ≤ np.toNat ∨ np.toNat + 8 * k ≤ rp.toNat
  n0 : ((n 0).toNat * n0'.toNat + 1) % 2 ^ 64 = 0

/-- The state before a square of the `k` words at `ap`, and after one: the stack pointer at the frame; `ap` in
`rsi`, `8k` in `r9`, and `-8k` in `r10`; zero in `xmm0`, and `rp`, `np`, `-8k`, and the table `tp` in the low words
of `xmm1` to `xmm4`; `n0` and the old stack pointer in the frame's slots 4 and 5; its words `2k + 6` and `2k + 7`
zero; `n`'s words; memory outside the frame's first bytes and `rp` as at `g0`; and the regions, the static's
addresses, and `mxcsr` as at `g0`. -/
structure SqInv (g0 s : S) (k : Nat) (wsp sp0 np rp tp : Addr) (n : Nat → BitVec 64) (n0' : BitVec 64)
    (rest : List Region) (ap : Addr) : Prop where
  rsp : s.vg.gpr .rsp = wsp
  wr : s.vg.wr = ⟨wsp, sp0.toNat + 8 - wsp.toNat⟩ :: rest
  rsi : s.vg.gpr .rsi = ap
  r9 : s.vg.gpr .r9 = BitVec.ofNat 64 (8 * k)
  r10 : s.vg.gpr .r10 = BitVec.ofNat 64 (2 ^ 64 - 8 * k)
  x0 : s.vg.xmm .xmm0 = 0
  x1 : sqrx8x.xlo s .xmm1 = rp
  x2 : sqrx8x.xlo s .xmm2 = np
  x3 : sqrx8x.xlo s .xmm3 = BitVec.ofNat 64 (2 ^ 64 - 8 * k)
  x4 : sqrx8x.xlo s .xmm4 = tp
  s4 : s.vg.mem.readW (wa wsp 4) 64 = n0'
  s5 : s.vg.mem.readW (wa wsp 5) 64 = sp0
  t2k : s.vg.mem.readW (wa wsp (2 * k + 6)) 64 = 0
  t2k1 : s.vg.mem.readW (wa wsp (2 * k + 7)) 64 = 0
  hN : ∀ i < k, s.vg.mem.readW (wa np i) 64 = n i
  keep : ∀ y, 16 * k + 328 ≤ (y - (wsp - 8)).toNat → 8 * k ≤ (y - rp).toNat → s.vg.mem y = g0.vg.mem y
  rd : s.vg.rd = g0.vg.rd
  mx : s.vg.mxcsr = g0.vg.mxcsr
  syms : s.vg.syms = g0.vg.syms
  lo : s.lo = g0.lo

/-- A square's trace: `bn_sqrx8x_internal`'s call, run, and return, then `bn_postx4x_internal`'s. -/
def sqTrace (k : Nat) (ap np rp wsp : Addr) : List Leak :=
  ([.addr (wsp - 8)] ++ sqrx8x.internalTrace k ap np (wsp - 8) ++ [.addr (wsp - 8)]) ++
    ([.addr (wsp - 8)] ++ postx4x.trace k np (wa (wsp - 8) (k + 7)) rp ++ [.addr (wsp - 8)])

/-! ## Bytes -/

theorem writeW_byte (M : Mem) (a y : Addr) (v : BitVec 64) (h : 8 ≤ (y - a).toNat) : M.writeW a v y = M y := by
  simp only [Mem.writeW]; exact write_other _ _ _ _ _ h

/-- `bn_sqrx8x_internal`'s `Keeps`, by distance from its frame. -/
theorem sqKeeps {M M' : Mem} {fp : Addr} {k : Nat} (hK : sqrx8x.Keeps M M' fp k) (hfp : fp.toNat + 16 * k + 72 ≤ 2 ^ 64)
    (y : Addr) (h : (y - fp).toNat < 8 ∨ (40 ≤ (y - fp).toNat ∧ (y - fp).toNat < 56) ∨ 16 * k + 72 ≤ (y - fp).toNat) :
    M' y = M y := by
  apply hK
  · simp only [wa, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat] at h ⊢; omega
  · simp only [wa, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat] at h ⊢; omega

/-- A byte of `L` words at `p`, apart from `W` bytes at `fp`, is `W` or more past `fp`. -/
theorem far_byte {p fp : Addr} {L i c W : Nat} (hc : c < 8) (hi : i < L) (hp : p.toNat + 8 * L ≤ 2 ^ 64)
    (hfp : fp.toNat + W ≤ 2 ^ 63) (h : p.toNat + 8 * L ≤ fp.toNat ∨ fp.toNat + W ≤ p.toNat) :
    W ≤ (wa p i + BitVec.ofNat 64 c - fp).toNat := by
  have := fp.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_add, wa_toNat hp hi, BitVec.toNat_ofNat]
  rcases h with h | h <;> omega

/-- A byte apart from `rp`'s `k` words. -/
theorem off_rp {y rp : Addr} {k : Nat} (hrp : rp.toNat + 8 * k ≤ 2 ^ 64)
    (h : rp.toNat + 8 * k ≤ y.toNat ∨ y.toNat < rp.toNat) : 8 * k ≤ (y - rp).toNat := by
  have := y.isLt
  rw [BitVec.toNat_sub]; rcases h with h | h <;> omega

theorem wa_wa (p : Addr) (i j : Nat) : wa (wa p i) j = wa p (i + j) := by simp only [wa]; bv_omega

theorem byte_toNat {p : Addr} {j c : Nat} (hc : c < 8) (h : p.toNat + 8 * j + 8 ≤ 2 ^ 64) :
    (wa p j + BitVec.ofNat 64 c).toNat = p.toNat + 8 * j + c := by
  simp only [wa, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega

theorem byte_dist {p : Addr} {j c : Nat} (hc : c < 8) (h : p.toNat + 8 * j + 8 ≤ 2 ^ 64) :
    (wa p j + BitVec.ofNat 64 c - p).toNat = 8 * j + c := by
  rw [BitVec.toNat_sub, byte_toNat hc h]; omega

theorem n_ne (n0 n0' : BitVec 64) (h : (n0.toNat * n0'.toNat + 1) % 2 ^ 64 = 0) : n0 ≠ 0 := by
  intro e; rw [e] at h; simp at h

theorem mont_of_post (r N A Q R : Nat) (c : Bool) (h : (r + c.toNat * N) * R = A + Q * N) :
    r * R % N = A % N := by
  have e : (r + c.toNat * N) * R = r * R + (c.toNat * R) * N := by ring
  rw [e] at h
  have := congrArg (· % N) h
  simpa only [Nat.add_mul_mod_self_right] using this

/-! ## The square -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem square_ok (g0 s : S) (k : Nat) (wsp sp0 np rp tp ap : Addr) (n a : Nat → BitVec 64) (n0' : BitVec 64)
    (rest : List Region) (C : Ctx g0 k wsp sp0 np rp n n0' rest) (hI : SqInv g0 s k wsp sp0 np rp tp n n0' rest ap)
    (hap : ap.toNat + 8 * k ≤ 2 ^ 64)
    (oA : ap.toNat + 8 * k ≤ wsp.toNat - 8 ∨ wsp.toNat + 16 * k + 320 ≤ ap.toNat)
    (rA : ⟨ap, 8 * k⟩ ∈ g0.vg.rd ++ rest) (hA : ∀ i < k, s.vg.mem.readW (wa ap i) 64 = a i) :
    ∃ s', Exec I Rind.X86_64.Powerx5.square s (sqTrace k ap np rp wsp) s' ∧
      SqInv g0 s' k wsp sp0 np rp tp n n0' rest rp ∧
      val (words s'.vg.mem rp) k * 2 ^ (64 * k) % val n k = val a k * val a k % val n k := by
  obtain ⟨k8, k0, k29, w1, hsp, al, hlo, hnp, oN, rN, hrp, oP, rP, sepPN, hn0⟩ := C
  have wL := wsp.isLt
  set L := sp0.toNat + 8 - wsp.toNat with hL
  -- The first call.
  obtain ⟨c₁, hc1, c_sp, c_wr, c_mem, c_g, c_xmm, c_rd, c_mx, c_sy, c_lo⟩ :=
    call_ok' s wsp L rest hI.rsp hI.wr (by rw [hI.lo]; exact hlo)
  obtain ⟨fp, hfp⟩ : ∃ fp, wsp - 8 = fp := ⟨_, rfl⟩
  rw [hfp] at c_sp c_wr c_mem
  unfold sqTrace
  rw [hfp]
  have F1 : fp.toNat + 8 = wsp.toNat := by
    rw [← hfp, BitVec.toNat_sub, show (8 : BitVec 64).toNat = 8 from rfl]; omega
  have fp8 : fp + 8 = wsp := by rw [← hfp]; exact BitVec.sub_add_cancel _ _
  have waP : ∀ i, wa fp (i + 1) = wa wsp i := fun i => by rw [← hfp]; exact wa_pred wsp i
  have hfpL : fp.toNat + 8 * (2 * k + 9) ≤ 2 ^ 64 := by omega
  have fpW : fp.toNat + (16 * k + 328) ≤ 2 ^ 63 := by omega
  -- Bytes the call leaves, and the routine's precondition.
  have m1 : ∀ y, 8 ≤ (y - fp).toNat → c₁.vg.mem y = s.vg.mem y := fun y hy => by
    rw [c_mem]; exact writeW_byte _ _ _ _ hy
  have r1 : ∀ x : Addr, (∀ b < 8, 8 ≤ (x + BitVec.ofNat 64 b - fp).toNat) →
      c₁.vg.mem.readW x 64 = s.vg.mem.readW x 64 := fun x h => readW_bytes fun b hb => m1 _ (h b hb)
  have farA : ∀ i < k, ∀ b < 8, 16 * k + 328 ≤ (wa ap i + BitVec.ofNat 64 b - fp).toNat := fun i hi b hb =>
    far_byte hb hi hap fpW (by rcases oA with h | h <;> omega)
  have farN : ∀ i < k, ∀ b < 8, 16 * k + 328 ≤ (wa np i + BitVec.ofNat 64 b - fp).toNat := fun i hi b hb =>
    far_byte hb hi hnp fpW (by rcases oN with h | h <;> omega)
  have farP : ∀ i < k, ∀ b < 8, 16 * k + 328 ≤ (wa rp i + BitVec.ofNat 64 b - fp).toNat := fun i hi b hb =>
    far_byte hb hi hrp fpW (by rcases oP with h | h <;> omega)
  have slotD : ∀ j c, c < 8 → j < 2 * k + 40 → (wa fp j + BitVec.ofNat 64 c - fp).toNat = 8 * j + c :=
    fun j c hc hj => byte_dist hc (by omega)
  have slotP : ∀ j c, c < 8 → j < 2 * k + 40 → 8 * k ≤ (wa fp j + BitVec.ofNat 64 c - rp).toNat :=
    fun j c hc hj => off_rp hrp (by rw [byte_toNat hc (by omega)]; rcases oP with h | h <;> omega)
  have e5 : wa fp 5 = wa wsp 4 := waP 4
  have e6 : wa fp 6 = wa wsp 5 := waP 5
  have e2k : wa fp (2 * k + 7) = wa wsp (2 * k + 6) := waP (2 * k + 6)
  have e2k1 : wa fp (2 * k + 8) = wa wsp (2 * k + 7) := waP (2 * k + 7)
  have rd1 : c₁.vg.rd = g0.vg.rd := c_rd.trans hI.rd
  have rest1 : ∀ r, r ∈ g0.vg.rd ++ rest → r ∈ c₁.vg.rd ++ c₁.vg.wr := fun r hr => by
    rw [rd1, c_wr]
    rcases List.mem_append.mp hr with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  have pre : sqrx8x.InPre c₁ k ap np fp a n n0' := by
    refine ⟨⟨k8, k0, ⟨k29, hap, hnp, hfpL, by rcases oA with h | h <;> omega, by rcases oN with h | h <;> omega,
      rest1 _ rA, rest1 _ (List.mem_append_left _ rN), ⟨L + 8, by omega, by rw [c_wr]; exact List.mem_cons_self⟩⟩,
      by omega, fun i hi => (r1 (wa ap i) fun b hb => by have := farA i hi b hb; omega).trans (hA i hi),
      fun i hi => (r1 (wa np i) fun b hb => by have := farN i hi b hb; omega).trans (hI.hN i hi),
      (r1 (wa fp 5) fun b hb => by rw [slotD 5 b hb (by omega)]; omega).trans (by rw [e5]; exact hI.s4),
      hn0, by show (c₁.vg.xmm .xmm2).setWidth 64 = np; rw [c_xmm]; exact hI.x2,
      by show (c₁.vg.xmm .xmm3).setWidth 64 = _; rw [c_xmm]; exact hI.x3⟩,
      k29, c_sp, (c_g .rsi (by decide)).trans hI.rsi, (c_g .r9 (by decide)).trans hI.r9, by rw [c_xmm]; exact hI.x0,
      ?_, ?_, by omega⟩
    · show c₁.vg.mem.readW (wa fp (2 * k + 7)) 64 = 0
      rw [r1 (wa fp (2 * k + 7)) fun b hb => by rw [slotD (2 * k + 7) b hb (by omega)]; omega, e2k]; exact hI.t2k
    · show c₁.vg.mem.readW (wa fp (2 * k + 1 + 7)) 64 = 0
      rw [show 2 * k + 1 + 7 = 2 * k + 8 by omega,
        r1 (wa fp (2 * k + 8)) fun b hb => by rw [slotD (2 * k + 8) b hb (by omega)]; omega, e2k1]
      exact hI.t2k1
  -- The square, and its return.
  obtain ⟨c₂, hxin, post⟩ := sqrx8x.bn_sqrx8x_internal_correct c₁ k ap np fp a n n0' pre
  have hF2 := post.frame
  have K2 : ∀ y, ((y - fp).toNat < 8 ∨ (40 ≤ (y - fp).toNat ∧ (y - fp).toNat < 56) ∨
      16 * k + 72 ≤ (y - fp).toNat) → c₂.vg.mem y = c₁.vg.mem y := sqKeeps post.keeps (by omega)
  have c2_sp : c₂.vg.gpr .rsp = fp := (hF2.gpr .rsp (by decide)).trans c_sp
  have hm2 : c₂.vg.mem.readW fp 64 = c₁.vg.mem.readW fp 64 := readW_bytes fun b hb => K2 _ (by
    have := slotD 0 b hb (by omega)
    rw [wa_zero] at this
    left; omega)
  obtain ⟨c₃, hret, r_sp, r_wr, r_mem, r_g, r_xmm, r_rd, r_mx, r_sy, r_lo⟩ :=
    ret_ok' c₁ c₂ fp (L + 8) rest c_sp c2_sp hm2 (by rw [hF2.wr, c_wr]) (by omega) (by omega)
  have hxc : Exec I (.call Rind.X86_64.Powerx5.sqr Rind.X86_64.Sqrx8x.prog) s
      ([.addr fp] ++ sqrx8x.internalTrace k ap np fp ++ [.addr fp]) c₃ := by
    have e := Exec.call (M := I) (name := Rind.X86_64.Powerx5.sqr) hc1 hxin hret
    have h1 : (I.callAddrs s).map Leak.addr = [.addr fp] := by
      show [Leak.addr (s.vg.gpr .rsp - 8)] = _; rw [hI.rsp, hfp]
    have h2 : (I.retAddrs c₂).map Leak.addr = [.addr fp] := by
      show [Leak.addr (c₂.vg.gpr .rsp)] = _; rw [c2_sp]
    rwa [h1, h2] at e
  have c3_sp : c₃.vg.gpr .rsp = wsp := by rw [r_sp, fp8]
  have c3_wr : c₃.vg.wr = ⟨wsp, L⟩ :: rest := by rw [r_wr, fp8, Nat.add_sub_cancel]
  have xm3 : c₃.vg.xmm = s.vg.xmm := by rw [r_xmm, hF2.xmm, c_xmm]
  have g3 : ∀ r, r ≠ .rsp → c₃.vg.gpr r = c₂.vg.gpr r := r_g
  -- The second call.
  obtain ⟨d₁, hd1, d_sp, d_wr, d_mem, d_g, d_xmm, d_rd, d_mx, d_sy, d_lo⟩ :=
    call_ok' c₃ wsp L rest c3_sp c3_wr (by rw [r_lo, hF2.lo, c_lo, hI.lo]; exact hlo)
  rw [hfp] at d_sp d_wr d_mem
  -- Bytes past the return address read in the postprocessing as the square left them.
  have mB : ∀ y, 8 ≤ (y - fp).toNat → d₁.vg.mem y = c₂.vg.mem y := fun y hy => by
    rw [d_mem, writeW_byte _ _ _ _ hy, r_mem, lose_byte _ _ _ _ _ hy]
  have rB : ∀ x : Addr, (∀ b < 8, 8 ≤ (x + BitVec.ofNat 64 b - fp).toNat) →
      d₁.vg.mem.readW x 64 = c₂.vg.mem.readW x 64 := fun x h => readW_bytes fun b hb => mB _ (h b hb)
  -- And bytes outside the square's slots and `t` as before it.
  have mA : ∀ y, 8 ≤ (y - fp).toNat → ((40 ≤ (y - fp).toNat ∧ (y - fp).toNat < 56) ∨
      16 * k + 72 ≤ (y - fp).toNat) → d₁.vg.mem y = s.vg.mem y := fun y h8 h => by
    rw [mB y h8, K2 y (Or.inr h), m1 y h8]
  set T : Nat → BitVec 64 := fun i => sqrx8x.tw c₂.vg.mem fp (k + i) with hT
  set c : Bool := decide ((c₂.vg.gpr .rax).toNat = 1) with hc
  have rdD : d₁.vg.rd = g0.vg.rd := by
    rw [d_rd, r_rd, others_rd hF2.others, rd1]
  have ppre : postx4x.Pre d₁ k np (wa fp (k + 7)) rp T n c := by
    refine ⟨k8, k0, ⟨k29, hnp, by simp only [wa_toNat hfpL (by omega : k + 7 < 2 * k + 9)]; omega, hrp, sepPN,
      ?_, by rw [rdD]; exact List.mem_append_left _ rN, ⟨fp, L + 8, ?_, ?_, ?_⟩,
      by rw [d_wr]; exact List.mem_cons_of_mem _ rP⟩,
      (d_g .rbp (by decide)).trans ((g3 .rbp (by decide)).trans post.rbp),
      (d_g .rdi (by decide)).trans ((g3 .rdi (by decide)).trans post.rdi),
      (d_g .rcx (by decide)).trans ((g3 .rcx (by decide)).trans post.rcx),
      (d_g .rax (by decide)).trans ((g3 .rax (by decide)).trans (bit_eq _ post.rax)),
      by show (d₁.vg.xmm .xmm1).setWidth 64 = rp; rw [d_xmm, xm3]; exact hI.x1,
      fun i hi => ?_, fun i hi => ?_, n_ne _ _ hn0⟩
    · rw [wa_toNat hfpL (by omega : k + 7 < 2 * k + 9)]; rcases oP with h | h <;> omega
    · rw [d_wr]; exact List.mem_append_right _ List.mem_cons_self
    · rw [wa_toNat hfpL (by omega : k + 7 < 2 * k + 9)]; omega
    · rw [wa_toNat hfpL (by omega : k + 7 < 2 * k + 9)]; omega
    · rw [wa_wa, rB (wa fp (k + 7 + i)) fun b hb => by rw [slotD (k + 7 + i) b hb (by omega)]; omega]
      show _ = c₂.vg.mem.readW (wa fp (k + i + 7)) 64
      rw [show k + 7 + i = k + i + 7 by omega]
    · exact (readW_bytes (x := wa np i) fun b hb => mA _ (by have := farN i hi b hb; omega)
        (Or.inr (by have := farN i hi b hb; omega))).trans (hI.hN i hi)
  -- The postprocessing, and its return.
  obtain ⟨d₂, hxp, pp⟩ := postx4x.bn_postx4x_internal_correct d₁ k np (wa fp (k + 7)) rp T n c ppre
  have hF4 := pp.frame
  have d2_sp : d₂.vg.gpr .rsp = fp := (hF4.gpr .rsp (by decide)).trans d_sp
  have hm4 : d₂.vg.mem.readW fp 64 = d₁.vg.mem.readW fp 64 := readW_bytes fun b hb => pp.keeps _ (by
    have := slotP 0 b hb (by omega)
    rw [wa_zero] at this
    exact this)
  obtain ⟨d₃, hret2, q_sp, q_wr, q_mem, q_g, q_xmm, q_rd, q_mx, q_sy, q_lo⟩ :=
    ret_ok' d₁ d₂ fp (L + 8) rest d_sp d2_sp hm4 (by rw [hF4.wr, d_wr]) (by omega) (by omega)
  have hxp' : Exec I (.call Rind.X86_64.Powerx5.post Rind.X86_64.Postx4x.prog) c₃
      ([.addr fp] ++ postx4x.trace k np (wa fp (k + 7)) rp ++ [.addr fp]) d₃ := by
    have e := Exec.call (M := I) (name := Rind.X86_64.Powerx5.post) hd1 hxp hret2
    have h1 : (I.callAddrs c₃).map Leak.addr = [.addr fp] := by
      show [Leak.addr (c₃.vg.gpr .rsp - 8)] = _; rw [c3_sp, hfp]
    have h2 : (I.retAddrs d₂).map Leak.addr = [.addr fp] := by
      show [Leak.addr (d₂.vg.gpr .rsp)] = _; rw [d2_sp]
    rwa [h1, h2] at e
  -- Bytes after the postprocessing's return.
  have mQ : ∀ y, 8 ≤ (y - fp).toNat → d₃.vg.mem y = d₂.vg.mem y := fun y hy => by
    rw [q_mem, lose_byte _ _ _ _ _ hy]
  have mC : ∀ y, 8 ≤ (y - fp).toNat → 8 * k ≤ (y - rp).toNat → d₃.vg.mem y = c₂.vg.mem y := fun y h8 hr => by
    rw [mQ y h8, pp.keeps y hr, mB y h8]
  have mS : ∀ y, 8 ≤ (y - fp).toNat → ((40 ≤ (y - fp).toNat ∧ (y - fp).toNat < 56) ∨ 16 * k + 72 ≤ (y - fp).toNat) →
      8 * k ≤ (y - rp).toNat → d₃.vg.mem y = s.vg.mem y := fun y h8 h hr => by
    rw [mQ y h8, pp.keeps y hr, mA y h8 h]
  have slotW : ∀ j, 5 ≤ j → j < 7 → d₃.vg.mem.readW (wa wsp (j - 1)) 64 = s.vg.mem.readW (wa wsp (j - 1)) 64 :=
    fun j h1 h2 => by
      rw [← show wa fp (j - 1 + 1) = wa wsp (j - 1) from waP (j - 1), show j - 1 + 1 = j by omega]
      exact readW_bytes fun b hb => mS _ (by rw [slotD j b hb (by omega)]; omega)
        (Or.inl (by rw [slotD j b hb (by omega)]; omega)) (slotP j b hb (by omega))
  refine ⟨d₃, Exec.seq hxc hxp', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [q_sp, fp8]
  · rw [q_wr, fp8, Nat.add_sub_cancel]
  · rw [q_g .rsi (by decide)]; exact pp.rsi
  · rw [q_g .r9 (by decide)]; exact pp.r9
  · rw [q_g .r10 (by decide)]; exact pp.r10
  · rw [q_xmm, hF4.xmm, d_xmm, xm3]; exact hI.x0
  · show (d₃.vg.xmm .xmm1).setWidth 64 = rp; rw [q_xmm, hF4.xmm, d_xmm, xm3]; exact hI.x1
  · show (d₃.vg.xmm .xmm2).setWidth 64 = np; rw [q_xmm, hF4.xmm, d_xmm, xm3]; exact hI.x2
  · show (d₃.vg.xmm .xmm3).setWidth 64 = _; rw [q_xmm, hF4.xmm, d_xmm, xm3]; exact hI.x3
  · show (d₃.vg.xmm .xmm4).setWidth 64 = tp; rw [q_xmm, hF4.xmm, d_xmm, xm3]; exact hI.x4
  · exact (slotW 5 (by omega) (by omega)).trans hI.s4
  · exact (slotW 6 (by omega) (by omega)).trans hI.s5
  · rw [← e2k]
    exact (readW_bytes (x := wa fp (2 * k + 7)) fun b hb =>
      mC _ (by rw [slotD (2 * k + 7) b hb (by omega)]; omega) (slotP (2 * k + 7) b hb (by omega))).trans post.t2k
  · rw [← e2k1]
    have := post.t2k1
    simp only [sqrx8x.tw, show 2 * k + 1 + 7 = 2 * k + 8 by omega] at this
    exact (readW_bytes (x := wa fp (2 * k + 8)) fun b hb =>
      mC _ (by rw [slotD (2 * k + 8) b hb (by omega)]; omega) (slotP (2 * k + 8) b hb (by omega))).trans this
  · intro i hi
    refine (readW_bytes (x := wa np i) fun b hb => mS _ (by have := farN i hi b hb; omega)
      (Or.inr (by have := farN i hi b hb; omega)) (off_rp hrp ?_)).trans (hI.hN i hi)
    rw [byte_toNat hb (by omega)]
    rcases sepPN with h | h
    · left; omega
    · right; omega
  · intro y hy hr
    have hy' : 16 * k + 328 ≤ (y - fp).toNat := by rw [← hfp]; exact hy
    rw [mS y (by omega) (Or.inr (by omega)) hr]
    exact hI.keep y hy hr
  · rw [q_rd, others_rd hF4.others, rdD]
  · rw [q_mx, others_mxcsr hF4.others, d_mx, r_mx, others_mxcsr hF2.others, c_mx, hI.mx]
  · rw [q_sy, others_syms hF4.others, d_sy, r_sy, others_syms hF2.others, c_sy, hI.syms]
  · rw [q_lo, hF4.lo, d_lo, r_lo, hF2.lo, c_lo, hI.lo]
  · -- The value.
    obtain ⟨Q, hQ, hmont⟩ := post.mont
    have hR : val (words d₃.vg.mem rp) k = val (fun i => d₂.vg.mem.readW (wa rp i) 64) k :=
      val_congr fun i hi => by
        unfold words
        exact readW_bytes fun b hb => mQ _ (by have := farP i hi b hb; omega)
    have hpm := postx4x.post_mont (val T k) (val n k) (val a k * val a k) Q (2 ^ (64 * k))
      (val (fun i => d₂.vg.mem.readW (wa rp i) 64) k) c (val_lt n k) (val_lt T k)
      (Nat.mul_lt_mul'' (val_lt a k) (val_lt a k)) hQ
      (by rw [hc, bit_toNat _ post.rax]; exact hmont) pp.out
    rw [hR]
    exact mont_of_post _ _ _ _ _ c hpm

end rind.x86_64.powerx5

/-- info: 'rind.x86_64.powerx5.square_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.powerx5.square_ok
