module
public import Rind.X86_64.VpaesWriter
@[expose] public section

/-!
# The key schedule loops

One pass advances by one, three or two round keys. All three loops
decrement RSI after expanding the last key of the pass, before deciding
whether to mangle that key or to branch to the common final store.
-/

namespace Rind.X86_64.Vpaes
open VG Rind.X86_64.Ssse3
open VG.X86_64 hiding byte ofBytes
open rind.vale

variable {w : Writer} {a : Algorithm} {i n : Nat} {s : State}

-- Instructions that change only scratch registers and flags preserve this cursor.
local macro "carry " h:ident : term =>
  `(⟨($h).layout, ($h).keep, ⟨($h).stack.sp, ($h).stack.wr⟩, ($h).written,
     ⟨($h).hot.mask, ($h).hot.inv, ($h).hot.inva, ($h).hot.sbhi, ($h).hot.sblo⟩,
     ($h).ptr, ($h).dir, ($h).idx, ($h).base⟩)

private theorem passes {head tail : Prog isa} (N : Nat) (hn : 1 < N)
    (I J : Nat → State → Prop) (init : I 0 s)
    (step : ∀ j t, j < N → I j t → WP isa head t fun u => J j u ∧ u.vg.zf = some (decide (j+1 = N)))
    (back : ∀ j t, j+1 < N → J j t → WP isa tail t (I (j+1))) :
    WP isa (.seq head (.ite (.vg .ne) (.loop (.seq tail head) (.vg .ne)) (.block []))) s (J (N-1)) := by
  apply WP.seq
  refine WP.mono (step 0 s (by omega) init) ?_
  rintro t ⟨ht, hz⟩
  refine WP.ite true ?_ ?_ (by simp)
  · change t.vg.zf.map (!·) = _
    rw [hz, decide_eq_false (by omega)]; rfl
  intro _
  let inv := fun j (u : State) => J (j-1) u ∧ u.vg.zf = some (decide (j = N))
  refine WP.mono (core_loop (i := 1) (rounds := N) inv ?_ (fun _ _ h => h.2)
    ⟨ht, hz⟩ hn (by decide)) fun _ h => h.1
  rintro (_|j) u hj hlt hu
  · omega
  apply WP.seq
  exact WP.mono (back j u hlt hu.1) fun v hv => step _ v hlt hv

private theorem dec_count {N : Nat} (hi : i < N) (hn : N ≤ 10)
    (hc : s.vg.gpr .rsi = BitVec.ofNat 64 (N-i)) :
    WP isa (.block [.dec .rsi]) s fun t =>
      t.vg.gpr .rsi = BitVec.ofNat 64 (N-(i+1)) ∧
      t.vg.zf = some (decide (i+1 = N)) ∧
      t.vg.xmm = s.vg.xmm ∧ ∀ w a j, Cursor w a j s → Cursor w a j t := by
  refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ?_⟩
  have e : s.vg.gpr .rsi - 1 = BitVec.ofNat 64 (N-(i+1)) := by
    rw [hc, show N - i = N - (i+1) + 1 by omega, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  refine ⟨e, ?_, rfl, ?_⟩
  · change some (s.vg.gpr .rsi - 1 == 0) = _
    rw [e]
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp; omega
  · intro w a j h
    exact carry h

private theorem expand_call {label : String} {body : Prog isa} {v rc : Quad32}
    (h : Cursor w a i s) (hi : i ≤ nr a)
    (run : WP isa body (w.stack.enter s) fun t => Expanded (w.stack.enter s) t v rc) :
    WP isa (call label body) s fun t =>
      Cursor w a i t ∧ t.vg.gpr .rsi = s.vg.gpr .rsi ∧ t.vg.xmm .xmm0 = encode v ∧
      t.vg.xmm .xmm5 = s.vg.xmm .xmm5 ∧ t.vg.xmm .xmm6 = s.vg.xmm .xmm6 ∧
      t.vg.xmm .xmm7 = encode v ∧ t.vg.xmm .xmm8 = rc := by
  refine invoke h.ready run ?_
  rintro t ⟨b, c, d, e, rfl⟩
  refine ⟨⟨rfl, rfl⟩, rfl, ⟨h.layout, h.keep, ⟨rfl, rfl⟩, h.call_mem hi rfl, ?_, h.ptr, h.dir, h.idx, h.base⟩,
    rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨h.hot.mask, h.hot.inv, h.hot.inva, h.hot.sbhi, h.hot.sblo⟩

/-- The final expansion bypasses the middle-key store. -/
def Last (w : Writer) (a : Algorithm) (s : State) :=
  Cursor w a (nr a - 1) s ∧ s.vg.xmm .xmm0 = encode (roundKey a w.key (nr a))

private def I128 (w : Writer) (j : Nat) (s : State) :=
  Cursor w .AES_128 j s ∧ s.vg.gpr .rsi = BitVec.ofNat 64 (10-j) ∧
  s.vg.xmm .xmm0 = encode (roundKey .AES_128 w.key j) ∧ s.vg.xmm .xmm7 = s.vg.xmm .xmm0 ∧
  s.vg.xmm .xmm8 = rcon j

private def J128 (w : Writer) (j : Nat) (s : State) :=
  Cursor w .AES_128 j s ∧ s.vg.gpr .rsi = BitVec.ofNat 64 (10-(j+1)) ∧
  s.vg.xmm .xmm0 = encode (roundKey .AES_128 w.key (j+1)) ∧ s.vg.xmm .xmm7 = s.vg.xmm .xmm0 ∧
  s.vg.xmm .xmm8 = rcon (j+1)

theorem key128_spec (h : Cursor w .AES_128 0 s)
    (h0 : s.vg.xmm .xmm0 = encode (roundKey .AES_128 w.key 0))
    (h7 : s.vg.xmm .xmm7 = s.vg.xmm .xmm0) (h8 : s.vg.xmm .xmm8 = rcon 0) :
    WP isa key128 s (Last w .AES_128) := by
  unfold key128 rounds key128Init
  apply WP.seq
  refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ?_⟩
  refine WP.mono (passes 10 (by decide) (I128 w) (J128 w) ?_ ?_ ?_) fun _ e => ⟨e.1, e.2.2.1⟩
  · exact ⟨carry h,
      rfl, h0, h7, h8⟩
  · rintro j t hj ⟨u, hc, v, k, rc⟩
    unfold key128Head
    apply WP.seq
    refine WP.mono (expand_call u (by simp [nr]; omega)
      (expand128 _ w.key j hj u.constants ⟨u.hot.mask, u.hot.inv, u.hot.inva, u.hot.sbhi, u.hot.sblo⟩ v k rc)) ?_
    rintro x ⟨hx, ex, vx, _, _, kx, rx⟩
    refine WP.mono (dec_count hj (by decide) (ex.trans hc)) ?_
    rintro y ⟨cy, z, ey, keep⟩
    exact ⟨⟨keep _ _ _ hx, cy, ey ▸ vx, ey ▸ kx.trans vx.symm, ey ▸ rx⟩, z⟩
  · rintro j t hj ⟨u, hc, v, k, rc⟩
    refine WP.mono (store_middle u hj v) ?_
    rintro x ⟨hx, ex, vx, _, kx, rx⟩
    exact ⟨hx, ex.trans hc, vx.trans v, (kx.trans k).trans vx.symm, rx.trans rc⟩

private def I256 (w : Writer) (j : Nat) (s : State) :=
  Cursor w .AES_256 (2*j) s ∧ s.vg.gpr .rsi = BitVec.ofNat 64 (7-j) ∧
  s.vg.xmm .xmm0 = encode (roundKey .AES_256 w.key (2*j+1)) ∧
  s.vg.xmm .xmm7 = encode (roundKey .AES_256 w.key (2*j)) ∧ s.vg.xmm .xmm8 = rcon j

private def J256 (w : Writer) (j : Nat) (s : State) :=
  Cursor w .AES_256 (2*j+1) s ∧ s.vg.gpr .rsi = BitVec.ofNat 64 (7-(j+1)) ∧
  s.vg.xmm .xmm0 = encode (roundKey .AES_256 w.key (2*j+2)) ∧
  s.vg.xmm .xmm6 = encode (roundKey .AES_256 w.key (2*j+1)) ∧
  s.vg.xmm .xmm7 = s.vg.xmm .xmm0 ∧ s.vg.xmm .xmm8 = rcon (j+1)

theorem passes256 (h : Cursor w .AES_256 0 s) (hc : s.vg.gpr .rsi = 7)
    (h0 : s.vg.xmm .xmm0 = encode (roundKey .AES_256 w.key 1))
    (h7 : s.vg.xmm .xmm7 = encode (roundKey .AES_256 w.key 0)) (h8 : s.vg.xmm .xmm8 = rcon 0) :
    WP isa (.seq key256Head (.ite (.vg .ne) (.loop (.seq key256Tail key256Head) (.vg .ne)) (.block [])))
      s (Last w .AES_256) := by
  refine WP.mono (passes 7 (by decide) (I256 w) (J256 w) ⟨h, hc, h0, h7, h8⟩ ?_ ?_)
    fun _ e => ⟨e.1, e.2.2.1⟩
  · rintro j t hj ⟨u, c, v, k, rc⟩
    unfold key256Head
    apply WP.seq
    refine WP.mono (store_middle u (by simp only [nr]; omega) v) ?_
    rintro x ⟨hx, cx, vx, _, kx, rx⟩
    apply WP.seq
    refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil (WP.seq ?_)⟩
    refine WP.mono (expand_call (w := w) (a := .AES_256) (i := 2*j+1) ?_ (by simp only [nr]; omega)
      (expand256_even _ w.key j hj ?_ ?_ (vx.trans v) (kx.trans k) (rx.trans rc))) ?_
    · exact carry hx
    · exact hx.constants
    · exact ⟨hx.hot.mask, hx.hot.inv, hx.hot.inva, hx.hot.sbhi, hx.hot.sblo⟩
    rintro y ⟨hy, cy, vy, _, mid, ky, ry⟩
    refine WP.mono (dec_count hj (by decide) (cy.trans (cx.trans c))) ?_
    rintro z ⟨cz, f, ez, keep⟩
    refine ⟨⟨keep _ _ _ hy, cz, ez ▸ vy, ?_, ez ▸ ky.trans vy.symm, ez ▸ ry⟩, f⟩
    rw [ez, mid]
    exact vx.trans v
  · rintro j t hj ⟨u, c, v, m6, k, rc⟩
    unfold key256Tail
    apply WP.seq
    refine WP.mono (store_middle u (by simp only [nr]; omega) v) ?_
    rintro x ⟨hx, cx, vx, m6x, kx, rx⟩
    apply WP.seq
    iterate 3 refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
    refine WP.block_nil (WP.seq ?_)
    refine WP.mono (expand_call (w := w) (a := .AES_256) (i := 2*j+2) ?_ (by simp only [nr]; omega)
      (expand256_odd _ w.key j ?_ ?_ (congrArg (fun z => shufDwords z 0xff) (vx.trans v)) (m6x.trans m6))) ?_
    · exact carry hx
    · exact hx.constants
    · exact ⟨hx.hot.mask, hx.hot.inv, hx.hot.inva, hx.hot.sbhi, hx.hot.sblo⟩
    rintro y ⟨hy, cy, vy, m5, _, _, ry⟩
    refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ?_⟩
    unfold I256
    rw [show 2 * (j+1) = 2*j+2 by omega]
    exact ⟨carry hy,
      cy.trans (cx.trans c), vy, m5.trans (kx.trans (k.trans v)), ry.trans (rx.trans rc)⟩

private theorem smear_call (h : Cursor w .AES_192 i s) (hi : i ≤ 12)
    (h6 : s.vg.xmm .xmm6 = encode (tail192 w.key n))
    (h7 : s.vg.xmm .xmm7 = encode (rind.vale.key192 w.key (n+1))) :
    WP isa (call "vpaes_schedule_192_smear" schedule192Smear) s fun t =>
      Cursor w .AES_192 i t ∧ t.vg.gpr .rsi = s.vg.gpr .rsi ∧
      t.vg.xmm .xmm0 = encode (window192 w.key (n+1)) ∧
      t.vg.xmm .xmm6 = encode (tail192 w.key (n+1)) ∧
      t.vg.xmm .xmm7 = s.vg.xmm .xmm7 ∧ t.vg.xmm .xmm8 = s.vg.xmm .xmm8 := by
  refine invoke h.ready (expand192_tail _ w.key n h6 h7) ?_
  rintro t rfl
  exact ⟨⟨rfl, rfl⟩, rfl, ⟨h.layout, h.keep, ⟨rfl, rfl⟩, h.call_mem hi rfl,
    ⟨h.hot.mask, h.hot.inv, h.hot.inva, h.hot.sbhi, h.hot.sblo⟩, h.ptr, h.dir, h.idx, h.base⟩,
    rfl, rfl, rfl, rfl, rfl⟩

private def I192 (w : Writer) (j : Nat) (s : State) :=
  Cursor w .AES_192 (3*j) s ∧ s.vg.gpr .rsi = BitVec.ofNat 64 (4-j) ∧
  s.vg.xmm .xmm0 = encode (window192 w.key (2*j)) ∧
  s.vg.xmm .xmm6 = encode (tail192 w.key (2*j)) ∧
  s.vg.xmm .xmm7 = encode (rind.vale.key192 w.key (2*j)) ∧ s.vg.xmm .xmm8 = rcon (2*j)

private def J192 (w : Writer) (j : Nat) (s : State) :=
  Cursor w .AES_192 (3*j+2) s ∧ s.vg.gpr .rsi = BitVec.ofNat 64 (4-(j+1)) ∧
  s.vg.xmm .xmm0 = encode (roundKey .AES_192 w.key (3*j+3)) ∧
  s.vg.xmm .xmm6 = encode (tail192 w.key (2*j+1)) ∧
  s.vg.xmm .xmm7 = encode (rind.vale.key192 w.key (2*j+2)) ∧ s.vg.xmm .xmm8 = rcon (2*j+2)

theorem passes192 (h : Cursor w .AES_192 0 s) (hc : s.vg.gpr .rsi = 4)
    (h0 : s.vg.xmm .xmm0 = encode (window192 w.key 0))
    (h6 : s.vg.xmm .xmm6 = encode (tail192 w.key 0))
    (h7 : s.vg.xmm .xmm7 = encode (roundKey .AES_192 w.key 0)) (h8 : s.vg.xmm .xmm8 = rcon 0) :
    WP isa (.seq key192Head (.ite (.vg .ne) (.loop (.seq key192Tail key192Head) (.vg .ne)) (.block [])))
      s (Last w .AES_192) := by
  refine WP.mono (passes 4 (by decide) (I192 w) (J192 w) ⟨h, hc, h0, h6, h7, h8⟩ ?_ ?_)
    fun _ e => ⟨e.1, e.2.2.1⟩
  · rintro j t hj ⟨u, c, v, m6, k, rc⟩
    unfold key192Head
    apply WP.seq
    refine WP.mono (expand_call u (by simp only [nr]; omega)
      (expand192 _ w.key (2*j) (by omega) _ u.constants
        ⟨u.hot.mask, u.hot.inv, u.hot.inva, u.hot.sbhi, u.hot.sblo⟩
        v (window192_last _ _) k rc)) ?_
    rintro x ⟨hx, cx, vx, _, m6x, kx, rx⟩
    apply WP.seq
    refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil (WP.seq ?_)⟩
    have join : alignRight (x.vg.xmm .xmm0) (x.vg.xmm .xmm6) 8 =
        encode (roundKey .AES_192 w.key (3*j+1)) := by rw [vx, m6x, m6, join192]
    refine WP.mono (store_middle (w := w) (a := .AES_192) (i := 3*j) (carry hx)
      (by simp only [nr]; omega) join) ?_
    rintro y ⟨hy, cy, _, m6y, ky, ry⟩
    apply WP.seq
    refine WP.mono (smear_call (n := 2*j) hy (by omega)
      (m6y.trans (m6x.trans m6)) (ky.trans kx)) ?_
    rintro z ⟨hz, cz, vz, m6z, kz, rz⟩
    apply WP.seq
    refine WP.mono (store_middle hz (by simp only [nr]; omega)
      (vz.trans (congrArg encode (window192_odd _ _)))) ?_
    rintro b ⟨hb, cb, vb, m6b, kb, rb⟩
    apply WP.seq
    refine WP.mono (expand_call hb (by simp only [nr]; omega)
      (expand192 _ w.key (2*j+1) (by omega) _ hb.constants
        ⟨hb.hot.mask, hb.hot.inv, hb.hot.inva, hb.hot.sbhi, hb.hot.sblo⟩
        (vb.trans vz) (window192_last _ _) (kb.trans (kz.trans (ky.trans kx)))
        (rb.trans (rz.trans (ry.trans rx))))) ?_
    rintro d ⟨hd, cd, vd, _, m6d, kd, rd⟩
    refine WP.mono (dec_count hj (by decide) (cd.trans (cb.trans (cz.trans (cy.trans (cx.trans c)))))) ?_
    rintro q ⟨cq, f, eq, keep⟩
    refine ⟨⟨keep _ _ _ hd, cq, ?_, eq ▸ m6d.trans (m6b.trans m6z), eq ▸ kd, eq ▸ rd⟩, f⟩
    rw [eq, roundKey192_even]
    exact vd
  · rintro j t hj ⟨u, c, v, m6, k, rc⟩
    unfold key192Tail
    apply WP.seq
    refine WP.mono (store_middle u (by simp only [nr]; omega) v) ?_
    rintro x ⟨hx, cx, _, m6x, kx, rx⟩
    refine WP.mono (smear_call (n := 2*j+1) hx (by omega) (m6x.trans m6) (kx.trans k)) ?_
    rintro y ⟨hy, cy, vy, m6y, ky, ry⟩
    unfold I192
    rw [show 2 * (j+1) = 2*j+2 by omega, show 3 * (j+1) = 3*j+3 by omega]
    exact ⟨hy, cy.trans (cx.trans c), vy, m6y, ky.trans (kx.trans k), ry.trans (rx.trans rc)⟩

end Rind.X86_64.Vpaes
