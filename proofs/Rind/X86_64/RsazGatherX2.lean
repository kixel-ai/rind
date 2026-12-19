module
public import Rind.X86_64.Asm
public import Rind.X86_64.Taint
public import RindIsa.X86_64.RsazGatherX2
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.TCB.X86_64.Target
@[expose] public section

open VG VG.X86_64 Rind.X86_64 rind.x86_64.taint rind.x86_64.asm

/-!
# aws-lc's dual RSAZ gathers, proven

`extract_multiplier_2x30_win5_correct` and `extract_multiplier_2x40_win5_correct`:
the routines `RindIsa/X86_64/RsazGatherX2.lean` gives as `x30` and `x40`,
which `admin/prove lean` checks are the machine code and relocations of
rind's naked functions `low::x86_64::rsaz_avx512::extract_multiplier_2x30_win5`
and `extract_multiplier_2x40_win5` as rind's Linux release build emits them,
run in rind's extension of VG's x86_64 model from a state `Pre` holds of,
terminate in one `Post` relates it to: output vector `c` is the table's
32-byte piece `c` of entry `i` (`rdx`) for the first value's vectors and of
entry `j` (`rcx`) for the second's; no memory past the output changes; and
the general registers but `rax`, `rsi` and `r10`, and those the System V ABI
makes the callee save, are as they were. Their traces are functions of their
pointers alone, the indices secret (`ConstantTime`, by the taint checker),
and some state meets `Pre`.

Each pass keeps `Gathered`: after `n` entries, `rsi` points at entry `n`, the
counter holds `n` in every quadword, and each register holds its piece of the
selected entry once the pass has reached it (`body30_run`, `body40_run`, from
`blends_run` and `step_run`). These proofs remain `?` until every EVEX form
they execute is grounded in Kraken. That includes `vpcmpq` and `vpblendmq`
with the opmask registers, `vpbroadcastq` from a general register, and the
currently ungrounded EVEX `vpaddq`/`vpxorq` on `ymm21`/`ymm27`, and
`evLoad`/`evStore` (`vmovdqu64`) into `ymm20`/`ymm26`. Unmasked EVEX.256
register-to-register `vmovdqa64` across `ymm0`–`ymm31` has a Kraken witness,
but is not yet bound to these gathers. Memory-source, masked and other EVEX
forms remain ungrounded. These are quarantined in
`proofs/Foundations/Isa/README.md`. The
RIP-relative `vmovdqa64` has a Kraken refinement
(`Rind.X86_64.Kraken.Static`) not yet bound to these routines. Every
theorem rests only on Lean's three axioms.
-/

set_option linter.unusedSimpArgs false

namespace rind.x86_64.rsazGatherX2

open Rind.X86_64.RsazGatherX2

/-- `q` in each of the four quadwords. -/
def bcast (q : BitVec 64) : BitVec 256 := q ++ q ++ q ++ q

/-- The 32 bytes at `a`. -/
def chunk (s : S) (a : Addr) : BitVec 256 := s.vg.mem.readW a 256

/-! ## Vectors -/

theorem extract_cat (v : BitVec 256) : v.extractLsb' 128 128 ++ v.extractLsb' 0 128 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_append]
  by_cases h : j < 128
  · simp [h]
  · simp [h, show j - 128 < 128 by omega, show 128 + (j - 128) = j by omega]

theorem vy_setVy (g : VG.X86_64.State) (d r : VReg) (v : BitVec 256) :
    (g.setVy d v).vy r = if r = d then v else g.vy r := by
  cases d <;> cases r <;> simp only [State.setVy, State.setV, State.vy, State.ymm, VReg.lo.injEq,
    VReg.hi.injEq, reduceCtorEq, ite_false]
  all_goals split <;> simp_all [extract_cat]

theorem getLsbD_at {n : Nat} (b : BitVec n) {x j : Nat} (p : Prop) [Decidable p] (hp : p) (hx : x = j) :
    (decide p && b.getLsbD x) = b.getLsbD j := by
  subst hx; simp [hp]

theorem qwords (b : BitVec 256) : qword256 b 3 ++ qword256 b 2 ++ qword256 b 1 ++ qword256 b 0 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [qword256, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split_ifs <;> exact getLsbD_at _ _ (by omega) (by omega)

theorem qword_bcast (q : BitVec 64) (j : Nat) (hj : j < 4) : qword256 (bcast q) j = q := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [qword256, bcast, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true,
    Bool.true_and]
  split_ifs <;> (congr 1; omega)

theorem blendQ_all (a b : BitVec 256) : blendQ 15 a b = b := by
  simp only [blendQ]
  exact qwords b

theorem blendQ_none (a b : BitVec 256) : blendQ 0 a b = a := by
  simp only [blendQ, BitVec.getLsbD_zero]
  exact qwords a

theorem bcast_q (q : BitVec 64) :
    (bcast q).extractLsb' 0 64 = q ∧ (bcast q).extractLsb' 64 64 = q ∧ (bcast q).extractLsb' 128 64 = q ∧
      (bcast q).extractLsb' 192 64 = q :=
  ⟨qword_bcast q 0 (by omega), qword_bcast q 1 (by omega), qword_bcast q 2 (by omega), qword_bcast q 3 (by omega)⟩

theorem cmpMask_bcast (x y : BitVec 64) :
    (cmpUqMask false (bcast x) (bcast y)).setWidth 64 = if x = y then 15 else 0 := by
  obtain ⟨x0, x1, x2, x3⟩ := bcast_q x
  obtain ⟨y0, y1, y2, y3⟩ := bcast_q y
  rw [cmpUqMask, show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, Bool.false_eq_true, ite_false, Nat.mul_zero, Nat.mul_one,
    Nat.reduceMul, x0, x1, x2, x3, y0, y1, y2, y3]
  by_cases h : x = y <;> simp [h]

theorem lane_bcast (q : BitVec 64) (i : Nat) (hi : i < 2) : lane256 (bcast q) i = q ++ q := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [lane256, bcast, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hb, decide_true, Bool.true_and]
  interval_cases i <;> split_ifs <;> (first | (congr 1; omega) | omega)

theorem qword_dup (q : BitVec 64) (i : Nat) (hi : i < 2) : qword (q ++ q) i = q := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [qword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hb, decide_true, Bool.true_and]
  interval_cases i <;> split_ifs <;> (first | (congr 1; omega) | omega)

theorem qword_pair (q : BitVec 64) (j : Nat) (hj : j < 4) : qword256 ((q ++ q) ++ (q ++ q)) j = q := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [qword256, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  split_ifs <;> (congr 1; omega)

theorem bcast_split (q : BitVec 64) : bcast q = (q ++ q) ++ (q ++ q) := by
  rw [← qwords ((q ++ q) ++ (q ++ q)), qword_pair q 0 (by omega), qword_pair q 1 (by omega),
    qword_pair q 2 (by omega), qword_pair q 3 (by omega)]
  rfl

theorem bcast_add (a b : BitVec 64) : lanes256 XBinOp.paddq.eval (bcast a) (bcast b) = bcast (a + b) := by
  simp only [lanes256, lane_bcast _ 0 (by omega), lane_bcast _ 1 (by omega), XBinOp.eval,
    qword_dup _ 0 (by omega), qword_dup _ 1 (by omega)]
  rw [bcast_split]

theorem lanes_xor_self (v : BitVec 256) : lanes256 XBinOp.pxor.eval v v = 0 := by
  simp only [lanes256, XBinOp.eval, BitVec.xor_self]; rfl

theorem ofNat_succ (n : Nat) : BitVec.ofNat 64 n + 1 = BitVec.ofNat 64 (n + 1) := by
  rw [BitVec.ofNat_add]; rfl

/-- An index below 2^64 is the counter `n` just when it is `n`. -/
theorem idx_eq (x : BitVec 64) (n : Nat) (hn : n < 2 ^ 64) : x = BitVec.ofNat 64 n ↔ x.toNat = n := by
  constructor
  · rintro rfl; simp; omega
  · rintro rfl; simp

theorem addr_off (b : Addr) (x y : Nat) : b + BitVec.ofNat 64 x + BitVec.ofNat 64 y = b + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem not_mem_drop {l : List VReg} (hl : l.Nodup) {c k : Nat} (h : c < l.length) (hc : c < k) : l[c] ∉ l.drop k := by
  intro hm
  obtain ⟨d, hd, e⟩ := List.getElem_of_mem hm
  rw [List.getElem_drop] at e
  have := (List.Nodup.getElem_inj hl).mp e
  omega

theorem not_mem_take {l : List VReg} (hl : l.Nodup) {c k : Nat} (h : c < l.length) (hc : k ≤ c) : l[c] ∉ l.take k := by
  intro hm
  obtain ⟨d, hd, e⟩ := List.getElem_of_mem hm
  rw [List.getElem_take] at e
  have := (List.Nodup.getElem_inj hl).mp e
  simp only [List.length_take] at hd
  omega

/-! ## Blocks -/

theorem app {A B : List Ins} {s s₁ s₂ : S} {t₁ t₂ : List Leak} (h₁ : execBlock I A s = some (s₁, t₁))
    (h₂ : execBlock I B s₁ = some (s₂, t₂)) : execBlock I (A ++ B) s = some (s₂, t₁ ++ t₂) := by
  rw [rind.asm.execBlock_append, h₁]; simp [h₂]

/-- What a block keeps that the gathers' postcondition names. -/
structure Keep (s s' : S) : Prop where
  lo : s'.lo = s.lo
  mem : s'.vg.mem = s.vg.mem
  rd : s'.vg.rd = s.vg.rd
  wr : s'.vg.wr = s.vg.wr
  mxcsr : s'.vg.mxcsr = s.vg.mxcsr

theorem Keep.refl (s : S) : Keep s s := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Keep.trans {s₁ s₂ s₃ : S} (a : Keep s₁ s₂) (b : Keep s₂ s₃) : Keep s₁ s₃ :=
  ⟨b.lo.trans a.lo, b.mem.trans a.mem, b.rd.trans a.rd, b.wr.trans a.wr, b.mxcsr.trans a.mxcsr⟩

/-- What a block of vector instructions keeps: all but the vector registers. -/
structure Rest (s s' : S) : Prop where
  keep : Keep s s'
  k : s'.k = s.k
  gpr : s'.vg.gpr = s.vg.gpr

theorem Rest.refl (s : S) : Rest s s := ⟨Keep.refl s, rfl, rfl⟩

theorem Rest.trans {s₁ s₂ s₃ : S} (a : Rest s₁ s₂) (b : Rest s₂ s₃) : Rest s₁ s₃ :=
  ⟨a.keep.trans b.keep, b.k.trans a.k, b.gpr.trans a.gpr⟩

theorem rest_setVy (s : S) (r : VReg) (v : BitVec 256) : Rest s { s with vg := s.vg.setVy r v } := by
  cases r <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- `blends` takes the entry's 32-byte pieces from `rsi + off` into the
registers `rs` when `p`, under `k` all ones, and leaves them when not. -/
theorem blends_run (tmp : VReg) (k : KReg) (p : Prop) [Decidable p] :
    ∀ (rs : List VReg) (off : Nat) (s : S), tmp ∉ rs → rs.Nodup →
      s.k k = (if p then 15 else 0) →
      (∀ c < rs.length, InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rsi + BitVec.ofNat 64 (off + 32 * c)) 32) →
      ∃ t s', execBlock I (blends tmp k off rs) s = some (s', t) ∧ Rest s s' ∧
        (∀ c (h : c < rs.length), s'.vg.vy rs[c] =
          if p then chunk s (s.vg.gpr .rsi + BitVec.ofNat 64 (off + 32 * c)) else s.vg.vy rs[c]) ∧
        (∀ r, r ∉ rs → r ≠ tmp → s'.vg.vy r = s.vg.vy r)
  | [], _, s, _, _, _, _ => ⟨[], s, rfl, Rest.refl s, fun c h => absurd h (by simp), fun _ _ _ => rfl⟩
  | r :: rs, off, s, htmp, hnd, hk, hreg => by
    have hl := hreg 0 (by simp)
    simp only [Nat.mul_zero, Nat.add_zero] at hl
    have hrt : r ≠ tmp := fun e => htmp (e ▸ List.mem_cons_self)
    have htmp' : tmp ∉ rs := fun h => htmp (List.mem_cons_of_mem _ h)
    obtain ⟨hr, hnd'⟩ := List.nodup_cons.mp hnd
    let v := chunk s (s.vg.gpr .rsi + BitVec.ofNat 64 off)
    let s₁ : S := { s with vg := s.vg.setVy tmp v }
    let s₂ : S := { s₁ with vg := s₁.vg.setVy r (blendQ (s.k k) (s.vg.vy r) v) }
    have k₁ : Rest s s₁ := rest_setVy s tmp v
    have k₂ : Rest s s₂ := k₁.trans (rest_setVy s₁ r _)
    have e : execBlock I (blends tmp k off (r :: rs)) s =
        (execBlock I (blends tmp k (off + 32) rs) s₂).map fun p =>
          (p.1, [Leak.addr (s.vg.gpr .rsi + BitVec.ofNat 64 off)] ++ p.2) := by
      rw [execBlock_acc]
      simp only [blends, execAcc_cons, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec, VG.X86_64.addrs,
        State.load256, State.ea, m, BitVec.ofInt_natCast, hl, ite_true, Option.map_some, List.map_cons,
        List.map_nil, List.nil_append, List.append_nil, vy_setVy, hrt, ite_false]
      rfl
    obtain ⟨t, s', ex, rest, hv, ho⟩ := blends_run tmp k p rs (off + 32) s₂ htmp' hnd'
      (by rw [k₂.k]; exact hk)
      (fun c hc => by
        rw [k₂.keep.rd, k₂.keep.wr, k₂.gpr, show off + 32 + 32 * c = off + 32 * (c + 1) by ring]
        exact hreg (c + 1) (by simp; omega))
    have hs₂r : s₂.vg.vy r = if p then v else s.vg.vy r := by
      simp only [s₂, vy_setVy, ite_true, hk]
      by_cases hp : p
      · simp only [hp, ite_true]; exact blendQ_all _ _
      · simp only [hp, ite_false]; exact blendQ_none _ _
    have hs₂o : ∀ r', r' ≠ r → r' ≠ tmp → s₂.vg.vy r' = s.vg.vy r' := fun r' h₁ h₂ => by
      simp only [s₂, s₁, vy_setVy, h₁, h₂, ite_false]
    refine ⟨_, s', by rw [e, ex]; rfl, k₂.trans rest, fun c hc => ?_, fun r' h₁ h₂ => ?_⟩
    · cases c with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.mul_zero, Nat.add_zero]
        rw [ho r hr hrt, hs₂r]
      | succ c =>
        have hc' : c < rs.length := by simpa using hc
        simp only [List.getElem_cons_succ]
        have hm : rs[c] ∈ rs := List.getElem_mem hc'
        rw [hv c hc', hs₂o _ (fun e => hr (e ▸ hm)) (fun e => htmp' (e ▸ hm))]
        simp only [chunk, k₂.keep.mem, k₂.gpr, show off + 32 + 32 * c = off + 32 * (c + 1) by ring]
    · rw [ho r' (fun h => h₁ (List.mem_cons_of_mem _ h)) h₂,
        hs₂o r' (fun e => h₁ (e ▸ List.mem_cons_self)) h₂]

theorem vy_setReg (g : VG.X86_64.State) (r : Reg) (v : BitVec 64) (x : VReg) : (g.setReg r v).vy x = g.vy x := by
  cases x <;> rfl

theorem vy_setFlags (g : VG.X86_64.State) (a b c d : Option Bool) (x : VReg) :
    (g.setFlags a b c d).vy x = g.vy x := by
  cases x <;> rfl

/-- The step: the counter on by `ones`, `rsi` on by `bytes`, and ZF set if `rsi` reached `rax`. -/
theorem step_run (count ones : VReg) (bytes : Nat) (t : S) :
    ∃ t', execBlock I (step count ones bytes) t = some (t', []) ∧
      t'.vg.gpr .rsi = t.vg.gpr .rsi + (BitVec.ofNat 32 bytes).signExtend 64 ∧
      (∀ r, r ≠ .rsi → t'.vg.gpr r = t.vg.gpr r) ∧
      t'.vg.vy count = lanes256 XBinOp.paddq.eval (t.vg.vy count) (t.vg.vy ones) ∧
      (∀ r, r ≠ count → t'.vg.vy r = t.vg.vy r) ∧
      t'.vg.zf = some (t.vg.gpr .rax - t'.vg.gpr .rsi == 0) ∧ Keep t t' := by
  let g₁ := t.vg.setVy count (lanes256 XBinOp.paddq.eval (t.vg.vy count) (t.vg.vy ones))
  let a := g₁.gpr .rsi
  let b := (BitVec.ofNat 32 bytes).signExtend 64
  let g₂ := (arithFlags g₁ (a + b) (2 ^ 64 ≤ a.toNat + b.toNat) (addOverflow a b (a + b))).setReg .rsi (a + b)
  let d := g₂.gpr .rax - g₂.gpr .rsi
  let g₃ := arithFlags g₂ d ((g₂.gpr .rax).toNat < (g₂.gpr .rsi).toNat) (subOverflow (g₂.gpr .rax) (g₂.gpr .rsi) d)
  let t' : S := { t with vg := g₃ }
  have hg : g₁.gpr = t.vg.gpr := by cases count <;> rfl
  have kk : Keep t { t with vg := g₁ } := (rest_setVy t count _).keep
  refine ⟨t', ?_, ?_, fun r hr => ?_, ?_, fun r hr => ?_, ?_, ⟨kk.lo, kk.mem, kk.rd, kk.wr, kk.mxcsr⟩⟩
  · rw [execBlock_acc]
    simp only [RsazGatherX2.step, execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec,
      VG.X86_64.addrs, Option.map_some, List.map_nil, List.append_nil]
    rfl
  · show (a + b) = _; rw [show a = t.vg.gpr .rsi from congrFun hg _]
  · show (if r = .rsi then _ else g₁.gpr r) = _; rw [if_neg hr, hg]
  · simp only [t', g₃, arithFlags, vy_setFlags, vy_setReg, g₂, g₁, vy_setVy, ite_true]
  · simp only [t', g₃, arithFlags, vy_setFlags, vy_setReg, g₂, g₁, vy_setVy, hr, ite_false]
  · show some (d == 0) = _
    simp only [d, g₂, State.setReg, arithFlags, State.setFlags, ite_true, show Reg.rax ≠ Reg.rsi by decide,
      ite_false, hg]
    rfl

/-! ## Stores -/

/-- `mem` with the values `vs` written 32 bytes apart from `out + off`. -/
def storeMem (out : Addr) : VG.Mem → Nat → List (BitVec 256) → VG.Mem
  | mem, _, [] => mem
  | mem, off, v :: vs => storeMem out (mem.writeW (out + BitVec.ofNat 64 off) v) (off + 32) vs

theorem storeMem_below (out : Addr) (o w : Nat) (hw : 0 < w / 8) :
    ∀ (vs : List (BitVec 256)) (mem : VG.Mem) (off : Nat), o + w / 8 ≤ off → off + 32 * vs.length ≤ 2 ^ 64 →
      (storeMem out mem off vs).readW (out + BitVec.ofNat 64 o) w = mem.readW (out + BitVec.ofNat 64 o) w
  | [], _, _, _, _ => rfl
  | v :: vs, mem, off, h, hb => by
    simp only [List.length_cons] at hb
    simp only [storeMem]
    rw [storeMem_below out o w hw vs _ (off + 32) (by omega) (by omega),
      readW_writeW_apart _ _ _ _ _ _ (.inr h) (by decide) hw (by omega) (by omega)]

theorem storeMem_read (out : Addr) :
    ∀ (vs : List (BitVec 256)) (mem : VG.Mem) (off c : Nat) (hc : c < vs.length), off + 32 * vs.length ≤ 2 ^ 64 →
      (storeMem out mem off vs).readW (out + BitVec.ofNat 64 (off + 32 * c)) 256 = vs[c]
  | [], _, _, _, hc, _ => absurd hc (by simp)
  | v :: vs, mem, off, 0, _, hb => by
    simp only [List.length_cons] at hb
    simp only [storeMem, Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero]
    rw [storeMem_below out off 256 (by decide) vs _ (off + 32) (by omega) (by omega)]
    exact Mem.readW_writeW_self _ _ 32 v (by decide)
  | v :: vs, mem, off, c + 1, hc, hb => by
    simp only [List.length_cons] at hb hc
    simp only [storeMem, List.getElem_cons_succ]
    rw [show off + 32 * (c + 1) = off + 32 + 32 * c by ring]
    exact storeMem_read out vs _ (off + 32) c (by omega) (by omega)

theorem storeMem_byte (out y : Addr) :
    ∀ (vs : List (BitVec 256)) (mem : VG.Mem) (off : Nat), off + 32 * vs.length ≤ (y - out).toNat →
      storeMem out mem off vs y = mem y
  | [], _, _, _ => rfl
  | v :: vs, mem, off, h => by
    simp only [List.length_cons] at h
    simp only [storeMem]
    rw [storeMem_byte out y vs _ (off + 32) (by omega)]
    simp only [Mem.writeW]
    apply write_other
    have : (BitVec.ofNat 64 off).toNat = off := by simp; omega
    bv_omega

/-- The stores leave memory but `rdi`'s pieces from `off` as it was. -/
theorem stores_run :
    ∀ (rs : List VReg) (off : Nat) (t : S),
      (∀ c < rs.length, InRegions t.vg.wr (t.vg.gpr .rdi + BitVec.ofNat 64 (off + 32 * c)) 32) →
      ∃ tr, execBlock I (stores off rs) t =
        some ({ t with vg := { t.vg with mem := storeMem (t.vg.gpr .rdi) t.vg.mem off (rs.map t.vg.vy) } }, tr)
  | [], _, t, _ => ⟨[], rfl⟩
  | r :: rs, off, t, hw => by
    have h0 := hw 0 (by simp)
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    let t₁ : S := { t with vg := { t.vg with mem := t.vg.mem.writeW (t.vg.gpr .rdi + BitVec.ofNat 64 off) (t.vg.vy r) } }
    have hvy : t₁.vg.vy = t.vg.vy := by funext x; cases x <;> rfl
    obtain ⟨tr, ex⟩ := stores_run rs (off + 32) t₁ (fun c hc => by
      rw [show off + 32 + 32 * c = off + 32 * (c + 1) by ring]
      exact hw (c + 1) (by simp; omega))
    have e : execBlock I (stores off (r :: rs)) t =
        (execBlock I (stores (off + 32) rs) t₁).map fun p =>
          (p.1, [Leak.addr (t.vg.gpr .rdi + BitVec.ofNat 64 off)] ++ p.2) := by
      rw [execBlock_acc]
      simp only [stores, execAcc_cons, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec, VG.X86_64.addrs,
        State.store256, State.ea, m, BitVec.ofInt_natCast, h0, ite_true, Option.map_some, List.map_cons,
        List.map_nil, List.nil_append, List.append_nil]
      rfl
    refine ⟨[Leak.addr (t.vg.gpr .rdi + BitVec.ofNat 64 off)] ++ tr, ?_⟩
    rw [e, ex, hvy]
    simp only [Option.map_some, List.map_cons, storeMem]
    rfl

/-! ## Loops -/

/-- What a pass keeps of its entry state `s₀` after `n` entries: `rsi` at
entry `n`, the counter at `n`, each register `rs[c]` holding piece `off + 32c`
of entry `sel c` once the pass has reached it, and all else but `tmp`, the
counter and the opmask registers as it was. -/
structure Gathered (s₀ : S) (bytes off : Nat) (sel : Nat → Nat) (rs : List VReg) (count tmp : VReg) (n : Nat)
    (t : S) : Prop where
  rsi : t.vg.gpr .rsi = s₀.vg.gpr .rsi + BitVec.ofNat 64 (bytes * n)
  gpr : ∀ r, r ≠ .rsi → t.vg.gpr r = s₀.vg.gpr r
  ctr : t.vg.vy count = bcast (BitVec.ofNat 64 n)
  held : ∀ c (h : c < rs.length), t.vg.vy rs[c] =
    if sel c < n then chunk s₀ (s₀.vg.gpr .rsi + BitVec.ofNat 64 (bytes * sel c + off + 32 * c)) else s₀.vg.vy rs[c]
  other : ∀ r, r ∉ rs → r ≠ tmp → r ≠ count → t.vg.vy r = s₀.vg.vy r
  keep : Keep s₀ t

theorem Gathered.zero {s₀ : S} {bytes off : Nat} {sel : Nat → Nat} {rs : List VReg} {count tmp : VReg}
    (h : s₀.vg.vy count = bcast 0) : Gathered s₀ bytes off sel rs count tmp 0 s₀ :=
  ⟨by simp, fun _ _ => rfl, h, fun c hc => by simp, fun _ _ _ _ => rfl, Keep.refl s₀⟩

/-- A pass over the 32 entries, from a body that steps its invariant. -/
theorem pass_run {body : List Ins} (P : Nat → S → Prop) (s₀ : S) (h0 : P 0 s₀)
    (hb : ∀ n t, n < 32 → P n t →
      ∃ t' tr, execBlock I body t = some (t', tr) ∧ t'.vg.zf = some (decide (n + 1 = 32)) ∧ P (n + 1) t') :
    ∃ t tr, Exec I (pass body) s₀ tr t ∧ P 32 t := by
  obtain ⟨t, tr, hx, hP⟩ := loop_run (body := .seq (.block [.align 32]) (.block body)) (c := .vg .ne) P
    (· < 32) (fun n => !decide (n + 1 = 32))
    (fun n t hP hn => by
      obtain ⟨t', tr, e, hz, hP'⟩ := hb n t hn hP
      exact ⟨t', _, Exec.seq (Exec.block rfl) (Exec.block e), by show t'.vg.zf.map (!·) = _; rw [hz]; rfl, hP'⟩)
    31 0 s₀ h0 (fun i hi => show 0 + i < 32 by omega) (fun i hi => by simp; omega) (by decide)
  exact ⟨t, tr, hx, hP⟩

/-- `rsi` at entry `n + 1` is the table's end just when `n + 1` is 32. -/
theorem end_eq (x : Addr) (bytes n : Nat) (hb : bytes = 512 ∨ bytes = 640) (hn : n < 32) :
    (x + BitVec.ofNat 64 (bytes * 32) - (x + BitVec.ofNat 64 (bytes * (n + 1))) == 0) = decide (n + 1 = 32) := by
  rw [rind.asm.add_sub_add]
  rcases hb with rfl | rfl <;> interval_cases n <;> rfl

/-! ## The passes' bodies -/

theorem regs_nodup : regs.Nodup := by decide

/-- The entry piece `c` comes from: `i` for the first value's `V` vectors, `j` for the second's. -/
def sel (V i j c : Nat) : Nat := if c < V then i else j

/-- Before entry `n`'s blend, a register holds the gathered piece once the
pass has reached its entry; after it, once the pass has passed it. -/
theorem held_step {α : Type} (e n : Nat) (hit then_ old : α) :
    (if e = n then hit else if e < n then then_ else old) =
      if e < n + 1 then (if e = n then hit else then_) else old := by
  by_cases h : e = n
  · rw [if_pos h, if_pos (by omega), if_pos h]
  · rw [if_neg h, if_neg h]
    by_cases h' : e < n
    · rw [if_pos h', if_pos (by omega)]
    · rw [if_neg h', if_neg (by omega)]

theorem body30_run (s₀ t : S) (x y : BitVec 64) (n : Nat) (hx : x.toNat < 32) (hy : y.toNat < 32) (hn : n < 32)
    (h28 : s₀.vg.vy (.hi .xmm28) = bcast x) (h29 : s₀.vg.vy (.hi .xmm29) = bcast y)
    (h30 : s₀.vg.vy (.hi .xmm30) = bcast 1)
    (hrax : s₀.vg.gpr .rax = s₀.vg.gpr .rsi + BitVec.ofNat 64 (512 * 32))
    (htab : InRegions (s₀.vg.rd ++ s₀.vg.wr) (s₀.vg.gpr .rsi) (512 * 32))
    (G : Gathered s₀ 512 0 (sel 8 x.toNat y.toNat) regs (.hi .xmm27) (.hi .xmm26) n t) :
    ∃ t' tr, execBlock I body30 t = some (t', tr) ∧ t'.vg.zf = some (decide (n + 1 = 32)) ∧
      Gathered s₀ 512 0 (sel 8 x.toNat y.toNat) regs (.hi .xmm27) (.hi .xmm26) (n + 1) t' := by
  have v28 : t.vg.vy (.hi .xmm28) = bcast x := (G.other _ (by decide) (by decide) (by decide)).trans h28
  have v29 : t.vg.vy (.hi .xmm29) = bcast y := (G.other _ (by decide) (by decide) (by decide)).trans h29
  have v30 : t.vg.vy (.hi .xmm30) = bcast 1 := (G.other _ (by decide) (by decide) (by decide)).trans h30
  -- The compares set `k1` where the counter is `i` and `k2` where it is `j`.
  let t₁ : S := { t with k := fun k' => if k' = .k2 then (if y = BitVec.ofNat 64 n then 15 else 0)
    else if k' = .k1 then (if x = BitVec.ofNat 64 n then 15 else 0) else t.k k' }
  have e₁ : execBlock I [.vpcmpqEq .k1 (.hi .xmm28) (.hi .xmm27), .vpcmpqEq .k2 (.hi .xmm29) (.hi .xmm27)] t =
      some (t₁, []) := by
    rw [execBlock_acc]
    simp only [execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs, v28, v29, G.ctr, cmpMask_bcast,
      Option.map_some, List.map_nil, List.append_nil]
    rfl
  have hk1 : t₁.k .k1 = if x = BitVec.ofNat 64 n then 15 else 0 := by simp [t₁]
  have hk2 : t₁.k .k2 = if y = BitVec.ofNat 64 n then 15 else 0 := by simp [t₁]
  have hr₁ : ∀ off c, off + 32 * c + 32 ≤ 512 →
      InRegions (t₁.vg.rd ++ t₁.vg.wr) (t₁.vg.gpr .rsi + BitVec.ofNat 64 (off + 32 * c)) 32 := fun off c h => by
    show InRegions (t.vg.rd ++ t.vg.wr) (t.vg.gpr .rsi + _) 32
    rw [G.keep.rd, G.keep.wr, G.rsi, addr_off]
    exact inRegions_sub htab (by omega)
  have n26 : VReg.hi .xmm26 ∉ regs := by decide
  have n27 : VReg.hi .xmm27 ∉ regs := by decide
  -- The blends.
  obtain ⟨tr₁, t₂, ex₁, R₁, hv₁, ho₁⟩ := blends_run (.hi .xmm26) .k1 (x = BitVec.ofNat 64 n) (regs.take 8) 0 t₁
    (by decide) (by decide) hk1 (fun c hc => hr₁ 0 c (by simp [regs] at hc; omega))
  obtain ⟨tr₂, t₃, ex₂, R₂, hv₂, ho₂⟩ := blends_run (.hi .xmm26) .k2 (y = BitVec.ofNat 64 n) (regs.drop 8) 256 t₂
    (by decide) (by decide) (by rw [R₁.k]; exact hk2)
    (fun c hc => by rw [R₁.keep.rd, R₁.keep.wr, R₁.gpr]; exact hr₁ 256 c (by simp [regs] at hc; omega))
  -- The step.
  obtain ⟨t₄, es, hrsi, hgpr, hcnt, hvo, hzf, K⟩ := step_run (.hi .xmm27) (.hi .xmm30) 512 t₃
  have g₃ : t₃.vg.gpr = t.vg.gpr := R₂.gpr.trans R₁.gpr
  have rsi₄ : t₄.vg.gpr .rsi = s₀.vg.gpr .rsi + BitVec.ofNat 64 (512 * (n + 1)) := by
    rw [hrsi, g₃, G.rsi, show (BitVec.ofNat 32 512).signExtend 64 = BitVec.ofNat 64 512 by decide, addr_off,
      show 512 * n + 512 = 512 * (n + 1) by ring]
  have c₃ : ∀ r, r ∉ regs → r ≠ .hi .xmm26 → t₃.vg.vy r = t.vg.vy r := fun r h₁ h₂ =>
    (ho₂ r (fun h => h₁ (List.mem_of_mem_drop h)) h₂).trans (ho₁ r (fun h => h₁ (List.mem_of_mem_take h)) h₂)
  refine ⟨t₄, _, app (app (app e₁ ex₁) ex₂) es, ?_,
    ⟨rsi₄, fun r hr => by rw [hgpr r hr, congrFun g₃ r, G.gpr r hr], ?_, fun c hc => ?_,
      fun r h₁ h₂ h₃ => by rw [hvo r h₃, c₃ r h₁ h₂]; exact G.other r h₁ h₂ h₃,
      G.keep.trans ((⟨rfl, rfl, rfl, rfl, rfl⟩ : Keep t t₁).trans (R₁.keep.trans (R₂.keep.trans K)))⟩⟩
  · rw [hzf, rsi₄, congrFun g₃ .rax, G.gpr _ (by decide), hrax, end_eq _ 512 n (.inl rfl) hn]
  · rw [hcnt, c₃ _ n27 (by decide), c₃ _ (by decide) (by decide), G.ctr, v30, bcast_add, ofNat_succ]
  · have hc16 : c < 16 := hc
    have hm := List.getElem_mem hc
    rw [hvo _ (fun e => n27 (e ▸ hm))]
    by_cases h8 : c < 8
    · have a := hv₁ c (by simp [regs]; omega)
      rw [List.getElem_take] at a
      rw [ho₂ _ (not_mem_drop regs_nodup hc h8) (fun e => n26 (e ▸ hm)), a]
      show (if x = BitVec.ofNat 64 n then chunk t _ else t.vg.vy (regs[c]'hc)) = _
      simp only [G.held c hc, idx_eq _ _ (show n < 2 ^ 64 by omega)]
      simp only [sel, h8, ite_true]
      rw [held_step]
      congr 1
      split_ifs with h
      · subst h
        simp only [chunk]
        rw [G.keep.mem, G.rsi, addr_off, show 512 * x.toNat + (0 + 32 * c) = 512 * x.toNat + 0 + 32 * c by omega]
      · rfl
    · obtain ⟨d, rfl⟩ : ∃ d, c = 8 + d := ⟨c - 8, by omega⟩
      have a := hv₂ d (by simp [regs]; omega)
      rw [List.getElem_drop] at a
      rw [a, R₁.gpr]
      show (if y = BitVec.ofNat 64 n then t₂.vg.mem.readW (t.vg.gpr .rsi + _) 256 else t₂.vg.vy (regs[8 + d]'hc)) = _
      simp only [ho₁ _ (not_mem_take regs_nodup hc (by omega)) (fun e => n26 (e ▸ hm)), R₁.keep.mem]
      show (if y = BitVec.ofNat 64 n then t.vg.mem.readW _ 256 else t.vg.vy (regs[8 + d]'hc)) = _
      simp only [G.held _ hc, idx_eq _ _ (show n < 2 ^ 64 by omega)]
      simp only [sel, show ¬ 8 + d < 8 by omega, ite_false]
      rw [held_step]
      congr 1
      split_ifs with h
      · subst h
        simp only [chunk]
        rw [G.keep.mem, G.rsi, addr_off,
          show 512 * y.toNat + (256 + 32 * d) = 512 * y.toNat + 0 + 32 * (8 + d) by omega]
      · rfl

theorem body40_run (index : VReg) (hidx : index = .hi .xmm22 ∨ index = .hi .xmm23) (off : Nat)
    (hoff : off = 0 ∨ off = 320) (s₀ t : S) (x : BitVec 64) (n : Nat) (hx : x.toNat < 32) (hn : n < 32)
    (hi : s₀.vg.vy index = bcast x) (h24 : s₀.vg.vy (.hi .xmm24) = bcast 1)
    (hrax : s₀.vg.gpr .rax = s₀.vg.gpr .rsi + BitVec.ofNat 64 (640 * 32))
    (htab : InRegions (s₀.vg.rd ++ s₀.vg.wr) (s₀.vg.gpr .rsi) (640 * 32))
    (G : Gathered s₀ 640 off (fun _ => x.toNat) regs40 (.hi .xmm21) (.hi .xmm20) n t) :
    ∃ t' tr, execBlock I (body40 index off) t = some (t', tr) ∧ t'.vg.zf = some (decide (n + 1 = 32)) ∧
      Gathered s₀ 640 off (fun _ => x.toNat) regs40 (.hi .xmm21) (.hi .xmm20) (n + 1) t' := by
  have nI : index ∉ regs40 ∧ index ≠ .hi .xmm20 ∧ index ≠ .hi .xmm21 := by rcases hidx with rfl | rfl <;> decide
  have vi : t.vg.vy index = bcast x := (G.other _ nI.1 nI.2.1 nI.2.2).trans hi
  have v24 : t.vg.vy (.hi .xmm24) = bcast 1 := (G.other _ (by decide) (by decide) (by decide)).trans h24
  let t₁ : S := { t with k := fun k' => if k' = .k1 then (if x = BitVec.ofNat 64 n then 15 else 0) else t.k k' }
  have e₁ : execBlock I [.vpcmpqEq .k1 index (.hi .xmm21)] t = some (t₁, []) := by
    rw [execBlock_acc]
    simp only [execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs, vi, G.ctr, cmpMask_bcast,
      Option.map_some, List.map_nil, List.append_nil]
    rfl
  have hk1 : t₁.k .k1 = if x = BitVec.ofNat 64 n then 15 else 0 := by simp [t₁]
  have n20 : VReg.hi .xmm20 ∉ regs40 := by decide
  have n21 : VReg.hi .xmm21 ∉ regs40 := by decide
  obtain ⟨tr₁, t₂, ex₁, R₁, hv₁, ho₁⟩ := blends_run (.hi .xmm20) .k1 (x = BitVec.ofNat 64 n) regs40 off t₁
    (by decide) (by decide) hk1 (fun c hc => by
      show InRegions (t.vg.rd ++ t.vg.wr) (t.vg.gpr .rsi + _) 32
      rw [G.keep.rd, G.keep.wr, G.rsi, addr_off]
      exact inRegions_sub htab (by simp [regs40, regs] at hc; omega))
  obtain ⟨t₄, es, hrsi, hgpr, hcnt, hvo, hzf, K⟩ := step_run (.hi .xmm21) (.hi .xmm24) 640 t₂
  have g₂ : t₂.vg.gpr = t.vg.gpr := R₁.gpr
  have rsi₄ : t₄.vg.gpr .rsi = s₀.vg.gpr .rsi + BitVec.ofNat 64 (640 * (n + 1)) := by
    rw [hrsi, g₂, G.rsi, show (BitVec.ofNat 32 640).signExtend 64 = BitVec.ofNat 64 640 by decide, addr_off,
      show 640 * n + 640 = 640 * (n + 1) by ring]
  refine ⟨t₄, _, app (app e₁ ex₁) es, ?_,
    ⟨rsi₄, fun r hr => by rw [hgpr r hr, congrFun g₂ r, G.gpr r hr], ?_, fun c hc => ?_,
      fun r h₁ h₂ h₃ => by rw [hvo r h₃, ho₁ r h₁ h₂]; exact G.other r h₁ h₂ h₃,
      G.keep.trans ((⟨rfl, rfl, rfl, rfl, rfl⟩ : Keep t t₁).trans (R₁.keep.trans K))⟩⟩
  · rw [hzf, rsi₄, congrFun g₂ .rax, G.gpr _ (by decide), hrax, end_eq _ 640 n (.inr rfl) hn]
  · rw [hcnt, ho₁ _ n21 (by decide), ho₁ _ (by decide) (by decide)]
    show lanes256 XBinOp.paddq.eval (t.vg.vy (.hi .xmm21)) (t.vg.vy (.hi .xmm24)) = _
    rw [G.ctr, v24, bcast_add, ofNat_succ]
  · have hm := List.getElem_mem hc
    rw [hvo _ (fun e => n21 (e ▸ hm)), hv₁ c hc]
    show (if x = BitVec.ofNat 64 n then t.vg.mem.readW (t.vg.gpr .rsi + _) 256 else t.vg.vy (regs40[c]'hc)) = _
    simp only [G.held c hc, idx_eq _ _ (show n < 2 ^ 64 by omega)]
    rw [held_step]
    congr 1
    split_ifs with h
    · subst h
      simp only [chunk]
      rw [G.keep.mem, G.rsi, addr_off, show 640 * x.toNat + (off + 32 * c) = 640 * x.toNat + off + 32 * c by omega]
    · rfl

/-! ## Setup -/

theorem gpr_setVy (g : VG.X86_64.State) (r : VReg) (v : BitVec 256) : (g.setVy r v).gpr = g.gpr := by
  cases r <;> rfl

theorem vy_setV_hi (g : VG.X86_64.State) (len : VLen) (r : XReg) (a b : BitVec 128) (h : HReg) :
    (g.setV len r a b).vy (.hi h) = g.vy (.hi h) := rfl

theorem vy_xor0 (g : VG.X86_64.State) :
    (g.setV .l128 .xmm0 (VBinOp.vpxor.sse.eval (g.lane .xmm0 0) (g.lane .xmm0 0))
      (VBinOp.vpxor.sse.eval (g.lane .xmm0 1) (g.lane .xmm0 1))).vy (.lo .xmm0) = bcast 0 := by
  simp only [State.setV, State.vy, State.ymm, VBinOp.sse, XBinOp.eval, BitVec.xor_self, ite_true]
  rfl

theorem gpr_setReg (g : VG.X86_64.State) (r : Reg) (v : BitVec 64) (x : Reg) :
    (g.setReg r v).gpr x = if x = r then v else g.gpr x := rfl

theorem gpr_setV (g : VG.X86_64.State) (len : VLen) (r : XReg) (a b : BitVec 128) : (g.setV len r a b).gpr = g.gpr :=
  rfl

/-- The register writes leave memory, the regions and MXCSR. -/
structure Mid (g g' : VG.X86_64.State) : Prop where
  mem : g'.mem = g.mem
  rd : g'.rd = g.rd
  wr : g'.wr = g.wr
  mxcsr : g'.mxcsr = g.mxcsr

theorem Mid.refl (g : VG.X86_64.State) : Mid g g := ⟨rfl, rfl, rfl, rfl⟩

theorem Mid.setVy {g g' : VG.X86_64.State} (h : Mid g g') (r : VReg) (v : BitVec 256) : Mid g (g'.setVy r v) := by
  cases r <;> exact ⟨h.mem, h.rd, h.wr, h.mxcsr⟩

theorem Mid.setReg {g g' : VG.X86_64.State} (h : Mid g g') (r : Reg) (v : BitVec 64) : Mid g (g'.setReg r v) :=
  ⟨h.mem, h.rd, h.wr, h.mxcsr⟩

theorem Mid.setV {g g' : VG.X86_64.State} (h : Mid g g') (len : VLen) (r : XReg) (a b : BitVec 128) :
    Mid g (g'.setV len r a b) :=
  ⟨h.mem, h.rd, h.wr, h.mxcsr⟩

theorem Mid.keep {s : S} {g : VG.X86_64.State} (h : Mid s.vg g) : Keep s { s with vg := g } :=
  ⟨rfl, h.mem, h.rd, h.wr, h.mxcsr⟩

theorem static_ones : static256 ones = some (bcast 1) := rfl

theorem ofInt_lit16384 : BitVec.ofInt 64 16384 = BitVec.ofNat 64 (512 * 32) := rfl

theorem ofInt_lit20480 : BitVec.ofInt 64 20480 = BitVec.ofNat 64 (640 * 32) := rfl

/-- `zeros rs` copies `ymm0` into each register of `rs`. By induction, so the
kernel never unfolds the whole chain of register writes at once. -/
theorem zeros_run : ∀ (rs : List VReg) (s : S), .lo .xmm0 ∉ rs →
    ∃ s', execBlock I (zeros rs) s = some (s', []) ∧ Rest s s' ∧
      (∀ r ∈ rs, s'.vg.vy r = s.vg.vy (.lo .xmm0)) ∧ (∀ r, r ∉ rs → s'.vg.vy r = s.vg.vy r)
  | [], s, _ => ⟨s, rfl, Rest.refl s, fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl⟩
  | r :: rs, s, h0 => by
    have hr0 : r ≠ .lo .xmm0 := fun e => h0 (e ▸ List.mem_cons_self)
    let s₁ : S := { s with vg := s.vg.setVy r (s.vg.vy (.lo .xmm0)) }
    have e : execBlock I (zeros (r :: rs)) s = execBlock I (zeros rs) s₁ := by
      rw [execBlock_acc, execBlock_acc]
      simp only [zeros, List.map_cons, execAcc_cons, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec,
        VG.X86_64.addrs, Option.map_some, EOp.exec, List.map_nil, List.append_nil]
      rfl
    have x0 : s₁.vg.vy (.lo .xmm0) = s.vg.vy (.lo .xmm0) := by
      simp only [s₁, vy_setVy, hr0.symm, ite_false]
    obtain ⟨s', ex, rest, hin, hout⟩ := zeros_run rs s₁ fun h => h0 (List.mem_cons_of_mem _ h)
    refine ⟨s', e.trans ex, (rest_setVy s r _).trans rest, fun x hx => ?_, fun x hx => ?_⟩
    · by_cases hxr : x ∈ rs
      · rw [hin x hxr, x0]
      · have : x = r := by simpa [hxr] using hx
        subst this
        rw [hout x hxr]
        simp only [s₁, vy_setVy, ite_true]
    · have h₁ : x ≠ r := fun e => hx (e ▸ List.mem_cons_self)
      have h₂ : x ∉ rs := fun h => hx (List.mem_cons_of_mem _ h)
      rw [hout x h₂]
      simp only [s₁, vy_setVy, h₁, ite_false]

/-- One instruction, as a block. -/
theorem one {i : Ins} {s t : S} (h : Rind.X86_64.exec i s = some t) :
    execBlock I [i] s = some (t, (Rind.X86_64.addrs i s).map .addr) := by
  rw [execBlock_acc, execAcc_cons, h, execAcc_nil, List.nil_append]

/-- One vector register write. The setup runs one instruction at a time,
each from an opaque state, so the kernel never checks a term holding the
whole chain of writes: Lean's kernel replay took hours on that chain. -/
theorem stepVy {i : Ins} {s : S} {d : VReg} {v : BitVec 256}
    (h : Rind.X86_64.exec i s = some { s with vg := s.vg.setVy d v }) :
    ∃ t tr, execBlock I [i] s = some (t, tr) ∧ Rest s t ∧ ∀ r, t.vg.vy r = if r = d then v else s.vg.vy r :=
  ⟨_, _, one h, rest_setVy s d v, fun r => vy_setVy _ _ _ _⟩

/-- One general register write. -/
theorem stepReg {i : Ins} {s : S} {d : Reg} {v : BitVec 64}
    (h : Rind.X86_64.exec i s = some { s with vg := s.vg.setReg d v }) :
    ∃ t tr, execBlock I [i] s = some (t, tr) ∧ Keep s t ∧ (∀ r, t.vg.vy r = s.vg.vy r) ∧
      ∀ r, t.vg.gpr r = if r = d then v else s.vg.gpr r :=
  ⟨_, _, one h, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun r => vy_setReg _ _ _ _, fun r => gpr_setReg _ _ _ _⟩

/-- `vpxor xmm0, xmm0, xmm0`. -/
theorem stepXor (s : S) :
    ∃ t tr, execBlock I [.vg (.vop (.vbin .vpxor .l128 .xmm0 .xmm0 .xmm0))] s = some (t, tr) ∧ Keep s t ∧
      t.vg.gpr = s.vg.gpr ∧ t.vg.vy (.lo .xmm0) = bcast 0 ∧ ∀ h, t.vg.vy (.hi h) = s.vg.vy (.hi h) :=
  ⟨_, _, one rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, vy_xor0 _, fun _ => rfl⟩

/-- `endbr64`. -/
theorem stepEndbr (s : S) : execBlock I [.endbr64] s = some (s, []) := one rfl

/-- The 3k setup: the step, the indices and the counter, and the table's end in `rax`. -/
theorem init30_run (s : S) : ∃ s₀ tr, execBlock I init30 s = some (s₀, tr) ∧
    s₀.vg.gpr .rax = s.vg.gpr .rsi + BitVec.ofNat 64 (512 * 32) ∧ (∀ r, r ≠ .rax → s₀.vg.gpr r = s.vg.gpr r) ∧
    s₀.vg.vy (.hi .xmm27) = bcast 0 ∧ s₀.vg.vy (.hi .xmm28) = bcast (s.vg.gpr .rdx) ∧
    s₀.vg.vy (.hi .xmm29) = bcast (s.vg.gpr .rcx) ∧ s₀.vg.vy (.hi .xmm30) = bcast 1 ∧ Keep s s₀ := by
  obtain ⟨s₂, t₂, e₂, R₂, v₂⟩ := stepVy (i := .rip (.vmovdqa64 (.hi .xmm30)) onesName ones) (s := s) (d := .hi .xmm30) (v := bcast 1)
    (by simp only [Rind.X86_64.exec, static_ones, Option.map_some])
  obtain ⟨s₃, t₃, e₃, R₃, v₃⟩ := stepVy (i := .vpbroadcastqR (.hi .xmm28) .rdx) (s := s₂)
    (v := bcast (s.vg.gpr .rdx)) (by rw [← R₂.gpr]; rfl)
  obtain ⟨s₄, t₄, e₄, R₄, v₄⟩ := stepVy (i := .vpbroadcastqR (.hi .xmm29) .rcx) (s := s₃)
    (v := bcast (s.vg.gpr .rcx)) (by rw [← R₂.gpr, ← R₃.gpr]; rfl)
  obtain ⟨s₅, t₅, e₅, K₅, v₅, g₅⟩ := stepReg (i := .lea .rax (m .rsi 16384)) (s := s₄) (d := .rax)
    (v := s.vg.gpr .rsi + BitVec.ofNat 64 (512 * 32)) (by rw [← R₂.gpr, ← R₃.gpr, ← R₄.gpr]; rfl)
  obtain ⟨s₆, t₆, e₆, K₆, g₆, x₆, v₆⟩ := stepXor s₅
  obtain ⟨s₇, e₇, R, zin, zout⟩ := zeros_run (.hi .xmm27 :: regs.drop 1) s₆ (by decide)
  have e := app (stepEndbr s) (app e₂ (app e₃ (app e₄ (app e₅ (app e₆ e₇)))))
  have hi (h : HReg) (n : .hi h ∉ .hi .xmm27 :: regs.drop 1) : s₇.vg.vy (.hi h) = s₅.vg.vy (.hi h) := by
    rw [zout _ n, v₆]
  have gpr (r : Reg) : s₇.vg.gpr r = s₅.vg.gpr r := by rw [R.gpr, g₆]
  refine ⟨s₇, _, e, ?_, fun r hr => ?_, ?_, ?_, ?_, ?_,
    R₂.keep.trans (R₃.keep.trans (R₄.keep.trans (K₅.trans (K₆.trans R.keep))))⟩
  · rw [gpr, g₅, if_pos rfl]
  · rw [gpr, g₅, if_neg hr, R₄.gpr, R₃.gpr, R₂.gpr]
  · rw [zin _ List.mem_cons_self, x₆]
  · rw [hi _ (by decide), v₅, v₄, if_neg (by decide), v₃, if_pos rfl]
  · rw [hi _ (by decide), v₅, v₄, if_pos rfl]
  · rw [hi _ (by decide), v₅, v₄, if_neg (by decide), v₃, if_neg (by decide), v₂, if_pos rfl]

/-- The 4k setup: the step, the indices and the counter, the table's end in
`rax` and its start in `r10`. -/
theorem init40_run (s : S) : ∃ s₀ tr, execBlock I init40 s = some (s₀, tr) ∧
    s₀.vg.gpr .rax = s.vg.gpr .rsi + BitVec.ofNat 64 (640 * 32) ∧ s₀.vg.gpr .r10 = s.vg.gpr .rsi ∧
    (∀ r, r ≠ .rax → r ≠ .r10 → s₀.vg.gpr r = s.vg.gpr r) ∧
    s₀.vg.vy (.hi .xmm21) = bcast 0 ∧ s₀.vg.vy (.hi .xmm22) = bcast (s.vg.gpr .rdx) ∧
    s₀.vg.vy (.hi .xmm23) = bcast (s.vg.gpr .rcx) ∧ s₀.vg.vy (.hi .xmm24) = bcast 1 ∧ Keep s s₀ := by
  obtain ⟨s₂, t₂, e₂, R₂, v₂⟩ := stepVy (i := .rip (.vmovdqa64 (.hi .xmm24)) onesName ones) (s := s) (d := .hi .xmm24) (v := bcast 1)
    (by simp only [Rind.X86_64.exec, static_ones, Option.map_some])
  obtain ⟨s₃, t₃, e₃, R₃, v₃⟩ := stepVy (i := .vpbroadcastqR (.hi .xmm22) .rdx) (s := s₂)
    (v := bcast (s.vg.gpr .rdx)) (by rw [← R₂.gpr]; rfl)
  obtain ⟨s₄, t₄, e₄, R₄, v₄⟩ := stepVy (i := .vpbroadcastqR (.hi .xmm23) .rcx) (s := s₃)
    (v := bcast (s.vg.gpr .rcx)) (by rw [← R₂.gpr, ← R₃.gpr]; rfl)
  obtain ⟨s₅, t₅, e₅, K₅, v₅, g₅⟩ := stepReg (i := .lea .rax (m .rsi 20480)) (s := s₄) (d := .rax)
    (v := s.vg.gpr .rsi + BitVec.ofNat 64 (640 * 32)) (by rw [← R₂.gpr, ← R₃.gpr, ← R₄.gpr]; rfl)
  obtain ⟨s₆, t₆, e₆, K₆, v₆, g₆⟩ := stepReg (i := .vg (.mov .r10 (.reg .rsi))) (s := s₅) (d := .r10)
    (v := s.vg.gpr .rsi) (by
      rw [show s.vg.gpr .rsi = s₅.vg.gpr .rsi by rw [g₅, if_neg (by decide), R₄.gpr, R₃.gpr, R₂.gpr]]
      rfl)
  obtain ⟨s₇, t₇, e₇, K₇, g₇, x₇, v₇⟩ := stepXor s₆
  obtain ⟨s₈, e₈, R, -, zout⟩ := zeros_run (regs40.drop 1) s₇ (by decide)
  -- The counter is zeroed last, by `vpxorq`.
  obtain ⟨s₉, t₉, e₉, R₉, v₉⟩ := stepVy (i := .vg (.eop (.bin .vpxorq (.hi .xmm21) (.hi .xmm21) (.hi .xmm21))))
    (s := s₈) (v := bcast 0) (by
      simp only [Rind.X86_64.exec, VG.X86_64.exec, Option.map_some, EOp.exec, EBinOp.sse, lanes_xor_self]
      rfl)
  have e := app (app (stepEndbr s) (app e₂ (app e₃ (app e₄ (app e₅ (app e₆ (app e₇ e₈))))))) e₉
  have hi (h : HReg) (n : .hi h ∉ regs40.drop 1) (n' : h ≠ .xmm21) : s₉.vg.vy (.hi h) = s₆.vg.vy (.hi h) := by
    rw [v₉, if_neg (by simpa using n'), zout _ n, v₇]
  have gpr (r : Reg) : s₉.vg.gpr r = s₆.vg.gpr r := by rw [R₉.gpr, R.gpr, g₇]
  refine ⟨s₉, _, e, ?_, ?_, fun r h₁ h₂ => ?_, ?_, ?_, ?_, ?_,
    R₂.keep.trans (R₃.keep.trans (R₄.keep.trans (K₅.trans (K₆.trans (K₇.trans (R.keep.trans R₉.keep))))))⟩
  · rw [gpr, g₆, if_neg (by decide), g₅, if_pos rfl]
  · rw [gpr, g₆, if_pos rfl]
  · rw [gpr, g₆, if_neg h₂, g₅, if_neg h₁, R₄.gpr, R₃.gpr, R₂.gpr]
  · rw [v₉, if_pos rfl]
  · rw [hi _ (by decide) (by decide), v₆, v₅, v₄, if_neg (by decide), v₃, if_pos rfl]
  · rw [hi _ (by decide) (by decide), v₆, v₅, v₄, if_pos rfl]
  · rw [hi _ (by decide) (by decide), v₆, v₅, v₄, if_neg (by decide), v₃, if_neg (by decide), v₂, if_pos rfl]

/-- Between the 4k passes: `rsi` back to `r10` and the counter zeroed. -/
theorem mid40_run (t : S) : ∃ t' tr, execBlock I mid40 t = some (t', tr) ∧
    t'.vg.gpr .rsi = t.vg.gpr .r10 ∧ (∀ r, r ≠ .rsi → t'.vg.gpr r = t.vg.gpr r) ∧
    t'.vg.vy (.hi .xmm21) = bcast 0 ∧ (∀ r, r ≠ .hi .xmm21 → t'.vg.vy r = t.vg.vy r) ∧ Keep t t' := by
  refine ⟨?t', ?tr, ?e, ?_⟩
  case e =>
    rw [execBlock_acc]
    simp only [mid40, execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec,
      VG.X86_64.addrs, readSrc, srcAddrs, Option.map_some, EOp.exec]
    rfl
  refine ⟨?_, fun r hr => ?_, ?_, fun r hr => ?_, Mid.keep ?_⟩
  · simp only [EOp.exec, gpr_setVy, gpr_setReg, ite_true]
  · simp only [EOp.exec, gpr_setVy, gpr_setReg, hr, ite_false]
  · simp only [EOp.exec, EBinOp.sse, vy_setVy, ite_true, lanes_xor_self]; rfl
  · simp only [EOp.exec, EBinOp.sse, vy_setVy, vy_setReg, hr, ite_false]
  · exact (Mid.refl _).setReg _ _ |>.setVy _ _

/-! ## The routines -/

/-- What the gathers need: indices below 32; the table's 32 entries of
`bytes` bytes readable at `rsi`; the two values' `2V` vectors writable at
`rdi`; and the return address outside them. -/
structure Pre (V bytes : Nat) (s : S) : Prop where
  i : (s.vg.gpr .rdx).toNat < 32
  j : (s.vg.gpr .rcx).toNat < 32
  table : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rsi) (bytes * 32)
  out : InRegions s.vg.wr (s.vg.gpr .rdi) (64 * V)
  ret : ∀ c < 8, 64 * V ≤ (s.vg.gpr .rsp + BitVec.ofNat 64 c - s.vg.gpr .rdi).toNat

/-- What they ensure: output vector `c` is the table's piece `c` of entry
`i` for the first value's `V` vectors and of entry `j` for the second's;
memory past the output is unchanged; and so are the general registers but
`rax`, `rsi` and `r10`, what the System V ABI makes the callee keep, and the
regions. -/
structure Post (V bytes : Nat) (s s' : S) : Prop where
  out : ∀ c < 2 * V, s'.vg.mem.readW (s.vg.gpr .rdi + BitVec.ofNat 64 (32 * c)) 256 =
    s.vg.mem.readW (s.vg.gpr .rsi +
      BitVec.ofNat 64 (bytes * sel V (s.vg.gpr .rdx).toNat (s.vg.gpr .rcx).toNat c + 32 * c)) 256
  mem : ∀ y, 64 * V ≤ (y - s.vg.gpr .rdi).toNat → s'.vg.mem y = s.vg.mem y
  gpr : ∀ r, r ≠ .rax → r ≠ .rsi → r ≠ .r10 → s'.vg.gpr r = s.vg.gpr r
  abi : abiPreserved s.vg s'.vg
  rd : s'.vg.rd = s.vg.rd
  wr : s'.vg.wr = s.vg.wr

theorem post_of (V bytes : Nat) (s s' : S)
    (hret : ∀ c < 8, 64 * V ≤ (s.vg.gpr .rsp + BitVec.ofNat 64 c - s.vg.gpr .rdi).toNat)
    (out : ∀ c < 2 * V, s'.vg.mem.readW (s.vg.gpr .rdi + BitVec.ofNat 64 (32 * c)) 256 =
      s.vg.mem.readW (s.vg.gpr .rsi +
        BitVec.ofNat 64 (bytes * sel V (s.vg.gpr .rdx).toNat (s.vg.gpr .rcx).toNat c + 32 * c)) 256)
    (mem : ∀ y, 64 * V ≤ (y - s.vg.gpr .rdi).toNat → s'.vg.mem y = s.vg.mem y)
    (gpr : ∀ r, r ≠ .rax → r ≠ .rsi → r ≠ .r10 → s'.vg.gpr r = s.vg.gpr r)
    (rd : s'.vg.rd = s.vg.rd) (wr : s'.vg.wr = s.vg.wr) (mxcsr : s'.vg.mxcsr = s.vg.mxcsr) : Post V bytes s s' := by
  refine ⟨out, mem, gpr, ⟨fun r hr => ?_, ?_, by rw [mxcsr]⟩, rd, wr⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact gpr _ (by decide) (by decide) (by decide)
  · simp only [Mem.readW]
    congr 1
    apply read_congr
    intro c hc
    exact mem _ (hret c (by omega))

theorem correct30 (s : S) (P : Pre 8 512 s) : ∃ tr s', Exec I x30 s tr s' ∧ Post 8 512 s s' := by
  obtain ⟨s₀, tr₀, e₀, rax₀, gpr₀, c27, c28, c29, c30, K₀⟩ := init30_run s
  have rsi₀ : s₀.vg.gpr .rsi = s.vg.gpr .rsi := gpr₀ _ (by decide)
  have rdi₀ : s₀.vg.gpr .rdi = s.vg.gpr .rdi := gpr₀ _ (by decide)
  have tab₀ : InRegions (s₀.vg.rd ++ s₀.vg.wr) (s₀.vg.gpr .rsi) (512 * 32) := by
    rw [K₀.rd, K₀.wr, rsi₀]; exact P.table
  obtain ⟨s₁, tr₁, x₁, G⟩ := pass_run (body := body30)
    (fun n t => Gathered s₀ 512 0 (sel 8 (s.vg.gpr .rdx).toNat (s.vg.gpr .rcx).toNat) regs (.hi .xmm27) (.hi .xmm26)
      n t)
    s₀ (Gathered.zero c27)
    (fun n t hn G => body30_run s₀ t _ _ n P.i P.j hn c28 c29 c30 (by rw [rax₀, rsi₀]) tab₀ G)
  have rdi₁ : s₁.vg.gpr .rdi = s.vg.gpr .rdi := (G.gpr _ (by decide)).trans rdi₀
  obtain ⟨tr₂, e₂⟩ := stores_run regs 0 s₁ (fun c hc => by
    rw [G.keep.wr, K₀.wr, rdi₁]; exact inRegions_sub P.out (by simp [regs] at hc; omega))
  refine ⟨_, _, Exec.seq (Exec.block e₀) (Exec.seq x₁ (Exec.block e₂)),
    post_of 8 512 s _ P.ret (fun c hc => ?_) (fun y hy => ?_) (fun r h₁ h₂ h₃ => ?_)
      ((G.keep.rd).trans K₀.rd) ((G.keep.wr).trans K₀.wr) ((G.keep.mxcsr).trans K₀.mxcsr)⟩
  · have hc' : c < regs.length := by simp [regs]; omega
    have r := storeMem_read (s₁.vg.gpr .rdi) (regs.map s₁.vg.vy) s₁.vg.mem 0 c (by simpa using hc')
      (by simp [regs])
    simp only [Nat.zero_add, List.getElem_map] at r
    show (storeMem (s₁.vg.gpr .rdi) s₁.vg.mem 0 (regs.map s₁.vg.vy)).readW _ 256 = _
    rw [← rdi₁, r, G.held c hc', if_pos (by simp only [sel]; split_ifs; exacts [P.i, P.j])]
    simp only [chunk, K₀.mem, rsi₀, Nat.add_zero]
  · show storeMem _ s₁.vg.mem 0 _ y = _
    rw [storeMem_byte _ _ _ _ _ (by rw [rdi₁]; simpa [regs] using hy), G.keep.mem, K₀.mem]
  · show s₁.vg.gpr r = _
    rw [G.gpr r h₂, gpr₀ r h₁]

theorem storeMem_far (out a : Addr) (vs : List (BitVec 256)) (mem : VG.Mem) (off : Nat)
    (h : ∀ k < 32, off + 32 * vs.length ≤ (a + BitVec.ofNat 64 k - out).toNat) :
    (storeMem out mem off vs).readW a 256 = mem.readW a 256 := by
  simp only [Mem.readW]
  congr 1
  apply read_congr
  intro k hk
  exact storeMem_byte out _ vs mem off (h k (by omega))

theorem correct40 (s : S) (P : Pre 10 640 s)
    (A : 640 ≤ (s.vg.gpr .rsi - s.vg.gpr .rdi).toNat ∧ 640 * 32 ≤ (s.vg.gpr .rdi - s.vg.gpr .rsi).toNat) :
    ∃ tr s', Exec I x40 s tr s' ∧ Post 10 640 s s' := by
  obtain ⟨s₀, tr₀, e₀, rax₀, r10₀, gpr₀, c21, c22, c23, c24, K₀⟩ := init40_run s
  have rsi₀ : s₀.vg.gpr .rsi = s.vg.gpr .rsi := gpr₀ _ (by decide) (by decide)
  have rdi₀ : s₀.vg.gpr .rdi = s.vg.gpr .rdi := gpr₀ _ (by decide) (by decide)
  have tab₀ : InRegions (s₀.vg.rd ++ s₀.vg.wr) (s₀.vg.gpr .rsi) (640 * 32) := by
    rw [K₀.rd, K₀.wr, rsi₀]; exact P.table
  -- The first value, from entry `i`.
  obtain ⟨s₁, tr₁, x₁, G₁⟩ := pass_run (body := body40 (.hi .xmm22) 0)
    (fun n t => Gathered s₀ 640 0 (fun _ => (s.vg.gpr .rdx).toNat) regs40 (.hi .xmm21) (.hi .xmm20) n t)
    s₀ (Gathered.zero c21)
    (fun n t hn G => body40_run _ (.inl rfl) 0 (.inl rfl) s₀ t _ n P.i hn c22 c24 (by rw [rax₀, rsi₀]) tab₀ G)
  have rdi₁ : s₁.vg.gpr .rdi = s.vg.gpr .rdi := (G₁.gpr _ (by decide)).trans rdi₀
  obtain ⟨tr₂, e₂⟩ := stores_run regs40 0 s₁ (fun c hc => by
    rw [G₁.keep.wr, K₀.wr, rdi₁]; exact inRegions_sub P.out (by simp [regs40, regs] at hc; omega))
  let s₂ : S := { s₁ with vg := { s₁.vg with mem := storeMem (s₁.vg.gpr .rdi) s₁.vg.mem 0 (regs40.map s₁.vg.vy) } }
  have vy₂ : s₂.vg.vy = s₁.vg.vy := by funext x; cases x <;> rfl
  -- Back to the table's start.
  obtain ⟨s₃, tr₃, e₃, rsi₃, gpr₃, c21', vy₃, K₃⟩ := mid40_run s₂
  have g₃ : ∀ r, r ≠ .rsi → s₃.vg.gpr r = s₀.vg.gpr r := fun r hr => (gpr₃ r hr).trans (G₁.gpr r hr)
  have rsi₃' : s₃.vg.gpr .rsi = s.vg.gpr .rsi := by
    rw [rsi₃]; exact (G₁.gpr _ (by decide)).trans r10₀
  have o₃ : ∀ r, r ∉ regs40 → r ≠ .hi .xmm20 → r ≠ .hi .xmm21 → s₃.vg.vy r = s₀.vg.vy r := fun r h₁ h₂ h₃ => by
    rw [vy₃ r h₃, vy₂]; exact G₁.other r h₁ h₂ h₃
  have tab₃ : InRegions (s₃.vg.rd ++ s₃.vg.wr) (s₃.vg.gpr .rsi) (640 * 32) := by
    rw [K₃.rd, K₃.wr, rsi₃']; show InRegions (s₁.vg.rd ++ s₁.vg.wr) _ _; rw [G₁.keep.rd, G₁.keep.wr, ← rsi₀]
    exact tab₀
  -- The second value, from entry `j`.
  obtain ⟨s₄, tr₄, x₄, G₂⟩ := pass_run (body := body40 (.hi .xmm23) 320)
    (fun n t => Gathered s₃ 640 320 (fun _ => (s.vg.gpr .rcx).toNat) regs40 (.hi .xmm21) (.hi .xmm20) n t)
    s₃ (Gathered.zero c21')
    (fun n t hn G => body40_run _ (.inr rfl) 320 (.inr rfl) s₃ t _ n P.j hn
      ((o₃ _ (by decide) (by decide) (by decide)).trans c23) ((o₃ _ (by decide) (by decide) (by decide)).trans c24)
      (by rw [g₃ _ (by decide), rax₀, rsi₃']) tab₃ G)
  have rdi₄ : s₄.vg.gpr .rdi = s.vg.gpr .rdi := (G₂.gpr _ (by decide)).trans ((g₃ _ (by decide)).trans rdi₀)
  obtain ⟨tr₅, e₅⟩ := stores_run regs40 320 s₄ (fun c hc => by
    rw [G₂.keep.wr, K₃.wr, rdi₄]
    show InRegions s₁.vg.wr _ _
    rw [G₁.keep.wr, K₀.wr]; exact inRegions_sub P.out (by simp [regs40, regs] at hc; omega))
  have mem₄ : s₄.vg.mem = storeMem (s.vg.gpr .rdi) s.vg.mem 0 (regs40.map s₁.vg.vy) := by
    rw [G₂.keep.mem, K₃.mem]; show storeMem (s₁.vg.gpr .rdi) s₁.vg.mem 0 _ = _; rw [rdi₁, G₁.keep.mem, K₀.mem]
  have far : ∀ x, x + 32 ≤ 640 * 32 → s₄.vg.mem.readW (s.vg.gpr .rsi + BitVec.ofNat 64 x) 256 =
      s.vg.mem.readW (s.vg.gpr .rsi + BitVec.ofNat 64 x) 256 := fun x hx => by
    rw [mem₄, storeMem_far]
    intro k hk
    simp only [regs40, regs, List.length_map, List.length_take, List.length_cons, List.length_nil]
    have : (BitVec.ofNat 64 x).toNat = x := by simp; omega
    have : (BitVec.ofNat 64 k).toNat = k := by simp; omega
    bv_omega
  refine ⟨_, _, Exec.seq (Exec.block e₀) (Exec.seq x₁ (Exec.seq (Exec.block e₂) (Exec.seq (Exec.block e₃)
      (Exec.seq x₄ (Exec.block e₅))))),
    post_of 10 640 s _ P.ret (fun c hc => ?_) (fun y hy => ?_) (fun r h₁ h₂ h₃ => ?_)
      ((G₂.keep.rd).trans (K₃.rd.trans ((G₁.keep.rd).trans K₀.rd)))
      ((G₂.keep.wr).trans (K₃.wr.trans ((G₁.keep.wr).trans K₀.wr)))
      ((G₂.keep.mxcsr).trans (K₃.mxcsr.trans ((G₁.keep.mxcsr).trans K₀.mxcsr)))⟩
  · show (storeMem (s₄.vg.gpr .rdi) s₄.vg.mem 320 (regs40.map s₄.vg.vy)).readW _ 256 = _
    rw [rdi₄]
    by_cases h10 : c < 10
    · have hc' : c < regs40.length := by simp [regs40, regs]; omega
      rw [storeMem_below _ (32 * c) 256 (by decide) _ _ 320 (by omega) (by simp [regs40, regs]), mem₄]
      have r := storeMem_read (s.vg.gpr .rdi) (regs40.map s₁.vg.vy) s.vg.mem 0 c (by simpa using hc')
        (by simp [regs40, regs])
      simp only [Nat.zero_add, List.getElem_map] at r
      rw [r, G₁.held c hc', if_pos P.i]
      simp only [chunk, K₀.mem, rsi₀, Nat.add_zero, sel, h10, ite_true]
    · obtain ⟨d, rfl⟩ : ∃ d, c = 10 + d := ⟨c - 10, by omega⟩
      have hd : d < regs40.length := by simp [regs40, regs]; omega
      have r := storeMem_read (s.vg.gpr .rdi) (regs40.map s₄.vg.vy) s₄.vg.mem 320 d (by simpa using hd)
        (by simp [regs40, regs])
      simp only [List.getElem_map] at r
      rw [show 32 * (10 + d) = 320 + 32 * d by ring, r, G₂.held d hd, if_pos P.j]
      simp only [sel, show ¬ 10 + d < 10 by omega, ite_false, chunk, rsi₃']
      rw [show 640 * (s.vg.gpr .rcx).toNat + 320 + 32 * d = 640 * (s.vg.gpr .rcx).toNat + (320 + 32 * d) by ring]
      have f := far (640 * (s.vg.gpr .rcx).toNat + (320 + 32 * d)) (by have := P.j; omega)
      rw [G₂.keep.mem] at f
      exact f
  · show storeMem _ s₄.vg.mem 320 _ y = _
    rw [storeMem_byte _ _ _ _ _ (by rw [rdi₄]; simp only [List.length_map, regs40, regs, List.length_take, List.length_cons, List.length_nil]; omega), mem₄,
      storeMem_byte _ _ _ _ _ (by simp only [List.length_map, regs40, regs, List.length_take, List.length_cons, List.length_nil]; omega)]
  · show s₄.vg.gpr r = _
    rw [G₂.gpr r h₂, g₃ r h₂, gpr₀ r h₁ h₃]

set_option maxRecDepth 20000 in
theorem x30_ct : ConstantTime Rind.X86_64.isa (fun _ => True) (Agree [onesName] (entry [.rdi, .rsi, .rsp])) x30 :=
  constantTime_of_regs (by decide +kernel)

set_option maxRecDepth 20000 in
theorem x40_ct : ConstantTime Rind.X86_64.isa (fun _ => True) (Agree [onesName] (entry [.rdi, .rsi, .rsp])) x40 :=
  constantTime_of_regs (by decide +kernel)

/-! ## The theorems -/

/-- The 4k gather's second pass reads the table after its first pass's stores, so the two must not overlap. -/
def TableApart (s : S) : Prop :=
  640 ≤ (s.vg.gpr .rsi - s.vg.gpr .rdi).toNat ∧ 640 * 32 ≤ (s.vg.gpr .rdi - s.vg.gpr .rsi).toNat

/-- A state both preconditions hold of: the output at `0x10000`, the table at
`0x20000`, the stack pointer at `0x30000`, and both indices 0. -/
def witness : S where
  vg := { gpr := fun r => if r = .rdi then 0x10000#64 else if r = .rsi then 0x20000#64
            else if r = .rsp then 0x30000#64 else 0,
          cf := none, zf := none, sf := none, of := none,
          mem := fun _ => 0,
          rd := [⟨0x20000#64, 640 * 32⟩],
          wr := [⟨0x10000#64, 640⟩] }
  lo := 0

theorem pre30_witness : Pre 8 512 witness := ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem pre40_witness : Pre 10 640 witness ∧ TableApart witness :=
  ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, by decide, by decide⟩

/-- `extract_multiplier_2x30_win5` copies the first value of entry `i` and the
second of entry `j` of its table to its output, changing nothing else the
System V ABI or its caller relies on; its trace depends only on its pointers,
not on the indices; and some state meets its precondition. -/
theorem extract_multiplier_2x30_win5_correct :
    (∀ s, Pre 8 512 s → ∃ t s', Exec I x30 s t s' ∧ Post 8 512 s s') ∧
      ConstantTime Rind.X86_64.isa (fun _ => True) (Agree [onesName] (entry [.rdi, .rsi, .rsp])) x30 ∧
      ∃ s, Pre 8 512 s :=
  ⟨correct30, x30_ct, _, pre30_witness⟩

/-- The same of `extract_multiplier_2x40_win5`, whose table must not overlap its output. -/
theorem extract_multiplier_2x40_win5_correct :
    (∀ s, Pre 10 640 s → TableApart s → ∃ t s', Exec I x40 s t s' ∧ Post 10 640 s s') ∧
      ConstantTime Rind.X86_64.isa (fun _ => True) (Agree [onesName] (entry [.rdi, .rsi, .rsp])) x40 ∧
      ∃ s, Pre 10 640 s ∧ TableApart s :=
  ⟨correct40, x40_ct, _, pre40_witness⟩

end rind.x86_64.rsazGatherX2

/-- info: 'rind.x86_64.rsazGatherX2.extract_multiplier_2x30_win5_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.rsazGatherX2.extract_multiplier_2x30_win5_correct

/-- info: 'rind.x86_64.rsazGatherX2.extract_multiplier_2x40_win5_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.rsazGatherX2.extract_multiplier_2x40_win5_correct
