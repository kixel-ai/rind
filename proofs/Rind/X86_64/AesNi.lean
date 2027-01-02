module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.AesNiExpand
public import Rind.X86_64.HashBlocks
public import Rind.X86_64.Taint
public import Rind.X86_64.VaesRound
public import RindIsa.X86_64.AesNi
import Rind.CallDescProof
@[expose] public section

/-!
# The AES-NI single blocks and key schedules, proven

`encrypt_correct`, `encrypt_words_correct`, `encrypt_low_correct`, `decrypt_correct`, `invert_correct` and `expand_correct` hold for AES's three
key sizes: each block writes FIPS 197's result under the round keys Rust
passed, or returns its first word, and nothing else, and its time depends on its pointers alone. The
decryption is the equivalent inverse cipher's.

`AesNiExpand` proves the key schedules.
-/

open VG VG.X86_64 rind.vale rind.x86_64.asm rind.x86_64.hashBlocks
open rind.x86_64.taint hiding step
open Rind.X86_64.Vpaes (m x)

namespace rind.x86_64.aesNi

/-! ## Loads and stores of a round key -/

theorem offset (i : Nat) : BitVec.ofInt 64 (16 * (i : Int)) = BitVec.ofNat 64 (16 * i) := by
  rw [← BitVec.ofInt_natCast]; push_cast; rfl

theorem run_key {g : VG.X86_64.State} {r : Reg} {d : XReg} {i : Nat}
    (h : InRegions (g.rd ++ g.wr) (g.gpr r + BitVec.ofNat 64 (16 * i)) 16) (is : List Ins) (s : S) :
    runBlock I (.vg (.movdquLoad d (m r (16 * i))) :: is) (on s g) =
      runBlock I is (on s (g.setXmm d (row g.mem (g.gpr r) i))) := by
  have : I.exec (.vg (.movdquLoad d (m r (16 * i)))) (on s g) = some (on s (g.setXmm d (row g.mem (g.gpr r) i))) := by
    change ((g.load128 (g.gpr r + BitVec.ofInt 64 (16 * (i : Int)))).map _).map _ = _
    rw [offset, State.load128, ite_eq_left h]
    rfl
  rw [runBlock, this]
  rfl

theorem run_put {g : VG.X86_64.State} {r : Reg} {d : XReg} {i : Nat}
    (h : InRegions g.wr (g.gpr r + BitVec.ofNat 64 (16 * i)) 16) (is : List Ins) (s : S) :
    runBlock I (.vg (.movdquStore (m r (16 * i)) d) :: is) (on s g) =
      runBlock I is (on s { g with mem := g.mem.writeW (g.gpr r + BitVec.ofNat 64 (16 * i)) (g.xmm d) }) := by
  have : I.exec (.vg (.movdquStore (m r (16 * i)) d)) (on s g) =
      some (on s { g with mem := g.mem.writeW (g.gpr r + BitVec.ofNat 64 (16 * i)) (g.xmm d) }) := by
    change (g.store128 (g.gpr r + BitVec.ofInt 64 (16 * (i : Int))) (g.xmm d)).map _ = _
    rw [offset, State.store128, ite_eq_left h]
    rfl
  rw [runBlock, this]
  rfl

theorem inside {rs : List Region} {a : Addr} {n i : Nat} (h : ⟨a, 16 * (n + 1)⟩ ∈ rs) (hi : i ≤ n) :
    InRegions rs (a + BitVec.ofNat 64 (16 * i)) 16 :=
  inRegions_sub (len := 16 * (n + 1)) ⟨_, h, by simp [Region.Contains]⟩ (by omega)

/-! ## The single blocks -/

/-- A run so far: the state is in XMM0, and only it and XMM1 changed. -/
structure At (e : S) (v : BitVec 128) (s : S) : Prop where
  frame : Only [] [.xmm0, .xmm1] e s
  state : s.vg.xmm .xmm0 = v

theorem At.gpr {e s : S} {v : BitVec 128} (h : At e v s) (r : Reg) : s.vg.gpr r = e.vg.gpr r := h.frame.gpr r (by simp)

theorem At.mem {e s : S} {v : BitVec 128} (h : At e v s) : s.vg.mem = e.vg.mem := congrArg (·.1) h.frame.fixed

/-- Two words `movq` loaded, as one vector. -/
theorem joined (u v : BitVec 64) :
    XBinOp.eval .punpcklqdq ((0 : BitVec 64) ++ u) ((0 : BitVec 64) ++ v) = v ++ u := by
  change lo ((0 : BitVec 64) ++ v) ++ lo ((0 : BitVec 64) ++ u) = v ++ u
  rw [lo_append, lo_append]

theorem joined_run (first : Reg) (e : S) :
    WP I (.block (Rind.X86_64.AesNi.joined first)) e (At e (e.vg.gpr .rcx ++ e.vg.gpr first)) := by
  apply start
  simp only [Rind.X86_64.AesNi.joined, x]
  rw [run_x, run_x, run_x, run_nil]
  refine ⟨_, rfl, ⟨fun r _ => by simp, fun r hr => ?_, by simp⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [hr]
  · rw [← joined]
    simp

theorem loaded_run {n : Nat} {e : S} (he : EncryptPre n e) :
    WP I (.block Rind.X86_64.AesNi.loaded) e (At e (row e.vg.mem (e.vg.gpr .rsi) 0)) := by
  have src : InRegions (e.vg.rd ++ e.vg.wr) (e.vg.gpr .rsi + BitVec.ofNat 64 (16 * 0)) 16 := by
    rw [he.rd]
    exact ⟨_, List.mem_cons_self, by simp [Region.Contains]⟩
  have run := run_key (d := .xmm0) (i := 0) src [] e
  rw [run_nil] at run
  refine start ⟨_, run, ⟨fun r _ => by simp, fun r hr => ?_, by simp⟩, by simp⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [hr]

theorem Pre.buffers {n : Nat} {s : S} (h : Pre n s) : Buffers n s := ⟨by rw [h.rd]; exact List.mem_singleton_self _, h.wr⟩

theorem EncryptPre.buffers {n : Nat} {s : S} (h : EncryptPre n s) : Buffers n s := ⟨by rw [h.rd]; simp, h.wr⟩

theorem round_run {n i : Nat} {k : Reg} {e s : S} {v : BitVec 128} (he : ⟨e.vg.gpr k, 16 * (n + 1)⟩ ∈ e.vg.rd) (hi : i ≤ n)
    (op : XBinOp) (h : At e v s) :
    WP I (.block (Rind.X86_64.AesNi.round op i k)) s (At e (op.eval v (row e.vg.mem (e.vg.gpr k) i))) := by
  have rd : s.vg.rd = e.vg.rd := congrArg (·.2.1) h.frame.fixed
  have key : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr k + BitVec.ofNat 64 (16 * i)) 16 := by
    rw [rd, h.gpr]
    exact inside (List.mem_append_left _ he) hi
  apply start
  simp only [Rind.X86_64.AesNi.round, x]
  rw [run_key key, run_x, run_nil]
  refine ⟨_, rfl, ⟨fun r _ => ?_, fun r hr => ?_, ?_⟩, ?_⟩
  · simpa using h.gpr r
  · have hr' := hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    simpa [hr'] using h.frame.xmm r hr
  · simpa using h.frame.fixed
  · simp [h.state, h.gpr, h.mem]

theorem rounds_run {n : Nat} {k : Reg} {e s : S} {v : BitVec 128} (he : ⟨e.vg.gpr k, 16 * (n + 1)⟩ ∈ e.vg.rd) (op : XBinOp)
    (h : At e v s) :
    ∀ i ≤ n, WP I (.block (Rind.X86_64.AesNi.rounds op i k)) s (At e (rounds op.eval (row e.vg.mem (e.vg.gpr k)) v i))
  | 0, _ => WP.of_runBlock ⟨s, run_nil s, h⟩
  | i + 1, hi => by
    rw [Rind.X86_64.AesNi.rounds]
    exact WP.block_append (WP.mono (rounds_run he op h i (by omega)) fun _ ht => round_run he hi op ht)

theorem store_run {n : Nat} {e s : S} {v : BitVec 128} (he : Buffers n e) (h : At e v s) :
    WP I (.block [.vg (.movdquStore (m .rdi 0) .xmm0)]) s fun u =>
      u.vg.gpr = e.vg.gpr ∧ rest u = rest e ∧ abi.Outside [⟨e.vg.gpr .rdi, 16⟩] e.vg.mem u.vg.mem ∧
        u.vg.mem.readW (e.vg.gpr .rdi) 128 = v := by
  have wr : s.vg.wr = e.vg.wr := congrArg (·.2.2.1) h.frame.fixed
  have zero (a : Addr) : a + BitVec.ofNat 64 (16 * 0) = a := by simp
  have out : InRegions s.vg.wr (s.vg.gpr .rdi + BitVec.ofNat 64 (16 * 0)) 16 := by
    rw [wr, he.wr, h.gpr, zero]
    exact ⟨_, List.mem_singleton_self _, by simp [Region.Contains]⟩
  have run := run_put (d := .xmm0) (i := 0) out [] s
  rw [run_nil, zero] at run
  refine start ⟨_, run, funext h.gpr, congrArg (·.2.2.2) h.frame.fixed, fun a ha => ?_, ?_⟩
  · have ha' := ha _ (List.mem_singleton_self _)
    simp only [Region.Contains] at ha'
    refine (rind.asm.write_other _ _ _ _ _ ?_).trans (congrFun h.mem a)
    rw [h.gpr]
    omega
  · change (s.vg.mem.writeW (s.vg.gpr .rdi) (s.vg.xmm .xmm0)).readW (e.vg.gpr .rdi) 128 = v
    rw [h.gpr, Mem.readW_writeW_self _ _ 16 _ (by decide)]
    exact h.state

theorem block_run {n : Nat} {e : S} {x : BitVec 128} {enter : List Ins} (he : Buffers n e) (op last : XBinOp)
    (entered : WP I (.block enter) e (At e x)) :
    WP I (Rind.X86_64.AesNi.block enter op last n) e (Post op.eval last.eval n x e) := by
  rw [Rind.X86_64.AesNi.block]
  refine WP.block_append (WP.mono entered fun a ha => ?_)
  refine WP.block_append (WP.mono (round_run he.rd (Nat.zero_le _) .pxor ha) fun b hb => ?_)
  refine WP.block_append (WP.mono (rounds_run he.rd op hb (n - 1) (by omega)) fun c hc => ?_)
  refine WP.block_append (WP.mono (round_run he.rd (Nat.le_refl _) last hc) fun d hd => ?_)
  exact WP.mono (store_run he hd) fun u ⟨gpr, rest, mem, out⟩ => ⟨gpr, rest, mem, out⟩

theorem low_run {n : Nat} {e : S} (he : LowPre n e) :
    WP I (Rind.X86_64.AesNi.encryptLow n) e
      (LowPost (XBinOp.eval .aesenc) (XBinOp.eval .aesenclast) n (row e.vg.mem (e.vg.gpr .rdi) 0) e) := by
  have keys : ⟨e.vg.gpr .rsi, 16 * (n + 1)⟩ ∈ e.vg.rd := by rw [he.rd]; simp
  have src : InRegions (e.vg.rd ++ e.vg.wr) (e.vg.gpr .rdi + BitVec.ofNat 64 (16 * 0)) 16 := by
    rw [he.rd]
    exact ⟨_, List.mem_cons_self, by simp [Region.Contains]⟩
  have entered : WP I (.block [.vg (.movdquLoad .xmm0 (m .rdi 0))]) e (At e (row e.vg.mem (e.vg.gpr .rdi) 0)) := by
    have run := run_key (d := .xmm0) (i := 0) src [] e
    rw [run_nil] at run
    refine start ⟨_, run, ⟨fun r _ => by simp, fun r hr => ?_, by simp⟩, by simp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [hr]
  rw [Rind.X86_64.AesNi.encryptLow, ← List.singleton_append]
  refine WP.block_append (WP.mono entered fun a ha => ?_)
  refine WP.block_append (WP.mono (round_run keys (Nat.zero_le _) .pxor ha) fun b hb => ?_)
  refine WP.block_append (WP.mono (rounds_run keys .aesenc hb (n - 1) (by omega)) fun c hc => ?_)
  refine WP.block_append (WP.mono (round_run keys (Nat.le_refl _) .aesenclast hc) fun d hd => ?_)
  refine start ⟨on d (d.vg.setReg .rax ((d.vg.xmm .xmm0).extractLsb' 0 64)), by rw [runBlock]; rfl, fun r hr => ?_, ?_, hd.mem, ?_⟩
  · simpa [State.setReg, hr] using hd.gpr r
  · exact congrArg (·.2.2.2) hd.frame.fixed
  · refine Eq.trans ?_ (congrArg (BitVec.setWidth 64) hd.state)
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [State.setReg, hi]

/-! ## The inverse schedules -/

/-- The first `i` round keys are written, and the cipher's are as they were. -/
structure Inv (n i : Nat) (e s : S) : Prop where
  gpr : s.vg.gpr = e.vg.gpr
  rest : rest s = rest e
  rd : s.vg.rd = e.vg.rd
  wr : s.vg.wr = e.vg.wr
  mem : abi.Outside [⟨e.vg.gpr .rdi, 16 * (n + 1)⟩] e.vg.mem s.vg.mem
  keys : ∀ j ≤ n, row s.vg.mem (e.vg.gpr .rsi) j = row e.vg.mem (e.vg.gpr .rsi) j
  out : ∀ j < i, row s.vg.mem (e.vg.gpr .rdi) j = inverse n (row e.vg.mem (e.vg.gpr .rsi)) j

theorem contains_row {a : Addr} {n i : Nat} (hi : i ≤ n) (hn : 16 * (n + 1) < 2 ^ 64) :
    (⟨a, 16 * (n + 1)⟩ : Region).Contains (a + BitVec.ofNat 64 (16 * i)) 16 := by
  have : (a + BitVec.ofNat 64 (16 * i) - a).toNat = 16 * i := by
    rw [rind.asm.add_sub_left, BitVec.toNat_ofNat]; omega
  simp only [Region.Contains, this]
  omega

theorem key_run {n i : Nat} {e s : S} (hn : 16 * (n + 1) < 2 ^ 64) (he : InvertPre n e) (hi : i ≤ n) (h : Inv n i e s) :
    WP I (.block (Rind.X86_64.AesNi.key n i)) s (Inv n (i + 1) e) := by
  have src : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rsi + BitVec.ofNat 64 (16 * (n - i))) 16 := by
    rw [h.rd, he.rd, h.gpr]
    exact inside (List.mem_append_left _ (List.mem_singleton_self _)) (by omega)
  have dst (g : VG.X86_64.State) (hw : g.wr = s.vg.wr) (hg : g.gpr = s.vg.gpr) :
      InRegions g.wr (g.gpr .rdi + BitVec.ofNat 64 (16 * i)) 16 := by
    rw [hw, hg, h.wr, he.wr, h.gpr]
    exact inside (List.mem_singleton_self _) hi
  -- Whichever branch runs, it stores the inverse schedule's key.
  have step : ∃ g : VG.X86_64.State, g.gpr = s.vg.gpr ∧ g.rd = s.vg.rd ∧ g.wr = s.vg.wr ∧ rest (on s g) = rest s ∧
      g.mem = s.vg.mem.writeW (e.vg.gpr .rdi + BitVec.ofNat 64 (16 * i))
        (inverse n (row e.vg.mem (e.vg.gpr .rsi)) i) ∧
      runBlock I (Rind.X86_64.AesNi.key n i) (on s s.vg) = some (on s g) := by
    have loaded : row s.vg.mem (s.vg.gpr .rsi) (n - i) = row e.vg.mem (e.vg.gpr .rsi) (n - i) := by
      rw [h.gpr]; exact h.keys _ (by omega)
    have rdi : s.vg.gpr .rdi = e.vg.gpr .rdi := by rw [h.gpr]
    rw [Rind.X86_64.AesNi.key, run_key src]
    by_cases edge : i = 0 ∨ i = n
    · rw [ite_eq_left edge, List.nil_append,
        run_put (dst (s.vg.setXmm .xmm0 (row s.vg.mem (s.vg.gpr .rsi) (n - i))) rfl rfl), run_nil]
      refine ⟨_, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · rfl
      · rfl
      · rfl
      · rfl
      rw [inverse, ite_eq_left edge, ← loaded, ← rdi]
      change s.vg.mem.writeW (s.vg.gpr .rdi + BitVec.ofNat 64 (16 * i))
        ((s.vg.setXmm .xmm0 (row s.vg.mem (s.vg.gpr .rsi) (n - i))).xmm .xmm0) = _
      rw [xmm_setXmm, ite_eq_left rfl]
    · rw [ite_eq_right edge, List.singleton_append, x, run_x,
        run_put (dst ((XOp.bin .aesimc .xmm0 .xmm0).exec
          (s.vg.setXmm .xmm0 (row s.vg.mem (s.vg.gpr .rsi) (n - i)))) rfl rfl), run_nil]
      refine ⟨_, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · rfl
      · rfl
      · rfl
      · rfl
      rw [inverse, ite_eq_right edge, ← loaded, ← rdi]
      change s.vg.mem.writeW (s.vg.gpr .rdi + BitVec.ofNat 64 (16 * i))
        (((XOp.bin .aesimc .xmm0 .xmm0).exec
          (s.vg.setXmm .xmm0 (row s.vg.mem (s.vg.gpr .rsi) (n - i)))).xmm .xmm0) = _
      rw [xmm_bin, ite_eq_left rfl, vaes.aesimc_eq, xmm_setXmm, ite_eq_left rfl]
  obtain ⟨g, gpr, rd, wr, rest', mem, run⟩ := step
  refine start ⟨_, run, gpr.trans h.gpr, rest'.trans h.rest, rd.trans h.rd, wr.trans h.wr, fun a ha => ?_,
    fun j hj => ?_, fun j hj => ?_⟩
  · have ha' := ha _ (List.mem_singleton_self _)
    change g.mem a = _
    rw [mem]
    refine (Mem.write_apply fun inRow => ha' ?_).trans (h.mem a ha)
    exact (contains_row hi hn).byte inRow
  · change row g.mem _ _ = _
    rw [mem, row, Mem.readW_writeW_sep (w := 128) (w' := 128)
      (he.apart.sep (contains_row hj hn) (contains_row hi hn)) (by decide)]
    exact h.keys j hj
  · change row g.mem _ _ = _
    rw [mem]
    by_cases last : j = i
    · subst last
      rw [row, Mem.readW_writeW_self _ _ 16 _ (by decide)]
    · rw [row, asm.readW_writeW_apart _ _ _ _ _ _ (by omega) (by decide) (by decide) (by omega) (by omega)]
      exact h.out j (by omega)

theorem keys_run {n : Nat} {e : S} (hn : 16 * (n + 1) < 2 ^ 64) (he : InvertPre n e) :
    ∀ i ≤ n + 1, WP I (.block (Rind.X86_64.AesNi.keys n i)) e (Inv n i e)
  | 0, _ => WP.of_runBlock ⟨e, run_nil e, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, nofun⟩
  | i + 1, hi => by
    rw [Rind.X86_64.AesNi.keys]
    exact WP.block_append (WP.mono (keys_run hn he i (by omega)) fun _ h => key_run hn he (by omega) h)

theorem invert_run {n : Nat} {e : S} (hn : 16 * (n + 1) < 2 ^ 64) (he : InvertPre n e) :
    WP I (Rind.X86_64.AesNi.invert n) e (InvertPost n e) :=
  WP.mono (keys_run hn he (n + 1) (Nat.le_refl _)) fun _ h => ⟨h.gpr, h.rest, h.mem, fun i hi => h.out i (by omega)⟩

/-! ## Constant time -/

theorem constant_time_of {P : S → Prop} {Pub : S → S → Prop} {code : Prog I} {regs : List Reg}
    (hc : (check [] code (entry regs)).isSome = true)
    (hp : ∀ s t, Pub s t → ∀ r, (entry regs).pub r = true → s.vg.gpr r = t.vg.gpr r)
    (hf : (entry regs).cf = false ∧ (entry regs).zso = false ∧ (entry regs).ks = 0) :
    ConstantTime I P Pub code := by
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp hc
  intro s₁ s₂ t₁ t₂ s₁' s₂' _ _ pub e₁ e₂
  refine constantTime_of_check h s₁ s₂ t₁ t₂ s₁' s₂' trivial trivial ?_ e₁ e₂
  exact Agree.of_agreeV ⟨fun r hr => hp _ _ pub r hr, fun h => absurd (hf.1.symm.trans h) (by decide),
    fun h => absurd (hf.2.1.symm.trans h) (by decide), nofun⟩ hf.2.2

theorem block_constant_time {P : S → Prop} {code : Prog I} (hc : (check [] code (entry [.rdi, .rdx])).isSome = true) :
    ConstantTime I P Public code :=
  constant_time_of hc (fun s t pub r hr => by cases r <;> first | exact pub.1 | exact pub.2 | exact absurd hr (by decide))
    ⟨by decide, by decide, by decide⟩

theorem encrypt_constant_time {P : S → Prop} {code : Prog I}
    (hc : (check [] code (entry [.rdi, .rsi, .rdx])).isSome = true) : ConstantTime I P EncryptPublic code :=
  constant_time_of hc (fun s t pub r hr => by
      cases r <;> first | exact pub.1 | exact pub.2.1 | exact pub.2.2 | exact absurd hr (by decide))
    ⟨by decide, by decide, by decide⟩

theorem pointers_constant_time {P : S → Prop} {code : Prog I} (hc : (check [] code (entry [.rdi, .rsi])).isSome = true) :
    ConstantTime I P InvertPublic code :=
  constant_time_of hc (fun s t pub r hr => by cases r <;> first | exact pub.1 | exact pub.2 | exact absurd hr (by decide))
    ⟨by decide, by decide, by decide⟩

/-! ## A state Rust can enter with, all of its memory zero -/

/-- `len` shared bytes at 2^32 and `out` exclusive ones at 0. -/
def initial (len out : Nat) : S where
  vg := {
    gpr := fun r => if r = .rdi then 0 else 0x100000000
    cf := none, zf := none, of := none, sf := none
    mem := fun _ => 0
    rd := [⟨0x100000000, len⟩]
    wr := [⟨0, out⟩] }
  lo := 0

/-- As Rust enters an encryption, the block and the round keys both at 2^32. -/
def initialEncrypt (n : Nat) : S :=
  { initial 0 16 with vg := { (initial 0 16).vg with rd := [⟨0x100000000, 16⟩, ⟨0x100000000, 16 * (n + 1)⟩] } }

theorem initial_encrypt (n : Nat) : EncryptPre n (initialEncrypt n) := ⟨rfl, rfl⟩

/-- As Rust enters an encryption that returns a word, the block at 0 and the round keys at 2^32. -/
def initialLow (n : Nat) : S :=
  { initial 0 0 with vg := { (initial 0 0).vg with rd := [⟨0, 16⟩, ⟨0x100000000, 16 * (n + 1)⟩], wr := [] } }

theorem initial_low (n : Nat) : LowPre n (initialLow n) := ⟨rfl, rfl⟩

theorem initial_block (n : Nat) : Pre n (initial (16 * (n + 1)) 16) := ⟨rfl, rfl⟩

theorem initial_invert {n : Nat} (hn : n ≤ 14) : InvertPre n (initial (16 * (n + 1)) (16 * (n + 1))) := by
  refine ⟨rfl, rfl, fun a h₁ h₂ => ?_⟩
  simp only [Region.Contains, initial, reduceCtorEq, ite_false, ite_true] at h₁ h₂
  bv_omega

theorem initial_expand (alg : Algorithm) : ExpandPre alg
    { initial 0 0 with vg := { (initial 0 0).vg with rd := [⟨0, 4 * nk alg⟩], wr := [⟨0x100000000, 16 * (nr alg + 1)⟩] } } := ⟨rfl, rfl⟩

/-! ## The routines -/

/-- AES's numbers of rounds. -/
def Rounds (n : Nat) : Prop := n = 10 ∨ n = 12 ∨ n = 14

theorem encrypt_round : XBinOp.eval .aesenc = evalRound := by
  funext s k; rw [vaes.aesenc_eq, evalRound, subBytes_shiftRows]

theorem encrypt_last : XBinOp.eval .aesenclast = fun s k => shiftRows (subBytes s) ^^^ k := by
  funext s k; rw [vaes.aesenclast_eq, subBytes_shiftRows]

set_option maxRecDepth 100000 in
theorem encrypt_correct {n : Nat} (hn : Rounds n) :
    (∀ s, EncryptPre n s → ∃ t u, Exec I (Rind.X86_64.AesNi.encrypt n) s t u ∧
      Post evalRound (fun s k => shiftRows (subBytes s) ^^^ k) n (row s.vg.mem (s.vg.gpr .rsi) 0) s u) ∧
      ConstantTime I (EncryptPre n) EncryptPublic (Rind.X86_64.AesNi.encrypt n) ∧ ∃ s, EncryptPre n s := by
  refine ⟨fun s h => ?_, ?_, _, initial_encrypt n⟩
  · rw [← encrypt_round, ← encrypt_last]
    exact block_run h.buffers .aesenc .aesenclast (loaded_run h)
  · rcases hn with rfl | rfl | rfl <;> exact encrypt_constant_time (by decide +kernel)

set_option maxRecDepth 100000 in
/-- The cipher of a block in RSI and RCX. -/
theorem encrypt_words_correct {n : Nat} (hn : Rounds n) :
    (∀ s, Pre n s → ∃ t u, Exec I (Rind.X86_64.AesNi.encryptWords n) s t u ∧
      Post evalRound (fun s k => shiftRows (subBytes s) ^^^ k) n (s.vg.gpr .rcx ++ s.vg.gpr .rsi) s u) ∧
      ConstantTime I (Pre n) Public (Rind.X86_64.AesNi.encryptWords n) ∧ ∃ s, Pre n s := by
  refine ⟨fun s h => ?_, ?_, _, initial_block n⟩
  · rw [← encrypt_round, ← encrypt_last]
    exact block_run h.buffers .aesenc .aesenclast (joined_run .rsi s)
  · rcases hn with rfl | rfl | rfl <;> exact block_constant_time (by decide +kernel)

set_option maxRecDepth 100000 in
/-- The first word of the cipher of a block at RDI. -/
theorem encrypt_low_correct {n : Nat} (hn : Rounds n) :
    (∀ s, LowPre n s → ∃ t u, Exec I (Rind.X86_64.AesNi.encryptLow n) s t u ∧
      LowPost evalRound (fun s k => shiftRows (subBytes s) ^^^ k) n (row s.vg.mem (s.vg.gpr .rdi) 0) s u) ∧
      ConstantTime I (LowPre n) InvertPublic (Rind.X86_64.AesNi.encryptLow n) ∧ ∃ s, LowPre n s := by
  refine ⟨fun s h => ?_, ?_, _, initial_low n⟩
  · rw [← encrypt_round, ← encrypt_last]
    exact low_run h
  · rcases hn with rfl | rfl | rfl <;> exact pointers_constant_time (by decide +kernel)

set_option maxRecDepth 100000 in
theorem decrypt_correct {n : Nat} (hn : Rounds n) :
    (∀ s, Pre n s → ∃ t u, Exec I (Rind.X86_64.AesNi.decrypt n) s t u ∧
      Post eqInvRound (fun s k => invShiftRows (invSubBytes s) ^^^ k) n (s.vg.gpr .rcx ++ s.vg.gpr .rax) s u) ∧
      ConstantTime I (Pre n) Public (Rind.X86_64.AesNi.decrypt n) ∧ ∃ s, Pre n s := by
  have middle : XBinOp.eval .aesdec = eqInvRound := by funext s k; exact vaes.aesdec_eq s k
  have last : XBinOp.eval .aesdeclast = fun s k => invShiftRows (invSubBytes s) ^^^ k := by
    funext s k; rw [vaes.aesdeclast_eq, invSubBytes_invShiftRows]
  refine ⟨fun s h => ?_, ?_, _, initial_block n⟩
  · rw [← middle, ← last]
    exact block_run h.buffers .aesdec .aesdeclast (joined_run .rax s)
  · rcases hn with rfl | rfl | rfl <;> exact block_constant_time (by decide +kernel)

set_option maxRecDepth 100000 in
theorem invert_correct {n : Nat} (hn : Rounds n) :
    (∀ s, InvertPre n s → ∃ t u, Exec I (Rind.X86_64.AesNi.invert n) s t u ∧ InvertPost n s u) ∧
      ConstantTime I (InvertPre n) InvertPublic (Rind.X86_64.AesNi.invert n) ∧ ∃ s, InvertPre n s := by
  have small : n ≤ 14 := by rcases hn with rfl | rfl | rfl <;> decide
  refine ⟨fun _ h => invert_run (by omega) h, ?_, _, initial_invert small⟩
  rcases hn with rfl | rfl | rfl <;> exact pointers_constant_time (by decide +kernel)

set_option maxRecDepth 100000 in
/-- The schedules' pointers are public, and the key is not. -/
theorem expand_correct (alg : Algorithm) :
    (∀ s, ExpandPre alg s → ∃ t u, Exec I (expand alg) s t u ∧ ExpandPost alg s u) ∧
      ConstantTime I (ExpandPre alg) Public (expand alg) ∧ ∃ s, ExpandPre alg s := by
  refine ⟨fun _ h => expand_run h, ?_, _, initial_expand alg⟩
  cases alg <;> exact block_constant_time (by decide +kernel)

/-- info: 'rind.x86_64.aesNi.encrypt_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms encrypt_correct

/-- info: 'rind.x86_64.aesNi.encrypt_words_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms encrypt_words_correct

/-- info: 'rind.x86_64.aesNi.encrypt_low_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms encrypt_low_correct

/-- info: 'rind.x86_64.aesNi.decrypt_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms decrypt_correct

/-- info: 'rind.x86_64.aesNi.invert_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms invert_correct

/-- info: 'rind.x86_64.aesNi.expand_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms expand_correct

end rind.x86_64.aesNi
