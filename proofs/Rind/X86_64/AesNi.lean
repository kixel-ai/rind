module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.AesNiLayout
public import Rind.X86_64.HashBlocks
public import Rind.X86_64.Taint
public import Rind.X86_64.VaesRound
public import RindIsa.X86_64.AesNi
import Rind.CallDescProof
import Rind.VgAes
import VerifiedGarbage.Proof.Aes.X86_64.AesNi.ExpandKey
import VerifiedGarbage.Proof.Framework.X86_64.LaneSse
@[expose] public section

/-!
# The AES-NI single blocks and key schedules, proven

`encrypt_correct`, `decrypt_correct`, `invert_correct` and `expand_correct` hold for AES's three
key sizes: each block writes FIPS 197's result under the round keys Rust
passed, and nothing else, and its time depends on its pointers alone. The
decryption is the equivalent inverse cipher's.

The key schedules are verified-garbage's instructions, so its proof is
theirs, once a run of the wrapped instructions is a run of its own.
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

theorem enter_run (e : S) :
    WP I (.block Rind.X86_64.AesNi.enter) e (At e (e.vg.gpr .rcx ++ e.vg.gpr .rax)) := by
  apply start
  simp only [Rind.X86_64.AesNi.enter, x]
  rw [run_x, run_x, run_x, run_nil]
  refine ⟨_, rfl, ⟨fun r _ => by simp, fun r hr => ?_, by simp⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [hr]
  · rw [← joined]
    simp

theorem round_run {n i : Nat} {e s : S} {v : BitVec 128} (he : Pre n e) (hi : i ≤ n) (op : XBinOp) (h : At e v s) :
    WP I (.block (Rind.X86_64.AesNi.round op i)) s (At e (op.eval v (row e.vg.mem (e.vg.gpr .rdx) i))) := by
  have rd : s.vg.rd = e.vg.rd := congrArg (·.2.1) h.frame.fixed
  have key : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rdx + BitVec.ofNat 64 (16 * i)) 16 := by
    rw [rd, he.rd, h.gpr]
    exact inside (List.mem_append_left _ (List.mem_singleton_self _)) hi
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

theorem rounds_run {n : Nat} {e s : S} {v : BitVec 128} (he : Pre n e) (op : XBinOp) (h : At e v s) :
    ∀ k ≤ n, WP I (.block (Rind.X86_64.AesNi.rounds op k)) s
      (At e (rounds op.eval (row e.vg.mem (e.vg.gpr .rdx)) v k))
  | 0, _ => WP.of_runBlock ⟨s, run_nil s, h⟩
  | k + 1, hk => by
    rw [Rind.X86_64.AesNi.rounds]
    exact WP.block_append (WP.mono (rounds_run he op h k (by omega)) fun _ ht => round_run he hk op ht)

theorem store_run {n : Nat} {e s : S} {v : BitVec 128} (he : Pre n e) (h : At e v s) :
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

theorem block_run {n : Nat} {e : S} (he : Pre n e) (op last : XBinOp) :
    WP I (Rind.X86_64.AesNi.block op last n) e (Post op.eval last.eval n e) := by
  rw [Rind.X86_64.AesNi.block]
  refine WP.block_append (WP.mono (enter_run e) fun a ha => ?_)
  refine WP.block_append (WP.mono (round_run he (Nat.zero_le _) .pxor ha) fun b hb => ?_)
  refine WP.block_append (WP.mono (rounds_run he op hb (n - 1) (by omega)) fun c hc => ?_)
  refine WP.block_append (WP.mono (round_run he (Nat.le_refl _) last hc) fun d hd => ?_)
  exact WP.mono (store_run he hd) fun u ⟨gpr, rest, mem, out⟩ => ⟨gpr, rest, mem, out⟩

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

/-! ## The key schedules -/

/-- `g` with the length and the stack pointer that verified-garbage's proof
asks for, which the schedules do not read. -/
private def patch (len : Nat) (g : VG.X86_64.State) : VG.X86_64.State :=
  { g with gpr := fun r => if r = .rsi then BitVec.ofNat 64 len else if r = .rsp then g.gpr .rdx + 240 else g.gpr r }

/-- Instructions that read no general register but RAX, RDI and RDX, and write none but RAX. -/
private def plain : VG.X86_64.Instr → Bool
  | .xop (.movq _ r) => r = .rax
  | .xop _ => true
  | .movImm64 r _ => r = .rax
  | .movdquLoad _ a => a.base = .rdi && a.index.isNone
  | .movdquStore a _ => a.base = .rdx && a.index.isNone
  | _ => false

/-- What `plain` instructions leave alone. -/
private def Kept (g u : VG.X86_64.State) : Prop :=
  (∀ r, r ≠ .rax → u.gpr r = g.gpr r) ∧ u.ymmH = g.ymmH ∧ u.zmmHiH = g.zmmHiH ∧ u.mxcsr = g.mxcsr

private theorem plain_exec {len : Nat} {i : VG.X86_64.Instr} (h : plain i = true) (g : VG.X86_64.State) :
    exec i (patch len g) = (exec i g).map (patch len) ∧ ∀ u, exec i g = some u → Kept g u := by
  cases i <;> simp only [plain, Bool.false_eq_true] at h
  case xop op =>
    refine ⟨?_, fun u hu => ?_⟩
    · cases op <;> first | rfl | (simp only [decide_eq_true_eq] at h; subst h; rfl)
    · cases hu
      cases op <;> exact ⟨fun _ _ => rfl, rfl, rfl, rfl⟩
  case movImm64 r v =>
    simp only [decide_eq_true_eq] at h
    subst h
    refine ⟨congrArg some ?_, fun u hu => ?_⟩
    · simp only [patch, State.setReg]
      congr 1
      funext r
      by_cases h₁ : r = .rax
      · subst h₁; simp
      · simp [h₁]
    · cases hu
      exact ⟨fun r hr => by simp [State.setReg, hr], rfl, rfl, rfl⟩
  case movdquLoad d a =>
    obtain ⟨base, index, scale, disp⟩ := a
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
    obtain ⟨rfl, rfl⟩ := h
    change ((if InRegions (g.rd ++ g.wr) (g.gpr .rdi + BitVec.ofInt 64 disp) 16 then _ else none : Option _).map _ =
      ((if InRegions (g.rd ++ g.wr) (g.gpr .rdi + BitVec.ofInt 64 disp) 16 then _ else none : Option _).map _).map _) ∧
      ∀ u, (if InRegions (g.rd ++ g.wr) (g.gpr .rdi + BitVec.ofInt 64 disp) 16 then _ else none : Option _).map _ =
        some u → _
    by_cases h : InRegions (g.rd ++ g.wr) (g.gpr .rdi + BitVec.ofInt 64 disp) 16
    · simp only [ite_eq_left h]
      exact ⟨rfl, fun u hu => by cases hu; exact ⟨fun _ _ => rfl, rfl, rfl, rfl⟩⟩
    · simp only [ite_eq_right h]
      exact ⟨rfl, nofun⟩
  case movdquStore a d =>
    obtain ⟨base, index, scale, disp⟩ := a
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
    obtain ⟨rfl, rfl⟩ := h
    change (if InRegions g.wr (g.gpr .rdx + BitVec.ofInt 64 disp) 16 then _ else none : Option _) =
      (if InRegions g.wr (g.gpr .rdx + BitVec.ofInt 64 disp) 16 then _ else none : Option _).map _ ∧
      ∀ u, (if InRegions g.wr (g.gpr .rdx + BitVec.ofInt 64 disp) 16 then _ else none : Option _) = some u → _
    by_cases h : InRegions g.wr (g.gpr .rdx + BitVec.ofInt 64 disp) 16
    · simp only [ite_eq_left h]
      exact ⟨rfl, fun u hu => by cases hu; exact ⟨fun _ _ => rfl, rfl, rfl, rfl⟩⟩
    · simp only [ite_eq_right h]
      exact ⟨rfl, nofun⟩

private theorem plain_run {len : Nat} : ∀ {is : List VG.X86_64.Instr}, is.all plain = true → ∀ (g : VG.X86_64.State) {v},
    runBlock VG.X86_64.isa is (patch len g) = some v →
      ∃ u, runBlock VG.X86_64.isa is g = some u ∧ v = patch len u ∧ Kept g u
  | [], _, g, v, hv => ⟨g, rfl, (Option.some.inj hv).symm, fun _ _ => rfl, rfl, rfl, rfl⟩
  | i :: is, h, g, v, hv => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨same, kept⟩ := plain_exec (len := len) h.1 g
    change (exec i (patch len g)).bind _ = _ at hv
    rw [same] at hv
    cases first : exec i g with
    | none => rw [first] at hv; cases hv
    | some w =>
      rw [first] at hv
      obtain ⟨u, run, eq, k⟩ := plain_run h.2 w hv
      have k' := kept w first
      refine ⟨u, ?_, eq, fun r hr => (k.1 r hr).trans (k'.1 r hr), k.2.1.trans k'.2.1, k.2.2.1.trans k'.2.2.1,
        k.2.2.2.trans k'.2.2.2⟩
      change (exec i g).bind _ = _
      rw [first]
      exact run

/-- Wrapped instructions run as verified-garbage's do. -/
private theorem wrapped_run (s : S) : ∀ (is : List VG.X86_64.Instr) (g : VG.X86_64.State),
    runBlock I (is.map .vg) (on s g) = (runBlock VG.X86_64.isa is g).map (on s)
  | [], g => rfl
  | i :: is, g => by
    change ((exec i g).map (on s)).bind (runBlock I (is.map .vg)) = ((exec i g).bind (runBlock VG.X86_64.isa is)).map (on s)
    cases exec i g with
    | none => rfl
    | some u => exact wrapped_run s is u

/-- A key schedule's program. -/
def expand : Algorithm → Prog I
  | .AES_128 => Rind.X86_64.AesNi.expand128
  | .AES_192 => Rind.X86_64.AesNi.expand192
  | .AES_256 => Rind.X86_64.AesNi.expand256

open VG.Impl.Aes.X86_64.AesNi in
/-- Verified-garbage's instructions for the same key size. -/
private def theirs : Algorithm → List VG.X86_64.Instr
  | .AES_128 => rcons ++ expand128
  | .AES_192 => rcons ++ expand192
  | .AES_256 => rcons ++ expand256

set_option maxRecDepth 100000 in
private theorem expand_eq (alg : Algorithm) : expand alg = .block ((theirs alg).map .vg) := by cases alg <;> rfl

set_option maxRecDepth 100000 in
private theorem expand_plain (alg : Algorithm) : (theirs alg).all plain = true := by cases alg <;> decide +kernel

open VG.Proof.Aes.X86_64.AesNi.Key in
private theorem theirs_run (alg : Algorithm) {g : VG.X86_64.State} (h : VG.Proof.Aes.X86_64.AesNi.Key.Pre g)
    (hl : (g.gpr .rsi).toNat = 4 * nk alg) :
    ∃ v, runBlock VG.X86_64.isa (theirs alg) g = some v ∧ KS g (nk alg) (4 * (nk alg + 7)) v := by
  apply VG.X86_64.WP.runBlock_of
  cases alg <;>
    refine WP.block_append_iff.mpr (WP.mono (rcons_ok g) fun _ ⟨frame, constants⟩ => ?_)
  · exact expand128_ok h hl frame constants
  · exact expand192_ok h hl frame constants
  · exact expand256_ok h hl frame constants

open rind.abi (le read_le) in
theorem expand_run {alg : Algorithm} {s : S} (h : ExpandPre alg s) : WP I (expand alg) s (ExpandPost alg s) := by
  have size : 4 * nk alg = 16 ∨ 4 * nk alg = 24 ∨ 4 * nk alg = 32 := by cases alg <;> decide
  have len : (BitVec.ofNat 64 (4 * nk alg)).toNat = 4 * nk alg := by rw [BitVec.toNat_ofNat]; omega
  have pre : VG.Proof.Aes.X86_64.AesNi.Key.Pre (patch (4 * nk alg) s.vg) := by
    refine ⟨?_, ?_, fun a h₁ h₂ => ?_, ?_⟩
    · change s.vg.rd = [⟨s.vg.gpr .rdi, (BitVec.ofNat 64 (4 * nk alg)).toNat⟩]
      rw [len, h.rd]
    · change (⟨s.vg.gpr .rdx, 240⟩ : Region) ∈ s.vg.wr
      rw [h.wr]; exact List.mem_singleton_self _
    · change (⟨s.vg.gpr .rdx + 240, 8⟩ : Region).Contains a 1 at h₁
      change (⟨s.vg.gpr .rdx, 240⟩ : Region).Contains a 1 at h₂
      simp only [Region.Contains] at h₁ h₂
      bv_omega
    · change (BitVec.ofNat 64 (4 * nk alg)).toNat = 16 ∨ (BitVec.ofNat 64 (4 * nk alg)).toNat = 24 ∨
        (BitVec.ofNat 64 (4 * nk alg)).toNat = 32
      rw [len]; exact size
  obtain ⟨v, run, post⟩ := theirs_run alg pre len
  obtain ⟨u, mine, rfl, kept⟩ := plain_run (expand_plain alg) s.vg run
  rw [expand_eq]
  refine start ⟨on s u, by rw [wrapped_run, mine]; rfl, kept.1, ?_, post.frame, fun i hi => ?_⟩
  · simp only [rest, vg_on, kept.2.1, kept.2.2.1, kept.2.2.2]
    rfl
  · have bytes := (VG.Proof.Aes.X86_64.AesNi.Key.fin pre (by cases alg <;> decide) len post).2
    change memoryBytes u.mem (s.vg.gpr .rdx) (16 * (Spec.Aes.rounds ((BitVec.ofNat 64 (4 * nk alg)).toNat / 4) + 1)) =
      Spec.Aes.expandKey (memoryBytes s.vg.mem (s.vg.gpr .rdi) (BitVec.ofNat 64 (4 * nk alg)).toNat) at bytes
    rw [len, show Spec.Aes.rounds (4 * nk alg / 4) = nr alg by cases alg <;> rfl,
      rind.vale.vg.expandKey_eq alg _ (by simp [memoryBytes]), leSeqQuad32ToBytes] at bytes
    have written : memoryBytes u.mem (s.vg.gpr .rdx) (16 * (nr alg + 1)) =
        le (keyToRoundKeys alg (seqNat8ToSeqNat32LE (memoryBytes s.vg.mem (s.vg.gpr .rdi) (4 * nk alg)))) :=
      bytes.trans (List.flatMap_congr fun x _ => (rind.vale.toLEBytes_eq x).symm)
    have count (raw) : (keyToRoundKeys alg raw).length = nr alg + 1 := by simp [keyToRoundKeys_eq]
    rw [getElem!_pos _ i (by rw [count]; omega)]
    exact read_le (k := 16) (by decide) written i (by rw [count]; omega)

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

theorem invert_constant_time_of {n : Nat} {code : Prog I} (hc : (check [] code (entry [.rdi, .rsi])).isSome = true) :
    ConstantTime I (InvertPre n) InvertPublic code :=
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

theorem initial_block (n : Nat) : Pre n (initial (16 * (n + 1)) 16) := ⟨rfl, rfl⟩

theorem initial_invert {n : Nat} (hn : n ≤ 14) : InvertPre n (initial (16 * (n + 1)) (16 * (n + 1))) := by
  refine ⟨rfl, rfl, fun a h₁ h₂ => ?_⟩
  simp only [Region.Contains, initial, reduceCtorEq, ite_false, ite_true] at h₁ h₂
  bv_omega

theorem initial_expand (alg : Algorithm) : ExpandPre alg
    { initial 0 0 with vg := { (initial 0 0).vg with rd := [⟨0, 4 * nk alg⟩], wr := [⟨0x100000000, 240⟩] } } := ⟨rfl, rfl⟩

/-! ## The twelve blocks -/

/-- AES's numbers of rounds. -/
def Rounds (n : Nat) : Prop := n = 10 ∨ n = 12 ∨ n = 14

set_option maxRecDepth 100000 in
theorem encrypt_correct {n : Nat} (hn : Rounds n) :
    (∀ s, Pre n s → ∃ t u, Exec I (Rind.X86_64.AesNi.encrypt n) s t u ∧
      Post evalRound (fun s k => shiftRows (subBytes s) ^^^ k) n s u) ∧
      ConstantTime I (Pre n) Public (Rind.X86_64.AesNi.encrypt n) ∧ ∃ s, Pre n s := by
  have middle : XBinOp.eval .aesenc = evalRound := by
    funext s k; rw [vaes.aesenc_eq, evalRound, subBytes_shiftRows]
  have last : XBinOp.eval .aesenclast = fun s k => shiftRows (subBytes s) ^^^ k := by
    funext s k; rw [vaes.aesenclast_eq, subBytes_shiftRows]
  refine ⟨fun s h => ?_, ?_, _, initial_block n⟩
  · rw [← middle, ← last]
    exact block_run h .aesenc .aesenclast
  · rcases hn with rfl | rfl | rfl <;> exact block_constant_time (by decide +kernel)

set_option maxRecDepth 100000 in
theorem decrypt_correct {n : Nat} (hn : Rounds n) :
    (∀ s, Pre n s → ∃ t u, Exec I (Rind.X86_64.AesNi.decrypt n) s t u ∧
      Post eqInvRound (fun s k => invShiftRows (invSubBytes s) ^^^ k) n s u) ∧
      ConstantTime I (Pre n) Public (Rind.X86_64.AesNi.decrypt n) ∧ ∃ s, Pre n s := by
  have middle : XBinOp.eval .aesdec = eqInvRound := by funext s k; exact vaes.aesdec_eq s k
  have last : XBinOp.eval .aesdeclast = fun s k => invShiftRows (invSubBytes s) ^^^ k := by
    funext s k; rw [vaes.aesdeclast_eq, invSubBytes_invShiftRows]
  refine ⟨fun s h => ?_, ?_, _, initial_block n⟩
  · rw [← middle, ← last]
    exact block_run h .aesdec .aesdeclast
  · rcases hn with rfl | rfl | rfl <;> exact block_constant_time (by decide +kernel)

set_option maxRecDepth 100000 in
theorem invert_correct {n : Nat} (hn : Rounds n) :
    (∀ s, InvertPre n s → ∃ t u, Exec I (Rind.X86_64.AesNi.invert n) s t u ∧ InvertPost n s u) ∧
      ConstantTime I (InvertPre n) InvertPublic (Rind.X86_64.AesNi.invert n) ∧ ∃ s, InvertPre n s := by
  have small : n ≤ 14 := by rcases hn with rfl | rfl | rfl <;> decide
  refine ⟨fun _ h => invert_run (by omega) h, ?_, _, initial_invert small⟩
  rcases hn with rfl | rfl | rfl <;> exact invert_constant_time_of (by decide +kernel)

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
