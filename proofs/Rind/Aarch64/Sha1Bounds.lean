module
public import Rind.Aarch64.Sha1HwRoutine
public import Rind.Aarch64.SailRun
public import Trial.EndToEnd
import Std.Tactic.BVDecide
@[expose] public section

/-! The two SHA-1 routines are proven on Arm's machine and not in a model with regions. Their runs load
and store only in the memory of the call.

Their contracts already say which addresses a run uses, in order (`Post.trace`). A word fixes how many
of them are its own, and their size (`Trial.accesses`). So the list says it all, and the routines'
own proofs stay as they are. -/

open ArmPilot ArmPilot.Routine VG
namespace Sha1Bounds
set_option autoImplicit true

/-! ## How many accesses a word makes -/

/-- `q` adds `n` addresses to the trace. -/
def Logs (q : SailM β) (n : Nat) : Prop := ∀ {s r}, q s = some r → ∃ xs, xs.length = n ∧ r.2.trace = s.trace ++ xs
/-- `q` adds none. -/
class Quiet (q : SailM β) : Prop where
  quiet {s r} : q s = some r → r.2.trace = s.trace

instance {q : SailM β} {g : β → SailM γ} [Quiet q] [∀ b, Quiet (g b)] : Quiet (q >>= g) where
  quiet h := let ⟨_, _, a, b⟩ := Trial.run_bind h; (Quiet.quiet b).trans (Quiet.quiet a)
instance {c : Prop} [Decidable c] {p q : SailM β} [Quiet p] [Quiet q] : Quiet (if c then p else q) where
  quiet h := by split at h <;> exact Quiet.quiet h
instance : Quiet (Pure.pure b : SailM β) where quiet h := by cases h; rfl
instance {q : SailM β} {f : β → γ} [Quiet q] : Quiet (f <$> q) := map_eq_pure_bind f q ▸ inferInstance
instance : Quiet (reject : SailM β) where quiet h := by cases h
instance : Quiet (X_read r w) where quiet h := by unfold X_read at h; split at h <;> cases h <;> rfl
instance : Quiet (X_set r w v) where quiet h := by unfold X_set at h; split at h <;> cases h <;> rfl
instance : Quiet (SP_read ()) where quiet h := by cases h; rfl
instance : Quiet (SP_set v) where quiet h := by cases h; rfl
instance : Quiet (V_read r w) where quiet h := by cases h; rfl
instance : Quiet (V_set r w v) where quiet h := by cases h; rfl
instance : Quiet (PC_read ()) where quiet h := by cases h; rfl
instance : Quiet (setFlags v) where quiet h := by cases h; rfl
instance : Quiet (BranchTo p t c) where quiet h := by cases h; rfl
instance : Quiet (BranchNotTaken t c) where quiet h := by cases h; rfl
instance : Quiet (CheckSPAlignment ()) where quiet h := by unfold CheckSPAlignment at h; split at h <;> cases h; rfl

instance : Quiet (DecodeShift k) := by unfold DecodeShift; split <;> infer_instance
instance : Quiet (ShiftReg r k a w) := by unfold ShiftReg; cases k <;> infer_instance
instance : Quiet (ROL x k) := by unfold ROL; infer_instance
instance : Quiet (DecodeBitMasks n s r i w) := by unfold DecodeBitMasks; infer_instance

instance : Quiet (execute_aarch64_instrs_system_hints o) := by unfold execute_aarch64_instrs_system_hints; cases o; infer_instance

theorem Logs.none {q : SailM β} [Quiet q] : Logs q 0 := fun h => ⟨[], rfl, by rw [Quiet.quiet h, List.append_nil]⟩
theorem Logs.bind {q : SailM β} {g : β → SailM γ} (l : Logs q n) (l' : ∀ b, Logs (g b) k) : Logs (q >>= g) (k + n) := fun h => by
  obtain ⟨_, _, a, b⟩ := Trial.run_bind h
  obtain ⟨xs, x, hx⟩ := l a
  obtain ⟨ys, y, hy⟩ := l' _ b
  exact ⟨xs ++ ys, by rw [List.length_append, x, y, Nat.add_comm], by rw [hy, hx, List.append_assoc]⟩
theorem Logs.skip {q : SailM β} {g : β → SailM γ} [Quiet q] (l : ∀ b, Logs (g b) n) : Logs (q >>= g) n := Logs.none.bind l
theorem Logs.read : Logs (Mem_read a n) 1 := fun h => by cases h; exact ⟨[a], rfl, rfl⟩
theorem Logs.write : Logs (Mem_set a n v) 1 := fun h => by cases h; exact ⟨[a], rfl, rfl⟩
/-- Count the accesses of a program of Sail's. -/
local macro "logs" : tactic => `(tactic| repeat' first
  | exact Logs.none | exact Logs.read | exact Logs.write | refine Logs.skip fun _ => ?_ | refine Logs.read.bind fun _ => ?_ | refine Logs.write.bind fun _ => ?_ | split)

/-- The number of accesses of the forms that SHA-1 uses, with the fields that it uses. -/
def count : Fields → Option Nat
  | .stpPre _ _ _ _ l opc | .stp _ _ _ _ l opc | .ldp _ _ _ _ l opc => if (l, opc) ∈ [(0, 0), (0, 2), (1, 0), (1, 2)] then some 2 else none
  | .ldr _ _ _ opc size | .str _ _ _ opc size => if (opc, size) ∈ [(1, 2), (0, 2)] then some 1 else none
  | .ldur _ _ _ opc size | .ldrPost _ _ _ opc size => if (opc, size) = (1, 3) then some 1 else none
  | .add .. | .subImm .. | .addReg .. | .eorR .. | .andR .. | .bicR .. | .orrR .. | .extr .. | .ubfm .. | .rev .. | .movz .. | .movk ..
  | .adrp .. | .adr .. | .nop .. | .cbnz .. | .ret .. | .sha1h .. | .sha1c .. | .sha1p .. | .sha1m .. | .sha1su0 .. | .sha1su1 .. => some 0
  | .vadd _ _ _ size u q => if (size, u, q) = (2, 0, 1) then some 0 else none
  | .vorr _ n m opc q => if (opc, q) = (2, 1) ∧ n = m then some 0 else none
  | .veor d n m opc q => if (opc, q) = (0, 1) ∧ n = d ∧ m = d then some 0 else none
  | .rev32V _ _ o size u q => if (o, size, u, q) = (0, 0, 1, 1) then some 0 else none
  | .ld1S t n size s opc r m l q => if (t, n, size, s) = (1, 0, 0, 0) ∧ (opc, r, m, l, q) = (4, 0, 0, 1, 0) then some 1 else none
  | .st1S t n size s opc r m l q => if (t, n, size, s) = (1, 0, 0, 0) ∧ (opc, r, m, l, q) = (4, 0, 0, 0, 0) then some 1 else none
  | .st1Post t n size opc m l q => if (t, n, size, opc, m, l, q) = (0, 0, 2, 7, 31, 0, 1) then some 4 else none
  | .ld1 t n size opc l q => if (t, n, size, opc, l, q) = (16, 4, 2, 2, 1, 1) then some 16 else none
  | .ld1Post t n size opc m l q => if (t, n, size, opc, m, l, q) = (0, 0, 2, 7, 31, 1, 1) then some 4 else
    if (t, n, size, opc, m, l, q) = (4, 1, 0, 2, 31, 1, 1) then some 64 else none
  | _ => none

/-- Open the program of a form. -/
local macro "program" : tactic => `(tactic| simp [ArmPilot.run, decode_hint_aarch64_instrs_system_hints,
    decode_stp_gen_aarch64_instrs_memory_pair_general_pre_idx, decode_ldp_gen_aarch64_instrs_memory_pair_general_offset,
    decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned,
    decode_ldur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal,
    decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx,
    decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate,
    decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, decode_and_log_shift_aarch64_instrs_integer_logical_shiftedreg,
    decode_extr_aarch64_instrs_integer_ins_ext_extract_immediate, decode_ubfm_aarch64_instrs_integer_bitfield,
    decode_rev_aarch64_instrs_integer_arithmetic_rev, decode_movk_aarch64_instrs_integer_ins_ext_insert_movewide,
    decode_adr_aarch64_instrs_integer_arithmetic_address_pc_rel, decode_cbnz_aarch64_instrs_branch_conditional_compare,
    decode_blr_aarch64_instrs_branch_unconditional_register, decode_sha1h_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_hash,
    decode_sha1c_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_choose,
    decode_sha1p_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_parity,
    decode_sha1m_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_majority,
    decode_sha1su0_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_sched0, decode_sha1su1_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_sched1,
    execute_aarch64_instrs_memory_pair_general_post_idx, execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx,
    execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, execute_aarch64_instrs_integer_arithmetic_add_sub_immediate,
    execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, execute_aarch64_instrs_integer_logical_shiftedreg,
    execute_aarch64_instrs_integer_ins_ext_extract_immediate, execute_aarch64_instrs_integer_bitfield, execute_aarch64_instrs_integer_arithmetic_rev,
    execute_aarch64_instrs_integer_ins_ext_insert_movewide, execute_aarch64_instrs_integer_arithmetic_address_pc_rel,
    execute_aarch64_instrs_branch_conditional_compare, execute_aarch64_instrs_branch_unconditional_register,
    execute_aarch64_instrs_vector_crypto_sha2op_sha1_hash, execute_aarch64_instrs_vector_crypto_sha3op_sha1_hash_choose,
    execute_aarch64_instrs_vector_crypto_sha3op_sha1_hash_parity, execute_aarch64_instrs_vector_crypto_sha3op_sha1_hash_majority,
    execute_aarch64_instrs_vector_crypto_sha3op_sha1_sched0, execute_aarch64_instrs_vector_crypto_sha2op_sha1_sched1])

theorem Logs.step {f : Fields} (l : Logs (ArmPilot.run f) n) {s t : Machine} (h : execute f s = some t) :
    ∃ xs, xs.length = n ∧ t.trace = s.trace ++ xs := by
  obtain ⟨_, run, rfl⟩ := Option.map_eq_some_iff.mp h
  exact l run

open rind.aarch64.sha1Hw in
theorem counted {f : Fields} {n : Nat} (c : count f = some n) {s t : Machine} (h : execute f s = some t) :
    ∃ xs, xs.length = n ∧ t.trace = s.trace ++ xs := by
  have same {d : Nat} {v : BitVec 2048} (e : execute f s = some (s.writeZ d v)) :
      ∃ xs, xs.length = 0 ∧ t.trace = s.trace ++ xs := by cases h.symm.trans e; exact ⟨[], rfl, (List.append_nil _).symm⟩
  unfold count at c
  split at c <;> (repeat' split at c) <;> cases c
  case h_1.isTrue.refl l | h_2.isTrue.refl l | h_3.isTrue.refl l =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at l
    rcases l with l | l | l | l <;> cases l <;> refine Logs.step ?_ h <;> program <;> logs
  case h_4.isTrue.refl l | h_5.isTrue.refl l =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at l
    rcases l with l | l <;> cases l <;> refine Logs.step ?_ h <;> program <;> logs
  case h_6.isTrue.refl l | h_7.isTrue.refl l => cases l; refine Logs.step ?_ h; program; logs
  case h_31.isTrue.refl l => cases l; exact same (run_vadd _ _ _ _)
  case h_32.isTrue.refl l => obtain ⟨⟨⟩, rfl⟩ := l; exact same (run_vmov _ _ _)
  case h_33.isTrue.refl l => obtain ⟨⟨⟩, rfl, rfl⟩ := l; exact same (run_vzero _ _)
  case h_34.isTrue.refl l => cases l; exact same (run_rev32 _ _ _)
  case h_35.isTrue.refl l => obtain ⟨⟨⟩, ⟨⟩⟩ := l; cases h.symm.trans (run_ld1s s); exact ⟨_, rfl, rfl⟩
  case h_36.isTrue.refl l => obtain ⟨⟨⟩, ⟨⟩⟩ := l; cases h.symm.trans (run_st1s s); exact ⟨_, rfl, rfl⟩
  case h_37.isTrue.refl l => cases l; cases h.symm.trans (run_st1q s); exact ⟨_, rfl, rfl⟩
  case h_38.isTrue.refl l => cases l; cases h.symm.trans (run_ld1k s); exact ⟨_, rfl, by simp only [List.append_assoc]; rfl⟩
  case h_39.isTrue.refl l => cases l; cases h.symm.trans (run_ld1q s); exact ⟨_, rfl, rfl⟩
  case h_39.isFalse.isTrue.refl l => cases l; cases h.symm.trans (run_ld1m s); exact ⟨_, rfl, by simp only [List.append_assoc]; rfl⟩
  all_goals (refine Logs.step ?_ h; program; logs)

/-! ## So the list of addresses says where a run goes -/

/-- The sizes of a word's accesses, in order, and whether they store. -/
def log (f : Fields) : List (Nat × Bool) := List.replicate ((count f).getD 0) (Trial.accesses f)
/-- An access of this size and direction, at this address, is allowed. -/
def Ok (loads stores : Addr → Prop) (n : Nat × Bool) (a : Addr) : Prop := Trial.Within (if n.2 then stores else loads) a n.1

variable {im : Image} {loads stores : Addr → Prop}

theorem step_same : Trial.step = ArmPilot.step ArmPilot.execute := by
  funext w m
  simp only [Trial.step, ArmPilot.step]
  rcases ArmPilot.dispatch w with _ | f <;> [rfl; (cases f <;> rfl)]

theorem all_of {n : Nat} {p : Nat × Bool} {xs : List Addr} (h : List.Forall₂ (Ok loads stores) (List.replicate n p) xs) :
    ∀ x ∈ xs, Ok loads stores p x := by
  induction n generalizing xs with
  | zero => cases h; exact fun _ m => absurd m List.not_mem_nil
  | succ n ih =>
    cases h with
    | cons here rest => exact fun x m => (List.mem_cons.mp m).elim (· ▸ here) (ih rest x)

/-- A run whose addresses are known stays where the claim says if each of them does. -/
theorem staysFor {pcs : List Addr} {fs : List Fields} {a z : Machine} (h : im.Runs a pcs z)
    (words : pcs.map (fun q => (im.fetch q).bind dispatch) = fs.map some) (known : ∀ f ∈ fs, (count f).isSome) :
    ∃ T, z.trace = a.trace ++ T ∧ (List.Forall₂ (Ok loads stores) (fs.flatMap log) T → Trial.StaysFor loads stores im.fetch pcs.length a) := by
  induction pcs generalizing a fs with
  | nil =>
    obtain rfl := (Prod.mk.inj (Option.some.inj h)).2
    exact ⟨[], (List.append_nil _).symm, fun _ => trivial⟩
  | cons p pcs ih =>
    cases fs with
    | nil => cases words
    | cons f fs =>
      simp only [List.map_cons, List.cons.injEq] at words
      simp only [Image.Runs, List.length_cons, Image.run, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨w, fetch, b, ok, ⟨_, _⟩, run, eq⟩ := h
      simp only [Prod.mk.injEq, List.cons.injEq] at eq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := eq
      have dec : dispatch w = some f := by simpa [fetch] using words.1
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (known f (.head _))
      obtain ⟨T, tr, rest⟩ := ih run words.2 fun g m => known g (.tail _ m)
      have ok' := ok
      simp only [ArmPilot.step, dec, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at ok'
      obtain ⟨t, e, last⟩ := ok'
      obtain ⟨xs, len, more⟩ := counted hn e
      have same : b.trace = a.trace ++ xs := by
        rw [← more]
        simp only [Option.pure_def, Option.some.injEq] at last
        subst last
        split <;> rfl
      refine ⟨xs ++ T, by rw [tr, same, List.append_assoc], fun all => ?_⟩
      simp only [List.flatMap_cons] at all
      have size : (log f).length = xs.length := by rw [log, List.length_replicate, hn, len]; rfl
      have first := List.forall₂_take_append _ _ _ all
      have second := List.forall₂_drop_append _ _ _ all
      rw [← size, List.take_left] at first
      rw [← size, List.drop_left] at second
      intro w' m' fetch' ok'
      obtain rfl := Option.some.inj (fetch.symm.trans fetch')
      rw [step_same, ok] at ok'
      obtain rfl := Option.some.inj ok'
      refine ⟨fun g d x m => ?_, rest second⟩
      obtain rfl := Option.some.inj (dec.symm.trans d)
      rw [same, List.drop_left] at m
      exact all_of first x m

/-! ## The routines -/

open rind.aarch64.sha1Nohw (elements_cons Loaded)

theorem part {S : Addr → Prop} {p : Addr} {n : Nat} (h : Trial.Within S p n) (k m : Nat) (le : k + m ≤ n) : Trial.Within S (p + .ofNat 64 k) m :=
  fun i lt => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h _ (by omega)

/-- `k` accesses of `n` bytes each, one after the other. -/
theorem row (n k : Nat) (st : Bool) {p : Addr} (h : Trial.Within (if st then stores else loads) p (n * k)) :
    List.Forall₂ (Ok loads stores) (List.replicate k (n, st)) (elements p n k) := by
  induction k generalizing p with
  | zero => exact .nil
  | succ k ih =>
    rw [elements_cons]
    refine .cons ?_ (ih (part h n (n * k) (by rw [Nat.mul_succ]; omega)))
    have := part h 0 n (by rw [Nat.mul_succ]; omega)
    rwa [BitVec.add_zero] at this

/-- A loop over 64-byte blocks. -/
theorem loop {l : List (Nat × Bool)} {g : Addr → List Addr} (h : ∀ p, Trial.Within loads p 64 → List.Forall₂ (Ok loads stores) l (g p))
    {k : Nat} {p : Addr} (all : Trial.Within loads p (64 * k)) :
    List.Forall₂ (Ok loads stores) (List.replicate k l).flatten ((elements p 64 k).flatMap g) := by
  induction k generalizing p with
  | zero => exact .nil
  | succ k ih =>
    rw [elements_cons, List.replicate_succ, List.flatten_cons, List.flatMap_cons]
    have := part all 0 64 (by omega)
    rw [BitVec.add_zero] at this
    exact List.rel_append (h p this) (ih (part all 64 (64 * k) (by omega)))

theorem repeated {α β : Type} (k : Nat) (l : List α) (g : α → List β) : (List.replicate k l).flatten.flatMap g = (List.replicate k (l.flatMap g)).flatten := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, List.flatten_cons, List.flatMap_append, ih]

/-- A routine that is a prologue, a loop over blocks and an epilogue. -/
theorem whole {before body after : List Fields} {p₀ p₁ p₂ q : Addr} {k : Nat} {a z : Machine} {t₀ t₂ : List Addr} {g : Addr → List Addr}
    (run : im.Runs a (elements p₀ 4 before.length ++ (List.replicate k (elements p₁ 4 body.length)).flatten ++ elements p₂ 4 after.length) z)
    (h₀ : Loaded im p₀ before) (h₁ : Loaded im p₁ body) (h₂ : Loaded im p₂ after)
    (known : (before ++ body ++ after).all (fun f => (count f).isSome) = true)
    (trace : z.trace = a.trace ++ (t₀ ++ (elements q 64 k).flatMap g ++ t₂))
    (r₀ : List.Forall₂ (Ok loads stores) (before.flatMap log) t₀)
    (r₁ : ∀ p, Trial.Within loads p 64 → List.Forall₂ (Ok loads stores) (body.flatMap log) (g p))
    (r₂ : List.Forall₂ (Ok loads stores) (after.flatMap log) t₂) (blocks : Trial.Within loads q (64 * k)) :
    Trial.StaysFor loads stores im.fetch
      (elements p₀ 4 before.length ++ (List.replicate k (elements p₁ 4 body.length)).flatten ++ elements p₂ 4 after.length).length a := by
  obtain ⟨T, same, stays⟩ := staysFor (loads := loads) (stores := stores) run
    (fs := before ++ (List.replicate k body).flatten ++ after) (by
      unfold Loaded at h₀ h₁ h₂
      simp only [List.map_append, List.map_flatten, List.map_replicate, h₀, h₁, h₂]) fun f m => by
    refine List.all_eq_true.mp known f ?_
    simp only [List.mem_append, List.mem_flatten, List.mem_replicate] at m ⊢
    rcases m with (m | ⟨_, ⟨-, rfl⟩, m⟩) | m
    · exact .inl (.inl m)
    · exact .inl (.inr m)
    · exact .inr m
  obtain rfl := List.append_cancel_left (same.symm.trans trace)
  refine stays ?_
  rw [List.flatMap_append, List.flatMap_append, repeated]
  exact List.rel_append (List.rel_append r₀ (loop r₁ blocks)) r₂

/-- The memory that a call of either routine may use: the digest, the blocks and its own stack. -/
structure Memory (loads stores : Addr → Prop) (a : Machine) (stack : Nat) : Prop where
  digest : Trial.Within loads (a.x 0) 20
  result : Trial.Within stores (a.x 0) 20
  blocks : Trial.Within loads (a.x 1) (64 * (a.x 2).toNat)
  restore : Trial.Within loads (a.sp - .ofNat 64 stack) stack
  save : Trial.Within stores (a.sp - .ofNat 64 stack) stack

section
open rind.aarch64.sha1Nohw

set_option maxRecDepth 100000 in
theorem nohw_known : (prologue ++ (body ++ [Fields.cbnz 2 0x7fc18 1 1]) ++ (epilogue ++ [Fields.ret 0 30 0 0 2 0])).all (fun f => (count f).isSome) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem nohw_body : (body ++ [Fields.cbnz 2 0x7fc18 1 1]).flatMap log =
    List.replicate 8 (8, false) ++ List.replicate 5 (4, false) ++ List.replicate 5 (4, true) := by decide +kernel

/-- The scalar routine loads and stores only in the memory of the call. -/
theorem nohw_stays {a : Machine} (pl : Placed im a.pc) (pre : Pre a) (m : Memory loads stores a 96) :
    Trial.StaysFor loads stores im.fetch (fetches a).length a := by
  obtain ⟨z, run, post⟩ := contract (im := im.direct) pl a rfl pre
  have h₀ : Loaded im (a.pc + .ofNat 64 0) prologue := segment pl (pre := []) (fs := prologue)
    (post := body ++ [.cbnz 2 0x7fc18 1 1] ++ epilogue ++ [.ret 0 30 0 0 2 0]) (by simp only [rind.aarch64.sha1Nohw.code, List.append_assoc, List.nil_append])
  rw [BitVec.add_zero] at h₀
  have h₁ := segment pl (pre := prologue) (fs := body ++ [.cbnz 2 0x7fc18 1 1]) (post := epilogue ++ [.ret 0 30 0 0 2 0])
    (by simp only [rind.aarch64.sha1Nohw.code, List.append_assoc])
  have h₂ := segment pl (pre := prologue ++ (body ++ [.cbnz 2 0x7fc18 1 1])) (fs := epilogue ++ [.ret 0 30 0 0 2 0]) (post := [])
    (by simp only [rind.aarch64.sha1Nohw.code, List.append_assoc, List.append_nil])
  have trace := post.trace
  simp only [addresses] at trace
  rw [List.append_assoc _ (elements (a.sp - 96 + 16) 8 10)] at trace
  have pcs : fetches a = elements a.pc 4 prologue.length ++
      (List.replicate (a.x 2).toNat (elements (a.pc + .ofNat 64 (4 * prologue.length)) 4 (body ++ [Fields.cbnz 2 0x7fc18 1 1]).length)).flatten ++
      elements (a.pc + .ofNat 64 (4 * (prologue ++ (body ++ [Fields.cbnz 2 0x7fc18 1 1])).length)) 4 (epilogue ++ [Fields.ret 0 30 0 0 2 0]).length := by
    simp only [fetches, List.length_append, List.length_singleton, prologue_length, body_length, epilogue_length]
    rfl
  rw [pcs] at run ⊢
  refine whole run.run h₀ h₁ h₂ nohw_known trace ?_ (fun p h => ?_) ?_ m.blocks
  · exact List.rel_append (row 8 12 true m.save) (row 4 5 false m.digest)
  · rw [nohw_body]
    exact List.rel_append (List.rel_append (row 8 8 false h) (row 4 5 false m.digest)) (row 4 5 true m.result)
  · refine List.rel_append (row 8 10 false (part m.restore 16 80 (by decide))) (.cons ?_ .nil)
    have := part m.restore 0 8 (by decide)
    rwa [BitVec.add_zero] at this
end

section
open rind.aarch64.sha1Hw

theorem joined {p : Addr} {xs ys : List Fields} (l : Loaded im p xs) (r : Loaded im (p + .ofNat 64 (4 * xs.length)) ys) : Loaded im p (xs ++ ys) := by
  unfold Loaded at *
  rw [List.length_append, elements_add, List.map_append, List.map_append, l, r]

theorem adrpDispatch (q : BitVec 21) : dispatch (adrpWord .x4 q) = some (.adrp 4 (q.extractLsb' 2 19) (q.extractLsb' 0 2) 1) := by
  simp only [adrpWord, AArch64.Reg.index]
  simp [dispatch, ArmPilot.ite_eq_iff]
  bv_decide
theorem adrDispatch (q : BitVec 21) : dispatch (adrWord .x4 q) = some (.adr 4 (q.extractLsb' 2 19) (q.extractLsb' 0 2) 0) := by
  simp only [adrWord, AArch64.Reg.index]
  simp [dispatch, ArmPilot.ite_eq_iff]
  bv_decide
theorem addDispatch (v : BitVec 12) : dispatch (loWord .x4 v) = some (.add 4 4 v 0 0 0 1) := by
  simp only [loWord, AArch64.Reg.index]
  simp [dispatch, ArmPilot.ite_eq_iff]
  bv_decide

/-- The two words that load the table's address, whichever the linker left, access nothing. -/
theorem address {pc p : Addr} {hi lo : BitVec 32} (h : AddressWords .x4 pc p hi lo) :
    ∃ f g, dispatch hi = some f ∧ dispatch lo = some g ∧ count f = some 0 ∧ count g = some 0 := by
  cases h with
  | relocated =>
    refine ⟨.adrp 4 _ _ 1, .add 4 4 _ 0 0 0 1, adrpDispatch _, addDispatch _, rfl, rfl⟩
  | relaxed => exact ⟨.nop 0 0, .adr 4 _ _ 0, rfl, adrDispatch _, rfl, rfl⟩

set_option maxRecDepth 100000 in
theorem hw_known : (prologue ++ (body ++ [Fields.cbnz 2 0x7ff9b 1 1]) ++ (epilogue ++ [Fields.ret 0 30 0 0 2 0])).all (fun f => (count f).isSome) = true := by
  decide +kernel
theorem hw_body : (body ++ [Fields.cbnz 2 0x7ff9b 1 1]).flatMap log = List.replicate 64 (1, false) := by decide +kernel

/-- The routine on the crypto extension does too, and it loads from its table. -/
theorem hw_stays {a : Machine} {table : Addr} (pl : Placed im a.pc table) (pre : Pre a table) (m : Memory loads stores a 16)
    (constants : Trial.Within loads table 64) : Trial.StaysFor loads stores im.fetch (fetches a).length a := by
  obtain ⟨z, run, post⟩ := contract (im := im.direct) pl a rfl pre
  obtain ⟨hi, lo, pair, fetchHi, fetchLo⟩ := fetch_pair pl
  obtain ⟨f, g, df, dg, cf, cg⟩ := address pair
  let rest : List Fields := [vzero 1, .ld1Post 0 0 2 7 31 1 1, .ld1S 1 0 0 0 4 0 0 1 0, .subImm 0 0 16 0 0 1 1, .ld1 16 4 2 2 1 1]
  let save : List Fields := [.stpPre 29 31 30 0x7e 0 2, .add 29 31 0 0 0 0 1]
  let old : List Fields := [.adrp 4 0 0 1, .add 4 4 0 0 0 0 1]
  let last : List Fields := epilogue ++ [Fields.ret 0 30 0 0 2 0]
  have h₀ : Loaded im a.pc (save ++ ([f, g] ++ rest)) := by
    refine joined ?_ (joined ?_ ?_)
    · have := segment pl (pre := []) (fs := save) (post := old ++ rest ++ (body ++ [.cbnz 2 0x7ff9b 1 1]) ++ last)
        (by simp only [rind.aarch64.sha1Hw.code, prologue, last, List.append_assoc, List.nil_append]; rfl) (by decide)
      rwa [show a.pc + .ofNat 64 (4 * ([] : List Fields).length) = a.pc from BitVec.add_zero _] at this
    · have second : a.pc + .ofNat 64 (4 * save.length) + .ofNat 64 4 = a.pc + 12 := BitVec.add_assoc _ _ _
      show (elements _ 4 2).map _ = _
      rw [elements_two, List.map_cons, List.map_cons, second, fetchLo, show a.pc + .ofNat 64 (4 * save.length) = a.pc + 8 from rfl, fetchHi,
        Option.bind_some, Option.bind_some, df, dg]
      rfl
    · have := segment pl (pre := save ++ old) (fs := rest) (post := (body ++ [.cbnz 2 0x7ff9b 1 1]) ++ last)
        (by simp only [rind.aarch64.sha1Hw.code, prologue, last, List.append_assoc]; rfl) (by decide)
      rwa [BitVec.add_assoc]
  have h₁ := segment pl (pre := prologue) (fs := body ++ [.cbnz 2 0x7ff9b 1 1]) (post := last)
    (by simp only [rind.aarch64.sha1Hw.code, last, List.append_assoc]) (by decide)
  have h₂ := segment pl (pre := prologue ++ (body ++ [.cbnz 2 0x7ff9b 1 1])) (fs := last) (post := [])
    (by simp only [rind.aarch64.sha1Hw.code, last, List.append_assoc, List.append_nil]) (by decide)
  have trace := post.trace
  simp only [addresses] at trace
  rw [List.append_assoc _ (elements (a.x 0) 4 5) [a.sp - 16]] at trace
  have pcs : fetches a = elements a.pc 4 (save ++ ([f, g] ++ rest)).length ++
      (List.replicate (a.x 2).toNat (elements (a.pc + .ofNat 64 (4 * prologue.length)) 4 (body ++ [Fields.cbnz 2 0x7ff9b 1 1]).length)).flatten ++
      elements (a.pc + .ofNat 64 (4 * (prologue ++ (body ++ [Fields.cbnz 2 0x7ff9b 1 1])).length)) 4 last.length := by
    simp only [fetches, List.length_append, List.length_singleton, prologue_length, body_length, last, epilogue_length]
    rfl
  rw [pcs] at run ⊢
  refine whole run.run h₀ h₁ h₂ ?_ trace ?_ (fun p h => ?_) ?_ m.blocks
  · have := hw_known
    simp only [last, List.all_append, Bool.and_eq_true] at this ⊢
    refine ⟨⟨⟨by decide +kernel, ?_, by decide +kernel⟩, this.1.2⟩, this.2⟩
    simp only [List.all_cons, cf, cg]; rfl
  · have none {f : Fields} (c : count f = some 0) : log f = [] := by rw [log, c]; rfl
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, none cf, none cg, List.nil_append, List.append_nil]
    rw [List.append_assoc]
    refine List.rel_append (row 8 2 true m.save) ?_
    exact List.rel_append (row 4 5 false m.digest) (row 4 16 false constants)
  · rw [hw_body]
    exact row 1 64 false h
  · refine List.rel_append (row 4 5 true m.result) (.cons ?_ .nil)
    have := part m.restore 0 8 (by decide)
    rwa [BitVec.add_zero] at this
end

end Sha1Bounds
