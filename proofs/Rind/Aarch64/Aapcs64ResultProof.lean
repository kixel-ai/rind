module
public import Rind.Aarch64.Aapcs64Result
public import Rind.Aarch64.Aapcs64Possible
@[expose] public section

/-!
# Calls that return more than their buffers, as proofs read them

Every description that `CallDesc.callWith` takes has an entry state and a
result, so no rule over one is vacuous. With nothing added it says what
`CallDesc.call` does.
-/

open VG VG.AArch64 Rind.AArch64 ArmPilot ArmPilot.Routine rind.abi
open rind.aarch64.asm (S I)
namespace rind.aarch64.aapcs64

variable {α β ρ : Type} [Layout β] [Returns ρ] {d : CallDesc β} {copies : List (Fin 31 × Fin 31)}

theorem Copied.nodup (ok : Copied d copies = true) : (d.args.map (·.1) ++ copies.map (·.1)).Nodup :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1

theorem Copied.arg (ok : Copied d copies = true) {c : Fin 31 × Fin 31} (h : c ∈ copies) : c.2 ∈ d.args.map (·.1) :=
  List.contains_iff_mem.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 c h)

/-- `x` with each copy made. -/
def copying (copies : List (Fin 31 × Fin 31)) (x : Nat → BitVec 64) (i : Nat) : BitVec 64 :=
  ((copies.find? (·.1.val == i)).map fun c => x c.2).getD (x i)

theorem copying_arg (ok : Copied d copies = true) {r : Fin 31} (h : r ∈ d.args.map (·.1)) (x) :
    copying copies x r = x r := by
  have apart := (List.nodup_append'.mp (Copied.nodup ok)).2.2
  rw [copying, List.find?_eq_none.mpr fun c hc e => apart h (List.mem_map.mpr ⟨c, hc, Fin.ext (eq_of_beq e)⟩)]
  rfl

theorem copying_copy (ok : Copied d copies = true) {c : Fin 31 × Fin 31} (h : c ∈ copies) (x) :
    copying copies x c.1 = copying copies x c.2 := by
  rw [copying_arg ok (Copied.arg ok h)]
  obtain ⟨b, eq⟩ := Option.isSome_iff_exists.mp <| List.find?_isSome (p := (·.1.val == c.1.val)) |>.mpr
    ⟨c, h, beq_self_eq_true _⟩
  have same : b.1.val == c.1.val := by simpa using List.find?_some eq
  have distinct := (List.nodup_append'.mp (Copied.nodup ok)).2.1
  obtain rfl : b = c := List.inj_on_of_nodup_map distinct (List.mem_of_find?_eq_some eq) h (Fin.ext (eq_of_beq same))
  rw [copying, eq]
  rfl

variable {rust : Aeneas.Std.Result α} {code : Code} {value : β → ρ → α} {link : Linkable code d.statics = true}
  {ok : Copied d copies = true}

/-- No rule over these calls is vacuous. -/
theorem CallDesc.possible_with : Possible (d.callWith rust code value copies link ok) := by
  obtain ⟨s, entry⟩ := entry_satisfiable d link
  let t : Running := ⟨s.image, { s.cpu with x := copying copies s.cpu.x }⟩
  have keep {r : Fin 31} (h : r ∈ d.args.map (·.1)) : t.cpu.x r = s.cpu.x r := copying_arg ok h _
  have outs : d.outputs t.cpu = d.outputs s.cpu := writable_congr fun a ha => keep (List.mem_map_of_mem ha)
  have ins : d.inputs t = d.inputs s := congrArg (· ++ _) (shared_congr fun a ha => keep (List.mem_map_of_mem ha))
  have own : d.owned t.cpu = d.owned s.cpu := congrArg (_ :: ·) outs
  have entry' : Entry d code t := {
    loaded := entry.loaded
    align := entry.align
    args a ha := (keep (List.mem_map_of_mem ha)).symm ▸ entry.args a ha
    statics := entry.statics
    owned := own ▸ entry.owned
    inputs := by rw [ins, own]; exact entry.inputs
    room := entry.room
    whole := by rw [ins, outs]; exact entry.whole }
  refine ⟨⟨t, ⟨entry', fun c hc => copying_copy ok hc _⟩, entry'.loaded⟩, fun a u _ _ => ?_⟩
  obtain ⟨b, h⟩ := d.onto u.cpu.mem fun r => a.cpu.x r
  exact ⟨_, b, h, rfl⟩

/-- With nothing added it is `CallDesc.call`. -/
theorem callWith_call {rust : Aeneas.Std.Result β} {ok : Copied d [] = true} :
    Sound (d.callWith rust code (fun b (_ : Unit) => b) [] link ok) ↔ Sound (d.call rust code link) := by
  simp [Sound, CallDesc.callWith, CallDesc.call]

/-- `CallDesc.callWith` as a proof about RindIsa's state reads it. -/
def _root_.rind.aarch64.model.CallDesc.sailWith (rust : Aeneas.Std.Result α) (code : Prog I) (d : model.CallDesc β)
    (value : β → ρ → α) (copies : List (Reg × Reg)) : SailCall α where
  rust := rust
  code := code
  entry s := model.Entry d s ∧ ∀ c ∈ copies, s.vg.gpr c.1 = s.vg.gpr c.2
  frame := model.Frame d
  output s u r := ∃ b, d.Returned s.vg.gpr u.vg.mem b ∧ r = value b (Returns.read (u.vg.gpr .x1 ++ u.vg.gpr .x0))

/-- As `Sound.sail`, for code that returns more than its buffers. -/
theorem _root_.rind.abi.Sound.sailWith {prog : Prog I} (sound : Sound (d.callWith rust code value copies link ok))
    (words : object code.body = ⟨function prog⟩ := by release_words) (named : d.Named := by rfl)
    (fn : code.inline = false := by rfl)
    (indices : ∀ c ∈ copies, (taint.regOf c.1).index = c.1.val ∧ (taint.regOf c.2).index = c.2.val := by decide) :
    Sound ((d.model named).sailWith rust prog value (copies.map fun c => (taint.regOf c.1, taint.regOf c.2))) := by
  refine sound_function sound words named fn (fun ⟨entry, same⟩ => ⟨entry, entry.model, fun c hc => ?_⟩) ?_
  · obtain ⟨c, mem, rfl⟩ := List.mem_map.mp hc
    change _ = _
    simp only [describe, (indices c mem).1, (indices c mem).2]
    exact same c mem
  · rintro s u x r rel ⟨b, back, rfl⟩
    refine ⟨b, returned_model rel back, ?_⟩
    rw [← rel.gpr, ← rel.gpr]
    rfl

private theorem low_word (x1 x0 : BitVec 64) : (x1 ++ x0).setWidth 32 = x0.setWidth 32 := by
  rw [← BitVec.setWidth_setWidth_of_le (x := x1 ++ x0) (show 32 ≤ 64 by decide), BitVec.setWidth_append]
  simp

/-- A `u32` that code returns is the low half of x0. -/
theorem returned_u32 {x1 x0 : BitVec 64} {v : Aeneas.Std.U32} :
    (Returns.read (x1 ++ x0) : Aeneas.Std.U32) = v ↔ x0.setWidth 32 = v.bv :=
  low_word x1 x0 ▸ ⟨fun h => congrArg (·.bv) h, fun h => (Aeneas.Std.UScalar.eq_equiv_bv_eq ..).mpr h⟩

/-- So is an `i32`. -/
theorem returned_i32 {x1 x0 : BitVec 64} {v : Aeneas.Std.I32} :
    (Returns.read (x1 ++ x0) : Aeneas.Std.I32) = v ↔ x0.setWidth 32 = v.bv :=
  low_word x1 x0 ▸ ⟨fun h => congrArg (·.bv) h, fun h => (Aeneas.Std.IScalar.eq_equiv_bv_eq ..).mpr h⟩

end rind.aarch64.aapcs64
