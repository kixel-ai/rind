module
public import Rind.Drop.Aarch64Code
@[expose] public section

/-!
# The AArch64 release drops of HPKE keys and a `rind::KeyPair`

They branch on the value's tags and jump through tables of their own, so each
is proven once for every value of the tags.
-/

namespace Rind.Drop.AArch64
open VG ArmPilot ArmPilot.Routine

-- One at a time, so that they check in parallel.
theorem hpke_public : hpkeAgrees none = true := by decide +kernel
theorem hpke_dh : hpkeAgrees (some 0) = true := by decide +kernel
theorem hpke_ml_kem512 : hpkeAgrees (some 1) = true := by decide +kernel
theorem hpke_ml_kem768 : hpkeAgrees (some 2) = true := by decide +kernel
theorem hpke_ml_kem1024 : hpkeAgrees (some 3) = true := by decide +kernel
theorem hpke_xwing : hpkeAgrees (some 4) = true := by decide +kernel

theorem hpke_agrees : ∀ d < 5, hpkeAgrees (some d) = true
  | 0, _ => hpke_dh
  | 1, _ => hpke_ml_kem512
  | 2, _ => hpke_ml_kem768
  | 3, _ => hpke_ml_kem1024
  | 4, _ => hpke_xwing

/-- And so are those under every tag of every variant of an enum. -/
theorem enums_agree : aarch64Enums.all (fun e => decide (0 < e.tagWidth) && keyPairDrop.name == "drop_" ++ e.name &&
    e.variants.all fun v => decide (v.hi < 256) && (List.range' v.lo (v.hi + 1 - v.lo)).all fun t =>
      (explore (step enumCode (e.shape table v t) 80) 1000 { fn := keyPairDrop }).any (found (e.on t))) = true := by decide +kernel

/-- Called at its symbol in any image that loads `hpkeCode`, on a key whose two
halves have the tags `d` and `e`, the drop returns to its caller with the key wiped, its boxed halves
freed, wiped first unless public, and all other memory but its stack unchanged. -/
theorem drops_hpke {im : Image} {env : Env} (load : Loaded im hpkeCode) (frees : Frees im env) (under : env.room < 2 ^ 32)
    {d e : Nat} (hd : d < 5) (he : e < 5) {a : Machine} {rest : Cell → Prop} (ready : Ready a (hpkeKeyShape (some d) e) env rest 128)
    (statics : Statics im hpkeCode a (hpkeKeyShape (some d) e) env rest 128) (pc : a.pc = im.symbols "drop_hpke_private_key") :
    ∃ pcs z, im.Runs a pcs z ∧ Dropped a (hpkeKeyShape (some d) e) env rest 128 (a.x 0) 688 z := by
  have ok := List.all_eq_true.mp (hpke_agrees d hd) e (List.mem_range.mpr he)
  rw [Bool.and_eq_true, List.all_eq_true] at ok
  exact wipes load frees (.head _) (fun es mem => wipesLast_run (by decide) (ok.1 es mem)) ok.2 (by omega) ready statics pc

/-- A standalone public key's drop frees its box, if any, and wipes the whole value. -/
theorem drops_hpke_public {im : Image} {env : Env} (load : Loaded im hpkeCode) (frees : Frees im env) (under : env.room < 2 ^ 32)
    {e : Nat} (he : e < 5) {a : Machine} {rest : Cell → Prop} (ready : Ready a (hpkeKeyShape none e) env rest 128)
    (statics : Statics im hpkeCode a (hpkeKeyShape none e) env rest 128) (pc : a.pc = im.symbols "drop_hpke_public_key") :
    ∃ pcs z, im.Runs a pcs z ∧ Dropped a (hpkeKeyShape none e) env rest 128 (a.x 0) 312 z := by
  have ok := List.all_eq_true.mp hpke_public e (List.mem_range.mpr he)
  rw [Bool.and_eq_true, List.all_eq_true] at ok
  exact wipes load frees (.tail _ (.head _)) (fun es mem => wipesLast_run (by decide) (ok.1 es mem)) ok.2 (by omega) ready statics pc

/-- Called at its symbol in any image that loads `enumCode` and its jump table,
on a value that is the variant `v` under the tag `t`, an enum's drop returns to
its caller with the payload that the variant's accessor returns wiped, or its
block wiped and freed, and all other memory but its stack unchanged. -/
theorem drops_enum {im : Image} {env : Env} (load : Loaded im enumCode) (frees : Frees im env) (under : env.room < 2 ^ 32)
    {e : Enum} (he : e ∈ aarch64Enums) {v : Variant} (hv : v ∈ e.variants) {t : Nat} (ht : v.lo ≤ t ∧ t ≤ v.hi)
    {a : Machine} {rest : Cell → Prop} (ready : Ready a (e.shape table v t) env rest 80)
    (statics : Statics im enumCode a (e.shape table v t) env rest 80) (pc : a.pc = im.symbols ("drop_" ++ e.name)) :
    ∃ pcs z, im.Runs a pcs z ∧ Dropped a (e.shape table v t) env rest 80 (v.payload e a.mem (a.x 0)) v.span z := by
  have ok := List.all_eq_true.mp enums_agree e he
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨wide, name⟩, all⟩ := ok
  have fits := List.all_eq_true.mp all v hv
  rw [Bool.and_eq_true, decide_eq_true_eq] at fits
  have does := List.all_eq_true.mp fits.2 t (List.mem_range'_1.mpr ⟨ht.1, by omega⟩)
  exact wipes load frees (.head _)
    (fun _ mem => Enum.covers (List.all_eq_true.mp aarch64_enums_ok e he) wide hv fits.1 ht ready.owns mem) does (by omega) ready statics (name ▸ pc)

end Rind.Drop.AArch64
