module
public import Rind.Drop.X86_64Code
@[expose] public section

/-!
# The x86_64 release drops of HPKE keys and a `rind::KeyPair`

They branch on the value's tags and jump through tables of their own, so each
is proven once for every value of the tags.
-/

namespace Rind.Drop.X86_64
open VG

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
theorem enums_agree : x86_64Enums.all (fun e => decide (0 < e.tagWidth) && keyPairDrop.name == "drop_" ++ e.name &&
    e.variants.all fun v => decide (v.hi < 256) && (List.range' v.lo (v.hi + 1 - v.lo)).all fun t =>
      (explore (step enumCode (e.shape table v t)) 4000 { loc := .fn keyPairDrop 0 }).any (found (e.on t))) = true := by decide +kernel

/-- Called at its symbol in any program that holds `hpkeCode`, on a key whose
two halves have the tags `d` and `e`, the drop returns to its caller with the key wiped, its boxed
halves freed, wiped first unless public, and all other memory but its stack unchanged. -/
theorem drops_hpke {p : Program} [Kraken.WellFormedLayout p] {env : Env} (image : Holds p env hpkeCode)
    {d e : Nat} (hd : d < 5) (he : e < 5) {a : MachineData} {ra : Int64} {m : VG.Mem} {rest : Cell → Prop} {pc : Int64}
    (ready : Ready p env hpkeCode a ra m (hpkeKeyShape (some d) e) rest) (statics : Statics p env hpkeCode a m (hpkeKeyShape (some d) e) rest)
    (at' : At p "drop_hpke_private_key" pc) :
    Eventually (step1 p.toExecutable) (Dropped env a ra m (hpkeKeyShape (some d) e) rest (gpr a .rdi) 688) ⟨a, pc⟩ := by
  have ok := List.all_eq_true.mp (hpke_agrees d hd) e (List.mem_range.mpr he)
  rw [Bool.and_eq_true, List.all_eq_true] at ok
  exact X86_64.wipes image.loaded (.head _) (fun es mem => wipesLast_run (by decide) (ok.1 es mem)) ok.2 ready statics at'

/-- A standalone public key's drop frees its box, if any, and wipes the whole value. -/
theorem drops_hpke_public {p : Program} [Kraken.WellFormedLayout p] {env : Env} (image : Holds p env hpkeCode)
    {e : Nat} (he : e < 5) {a : MachineData} {ra : Int64} {m : VG.Mem} {rest : Cell → Prop} {pc : Int64}
    (ready : Ready p env hpkeCode a ra m (hpkeKeyShape none e) rest) (statics : Statics p env hpkeCode a m (hpkeKeyShape none e) rest)
    (at' : At p "drop_hpke_public_key" pc) :
    Eventually (step1 p.toExecutable) (Dropped env a ra m (hpkeKeyShape none e) rest (gpr a .rdi) 312) ⟨a, pc⟩ := by
  have ok := List.all_eq_true.mp hpke_public e (List.mem_range.mpr he)
  rw [Bool.and_eq_true, List.all_eq_true] at ok
  exact X86_64.wipes image.loaded (.tail _ (.head _)) (fun es mem => wipesLast_run (by decide) (ok.1 es mem)) ok.2 ready statics at'

/-- Called at its symbol in any program that holds `enumCode` and its jump
table, on a value that is the variant `v` under the tag `t`, an enum's drop
returns to its caller with the payload that the variant's accessor returns
wiped, or its block wiped and freed, and all other memory but its stack unchanged. -/
theorem drops_enum {p : Program} [Kraken.WellFormedLayout p] {env : Env} (image : Holds p env enumCode)
    {e : Enum} (he : e ∈ x86_64Enums) {v : Variant} (hv : v ∈ e.variants) {t : Nat} (ht : v.lo ≤ t ∧ t ≤ v.hi)
    {a : MachineData} {ra : Int64} {m : VG.Mem} {rest : Cell → Prop} {pc : Int64}
    (ready : Ready p env enumCode a ra m (e.shape table v t) rest) (statics : Statics p env enumCode a m (e.shape table v t) rest)
    (at' : At p ("drop_" ++ e.name) pc) :
    Eventually (step1 p.toExecutable) (Dropped env a ra m (e.shape table v t) rest (v.payload e m (gpr a .rdi)) v.span) ⟨a, pc⟩ := by
  have ok := List.all_eq_true.mp enums_agree e he
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨wide, name⟩, all⟩ := ok
  have fits := List.all_eq_true.mp all v hv
  rw [Bool.and_eq_true, decide_eq_true_eq] at fits
  have does := List.all_eq_true.mp fits.2 t (List.mem_range'_1.mpr ⟨ht.1, by omega⟩)
  exact X86_64.wipes image.loaded (.head _)
    (fun _ mem => Enum.covers (List.all_eq_true.mp x86_64_enums_ok e he) wide hv fits.1 ht ready.owns mem) does ready statics (name ▸ at')

end Rind.Drop.X86_64
