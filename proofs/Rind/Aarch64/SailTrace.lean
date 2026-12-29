module
public import ArmPilot.Trace

@[expose] public section
namespace ArmPilot.Routine
open VG

/-- A trace decoder relates a consumed model prefix to the fetched PCs
and the ordered data addresses. It never sees the machine registers. -/
abbrev Decoder := List Leak → List Addr → List Addr → Prop

def UniqueTrace (D : Decoder) :=
  ∀ {t u l k x y a b}, D t l x → D u k y → t ++ a = u ++ b → l = k ∧ x = y ∧ a = b

inductive Chain (D E : Decoder) : Decoder
  | join {t u l k x y} : D t l x → E u k y → Chain D E (t ++ u) (l ++ k) (x ++ y)

inductive Choice (p : Addr) (D E : Decoder) : Decoder
  | yes {t l x} : D t l x → Choice p D E (.branch true :: t) (p :: l) x
  | no {t l x} : E t l x → Choice p D E (.branch false :: t) (p :: l) x

inductive Repeat (p : Addr) (D : Decoder) : Decoder
  | done {t l x} : D t l x → Repeat p D (t ++ [.branch false]) (l ++ [p]) x
  | more {t l x u k y} : D t l x → Repeat p D u k y →
      Repeat p D (t ++ .branch true :: u) (l ++ [p] ++ k) (x ++ y)

def Fixed (pcs : List Addr) : Decoder := fun t l x => t = [] ∧ l = pcs ∧ x = []

variable {D E : Decoder}

theorem uniqueFixed (l) : UniqueTrace (Fixed l) := by
  rintro _ _ _ _ _ _ _ _ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ h
  exact ⟨rfl, rfl, h⟩

theorem UniqueTrace.chain (d : UniqueTrace D) (e : UniqueTrace E) : UniqueTrace (Chain D E) := by
  intro _ _ _ _ _ _ _ _ x y h
  cases x with | join a b =>
  cases y with | join f g =>
  rw [List.append_assoc, List.append_assoc] at h
  obtain ⟨rfl,rfl,h⟩ := d a f h
  obtain ⟨rfl,rfl,h⟩ := e b g h
  exact ⟨rfl,rfl,h⟩

theorem UniqueTrace.choice (p) (d : UniqueTrace D) (e : UniqueTrace E) :
    UniqueTrace (Choice p D E) := by
  intro _ _ _ _ _ _ _ _ x y h
  cases x <;> cases y <;> simp at h
  · rename_i a _ _ b
    obtain ⟨rfl,rfl,h⟩ := d a b h
    exact ⟨rfl,rfl,h⟩
  · rename_i a _ _ b
    obtain ⟨rfl,rfl,h⟩ := e a b h
    exact ⟨rfl,rfl,h⟩

theorem UniqueTrace.repeat (p) (d : UniqueTrace D) : UniqueTrace (Repeat p D) := by
  intro t u l k x y a b f g h
  induction f generalizing u k y with
  | done hd =>
    cases g with
    | done he =>
      rw [List.append_assoc, List.append_assoc] at h
      obtain ⟨rfl,rfl,h⟩ := d hd he h
      exact ⟨rfl,rfl,by simpa using h⟩
    | more he _ =>
      rw [List.append_assoc, List.append_assoc] at h
      have := (d hd he h).2.2
      simp at this
  | more hd _ ih =>
    cases g with
    | done he =>
      rw [List.append_assoc, List.append_assoc] at h
      have := (d hd he h).2.2
      simp at this
    | more he rest =>
      rw [List.append_assoc, List.append_assoc] at h
      obtain ⟨rfl,rfl,h⟩ := d hd he h
      obtain ⟨rfl,rfl,h⟩ := ih rest (List.cons.inj h).2
      exact ⟨rfl,rfl,h⟩

/-- Split exactly the number of addresses reported by this instruction,
then expand each block address into ArmPilot's element accesses. -/
def WordTrace (p : Addr) (i : Rind.AArch64.Instr) (n : Nat) : Decoder :=
  fun t l x => ∃ xs : List Addr, xs.length = n ∧ t = xs.map Leak.addr ∧ l = [p] ∧ x = accesses i xs

theorem uniqueWord (p i n) : UniqueTrace (WordTrace p i n) := by
  rintro _ _ _ _ _ _ _ _ ⟨xs, hx, rfl, rfl, rfl⟩ ⟨ys, hy, rfl, rfl, rfl⟩ h
  have len : (xs.map Leak.addr).length = (ys.map Leak.addr).length := by simp [hx, hy]
  obtain ⟨same, rest⟩ := List.append_inj h len
  have eq := (List.map_inj_right (f := Leak.addr) (fun _ _ e => Leak.addr.inj e)).mp same
  exact ⟨rfl, congrArg _ eq, rest⟩

end ArmPilot.Routine
