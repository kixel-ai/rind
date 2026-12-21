module
public import Rind.X86_64.Kraken.Leakage
public import Rind.X86_64.Kraken.Compare
public import Rind.X86_64.Kraken.Static

@[expose] public section
namespace Rind.X86_64.Ground.Comparison
open rind.x86_64.compare

theorem fixedLeakage {s : State} {k : MachineData} (h : Matches s.vg k) :
    ∃ t, Observes fixed 0 9 k t [] := by
  obtain ⟨t, e, _⟩ := fixed_run s
  exact ⟨t, (fixedPath (base := k.dmem) e).observed (fun _ => id) h []⟩

/-- The actual JE back at the header observes the complement of the
loop's continue bit. Equality of source traces survives this projection. -/
theorem bytesConstantTime {s u : State} {k m : MachineData}
    (h : Matches s.vg k) (g : Matches u.vg m) (a : Bounds s) (b : Bounds u) (pub : Pub s u) :
    ∃ t v trace, Observes bytes 0 32 k t trace ∧ Observes bytes 0 32 m v trace := by
  obtain ⟨t, x, _⟩ := rind.x86_64.compare.run s a
  obtain ⟨v, y, _⟩ := rind.x86_64.compare.run u b
  have eq := safe _ _ _ _ _ _ a b pub x y
  rw [← eq] at y
  exact ⟨t, v, (emitted (trace s)).map event,
    (bytesPath (base := k.dmem) x).observed (fun _ => id) h [],
    (bytesPath (base := m.dmem) y).observed (fun _ => id) g []⟩

end Rind.X86_64.Ground.Comparison
