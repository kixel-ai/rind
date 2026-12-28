module
public import Rind.FunsExternal
@[expose] public section
open Aeneas Aeneas.Std Result

/-- `getrandom::fill` projected to the mutable-slice signature Aeneas translates. -/
def getrandom.fill (s : Slice Std.U8) :
    Result (core.result.Result Unit getrandom.error.Error × Slice Std.U8) := do
  let (r, out) ← getrandom.fillBorrowed s
  ok (r, out.val)

/-- A returned borrow has the original length, including on a system error. -/
theorem getrandom.fill_length {s out : Slice Std.U8} {r}
    (h : getrandom.fill s = ok (r, out)) : out.length = s.length := by
  unfold getrandom.fill at h
  cases hr : getrandom.fillBorrowed s with
  | ret p =>
    rcases p with ⟨status, bytes⟩
    simp [hr] at h
    exact h.2 ▸ bytes.property
  | vis e k => simp [hr] at h
  | div => simp [hr] at h

/-- The system source returns on the zeroed buffer a caller passes. -/
def getrandom.Returns (n : Std.Usize) : Prop :=
  ∃ p, getrandom.fillBorrowed (Array.repeat n 0#u8).to_slice = ok p

theorem getrandom.fill_returns {n} (h : getrandom.Returns n) :
    ∃ r out, getrandom.fill (Array.repeat n 0#u8).to_slice = ok (r, out) := by
  obtain ⟨⟨r, out⟩, hr⟩ := h
  exact ⟨r, out.val, by simp [getrandom.fill, hr]⟩
