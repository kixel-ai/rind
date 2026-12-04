import Rind.Spec

namespace rind.armv7.poly1305

/-- The live portion of libcrux's 16-byte buffer. The updating code keeps
the last block pending even when the stream so far ends on a block boundary. -/
def pending (total : Nat) : Nat :=
  if total % 16 = 0 ∧ 0 < total then 16 else total % 16

private theorem pending_bounds (n : Nat) :
    pending n ≤ n ∧ pending n ≤ 16 ∧ (pending n = 0 ↔ n = 0) := by
  unfold pending
  split <;> omega

/-- The byte count already submitted to the block accumulator is aligned. -/
theorem committed_aligned (n : Nat) : (n - pending n) % 16 = 0 := by
  unfold pending
  split <;> omega

private theorem pending_after_blocks {aligned rest : Nat} (h : aligned % 16 = 0) :
    pending (aligned + rest) = pending rest ∨ rest = 0 := by
  unfold pending
  split <;> split <;> omega

/-- The first update branch appends the whole chunk to the pending bytes. -/
theorem update_fits {total len : Nat} (h : len ≤ 16 - pending total) :
    pending (total + len) = pending total + len := by
  unfold pending at h ⊢
  split at h <;> split <;> omega

/-- The empty-buffer branch keeps the tail of the new chunk directly. -/
theorem update_empty {total len : Nat} (hz : pending total = 0) :
    pending (total + len) = pending len := by
  obtain rfl := (pending_bounds total).2.2.mp hz
  simp

/-- The final update branch fills the old buffer, submits that block, and
keeps the last block of the remaining nonempty chunk. -/
theorem update_flush {total len : Nat} (hl : 16 - pending total < len) :
    let fill := 16 - pending total
    pending (total + fill) = 16 ∧ pending (total + len) = pending (len - fill) := by
  dsimp
  have hsize := pending_bounds total
  have hfit := update_fits (total := total) (len := 16 - pending total) (by omega)
  constructor
  · omega
  · have hmod := committed_aligned total
    have halign : (total + (16 - pending total)) % 16 = 0 := by omega
    have hsum : total + len = (total + (16 - pending total)) + (len - (16 - pending total)) :=
      by omega
    rw [hsum]
    exact (pending_after_blocks halign).resolve_right (by omega)

private def fullBytes (len : Nat) : Nat := 16 * ((len - pending len) / 16)

private theorem split_blocks {α : Type} (bytes : List α) :
    let n := fullBytes bytes.length
    bytes.take n ++ bytes.drop n = bytes ∧
      (bytes.take n).length % 16 = 0 ∧ (bytes.drop n).length = pending bytes.length := by
  have ha := committed_aligned bytes.length
  have hle := (pending_bounds bytes.length).1
  have hn : fullBytes bytes.length = bytes.length - pending bytes.length := by
    unfold fullBytes
    omega
  simp only [hn, List.take_append_drop, true_and, List.length_take, List.length_drop]
  omega

/-- The three libcrux update branches split the old pending bytes and new
chunk into full blocks for the accumulator and the exact pending suffix. -/
theorem update_partition {α : Type} (total : Nat) (buffer chunk : List α)
    (hb : buffer.length = pending total) :
    let parts :=
      if chunk.length ≤ 16 - pending total then ([], buffer ++ chunk)
      else if pending total = 0 then
        (chunk.take (fullBytes chunk.length), chunk.drop (fullBytes chunk.length))
      else
        let fill := 16 - pending total
        let rest := chunk.drop fill
        (buffer ++ chunk.take fill ++ rest.take (fullBytes rest.length), rest.drop (fullBytes rest.length))
    parts.1 ++ parts.2 = buffer ++ chunk ∧ parts.1.length % 16 = 0 ∧
      parts.2.length = pending (total + chunk.length) := by
  dsimp only
  by_cases hfit : chunk.length ≤ 16 - pending total
  · simp [hfit, hb, update_fits hfit]
  · by_cases hz : pending total = 0
    · have hnil : buffer = [] := List.length_eq_zero_iff.mp (hb.trans hz)
      simp only [ite_eq_right hfit, ite_eq_left hz, hnil, List.nil_append, update_empty hz]
      exact split_blocks chunk
    · simp only [ite_eq_right hfit, ite_eq_right hz]
      let fill := 16 - pending total
      let rest := chunk.drop fill
      obtain ⟨hc, ha, hr⟩ := split_blocks rest
      have hl : fill < chunk.length := by unfold fill; omega
      have hfilled : (buffer ++ chunk.take fill).length = 16 := by
        rw [List.length_append, List.length_take, min_eq_left (by omega), hb]
        have := pending_bounds total
        unfold fill
        omega
      refine ⟨?_, ?_, ?_⟩
      · rw [List.append_assoc (buffer ++ chunk.take fill), hc,
          List.append_assoc, List.take_append_drop]
      · rw [List.length_append, hfilled]
        change (16 + (rest.take (fullBytes rest.length)).length) % 16 = 0
        omega
      · rw [hr, List.length_drop, (update_flush hl).2]

/-- Digest submits the entire pending buffer in its last block call. -/
theorem digest_pending (n : Nat) : pending (pending n) = pending n := by
  have h := pending_bounds n
  generalize pending n = r at *
  unfold pending
  split <;> omega

end rind.armv7.poly1305
