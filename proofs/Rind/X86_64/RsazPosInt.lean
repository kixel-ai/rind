module
public import Rind.X86_64.RsazExp
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa
namespace rind.x86_64
open rind.x86_64.rsa

set_option exponentiation.threshold 2100
set_option maxHeartbeats 1500000

theorem mod_exp_rsaz_spec {N : Usize} (t : low.x86_64.cpu.HaveAvx2)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (a e n rr : low.posint.PosInt N) (n0 : U64) (hN : 16 ≤ N.val)
    (odd : wordsNat (lowWords n 16) % 2 = 1)
    (inv : (wordsNat (lowWords n 16) * n0.val + 1) % 2^64 = 0)
    (rrEq : wordsNat (lowWords rr 16) = 2^2048 % wordsNat (lowWords n 16))
    (lt : wordsNat (lowWords a 16) < wordsNat (lowWords n 16)) :
    low.posint.PosInt.mod_exp_rsaz a t e n rr n0 ⦃ o => ∃ r, o = some r ∧
      r.used = n.used ∧ wordsNat (lowWords r 16) =
        wordsNat (lowWords a 16) ^ wordsNat (lowWords e 16) % wordsNat (lowWords n 16) ⦄ := by
  obtain ⟨g,hg⟩ := hmcdt
  have len (a : Array U64 N) : (16#usize : Usize).val ≤ a.to_slice.length := by simpa using hN
  simp only [low.posint.PosInt.mod_exp_rsaz,low.posint.PosInt.zero, lift,bind_ok,Array.to_slice_mut,
    core.slice.Slice.first_chunk_mut,core.slice.Slice.first_chunk,len, ↓reduceDIte, uncurry,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch, low.x86_64.rsaz.Rsaz.mod_exp,hg]
  let chunk (a : Array U64 N) : Array U64 16#usize :=
    Array.from (a.to_slice.val.take (16#usize : Usize).val) (by simp [hN])
  step with rsaz.mod_exp_spec t (chunk (Array.repeat N 0#u64)) (chunk a.words) (chunk e.words)
    (chunk n.words) (chunk rr.words) n0 (by simpa [chunk, lowWords, Array.from_val] using odd)
    (by simpa [chunk, lowWords, Array.from_val] using inv)
    (by simpa [chunk, lowWords, Array.from_val] using rrEq)
    (by simpa [chunk, lowWords, Array.from_val] using lt) as ⟨r,hr⟩
  refine ⟨_,rfl,rfl,?_⟩
  simp only [lowWords]
  rw [Array.from_slice_val _ _ (by simp [Slice.from_val])]
  simp only [Slice.from_val, List.setSlice!,
    Array.val_to_slice, Array.property, Array.from_val, List.take_zero, Nat.sub_zero,
    show (16#usize : Usize).val = 16 from rfl, min_eq_left hN, List.nil_append,
    Nat.zero_add] at hr ⊢
  have l : r.val.length = 16 := r.property
  rw [List.take_of_length_le l.le, List.take_append_of_le_length l.ge, List.take_of_length_le l.le]
  exact hr

end rind.x86_64
