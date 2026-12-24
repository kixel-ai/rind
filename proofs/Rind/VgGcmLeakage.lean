module
public import Rind.GcmLeakage
public import Rind.VgLeakage
public import Rind.VgGcm
public import VerifiedGarbage.Spec.Gcm.Contiguous
@[expose] public section

namespace rind.leakage.gcm
open VG rind.vale
noncomputable section
private theorem toWord (x : Quad32) : toQuad32 (toPoly x) = x := by
  apply toPoly_inj
  exact ofQuad32_toQuad32 (small_toPoly x)

private theorem mul_eq : mul = VG.Spec.Gcm.mul := by
  funext x y
  rw [mul, ← vg.toPoly_mul, toWord]

private theorem iv_eq (h : Quad32) (iv : Bytes) : VG.Spec.Gcm.j0 h iv = ivBlock h iv := by
  rw [VG.Spec.Gcm.j0, ivBlock]
  split
  · exact vg.ofBytes_eq _ (by simp [*])
  · simp only [VG.Spec.Gcm.ghash, ← vg.blocks_eq, List.map_map]
    have e : polyLE ∘ reverseBytesQuad32 = fun q => toPoly q := by
      funext x; simp [polyLE, reverseBytesQuad32_involutive]
    rw [e, ← toPoly_zero, ← vg.toPoly_ghashFrom, toWord]
    rfl

private theorem unchunks (w : Bytes) (hw : w.length % 16 = 0) :
    leSeqQuad32ToBytes (leBytesToSeqQuad32 w) = w := by
  have h := flatten_chunksOf_rest 16 (by decide) w
  have he : chunksRest 16 w = [] := List.eq_nil_of_length_eq_zero (by rw [chunksRest_length, hw])
  rw [he, List.append_nil] at h
  rw [leSeqQuad32ToBytes, leBytesToSeqQuad32_eq, List.flatMap_map, List.flatMap_def]
  refine Eq.trans ?_ h
  congr 1
  exact List.map_congr_left (fun x hx => leQuad32ToBytes_leBytesToQuad32' x (chunksOf_length_mem hx)) |>.trans (List.map_id _)

private theorem tag_eq (alg : Algorithm) (w : Bytes) (hw : w.length = 16 * (nr alg + 1))
    (h : Quad32) (iv a c : Bytes) :
    VG.Spec.Gcm.fullTag (VG.Spec.Gcm.aesWith (nr alg) w) h iv a c = tag alg w h iv a c := by
  have hk : (leBytesToSeqQuad32 w).length = nr alg + 1 := by
    rw [leBytesToSeqQuad32_eq, List.length_map, chunksOf_length, hw]; omega
  have he := vg.aesWith_eq alg (leBytesToSeqQuad32 w) (reverseBytesQuad32 (ivBlock h iv)) hk
  rw [unchunks w (by rw [hw]; omega), VG.Spec.Cbc.aesWith] at he
  have gh := vg.ghash_eq (reverseBytesQuad32 h) a c
  rw [reverseBytesQuad32_involutive] at gh
  rw [VG.Spec.Gcm.fullTag, gh, vg.toBytes_eq, reverseBytesQuad32_involutive, VG.Spec.Gcm.gctr,
    VG.Spec.Gcm.keystream, iv_eq]
  simp only [show ∀ x, (leQuad32ToBytes x).length = 16 by simp [leQuad32ToBytes],
    show (16 + 15) / 16 = 1 from rfl, List.range_one, List.map_singleton, Nat.repeat,
    List.flatMap_singleton, VG.Spec.Gcm.aesWith, vg.toBytes_eq, he]
  rw [vg.ofBytes_eq _ (by simp [leQuad32ToBytes]), reverseBytesQuad32_involutive]
  rw [leBytesToQuad32_leQuad32ToBytes]
  rfl

private theorem block_eq (m : Mem) (p : Addr) :
    VG.Spec.Gcm.ctxH m p = block (bytes m (p + 240) 16) :=
  vg.ofBytes_eq _ (by simp [VG.Spec.Aes.bytesAt])

private theorem prepared_eq : prepared = fun m p => VG.Spec.Gcm.PreparedRepr m p .narrow := by
  funext m p
  have e : powers m p 4 = VG.Spec.Gcm.PreparedPowers8Repr m p := by
    rw [powers, ← block_eq, mul_eq]; rfl
  rw [prepared, e, VG.Spec.Gcm.PreparedRepr]
  change _ = ((8 ≤ count m p → _) ∧ (16 ≤ count m p → _) ∧ (48 ≤ count m p → _) ∧
    ∀ n, some 8 = some n → count m p = n)
  apply propext
  constructor
  · rintro ⟨h, hp⟩
    exact ⟨fun _ => hp, fun h' => by omega, fun h' => by omega, fun n hn => h.trans (Option.some.inj hn)⟩
  · rintro ⟨hp, _, _, h⟩
    exact ⟨h 8 rfl, hp (by rw [h 8 rfl])⟩

private theorem auth_eq (m : Mem) (p : Addr) (r : Nat) (iv a c t : Bytes) (n : Nat) :
    auth m p r iv a c t n =
      if ¬ valid r then [] else
        [if (VG.Spec.Gcm.openResult (VG.Spec.Gcm.ctxCiph m p r) (VG.Spec.Gcm.ctxH m p) n iv c a t).isSome
          then 1 else 0] := by
  rw [auth]
  split
  · rfl
  next hr =>
    have hv := not_not.mp hr
    let alg := if r = 10 then Algorithm.AES_128 else if r = 12 then .AES_192 else .AES_256
    have hn : nr alg = r := by rcases hv with h | h | h <;> subst r <;> rfl
    have he := tag_eq alg (bytes m p (16 * (r + 1))) (by simp [bytes, memoryBytes, hn]) (VG.Spec.Gcm.ctxH m p) iv a c
    rw [hn, block_eq] at he
    simp only [VG.Spec.Gcm.openResult, VG.Spec.Gcm.decryptWith, VG.Spec.Gcm.ctxCiph,
      show VG.Spec.Aes.bytesAt = bytes from rfl, block_eq, he, VG.Spec.Gcm.tagLenOk,
      Bool.and_eq_true, decide_eq_true_eq]
    have e (x y : Bytes) : [if 4 ≤ n ∧ n ≤ 16 ∧ x.take n = t then 1 else 0] =
        [if (if 4 ≤ n ∧ n ≤ 16 then (if x.take n = t then some y else none) else none).isSome then 1 else 0] := by
      by_cases h : 4 ≤ n ∧ n ≤ 16
      · by_cases ht : x.take n = t <;> simp [h, ht]
      · simp [h, ← and_assoc]
    exact e _ _

theorem seal_eq {M : ISA} (A : Abi M) (stack : Nat) :
    sealContiguousPreparedContract A stack =
      project (VG.Spec.Gcm.sealContiguousPreparedContract A stack .narrow) := by
  simp only [sealContiguousPreparedContract, Layout.ready, prepared_eq]
  rfl

theorem open_eq {M : ISA} (A : Abi M) (stack : Nat) :
    openPreparedContract A stack = project (VG.Spec.Gcm.openPreparedContract A stack .narrow) := by
  have e : openLeak A.ptrBits = VG.Spec.Gcm.openPreparedLeak A.ptrBits .narrow := by
    funext p r iv il a al c cl t tl m
    rw [openLeak, auth_eq]
    rfl
  simp only [openPreparedContract, e, Layout.ready, prepared_eq]
  rfl

private theorem widePrepared_eq : widePrepared = fun m p => VG.Spec.Gcm.PreparedRepr m p .wide := by
  funext m p
  simp only [widePrepared, powers, ← block_eq, mul_eq, VG.Spec.Gcm.PreparedRepr, VG.Spec.Gcm.Layout.wide,
    reduceCtorEq, false_implies, implies_true, and_true]
  rfl

theorem wideSeal_eq {M : ISA} (A : Abi M) (stack : Nat) :
    sealContiguousPreparedContract A stack .wide =
      project (VG.Spec.Gcm.sealContiguousPreparedContract A stack .wide) := by
  simp only [sealContiguousPreparedContract, Layout.ready, widePrepared_eq]
  rfl

theorem wideOpen_eq {M : ISA} (A : Abi M) (stack : Nat) :
    openPreparedContract A stack .wide = project (VG.Spec.Gcm.openPreparedContract A stack .wide) := by
  have e : openLeak A.ptrBits .wide = VG.Spec.Gcm.openPreparedLeak A.ptrBits .wide := by
    funext p r iv il a al c cl t tl m
    rw [openLeak, auth_eq]
    rfl
  simp only [openPreparedContract, e, Layout.ready, widePrepared_eq]
  rfl

end
end rind.leakage.gcm
