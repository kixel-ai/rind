module
public import Rind.Armv7.ChaCha20Poly1305
public import Rind.Armv7.ChaCha20Poly1305Core
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# ChaCha20 under way on armv7, as `mid::chacha20poly1305` starts it

What `Rind/X86_64/ChaChaKeyed.lean` proves of the other targets' ciphers, over
HACL*'s 16-word state and aws-lc's routines, which `ChaCha20Cipher` covers.
-/

namespace rind.armv7
open rind.armv7.chacha20

/-- The entry guard and the NEON check return. -/
def RunsCipher : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧ ∃ o, low.arm.cpu.HaveNeon.check = ok o

/-- `cc` encrypts under `k` and `n` from block counter `c` on. -/
structure Keyed (k n : List (BitVec 8)) (c : BitVec 32) (cc : low.arm.chacha20.ChaCha20) : Prop where
  key : chacha.key cc.ctx = k
  nonce : chacha.nonce cc.ctx = n
  counter : cc.ctx.val[12]!.bv = c

theorem Keyed.encrypts (_ : RunsCipher) {k n : List (BitVec 8)} {c : BitVec 32}
    {cc : low.arm.chacha20.ChaCha20} (h : Keyed k n c cc) (buffer : Slice U8) (hin : buffer.length < 2 ^ 32)
    (_ : c.toNat + (buffer.length + 63) / 64 ≤ 2 ^ 32) :
    low.arm.chacha20.ChaCha20.cipher cc buffer ⦃ r =>
      bvs r.2.val = chacha20.encrypt k c n (bvs buffer.val) ∧ r.2.length = buffer.length ⦄ := by
  apply WP.spec_mono (chacha.cipher_spec cc buffer hin)
  rintro ⟨_, out⟩ ⟨-, hl, ho, -⟩
  refine ⟨?_, hl⟩
  rw [← h.key, ← h.nonce, ← h.counter]
  exact ho

theorem chacha20_spec (runs : RunsCipher) (g : mid.chacha20poly1305.ChaCha20Poly1305)
    (nonce : Std.Array U8 12#usize) (counter : U32) :
    mid.chacha20poly1305.chacha20 g nonce counter ⦃ cc =>
      Keyed (bvs g.key.val) (bvs nonce.val) counter.bv cc ⦄ := by
  obtain ⟨-, o, ho⟩ := runs
  have hT : counter.bv.toLEBytes.length = 4 := by simp [BitVec.toLEBytes_length]
  have hnl : nonce.val.length = 12 := nonce.property
  unfold mid.chacha20poly1305.chacha20
  step as ⟨s0, back, hs0, hs0l, hback⟩
  step as ⟨a0, ha0⟩
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  step as ⟨s3, back1, hs3, hs3l, hback1⟩
  step as ⟨s4, hs4⟩
  step as ⟨s5, hs5⟩
  step with chacha.new_spec g.key _ ho as ⟨cc, _, hcc⟩
  set cn := back1 s5 with hcnd
  have hcn : cn.val.map (·.bv) = counter.bv.toLEBytes ++ bvs nonce.val := by
    rw [hcnd, hback1, hs5, hs4, hback, hs2, hs1]
    simp [List.setSlice!, ha0, hT, Function.comp_def]
    rw [List.take_of_length_le (by rw [hT]), List.take_of_length_le (by simp [hnl])]
  have hK : (bvs g.key.val).length = 32 := by simp [bvs]
  have hwK : (chacha20.words (bvs g.key.val)).length = 8 := by simp [chacha20.words, bvs]
  have hW : vg.wordBytes (cc.ctx.val.drop 12) = counter.bv.toLEBytes ++ bvs nonce.val := by
    rw [← hcn]
    apply vg.wordBytes_of_words _ _ 4 (by simp)
    rw [List.map_drop, hcc]
    simp [List.drop_append, hwK]
  obtain ⟨h0, h1⟩ := vg.counter_nonce_words _ _ _ (by simp) hW
  constructor
  · apply vg.wordBytes_of_words _ _ 8 hK
    rw [List.map_take, List.map_drop, hcc]
    simp [List.drop_append, hwK]
  · rw [chacha.nonce, ← h1, List.drop_drop]
  · rw [← h0]
    simp

end rind.armv7
