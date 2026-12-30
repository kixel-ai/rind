module
public import Rind.X86_64.ChaCha20Poly1305Core
public import Rind.ChaChaCursor
public import Rind.Loop
-- COPY-BEGIN x86_64
public import Rind.X86_64.ChaCha20Cipher
-- COPY-END x86_64
-- aarch64: public import Rind.Aarch64.VgChaCha20
-- mcu: public import Rind.Mcu.ChaCha20Cipher
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.cursor

/-!
# ChaCha20 under way, as `mid::chacha20poly1305` starts it

The target's cipher from a block counter on, which `ChaChaState` and
`ChaChaSealer` are over. armv7 lays out its state otherwise, and proves its own.
-/

namespace rind.x86_64
open rind.x86_64.chacha20

/-- `cc` encrypts under `k` and `n` from block counter `c` on. -/
structure Keyed (k n : Bytes) (c : BitVec 32) (cc : low.x86_64.chacha20.ChaCha20) : Prop where
  key : vg.wordBytes cc.key.val = k
  counter : cc.counter_nonce.val[0]!.bv = c
  nonce : vg.wordBytes (cc.counter_nonce.val.drop 1) = n

/-- The blocks `len` bytes touch. -/
abbrev blocks (len : Nat) : BitVec 32 := BitVec.ofNat 32 ((len + 63) / 64)

theorem Keyed.cipher (streams : StreamRuns) (runs : RunsCipher) {k n : Bytes} {c : BitVec 32}
    {cc : low.x86_64.chacha20.ChaCha20} (h : Keyed k n c cc) (buffer : Slice U8)
    (hl : c.toNat + (buffer.length + 63) / 64 ≤ 2 ^ 32) :
    low.x86_64.chacha20.ChaCha20.cipher cc buffer ⦃ r =>
      bvs r.2.val = chacha20.encrypt k c n (bvs buffer.val) ∧ r.2.length = buffer.length ∧
      Keyed k n (c + blocks buffer.length) r.1 ⦄ := by
  have hl' : cc.counter_nonce.val[0]!.val + (buffer.length + 63) / 64 ≤ 2 ^ 32 := by
    have := congrArg BitVec.toNat h.counter
    rw [UScalar.bv_toNat] at this; omega
  have hk : k.length = 32 := by rw [← h.key]; simp [vg.length_wordBytes]
  have hn : n.length = 12 := by rw [← h.nonce]; simp [vg.length_wordBytes]
  have hcn : cc.counter_nonce.val.length = 4 := cc.counter_nonce.property
  -- COPY-BEGIN x86_64
  apply WP.spec_mono (cipher_all_spec streams cc buffer hl')
  rintro ⟨cc', r⟩ ⟨he, hkey, -, -, hc⟩
  -- COPY-END x86_64
-- aarch64:   apply WP.spec_mono (cipher_spec streams cc buffer hl')
-- aarch64:   rintro ⟨cc', r⟩ ⟨he, hkey, -, hc⟩
-- mcu:   apply WP.spec_mono (chacha.cipher_spec cc buffer)
-- mcu:   rintro ⟨cc', r⟩ ⟨-, he, hkey, hc⟩
  rw [h.key, h.counter, h.nonce] at he
  refine ⟨he, ?_, ?_⟩
  · have e := congrArg List.length he
    rw [vg.length_encrypt _ _ _ _ hk hn] at e
    exact (List.length_map _).symm.trans (e.trans (List.length_map _))
  · constructor
    · rw [hkey, h.key]
    · rw [hc, Array.set_val_eq, ← h.counter]
      exact congrArg _ (rind.Loop.getElem!_set_self _ 0 _ (by simp [hcn]))
    · rw [hc, Array.set_val_eq, ← h.nonce, List.drop_set_of_lt (by simp)]

/-- `Keyed.cipher`, for a cipher used once. -/
theorem Keyed.encrypts (streams : StreamRuns) (runs : RunsCipher) {k n : Bytes} {c : BitVec 32}
    {cc : low.x86_64.chacha20.ChaCha20} (h : Keyed k n c cc) (buffer : Slice U8)
    (hl : c.toNat + (buffer.length + 63) / 64 ≤ 2 ^ 32) :
    low.x86_64.chacha20.ChaCha20.cipher cc buffer ⦃ r =>
      bvs r.2.val = chacha20.encrypt k c n (bvs buffer.val) ∧ r.2.length = buffer.length ⦄ :=
  WP.spec_mono (h.cipher streams runs buffer hl) fun _ hr => ⟨hr.1, hr.2.1⟩

theorem chacha20_spec (runs : RunsCipher) (g : mid.chacha20poly1305.ChaCha20Poly1305)
    (nonce : Std.Array U8 12#usize) (counter : U32) :
    mid.chacha20poly1305.chacha20 g nonce counter ⦃ cc =>
      Keyed (bvs g.key.val) (bvs nonce.val) counter.bv cc ⦄ := by
  -- COPY-BEGIN x86_64
  obtain ⟨-, ⟨a, ha⟩, ⟨b, hb⟩, s, hs⟩ := runs
  -- COPY-END x86_64
-- aarch64:   obtain ⟨-, s, hs⟩ := runs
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
  -- COPY-BEGIN x86_64
  step with new_spec _ _ a b s ha hb hs as ⟨cc, hkey, hcn, _, _⟩
  -- COPY-END x86_64
-- aarch64:   step with new_spec _ _ s hs as ⟨cc, hkey, hcn, _⟩
-- mcu:   step with chacha.new_spec as ⟨cc, hkey, hcn⟩
  have hB : vg.wordBytes cc.counter_nonce.val = counter.bv.toLEBytes ++ bvs nonce.val := by
    rw [hcn, hback1, hs5, hs4, hback, hs2, hs1]
    change List.map (fun x : U8 => x.bv) _ = _ ++ List.map (fun x : U8 => x.bv) _
    simp [List.setSlice!, ha0, hT, Function.comp_def]
    rw [List.take_of_length_le (by rw [hT]), List.take_of_length_le (by simp [hnl])]
  obtain ⟨h0, h1⟩ := vg.counter_nonce_words _ _ _ (by simp) hB
  constructor
  · exact hkey
  · exact h0
  · exact h1

end rind.x86_64
