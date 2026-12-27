module
public import Rind.VgCurve25519
public import Rind.X86_64.AesCbcVaesCorrect
public import Rind.X86_64.Abi.VaesCbc
import VerifiedGarbage.Proof.AesCbc.X86_64.Loop
@[expose] public section

namespace rind.x86_64
open rind.x86_64.aes

open Aeneas Aeneas.Std Result rind.spec
open VG.Proof.AesCbc.X86_64 (W R Iv Dp N blks iv0)
open Rind.X86_64.AesCbcVaes (contract prog)

/-- The wrapper computes the CBC contract for the key whose transformed
schedule it reads. -/
theorem vaes_cbc_decrypt_spec (k : low.x86_64.aes.HwDecKey) (token : low.x86_64.cpu.HaveVaesForAesCbc)
    (iv : Std.Array U8 16#usize) (blocks : CbcBlocks) (hn : 16 * blocks.length ≤ Usize.max / 2)
    (key : List VG.Byte) (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32)
    (hr : vaesCbcRounds k = VG.Spec.Aes.rounds (key.length / 4))
    (hs : vaesCbcSchedule k = Rind.Spec.Cbc.invExpandKey (vaesCbcRounds k) (VG.Spec.Aes.expandKey key)) :
    low.x86_64.aes_cbc.vaes_decrypt k token iv blocks ⦃ r => cbcBlockBytes r =
      VG.Spec.Cbc.decrypt (VG.Spec.Cbc.aesInv key) (spec.bvs iv.val) (cbcBlockBytes blocks) ⦄ := by
  refine sysv_x86_64_call.vaescbc (.vaesCbc k token iv blocks hn) _ ?_
  rintro s ⟨hp, hround, hsch, hiv, hblocks⟩
  change R s.vg = vaesCbcRounds k at hround
  change VG.Spec.Aes.bytesAt s.vg.mem (W s.vg) (16 * (R s.vg + 1)) = vaesCbcSchedule k at hsch
  change iv0 s.vg = spec.bvs iv.val at hiv
  change blks s.vg = cbcBlockBytes blocks at hblocks
  obtain ⟨tr, t, run, preserved, frame, ht⟩ := Rind.X86_64.AesCbcVaes.correct s hp
  refine ⟨tr, t, run, ⟨preserved, frame, ht.2⟩, ?_⟩
  intro r hout
  change cbcBlockBytes r = VG.Spec.Cbc.blocksAt t.vg.mem (Dp s.vg) (N s.vg) at hout
  have hkey : Rind.Spec.Cbc.InvKeySchedule s.vg.mem (W s.vg) (R s.vg) key :=
    ⟨hk, hround.trans hr, by rw [hround] at hsch ⊢; exact hsch.trans hs⟩
  change (∀ key, Rind.Spec.Cbc.InvKeySchedule s.vg.mem (W s.vg) (R s.vg) key →
      VG.Spec.Cbc.blocksAt t.vg.mem (Dp s.vg) (N s.vg) =
        VG.Spec.Cbc.decrypt (VG.Spec.Cbc.aesInv key) (iv0 s.vg) (blks s.vg) ∧ _) ∧ _ at ht
  rw [hout, (ht.1 key hkey).1, hiv, hblocks]

end rind.x86_64
