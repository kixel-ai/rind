module
public import Rind.X86_64.GhashSsse3
public import Rind.X86_64.AesGcmClmul
import Rind.VgGcm
import VerifiedGarbage.Proof.Framework.Mem
@[expose] public section

/-!
# From the SSSE3 assembly entry to GCM's hash callback

The binding covers only the SysV call. The alignment of the table
comes from its Rust type. The two statics and their relocations are
checked with the instructions. Rust supplies a unique state buffer and
a shared slice of whole blocks. The empty case and padding are in
`ssse3_hashes`.
-/

namespace rind.x86_64.ssse3
open Aeneas Aeneas.Std Result rind.vale rind.simd
open rind.x86_64.symmetric low.x86_64.ghash_ssse3_x86_64

/-- Bind the opaque call in `AesGcmModel` to the program proved by
`ghash_spec`. The object-size bound leaves room for the table, statics
and state alongside the input. The returned array is the 16 bytes at
the original RDI. No property of the table contents is assumed here. -/
axiom ghash_ffi (xi : Std.Array U8 16#usize) (t : Ssse3Table)
    (bs : Slice (Std.Array U8 16#usize)) (len : BitVec 64)
    (hne : 0 < bs.length) (hlen : len.toNat = 16 * bs.length) (hobj : len.toNat < 2 ^ 63)
    (Q : Std.Array U8 16#usize → Prop)
    (run : ∀ s : Rind.X86_64.State, s.vg.gpr .rcx = len →
      Call s (tableRow t) (blockBE xi.val) (bs.val.map fun b => blockBE b.val) →
      VG.WP Rind.X86_64.isa Rind.X86_64.GhashSsse3.prog s fun u =>
        (∃ value, frame u = frame (store s value)) ∧
        ∀ r, loadBytes r.val = u.vg.mem.readW (s.vg.gpr .rdi) 128 → Q r) :
    gcm_ghash_ssse3 xi t bs len ⦃ r => Q r ⦄

/-- The assembly call preserves the hash interpretation of each table row. -/
theorem callback {h : Quad32} {t : Ssse3Table} (ht : TableFor h t) :
    Ssse3Call (toPoly h) t := by
  intro xi bs len hne hlen hobj
  apply ghash_ffi xi t bs len hne hlen hobj
  intro s _ hc
  refine VG.WP.mono (ghash_spec hc ht.rows) fun u hu => ⟨⟨_, hu⟩, ?_⟩
  intro r hr
  have hm := congrArg (fun z => z.vg.mem) hu
  change u.vg.mem = s.vg.mem.writeW (s.vg.gpr .rdi) (reverseBytesQuad32 _) at hm
  rw [hm, VG.Mem.readW_writeW_self _ _ 16 _ (by decide)] at hr
  rw [blockBE, hr, reverseBytesQuad32_involutive, vg.toPoly_ghashFrom, List.map_map]
  rfl

/-- The SSSE3 table hashes arbitrary bytes, including the length block. -/
theorem hashes {h : Quad32} {t : Ssse3Table} (ht : TableFor h t) :
    GhashOnSlices (toPoly h) (.Ssse3 t) ∧ LengthsOf (toPoly h) (.Ssse3 t) :=
  ssse3_hashes _ _ (callback ht)

/-- Rust's key setup establishes both GCM hash contracts on this tier. -/
theorem new_hashes (h : Std.Array U8 16#usize) (cpu : low.x86_64.cpu.HaveSsse3) :
    Ssse3Table.new h cpu ⦃ t =>
      GhashOnSlices (toPoly (blockBE h.val)) (.Ssse3 t) ∧
      LengthsOf (toPoly (blockBE h.val)) (.Ssse3 t) ⦄ := by
  step with table_new_spec h cpu as ⟨t, ht⟩
  exact hashes ht

end rind.x86_64.ssse3
