module
public import Rind.X86_64.GhashSsse3
public import Rind.X86_64.Abi.Ghash
public import Rind.X86_64.GhashDispatch
import VerifiedGarbage.Proof.Framework.Mem
@[expose] public section

/-!
# From the SSSE3 assembly entry to GCM's hash callback

The binding covers only the SysV call. The alignment of the table
comes from its Rust type. The two statics and their relocations are
checked with the instructions. Rust supplies a unique state buffer and
a shared slice of whole blocks. An empty one never reaches the assembly.
-/

namespace rind.x86_64.ssse3
open Aeneas Aeneas.Std Result rind.vale rind.simd
open rind.x86_64.aes low.x86_64.ghash_ssse3_x86_64

/-- On a nonempty slice of whole blocks, whose size in bytes is the count it
takes, the assembly continues GHASH. -/
theorem callback {h : Quad32} {t : Ssse3Table} (ht : TableFor h t) (xi : Std.Array U8 16#usize)
    (bs : Slice (Std.Array U8 16#usize)) (len : BitVec 64) (hne : 0 < bs.length)
    (hlen : len.toNat = 16 * bs.length) (hobj : len.toNat < 2 ^ 63) :
    gcm_ghash_ssse3 xi t bs len ⦃ r => toPoly (blockBE r.val) =
      ghashPoly (toPoly h) (toPoly (blockBE xi.val)) (bs.val.map fun b => toPoly (blockBE b.val)) ⦄ := by
  refine sysv_x86_64_call.ghash (.ghash xi t bs len hne hlen hobj) _ ?_
  rintro s ⟨_, hc⟩
  obtain ⟨tr, u, run, value, hu, hash⟩ := ghash_spec hc ht.rows
  refine ⟨tr, u, run, ⟨value, hu⟩, ?_⟩
  intro r hr
  change loadBytes r.val = u.vg.mem.readW (s.vg.gpr .rdi) 128 at hr
  have hm := congrArg (fun z => z.vg.mem) hu
  change u.vg.mem = s.vg.mem.writeW (s.vg.gpr .rdi) (reverseBytesQuad32 _) at hm
  rw [hm, VG.Mem.readW_writeW_self _ _ 16 _ (by decide)] at hr
  rw [blockBE, hr, reverseBytesQuad32_involutive, hash, List.map_map]
  rfl

/-- The SSSE3 table hashes whole blocks. -/
theorem hashes {h : Quad32} {t : Ssse3Table} (ht : TableFor h t) : Hashes (toPoly h) (.Ssse3 t) := by
  rintro ⟨table, c⟩ blocks e small
  obtain rfl : table = _ := e
  simp only [low.x86_64.ghash.Ghash.add_blocks]
  apply WP.spec_bind (Pₘ := fun r => toPoly (blockBE r.val) =
    ghashPoly (toPoly h) (toPoly (blockBE c.val)) (blocks.val.map fun b => toPoly (blockBE b.val)))
  · unfold Ssse3Table.ghash
    split
    · rename_i empty
      simp only [empty, List.map_nil, ghashPoly_nil, WP.spec_ok]
    · rename_i nonempty
      have hl : (BitVec.ofNat 64 (16 * blocks.length)).toNat = 16 * blocks.length :=
        (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by omega))
      exact callback ht c blocks _ (List.length_pos_of_ne_nil nonempty) hl (by rw [hl]; exact small)
  · intro r hr
    exact (WP.spec_ok _).2 ⟨rfl, hr⟩

/-- Rust's key setup establishes the hash contract on this tier. -/
theorem new_hashes (h : Std.Array U8 16#usize) (cpu : low.x86_64.cpu.HaveSsse3) :
    Ssse3Table.new h cpu ⦃ t => Hashes (toPoly (blockBE h.val)) (.Ssse3 t) ⦄ := by
  step with table_new_spec h cpu as ⟨t, ht⟩
  exact hashes ht

end rind.x86_64.ssse3
