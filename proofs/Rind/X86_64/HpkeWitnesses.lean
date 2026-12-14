module
public import Rind.X86_64.HashWitnesses
public import Rind.X86_64.Hpke
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec
namespace rind.x86_64.witness
open rind.x86_64.kdf rind.x86_64.symmetric

private abbrev kem (id : U16) (label : Str) (privateLen : Usize) : high.hpke.Kem :=
  ⟨id, label, high.hpke.tables.2 id, privateLen⟩

private abbrev dhKem := kem 0x12#u16 (toStr "DHKEM(P-521, HKDF-SHA512)") 66#usize
private abbrev mlKem := kem 0x41#u16 (toStr "ML-KEM-768") 64#usize
private abbrev sha512Kdf : high.hpke.Kdf := ⟨3#u16, .HMAC_SHA512⟩
private abbrev suite : high.hpke.Suite := ⟨sha512Kdf, ⟨3#u16, aead.CHACHA20_POLY1305⟩⟩
private abbrev secret := (Array.repeat 32#usize 0#u8).to_slice

theorem hpkeDh (h : RunsSha512) : hypotheses_of% kdf.shared_secret_dh_spec :=
  ⟨.HMAC_SHA512, ⟨h.1, h⟩, dhKem, emptyBytes, emptyBytes, emptyBytes,
    by decide, by decide, by decide, trivial⟩

theorem hpkeKem : hypotheses_of% kdf.shared_secret_kem_spec :=
  ⟨mlKem, secret, by decide, trivial⟩

theorem hpkeExport (h : RunsSha512) : hypotheses_of% kdf.exporter_export_spec := by
  obtain ⟨k, hk⟩ := key h
  let sid := Array.repeat 10#usize 0#u8
  exact ⟨.HMAC_SHA512, ⟨h.1, h⟩, bv sid.val, [], ⟨k, sid⟩, ⟨by decide, rfl, hk⟩,
    emptyBytes, secret, by decide, trivial⟩

theorem hpkeExporterSchedule (h : RunsSha512) : hypotheses_of% kdf.exporter_schedule_spec := by
  obtain ⟨sh, hs⟩ := WP.spec_exists (shared_secret_kem_spec mlKem secret (by decide))
  exact ⟨.HMAC_SHA512, ⟨h.1, h⟩, sha512Kdf, rfl, mlKem, _, sh, hs, emptyBytes, by decide, trivial⟩

theorem hpkeSchedule (h : RunsSha512) : hypotheses_of% kdf.schedule_spec := by
  obtain ⟨sh, hs⟩ := WP.spec_exists (shared_secret_kem_spec mlKem secret (by decide))
  exact ⟨.HMAC_SHA512, ⟨h.1, h⟩, suite, rfl, mlKem, _, sh, hs, emptyBytes, by decide, _, .chacha, trivial⟩

end rind.x86_64.witness
