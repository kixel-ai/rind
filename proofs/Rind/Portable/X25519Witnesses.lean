module
public import Rind.HypothesisWitness
public import Rind.BytesWitness
public import Rind.Portable.X25519Agreement
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec
namespace rind.portable.witness

theorem x25519Generate (h : Runs) (hf : getrandom.Returns 32#usize) :
    hypotheses_of% x25519_generate := by
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨h, r, out, hr, trivial⟩

private abbrev bytes (n : Usize) := (Array.repeat n 0#u8).to_slice

theorem x25519FromScalar (h : Runs) :
    hypotheses_of% x25519_from_scalar := by
  exact ⟨h, bytes 32#usize, trivial⟩

private abbrev key : mid.x25519.PrivateKey := Array.repeat 4#usize 0#u64
private abbrev peer : Std.Array U8 32#usize := Array.repeat 32#usize 0#u8

theorem x25519Agree (h : Runs) : hypotheses_of% x25519_agree :=
  ⟨h, ⟨key, peer⟩, peer, trivial⟩

theorem x25519PublicKeyNew (h : Runs) : hypotheses_of% x25519_public_key_new :=
  ⟨h, bytes 32#usize, trivial⟩

theorem x25519NewAgree (h : Runs) : hypotheses_of% x25519_new_agree :=
  ⟨h, ⟨key, peer⟩, bytes 32#usize, trivial⟩

theorem x25519Public : hypotheses_of% x25519_public_key := by
  have : NeZero hol.p_25519 := ⟨by decide⟩
  have hd : rfcx25519 (wordsNat key.val) 9 < 2 ^ 256 :=
    (ZMod.val_lt (n := hol.p_25519) _).trans (by norm_num [hol.p_25519])
  obtain ⟨b, hb⟩ := exists_bytes hd
  exact ⟨⟨key, b⟩, wordsNat key.val, ⟨rfl, hb⟩, trivial⟩

end rind.portable.witness
