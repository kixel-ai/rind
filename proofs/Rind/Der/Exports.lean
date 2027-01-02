module
public import Rind.Der.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

/-! Only key loaders import the DER functions. Export the original declarations
under the Rust paths Aeneas uses in each target, with no model in between. -/

namespace rind
namespace high.asn1
export rind.der.high.asn1 (Any)
namespace oid
export rind.der.high.asn1.oid (id_ed25519 id_X25519 id_prime256v1 secp384r1 secp521r1
  id_ml_dsa_44 id_ml_dsa_65 id_ml_dsa_87)
end oid
namespace ObjectId.Insts.CoreCloneClone
export rind.der.high.asn1.ObjectId.Insts.CoreCloneClone (clone)
end ObjectId.Insts.CoreCloneClone
namespace der
export rind.der.high.asn1.der (write_uint_pair)
end der
end high.asn1

namespace high.spki
export rind.der.high.spki (decode)
end high.spki
namespace high.pkcs8
export rind.der.high.pkcs8 (decode_curve)
end high.pkcs8
namespace high.sec1
export rind.der.high.sec1 (decode decode_pkcs8)
end high.sec1
namespace high.ecdsa
export rind.der.high.ecdsa (der_to_fixed)
end high.ecdsa
namespace high.rsa
export rind.der.high.rsa (pkcs1_components spki_components private_components pkcs8_private_components)
end high.rsa
namespace high.signature.ml_dsa
export rind.der.high.signature.ml_dsa (decode_pkcs8 decode_spki)
end high.signature.ml_dsa

/-- All the wrappers compare the embedded public key by slice equality. -/
theorem public_bytes_ne (inst : core.cmp.PartialEq (Slice U8) (Slice U8))
    (he : inst.eq = core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8)
    (hn : inst.ne = core.cmp.PartialEq.ne.trait_default inst) (x y : Slice U8) :
    core.cmp.impls.PartialEqShared.ne inst x y ⦃ b => b ↔ x ≠ y ⦄ := by
  unfold core.cmp.impls.PartialEqShared.ne
  rw [hn]
  apply core.cmp.PartialEq.ne.trait_default.spec
  rw [he]
  exact core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 x y (fun a b => by simp [liftFun2])

end rind
