module
import Rind.Armv7.AeadWitnesses
import Rind.Armv7.EcdsaPanicFree
import Rind.Armv7.WitnessMarks
import all Rind.Armv7.FunsExternal
import all Rind.FunsExternal

open rind.armv7

private abbrev ecdsaSigningEmptyBytes : Aeneas.Std.Slice Aeneas.Std.U8 :=
  (Aeneas.Std.Array.repeat 0#usize 0#u8).to_slice

namespace rind.armv7.witness

theorem p256SigningPkcs8 (h : Runs) (held : Held) :
    hypotheses_of% p256_signing_pkcs8_panic_free :=
  ⟨(fun signing => .P256Sha256Fixed signing), (fun key => .P256Sha256Fixed key), h, held, ecdsaSigningEmptyBytes, trivial⟩
theorem p256SigningSec1 (h : Runs) (held : Held) :
    hypotheses_of% p256_signing_sec1_panic_free :=
  ⟨(fun signing => .P256Sha256Fixed signing), (fun key => .P256Sha256Fixed key), h, held, ecdsaSigningEmptyBytes, trivial⟩
theorem p256SigningScalar (h : Runs) (held : Held) :
    hypotheses_of% p256_signing_scalar_panic_free :=
  ⟨(fun signing => .P256Sha256Fixed signing), (fun key => .P256Sha256Fixed key), h, held,
    ecdsaSigningEmptyBytes, ecdsaSigningEmptyBytes, trivial⟩
theorem p384SigningPkcs8 (h : Runs) (held : Held) :
    hypotheses_of% p384_signing_pkcs8_panic_free :=
  ⟨(fun signing => .P384Sha384Fixed signing), (fun key => .P384Sha384Fixed key), h, held, ecdsaSigningEmptyBytes, trivial⟩
theorem p384SigningSec1 (h : Runs) (held : Held) :
    hypotheses_of% p384_signing_sec1_panic_free :=
  ⟨(fun signing => .P384Sha384Fixed signing), (fun key => .P384Sha384Fixed key), h, held, ecdsaSigningEmptyBytes, trivial⟩
theorem p384SigningScalar (h : Runs) (held : Held) :
    hypotheses_of% p384_signing_scalar_panic_free :=
  ⟨(fun signing => .P384Sha384Fixed signing), (fun key => .P384Sha384Fixed key), h, held,
    ecdsaSigningEmptyBytes, ecdsaSigningEmptyBytes, trivial⟩
theorem p521SigningPkcs8 (h : Runs) (held : Held) :
    hypotheses_of% p521_signing_pkcs8_panic_free :=
  ⟨(fun signing => .P521Sha512Fixed signing), (fun key => .P521Sha512Fixed key), h, held, ecdsaSigningEmptyBytes, trivial⟩
theorem p521SigningSec1 (h : Runs) (held : Held) :
    hypotheses_of% p521_signing_sec1_panic_free :=
  ⟨(fun signing => .P521Sha512Fixed signing), (fun key => .P521Sha512Fixed key), h, held, ecdsaSigningEmptyBytes, trivial⟩
theorem p521SigningScalar (h : Runs) (held : Held) :
    hypotheses_of% p521_signing_scalar_panic_free :=
  ⟨(fun signing => .P521Sha512Fixed signing), (fun key => .P521Sha512Fixed key), h, held,
    ecdsaSigningEmptyBytes, ecdsaSigningEmptyBytes, trivial⟩
theorem ecdsaSigningPkcs8 (h : Runs) (held : Held) :
    hypotheses_of% ecdsa_signing_pkcs8_panic_free :=
  ⟨h, held, ecdsaSigningEmptyBytes, trivial⟩
theorem ecdsaSigningSec1 (h : Runs) (held : Held) :
    hypotheses_of% ecdsa_signing_sec1_panic_free :=
  ⟨h, held, ecdsaSigningEmptyBytes, trivial⟩
theorem ecdsaSigningScalar (h : Runs) (held : Held) :
    hypotheses_of% ecdsa_signing_scalar_panic_free :=
  ⟨h, held, ecdsaSigningEmptyBytes, ecdsaSigningEmptyBytes, trivial⟩

end rind.armv7.witness

#check_witness rind.armv7.p256_signing_pkcs8_panic_free using rind.armv7.witness.p256SigningPkcs8
#check_witness rind.armv7.p256_signing_sec1_panic_free using rind.armv7.witness.p256SigningSec1
#check_witness rind.armv7.p256_signing_scalar_panic_free using rind.armv7.witness.p256SigningScalar
#check_witness rind.armv7.p384_signing_pkcs8_panic_free using rind.armv7.witness.p384SigningPkcs8
#check_witness rind.armv7.p384_signing_sec1_panic_free using rind.armv7.witness.p384SigningSec1
#check_witness rind.armv7.p384_signing_scalar_panic_free using rind.armv7.witness.p384SigningScalar
#check_witness rind.armv7.p521_signing_pkcs8_panic_free using rind.armv7.witness.p521SigningPkcs8
#check_witness rind.armv7.p521_signing_sec1_panic_free using rind.armv7.witness.p521SigningSec1
#check_witness rind.armv7.p521_signing_scalar_panic_free using rind.armv7.witness.p521SigningScalar
#check_witness rind.armv7.ecdsa_signing_pkcs8_panic_free using rind.armv7.witness.ecdsaSigningPkcs8
#check_witness rind.armv7.ecdsa_signing_sec1_panic_free using rind.armv7.witness.ecdsaSigningSec1
#check_witness rind.armv7.ecdsa_signing_scalar_panic_free using rind.armv7.witness.ecdsaSigningScalar
