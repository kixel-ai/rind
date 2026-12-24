-- Copyright (c) Individual contributors.
-- SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause

module

public import VerifiedGarbage.Spec.Sha1
public import VerifiedGarbage.Spec.Sha256
public import VerifiedGarbage.Spec.Sha512

@[expose] public section

namespace VG.Spec.Mgf1

/-- PBKDF2's MdHash proofs use these SHA descriptors to check names, digest
lengths and functions. Keeping the upstream namespace leaves those proofs
unchanged. No padding algorithm is defined here. -/
structure Hash where
  rust : String
  len : Nat
  hash : List Byte → List Byte

/-- SHA-1 (FIPS 180-4): 20-octet digests. -/
def sha1 : Hash := ⟨"sha1", 20, Sha1.hash⟩

/-- SHA-224 (FIPS 180-4): 28-octet digests. -/
def sha224 : Hash := ⟨"sha224", 28, Sha256.sha224⟩

/-- SHA-256 (FIPS 180-4): 32-octet digests. -/
def sha256 : Hash := ⟨"sha256", 32, Sha256.hash⟩

/-- SHA-384 (FIPS 180-4): 48-octet digests. -/
def sha384 : Hash := ⟨"sha384", 48, Sha512.sha384⟩

/-- SHA-512 (FIPS 180-4): 64-octet digests. -/
def sha512 : Hash := ⟨"sha512", 64, Sha512.sha512⟩

/-- SHA-512/224 (FIPS 180-4): 28-octet digests. -/
def sha512_224 : Hash := ⟨"sha512_224", 28, Sha512.sha512_224⟩

/-- SHA-512/256 (FIPS 180-4): 32-octet digests. -/
def sha512_256 : Hash := ⟨"sha512_256", 32, Sha512.sha512_256⟩

end VG.Spec.Mgf1
