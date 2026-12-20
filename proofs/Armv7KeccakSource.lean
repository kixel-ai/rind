module

/-! Lake tracks both inputs through this library's `needs`. -/

namespace Armv7KeccakSource

/-- OpenSSL's integer and NEON permutations and literal tables. -/
public meta def assembly := include_str "../rind-low/src/low/arm/openssl/keccak1600-armv4.s"

/-- Rind's NEON register wrapper in global_asm!. -/
public meta def wrapper := include_str "../rind-low/src/low/arm/keccak1600_armv4.rs"

end Armv7KeccakSource
