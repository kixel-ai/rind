module
@[expose] public section

/-- `__m128i`: 128 bits, lane 0 lowest. -/
@[reducible] def core.core_arch.x86.__m128i : Type := BitVec 128

/-- `__m256i`: 256 bits, 128-bit lane 0 lowest. -/
@[reducible] def core.core_arch.x86.__m256i : Type := BitVec 256

/-- `__m512i`: 512 bits, 128-bit lane 0 lowest. -/
@[reducible] def core.core_arch.x86.__m512i : Type := BitVec 512
