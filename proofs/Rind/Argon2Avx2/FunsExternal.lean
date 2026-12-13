module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2Avx2.Types
public import Rind.X86_64.Argon2Simd
@[expose] public section
open Aeneas Aeneas.Std Result

namespace rind.argon2avx2.low.x86_64.cpu

-- Quantify over every CPU feature outcome, including the baseline path.
opaque HaveAvx512ForArgon2.detected : Option HaveAvx512ForArgon2
def HaveAvx512ForArgon2.check : Result (Option HaveAvx512ForArgon2) := ok HaveAvx512ForArgon2.detected
opaque HaveAvx2.detected : Option HaveAvx2
def HaveAvx2.check : Result (Option HaveAvx2) := ok HaveAvx2.detected
opaque HaveSsse3.detected : Option HaveSsse3
def HaveSsse3.check : Result (Option HaveSsse3) := ok HaveSsse3.detected

end rind.argon2avx2.low.x86_64.cpu
