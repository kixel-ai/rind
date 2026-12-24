module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2Neon.Types
@[expose] public section
open Aeneas Aeneas.Std Result

namespace rind.argon2neon.low.aarch64.cpu

-- Quantify over every CPU feature outcome, including the baseline path.
opaque HaveSha3.detected : Option HaveSha3
def HaveSha3.check_fast : Result (Option HaveSha3) := ok HaveSha3.detected

end rind.argon2neon.low.aarch64.cpu
