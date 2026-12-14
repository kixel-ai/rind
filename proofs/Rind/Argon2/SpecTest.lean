module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.TraversalSpec
public import Rind.Argon2.BlockSpec
meta import Rind.Argon2.TraversalSpec
meta import Rind.Argon2.BlockSpec
@[expose] public section
open Aeneas.Std Rind.Argon2

-- RFC 9106 §5.3, including the secret and associated data.
#guard (tag blockG ⟨32#u32, 3#u32, 4#u32⟩
  (List.replicate 32 1#u8) (List.replicate 16 2#u8)
  (List.replicate 8 3#u8) (List.replicate 12 4#u8) 32).map (·.bv) ==
  (0x0d640df58d78766c08c037a34a8b53c9d01ef0452d75b65eb52520e96b01e659#256).toBEBytes

-- OpenSSL ARGON2ID with five lanes exercises a short last group, the
-- first independent word after the seeds and 63 KiB rounded down to 60.
#guard (tag blockG ⟨63#u32, 2#u32, 5#u32⟩
  ("password".toList.map fun c => ⟨BitVec.ofNat 8 c.toNat⟩)
  ("somesalt".toList.map fun c => ⟨BitVec.ofNat 8 c.toNat⟩) [] [] 32).map (·.bv) ==
  (0x1ae1221d9ff5662c8ba807222d3c036eaf6f692cbb00fd1e24fd3add5ec3f582#256).toBEBytes
