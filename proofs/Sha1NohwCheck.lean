import Rind.Aarch64.Sha1NohwRoutine

/-! Check that the scalar SHA-1 release symbol holds `words`, which by
`placed_release` makes `contract` cover it, and run it in the ArmPilot Sail
projection as a differential test of the contract, independent of CPU dispatch. -/

open ArmPilot ArmPilot.Routine rind.aarch64.sha1Nohw

-- Non-IV chaining values and unaligned input exercise the ABI without
-- relying on the high-level digest or padding implementation.
private def sample (n seed : Nat) : Machine where
  x := fun i => match i with
    | 0 => 0x2000
    | 1 => 0x3001
    | 2 => .ofNat 64 n
    | 30 => 0x5000
    | _ => .ofNat 64 (i * 8192 + seed)
  sp := 0x4000
  pc := 0
  nzcv := 0
  dit := false
  vl := .b128
  z := fun i => .ofNat 2048 (seed + i)
  mem := fun p => .ofNat 8 ((p.toNat * 0x9e3779b9 + seed) >>> 16)
  trace := [42]

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "expected the bytes of sha1_block_data_order_nohw"
  let code ← IO.FS.readBinFile path
  let im := release code
  unless code.size == (fetches (sample 1 0)).length * 4 && released code do
    throw <| IO.userError s!"the {code.size}-byte SHA-1 symbol differs from the proven words"
  for n in [1, 2, 3] do
    -- Both runs must follow the same public trace despite differing state and input.
    let a := sample n 0
    for seed in [0, 0xa5a5a5a5] do
      let s := sample n seed
      let some b := replay im s (fetches a)
        | throw <| IO.userError s!"SHA-1 Sail execution or fetch trace failed at block count {n}"
      unless digest b (s.x 0) == expected s do
        throw <| IO.userError s!"SHA-1 state mismatch at block count {n}, seed {seed}"
      unless b.pc == s.x 30 && b.sp == s.sp && b.dit == s.dit && b.vl == s.vl &&
          (List.range 13).all (fun i => b.x (18 + i) == s.x (18 + i)) &&
          (List.range 32).all (fun i => b.z i == s.z i) do
        throw <| IO.userError "SHA-1 did not preserve the ABI"
      unless b.trace == a.trace ++ addresses a do
        throw <| IO.userError s!"SHA-1 data trace mismatch: {b.trace}"
      -- The trace records starts, not widths. Inspect a full X register at
      -- each start to catch a widened final W store as well as input writes.
      for p in addresses a do
        for q in elements p 1 8 do
          unless writable s q || b.mem q == s.mem q do
            throw <| IO.userError s!"SHA-1 wrote outside its frame at {q}"
