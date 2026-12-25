# From the trial to a signature: steps and files

Steps 1 to 4 are done. Step 5 is the maintainer's.

## 1. Trust Sail's build (done)

- `proofs/sail-trial/sail.nix`, 25 lines, pins rems-project/sail at f7a1fedbc. The maintainer has allowed running it exactly as it is (2026-12-25). Any edit needs a new answer.
- That commit is in no release. The maintainer has accepted that published proofs rest on it (2026-12-25).
- **Follow-up:** when a Sail release has the fix, move to it, and check that it prints the same text. The newest, 0.20.3 (2026-09-23), does not have it.
- With the next edit that the maintainer allows, correct its first comment: `sail/` is now `Armv9/`.

## 2. Make the memory assumptions true (done)

They now speak only of addresses the process may use: see [TRUST.md](TRUST.md#memory).

## 3. Build it in `proofs/`

Done. rind's own Lake project builds this directory as three libraries, and `admin/prove lean` replays it and checks its certificates like any other import of rind's theorems. `admin/ledger`, `admin/olean-audit.lean`, `admin/lean-modules`, `admin/lean_dependencies.py` and `admin/audit-scope` know where its files are.

`Trial/Attr.lean` registers a named list of rewrite rules, which runs when the module loads. The maintainer has accepted the line of `admin/tcb-allowlist` that pins it, and that `admin/ledger` and `admin/olean-audit.lean` let this file register an initializer (2026-12-25). The answer rests on `Attr.lean` holding only that list and its attribute's syntax.

## 4. State the claim over Sail's output

Done. Every calling rule reads a run through `Code.Runs`, or for PBKDF2 `VgRun`, and both are now built on `Trial.OnSail`. No rule names an instruction of the slice.

**What a reader sees change:**

| File | Change |
|---|---|
| `Rind/Aarch64/Machine.lean` | `Running` gains `loads` and `stores`, where the process may load from and store to. `Code.Runs` is a run on Sail's output. `Code.ConstantTime` speaks of two runs in one process. `Image.Runs` is gone |
| `Rind/Aarch64/Aapcs64.lean` | `Entry` gains `loads` and `stores`: the process may use the call's memory, and nothing says that it may use more |
| `Rind/Aarch64/CallBoundary.lean` | The entry state that each rule must have has its code and return address below 2^55, since `OnSail` says nothing of any other |
| `Rind/Aarch64/SailLayout.lean`, `VgCallLayout.lean` | The same for PBKDF2's rule, which `benchmarks/verified.toml` does not list |
| `Rind/Aarch64/Aapcs64Proof.lean`, `AssemblyBoundary.lean` | The constant-time theorems also ask that the process may use the call's memory, as `Entry` does. None of them is in `benchmarks/verified.toml` |
| `Sail.lean` | Its notation is `scoped`, so that it does not change how rind's other files read |

The maintainer accepted all of these texts on 2026-12-25: the calling rules' as in 81bdcbfe8, including that every routine must prove its reads in bounds, and `ConstantTime` and its theorems' condition on memory as in cb31d4456. A change to one, even of wording, needs a new answer. `Sail.lean`'s notation is read before signing, with the rest of [TRUST.md](TRUST.md).

**No routine reads past a buffer**, not even to round up to 16 bytes. The proof is not a premise of the rule. The rule grants the call's stack, buffers and statics, so a routine that asks for more has no proof. `Entry.inside` in `Rind/Aarch64/Aapcs64Bounds.lean` proves that.

- **Each instruction:** `Rind/Aarch64/SailBounds.lean` proves that a step which RindIsa's or VG's model allows stays in its regions, by the sizes in Arm's text.
- **A run:** `Confined` in `Rind/Aarch64/Sail.lean` carries that along, and `Confined.onSail` in `SailRun.lean` turns it into a run on Sail's output.
- **SHA-1**, which is proven in neither model: `Rind/Aarch64/Sha1Bounds.lean` proves it from the addresses that the routines' contracts list.

**Drops stay on the slice.** `Rind/Drop/Aarch64.lean` and its proofs name `Image.Runs`. `Frees` assumes a run of the allocator instead of claiming one, so moving them needs a lemma that joins two `OnSail`s.

**CPU extensions have the same gap that reads had, and had it before.** No rule says which extensions a call may use. A routine that used AES without rind having checked for it would keep its proof. It could be closed the same way: a third field in `Running`, and in each `CallDesc` the features that the Rust code has checked.

## 5. Sign it (maintainer)

The claim needs seven definitions of `ArmPilot/EL0.lean`. AGENTS.md says that ISA models cannot be signed, and `admin/lean_foundations.py` refuses every declaration in a module named `ArmPilot`.
The maintainer allows signing exactly these seven, as a narrow exception, and has declined to relax the rule for CPU models in general (2026-12-25).

This is its own small pull request. It makes the exception and signs nothing. Signing happens only in a pull request that the maintainer approves on GitHub.

**The same pull request makes CI compare `Armv9/` with Sail's output.** Until then nothing may count from `Armv9/`: see [TRUST.md](TRUST.md). A task in `quest.toml` fits, with `tier = "pr"` and `Armv9/`, `scripts/`, `trial`, `sail.nix` and `admin/import-sail`, which pins Arm's model, as its paths: it runs only when one of them changes, and it blocks the merge. It runs `sail.nix` in CI, which the maintainer has not allowed yet.

**The final text**, a new module `ArmState` in `proofs/verified-garbage`, which `EL0.lean` then imports. The definitions are EL0's own, moved with their names, so nothing else changes. Only the comments are new:

```lean
/-! The registers and memory of Arm's machine, as a program at EL0 sees them. Nothing here says what an
instruction does. -/
namespace ArmPilot

/-- The lengths a scalable vector register may have. -/
inductive VL | b128 | b256 | b512 | b1024 | b2048

def VL.bits : VL → Nat
  | .b128 => 128
  | .b256 => 256
  | .b512 => 512
  | .b1024 => 1024
  | .b2048 => 2048

structure Machine where
  /-- x0 to x30. -/
  x : Nat → BitVec 64
  sp : BitVec 64
  pc : BitVec 64
  /-- The flags N, Z, C and V. N is the highest bit. -/
  nzcv : BitVec 4
  /-- PSTATE.DIT, which asks for timing that does not depend on data. -/
  dit : Bool
  vl : VL
  /-- z0 to z31. The low 128 bits are v0 to v31, and bits from `vl` up are not there. -/
  z : Nat → BitVec 2048
  mem : BitVec 64 → BitVec 8
  /-- Where each load and store so far began, in order. -/
  trace : List (BitVec 64) := []

/-- The `n` bytes from `a` up. The byte at `a` is the lowest. -/
def readLE (mem : BitVec 64 → BitVec 8) (a : BitVec 64) : (n : Nat) → BitVec (8*n)
  | 0 => 0#0
  | n+1 => readLE mem (a+1) n ++ mem a

/-- Something that may read and change the machine, or fail. -/
abbrev SailM := StateT Machine Option

/-- Load `n` bytes from `a`. -/
def Mem_read (a : BitVec 64) (n : Nat) : SailM (BitVec (8*n)) := fun s =>
  some (readLE s.mem a n, { s with trace := s.trace ++ [a] })

/-- Store the `n` bytes of `v` at `a`, the lowest first. -/
def Mem_set (a : BitVec 64) (n : Nat) (v : BitVec (8*n)) : SailM Unit := fun s =>
  some ((), { s with trace := s.trace ++ [a], mem := fun p =>
    let i := (p - a).toNat
    if i < n then v.extractLsb' (8*i) 8 else s.mem p })

end ArmPilot
```

`Mem_read` and `Mem_set` are the closest to an instruction: they say what a load finds and what a store leaves. The four assumptions about memory are stated with them.
Making the memory assumptions true added nothing to the seven.

**The change to AGENTS.md**, one sentence after "`Rind.Der` and ISA models cannot be signed, …":

> The one exception to the rule on ISA models is the module `ArmState`, which may hold only Arm's registers and memory and how bytes are read from and written to that memory (`VL`, `VL.bits`, `Machine`, `readLE`, `SailM`, `Mem_read`, `Mem_set`), and never what an instruction does.

**How the checker keeps anything else out.** `admin/lean_foundations.py` already has one exception of this kind, for `Rind.Der.FunsExternal`. This one works the same way:

- `ArmState` joins `UNSIGNABLE`, so by default nothing in it can be signed.
- `unsignable` lets through exactly these seven names in that module, with the constructors and field names Lean makes for `VL` and `Machine`. Any eighth definition is refused.
- It also looks at what each of the seven `uses`. Only the other six and Lean's own library are allowed, so none can call an instruction, the slice or Sail's output, even through a helper in another module.
- A signature covers a hash of all a definition rests on, as for every signed entry. A changed body needs a new signature.
- `admin/ledger-test` plants an eighth definition, and a `Mem_read` that names an instruction. Both must be refused.

| File | Change |
|---|---|
| `proofs/verified-garbage/ArmState.lean` (new), its `lakefile.toml`, `ArmPilot/EL0.lean` | The move above. `ArmPilot/Generated` does not change |
| `AGENTS.md`, `admin/lean_foundations.py`, `admin/ledger` and its test | The exception above, and a rule for Sail's output: audited because Sail printed it from the pinned Arm model, which `trial sail` checks. Then entries for `Sail`, `Armv9.Hooks`, `Trial.Relation` and `ArmState` |
| `quest.toml`, `sh/dispatch.sh` | The task that runs `trial sail` |
| `benchmarks/lean-proofs.json`, `docs/benchmarks.md`, `proofs/docs/trust-base.md` | Written again, since signing changes the marks |
