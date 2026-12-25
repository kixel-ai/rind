# What a person must read and believe

The result: `Trial.onSail` (`Trial/EndToEnd.lean`) turns "this code runs on `ArmPilot`" into "this code runs on Sail's output of Arm's model", for all 175 instruction forms and runs of any length.
Below is all it asks a person to believe. `trial prove` counts it by program: every declaration the claim, `Trial.OnSail`, is made of.

**Nobody has signed it.** The maintainer has accepted the unreleased Sail that prints Arm's model and the calling rules' text over it, and allows signing seven definitions of `ArmPilot/EL0.lean`, but has not signed anything yet. See steps 1 and 5 of [LANDING.md](LANDING.md).

**Two conditions before anything here may count towards a ✓:**

- **CI compares `Armv9/` with what the pinned Sail prints**, and a change that makes them differ cannot merge. No job does that yet, so today a hand edit to `Armv9/`, with its proof adjusted, would pass every check.
- **Whoever signs has run `trial sail` first**, on the commit they sign.

## Read these

| What | Lines | If it were wrong | What checks it |
|---|---|---|---|
| `Sail.lean`: Sail's runtime, ours, with its `scoped` notation: what `+i`, `+++`, `≤b` and the like mean in `Armv9/` | 340 | An operation means something else than Sail's, so the theorems are about another CPU | `trial cpu`. Most mistakes also break a proof, since the slice uses Lean's own operations |
| `Armv9/Hooks.lean`, up to Sail's own headings: the library at this model's types | 38 | As above | As above |
| `Trial/Relation.lean`: how states match, `El0`, what a step and a run are, and the claim itself, `OnSail` | 144 | See [the assumptions](#the-assumptions) | `trial cpu`; `Trial/Model.lean` proves it can all be true at once, whichever addresses a process may use, that nothing a proof chooses can make the claim empty (`pinned`), and that a run outside the addresses the claim names has no proof (`stays`) |
| `ArmPilot/EL0.lean`: `VL`, `Machine`, `readLE`, `SailM`, `Mem_read` and `Mem_set` | 29 | As above | As above |
| `scripts/prep.py`, `EDITS` and `DEFS`: the four edits to Sail's output | 15 | Another program than Sail's | `trial sail` undoes them and compares with Sail's text |
| `scripts/extract.py`, from `table` to `cut`: which clauses of Arm's decode tables are dropped | 113 | A dropped clause could take a word before the one we keep | `trial controls` plants two such clauses. `trial cpu`: the CPU would do something else |

## Believe these without reading them

| What | Lines | If it were wrong | What checks it |
|---|---|---|---|
| Arm's model, unedited (https://github.com/rems-project/sail-arm) | | Arm's own text is wrong | Audited upstream |
| Sail's Lean printer, at https://github.com/rems-project/sail/pull/1772 | 14,222 printed | It prints another instruction than Arm's. It has had such bugs (https://github.com/rems-project/sail/issues/1803), and the slice comes from the same printer, so the proofs cannot notice | Only `trial cpu`: 87,131 random cases on a real CPU, at least 304 for every form |
| Lean, its three axioms, and 747 `bv_decide` certificates | | Any theorem of rind's could be false | `admin/check-bv-lrat`: a verified checker accepts all 747 |

## No longer needs believing

- `admin/import-sail` (1,650 lines), its edits to Arm's files included, and the slice it writes, `ArmPilot/Generated` (4,724 lines): `trial prove` fails if the claim rests on any of it. Sail reads Arm's files as Arm publishes them.
- `Armv9/`: `trial sail` prints Arm's whole model again and compares.
- What registers, flags, the PC, stack checks and system settings do: Arm's own text says it, and the proofs follow it there.
- The 45 functions of `Uncalled`: the theorems hold whatever they do, so no accepted word calls one.
- The 511 marks in `Armv9/`: deleting them gives Sail's text, and a mark that would lose something gives a value nothing can be proven about. A wrong mark can stop a proof but not make a false one.
- The rest of `Trial/`: proofs, which Lean checks.

## The assumptions

### What `El0` assumes of seven functions

| Lines | Say |
|---|---|
| `Mem_read` `Mem_set` `Mem_read_pair` `Mem_set_pair` | Where the process may load or store, and nobody else writes, an access does not fault, and memory holds what was last written, lowest byte first. A pair is two accesses, low half first. Of other addresses they say nothing: see [Memory](#memory) |
| `NewAccDesc` | A description of an access names the kind of access it was made for |
| `BRBEBranch` `SPEBranch` | Recording a branch, for a debugger or a profiler, changes nothing a program sees |

### What `Related` asks of the CPU's state

If one of these does not hold, the theorems say nothing. They are stated by what Arm's own functions answer, so it does not matter which system registers bring it about, or whether the kernel runs at EL1 or EL2.

| Fields | Say |
|---|---|
| `memory` `x` `sp` `pc` `z` `vl` `pstate` | The registers, flags, DIT and memory are the machine's. Vector registers count up to the vector length, or 128 bits without SVE2. Rind's rules read at most 128 (`Frame.v`, `Frame.low`, `RindRelated`) |
| `pstate` | The code runs at EL0, in AArch64, and not in SME's streaming mode |
| `fp` `little` | EL0 may use FP and AdvSIMD, and its data is little-endian |
| `unguarded` | No guarded control stack. A process that turns it on is outside the theorems |
| `extensions` `sve` | Each extension in `Cpu.has` is there, and EL0 may use SVE if SVE2 is one |
| `full` | Every register has a value. Any value will do: FPCR, FPSR, traps, pointer authentication, and the rest |

### What `OnSail` asks of a run

- **All code and the last PC lie below 2^55.** Arm's model may drop the top byte of a branch's target, and Linux tells it to. Below 2^55 that changes nothing, and no Linux process has code above.
- **The process may use the addresses the claim names**, `loads` and `stores`: see [Memory](#memory). That the run stays there is not asked but proven.
- **The CPU has the extensions its instructions need**: AES, PMULL, SHA1, SHA256, SHA512, SHA3 or SVE2, by the table `extended`. Choosing code the CPU supports is the job of rind's feature checks. The table needs no trust: a proof fails if a row is missing.

Three things a theorem does not promise:

- **No trap.** On Linux a process's first SVE instruction traps, and the kernel turns SVE on and runs it again. The theorems speak of SVE from then on.
- **Nothing about FPSR**, so nothing about its saturation flag.
- **No signal handler on the same stack.** One that runs meanwhile writes below the stack pointer, and a call's stack counts as the routine's own from its first instruction on. `ArmPilot`'s machine has no signals either, so this is not new. A routine that keeps nothing below the stack pointer is safe anyway, but only VG's own model checks that.

## Memory

On Linux most of the 2^64 addresses fault, and two that differ only in their top byte are the same byte. So the assumptions speak only of some addresses:

- `Cpu.loads` and `Cpu.stores` are addresses the process may load from and store to, one name for each byte, where nobody else writes meanwhile. Two sets, since a constant table can be read and not written.
- `Holds` speaks of memory only there, and the four lines above only of accesses that lie inside, every byte of them.
- `OnSail` names the addresses a run may use, and asks that the process may use those. Whoever uses the claim fixes them: a call's stack, buffers and constant tables.

A call that passes the same bytes under two names, such as one pointer with a tag and one without, is outside the claim. Rust derives all references to an object from one pointer, so they share a tag.

Leaving a premise that the run stays inside would not do. If a routine read past a buffer, the premise would be false, the claim would say nothing, and rind's rule would still vouch for the routine. As it stands such a routine has no proof: a process that may use only the named addresses would fault.

## Where the slice does less than Sail

"Equal" means: whenever the slice runs, Sail runs with the same result. The slice refuses some words that Arm allows. That is safe, since a proof about such a word fails, but nobody should read these as covered:

| Instructions | The slice runs only |
|---|---|
| Any other than the 175 forms | Nothing |
| SUBHN, SUBHN2 | 32-bit lanes to 16-bit |
| XAR (SVE2) | 32-bit lanes |
| AND, ANDS, EOR, ORR with a constant | Constants that do not repeat within the register: not 0x5555…, for example |
| LD1, ST1 of one lane | 32-bit lanes of one register |
| LD4R | LD4R itself, not LD4 and ST4 of one lane, which share its form |
| LDUR, STUR | 64-bit general registers |
| SQDMULH, SQRDMULH | Inputs where no lane saturates, since saturating sets a flag in FPSR |
| Loads of a pair, and loads and stores that move their base register | Words that name different registers. Arm leaves the result open when they are the same |

The random comparison found no other form where Sail runs and the slice refuses. That is evidence, not proof.

## How rind's theorems use it

Of rind's 159 published aarch64 theorems, 97 speak of runs of machine code. All 97 name `Trial.OnSail`, through `rind.aarch64.Code.Runs`, and no published theorem names an instruction of the slice (traced by program through every axiom they use). [LANDING.md](LANDING.md) lists the steps and the files each one touched.

Once signed, each ✓ rests on `Armv9.*` (Sail's output), `Sail`, `Armv9.Hooks`, `Trial.Relation` and the definitions of `ArmPilot.EL0` named above.
