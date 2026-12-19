import type { Page } from "./pages";
import { repoUrl } from "./repo";

const title = "Foundations";

export const intro =
	"**Rind was written entirely by LLMs.** We minimize the foundations our proofs trust and mark any proof that rests on unaudited foundations as **?** (unaudited). To count as formally verified (**✓**), a proof must rest only on audited, human-written foundations:";

// The audited, human-written foundations a ✓ may rest on, matching AGENTS.md
// and benchmarks/verified.toml.
export const trusted = [
	{ name: "Lean and nanoda", href: "https://lean-lang.org/" },
	{ name: "Charon and Aeneas", href: "https://github.com/AeneasVerif/aeneas" },
	{ name: "HOL Light", href: "https://github.com/jrh13/hol-light" },
	{ name: "Kraken", href: "https://github.com/AeneasVerif/kraken" },
	{ name: "Arm ASL via Sail", href: "https://github.com/rems-project/sail-arm" },
	{ name: "SymCrypt", href: "https://github.com/microsoft/SymCrypt" },
	{ name: "s2n-bignum", href: "https://github.com/awslabs/s2n-bignum" },
	{ name: "mlkem-native", href: "https://github.com/pq-code-package/mlkem-native" },
	{ name: "HACL* and Vale", href: "https://github.com/hacl-star/hacl-star" },
	{ name: "fiat-crypto", href: "https://github.com/mit-plv/fiat-crypto" },
	{ name: "aws-lc-verification", href: "https://github.com/awslabs/aws-lc-verification" },
];

export const trustedAlso =
	"HOL Light over unmodified upstream audited models (such as s2n-bignum and mlkem-native) is a foundation. `verified-garbage` is inspiration and a proof base, never a foundation on its own—its Lean proofs only rest on foundations once their instruction models are refined against an audited ISA (such as Arm ASL via Sail, Kraken, or s2n-bignum’s x86-64 model) and their specifications are proven equivalent to audited or Rind specifications. Externally unaudited efforts such as Beneficial AI Foundation’s `curve25519-dalek` proofs stay marked **?** until audited.";

export const foundationsList = [
	{
		name: "Specifications",
		text: "The mathematical definitions in our proofs match the standards they describe. We keep them minimal and test each one against published vectors and random inputs.",
	},
	{
		name: "Proof checkers",
		text: "[Lean](https://lean-lang.org/), [nanoda](https://github.com/ammkrn/nanoda_lib), [HOL Light](https://github.com/jrh13/hol-light) and the other proof checkers accept only valid proofs. Each week, [con-leche](https://github.com/leanprover/con-leche) also checks every nanoda export that uses only standard Lean axioms. Its consistency proof assumes a set-theoretic model. Exports with reviewed assumptions or `bv_decide` certificates stay with nanoda. We also trust Lean’s compiler when it runs certificate checks or substitutes optimized code.",
	},
	{
		name: "Rust translation",
		text: "[Charon](https://github.com/AeneasVerif/charon), [Aeneas](https://github.com/AeneasVerif/aeneas) and our trivial quote-checked dispatch shims preserve what Rust computes. Non-trivial LLM-written hand models of Rust (such as `AesGcmModel` or SIMD intrinsic models) force **?** until thinned, eliminated, or audited. The translation skips destructors, so key wiping on drop needs a separate proof.",
	},
	{
		name: "Imported proofs",
		text: "We trust the mechanical translation of external results into Lean. Where it omits a condition such as a memory address bound, we rely on the calling code and tools to satisfy it.",
	},
	{
		name: "Compiled code",
		text: "The compiler, assembler and linker preserve the program. Rust calls the right routine with the expected arguments, memory layout and stack space. We check that the bytes Rind ships match the ones proven.",
	},
	{
		name: "Hardware",
		text: "The instruction models match the CPU, including where Rust stands in for Xtensa assembly. We refine AArch64 models against Arm ASL via Sail, target Kraken for x86-64 assembly semantics, and test every instruction model against real CPUs, falling back to Intel SDE or QEMU where a host lacks an instruction. For constant time, we assume secret values do not affect individual instruction timings.",
	},
];

export const credits =
	"Rind’s proofs stand on years of open work by others, with `verified-garbage` as inspiration and the starting point for many assembly proofs. [Rigor](/rigor) lists every tool and check Rind runs.";

export const coverageTitle = "What does a checkmark mean?";
export const coverage = [
	"On the [coverage page](/verified), **✓** marks correctness on that CPU and operating system over audited foundations alone. Randomness and any precomputed message hash supplied to a signature are inputs. Generating them is outside the proof.",
	"A **?** means the proof is machine-checked but rests on unaudited foundations: an ungrounded instruction model, an unaudited axiom, a non-trivial LLM-written Rust hand model, an externally unaudited proof dependency, or an undischarged hypothesis. A **◐** means it covers only part of the computation. Constant time, memory safety and zeroing each need their own proof.",
];

export const sources = `[Full trust base](${repoUrl}/blob/main/proofs/README.md#trust-base) · [Reviewed axioms](${repoUrl}/blob/main/proofs/allowed-axioms.jsonl) · [Run the proofs](${repoUrl}/blob/main/proofs/README.md)`;

export const foundations: Page = {
	path: "/foundations",
	title,
	answers: "Which audited foundations a formally verified (✓) proof may rely on, what every Rind proof trusts, and when an operation counts as formally proven.",
	markdown: () =>
		[
			`# ${title}`,
			intro,
			trusted.map((t) => `- [${t.name}](${t.href})`).join("\n"),
			trustedAlso,
			...foundationsList.map(({ name, text }) => `## ${name}\n\n${text}`),
			credits,
			`## ${coverageTitle}`,
			...coverage,
			sources,
		].join("\n\n") + "\n",
};
