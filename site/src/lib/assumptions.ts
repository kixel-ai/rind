import type { Page } from "./pages";
import { repoUrl } from "./repo";

const title = "Assumptions";

export const intro =
	"**Rind was written entirely by LLMs.** We consider proofs that rest on LLM-generated axioms unaudited (?). To count as formally verified (✓), a proof must rely only on trusted sources, such as:";

// The audited, human-written sources whose proofs a ✓ may rest on, as
// benchmarks/verified.toml's audited-source rule names them.
export const trusted = [
	{ name: "s2n-bignum", href: "https://github.com/awslabs/s2n-bignum" },
	{ name: "mlkem-native", href: "https://github.com/pq-code-package/mlkem-native" },
	{ name: "HACL* and Vale", href: "https://github.com/hacl-star/hacl-star" },
	{ name: "fiat-crypto", href: "https://github.com/mit-plv/fiat-crypto" },
	{ name: "aws-lc-verification", href: "https://github.com/awslabs/aws-lc-verification" },
];

export const trustedAlso = "Every proof, verified or not, also trusts the following.";

export const foundations = [
	{
		name: "Specifications",
		text: "The mathematical definitions in our proofs match the standards they describe. We test each one against published vectors and random inputs.",
	},
	{
		name: "Proof checkers",
		text: "[Lean](https://lean-lang.org/), [HOL Light](https://github.com/jrh13/hol-light) and the other proof checkers accept only valid proofs. We also trust Lean’s compiler when it runs certificate checks or substitutes optimized code.",
	},
	{
		name: "Rust translation",
		text: "[Charon](https://github.com/AeneasVerif/charon), [Aeneas](https://github.com/AeneasVerif/aeneas) and our handwritten models preserve what Rust computes. We trust the contracts for the `subtle` and `zeroize` crates. The translation skips destructors, so key wiping on drop needs a separate proof.",
	},
	{
		name: "Imported proofs",
		text: "We trust the translation of external results into Lean. Where it omits a condition such as a memory address bound, we rely on the calling code and tools to satisfy it.",
	},
	{
		name: "Compiled code",
		text: "The compiler, assembler and linker preserve the program. Rust calls the right routine with the expected arguments, memory layout and stack space. We check that the bytes Rind ships match the ones proven.",
	},
	{
		name: "Hardware",
		text: "The instruction models match the CPU, including where Rust stands in for Xtensa assembly. We test the models against real CPUs and emulators. For constant time, we assume secret values do not affect individual instruction timings.",
	},
];

export const credits =
	"Rind’s proofs stand on years of open work by others. [Rigor](/rigor) credits every tool and proof they build on, and every other check Rind runs.";

export const coverageTitle = "What does a checkmark mean?";
export const coverage = [
	"On the [coverage page](/verified), **✓** marks correctness on that CPU and operating system. Randomness and any precomputed message hash supplied to a signature are inputs. Generating them is outside the proof.",
	"A **?** means the proof is unaudited: it rests on an assumption no proof discharges, or on LLM-generated instruction models, specifications or axioms. A **◐** means it covers only part of the computation. Constant time, memory safety and zeroing each need their own proof.",
];

export const sources = `[Full trust base](${repoUrl}/blob/main/proofs/README.md#trust-base) · [Reviewed axioms](${repoUrl}/blob/main/proofs/allowed-axioms.jsonl) · [Run the proofs](${repoUrl}/blob/main/proofs/README.md)`;

export const assumptions: Page = {
	path: "/assumptions",
	title,
	answers: "Which sources a formally verified (✓) proof may rely on, what every Rind proof trusts, and when an operation counts as formally proven.",
	markdown: () =>
		[
			`# ${title}`,
			intro,
			trusted.map((t) => `- [${t.name}](${t.href})`).join("\n"),
			trustedAlso,
			...foundations.map(({ name, text }) => `## ${name}\n\n${text}`),
			credits,
			`## ${coverageTitle}`,
			...coverage,
			sources,
		].join("\n\n") + "\n",
};
