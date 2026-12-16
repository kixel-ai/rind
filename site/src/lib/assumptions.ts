import type { Page } from "./pages";
import { repoUrl } from "./repo";

const title = "Proof assumptions";

export const intro =
	"We call an operation formally proven only if a machine-checked proof covers the whole computation for every input on that platform. It may rely only on Rind’s published trust base, summarized below.";

export const foundations = [
	{
		name: "Specifications",
		text: "The mathematical definitions in our proofs match the standards they describe.",
	},
	{
		name: "Proof checkers",
		text: "Lean, HOL Light and the other proof checkers accept only valid proofs. We also trust Lean’s compiler when it runs certificate checks or substitutes optimized code.",
	},
	{
		name: "Rust translation",
		text: "Charon, Aeneas and our handwritten models preserve what Rust computes. We trust the contracts for the `subtle` and `zeroize` crates. The translation skips destructors, so key wiping on drop needs a separate proof.",
	},
	{
		name: "Imported proofs",
		text: "We trust the translation of external results into Lean. Where it omits a condition such as a memory address bound, we rely on the calling code and tools to satisfy it.",
	},
	{
		name: "Compiled code",
		text: "The compiler, assembler and linker preserve the program. Rust calls the right routine with the expected arguments, memory layout and stack space.",
	},
	{
		name: "Hardware",
		text: "The instruction models match the CPU, including where Rust stands in for Xtensa assembly. For constant time, we assume secret values do not affect individual instruction timings.",
	},
];

export const coverageTitle = "What does a checkmark mean?";
export const coverage = [
	"On the [proof coverage page](/verified), **✓** marks correctness on that CPU and operating system. Randomness and any precomputed message hash supplied to a signature are inputs. Generating them is outside the proof.",
	"A **?** means the proof needs an extra assumption. A **◐** means it covers only part of the computation. Constant time, memory safety and zeroing each need their own proof.",
];

export const sources = `[Full trust base](${repoUrl}/blob/main/proofs/README.md#trust-base) · [Reviewed axioms](${repoUrl}/blob/main/proofs/allowed-axioms.jsonl)`;

export const assumptions: Page = {
	path: "/assumptions",
	title,
	answers: "What Rind trusts and when an operation counts as formally proven.",
	markdown: () => [
		`# ${title}`,
		intro,
		...foundations.map(({ name, text }) => `## ${name}\n\n${text}`),
		`## ${coverageTitle}`,
		...coverage,
		sources,
	].join("\n\n") + "\n",
};
