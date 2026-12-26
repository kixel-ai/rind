// Side channels: the homepage's constant-time section, and the page on which
// leaks Rind proves absent, tests for, or leaves alone.
import type { Page } from "./pages";
import { repoUrl } from "./repo";

const blob = `${repoUrl}/blob/main`;

export interface Copy {
	name: string;
	code: string;
	// The CPU's steps when the secret is 0, and when it is 1.
	steps: [string[], string[]];
	result: string;
	proven: boolean;
}
// `copyTrace` in proofs/Rind/Rust/X86.lean, which lists the address of each.
const proven = ["write", "read", "read", "read", "read", "write", "read", "write"];
export const copies: Copy[] = [
	{
		name: "Leaks",
		code: "if secret == 0 { a = b }",
		steps: [["branch", "read", "write", "read", "write"], ["branch"]],
		result: "Different steps. Time them and you know the secret.",
		proven: false,
	},
	{
		name: "Proven",
		code: "a = b ^ (-secret & (a ^ b))",
		steps: [proven, proven],
		result: "The same steps, whatever the secret.",
		proven: true,
	},
];
const copiesMarkdown = copies
	.map((c) => `- **${c.name}**: \`${c.code}\`\n${c.steps.map((s, secret) => `  - \`secret = ${secret}\`: ${s.join(", ")}\n`).join("")}  - ${c.result}`)
	.join("\n");

// The homepage's section.
export const constantTime = {
	title: "Can timing leak your key?",
	lead: "If a secret changes the steps a CPU takes, an attacker can time them and work it out.",
	claim: "For much of Rind’s assembly, a proof shows that no secret changes a branch or a memory address.",
	links: [
		{ label: "What’s covered", href: "/side-channels" },
		{ label: "This copy’s proof", href: `${blob}/proofs/Rind/Rust/X86.lean` },
	],
};
export const constantTimeMarkdown = (): string[] => [
	`## ${constantTime.title}`,
	constantTime.lead,
	constantTime.claim,
	copiesMarkdown,
	constantTime.links.map((l) => `[${l.label}](${l.href})`).join(" · "),
];

export const title = "Side channels";
export const intro = "Correct code can still leak its key, through how long it takes or what it leaves in the CPU’s cache.";

export const howTitle = "How do you prove nothing leaks?";
export const how = [
	{ name: "List the steps", text: "Rind’s CPU model records every branch taken and every address touched." },
	{ name: "Leave the inputs blank", text: "Nothing runs. Lean works the list out with every input as a variable, like algebra." },
	{ name: "Prove it never changes", text: "With the same public inputs, the list must be the same for every secret." },
];
export const source = `The proven steps are from Rind’s [\`ct_copy\`](${blob}/rind/src/low/generic/ct_copy.rs) and [its proof](${blob}/proofs/Rind/Rust/X86.lean) on x86-64. The idea isn’t new: [Vale](https://github.com/project-everest/vale) and [s2n-bignum](https://github.com/awslabs/s2n-bignum) prove this too, and Rind relies on s2n-bignum’s proof for many of the routines it takes from there.`;

export const coverageTitle = "What is covered?";
export type Cover = "Proven and tested" | "Scanned, not proven" | "Wiped and tested" | "Not covered";
export const coverage: { leak: string; cover: Cover; text: string }[] = [
	{
		leak: "Branches and memory addresses",
		cover: "Proven and tested",
		text: `Proofs cover much of the assembly. Tests cover the rest and the compiled Rust, but only on Linux. Wasm has neither. [Where the checks are thinnest](${blob}/docs/audit/overview.md#where-the-checks-are-thinnest)`,
	},
	{
		leak: "Instructions with varying speed",
		cover: "Scanned, not proven",
		text: `Rind scans its Linux release builds for ones like division. Others, such as multiplication, depend on the CPU and its settings. [CPU timing guarantees](${blob}/docs/platforms.md)`,
	},
	{
		leak: "Keys left in memory",
		cover: "Wiped and tested",
		text: `Dropping a key wipes it. Stack copies, messages and unfinished hashes are not wiped. [What Rind wipes](${repoUrl}#wiping-keys)`,
	},
	{
		leak: "Spectre",
		cover: "Not covered",
		text: "Rind proves nothing about code the CPU runs by guessing ahead.",
	},
	{
		leak: "Power, radio and physical access",
		cover: "Not covered",
		text: "Rind assumes the attacker can’t touch or measure the machine.",
	},
];

export const limitsTitle = "What should you know?";
export const limits = [
	"**A ✓ doesn’t mean constant time.** The [coverage page](/verified) tracks correct results, not timing.",
	"**Compiled Rust is mostly tested, not proven.** A compiler can turn careful Rust into a branch.",
	"**Rind’s own rules for what leaks are unaudited**, so the [tests](/rigor#defense-in-depth) stay.",
	"**Argon2id reads secret-dependent addresses**, because [its standard](https://www.rfc-editor.org/rfc/rfc9106) requires it.",
];
export const sources = `[Threat model](${blob}/docs/audit/overview.md) · [Report a leak](${blob}/SECURITY.md)`;

export const sideChannels: Page = {
	path: "/side-channels",
	title,
	answers: "How Rind proves that code doesn’t leak secrets through timing, and which side channels are proven absent, tested for, or not covered.",
	markdown: () =>
		[
			`# ${title}`,
			intro,
			copiesMarkdown,
			`## ${howTitle}`,
			how.map((s, i) => `${i + 1}. **${s.name}.** ${s.text}`).join("\n"),
			source,
			`## ${coverageTitle}`,
			`| Leak | Covered | How |\n|---|---|---|\n${coverage.map((c) => `| ${c.leak} | ${c.cover} | ${c.text} |`).join("\n")}`,
			`## ${limitsTitle}`,
			limits.map((l) => `- ${l}`).join("\n"),
			sources,
		].join("\n\n") + "\n",
};
