// How the proofs work, drawn on the homepage by components/How.astro and
// written out in its Markdown twin.
import { repoUrl } from "./repo";

export const title = "How does Lean check code?";

// ChaCha20-Poly1305's Rust entry point and ChaCha20's first step, as each source
// writes them and as Lean sees them.
export const sources = [
	{ name: "Rust", code: "open_in_place", via: "translated by Aeneas", lean: "ok result, or panic" },
	{ name: "Assembly", code: "paddd %xmm4, %xmm0", via: "a model of each CPU instruction", lean: "xmm0 = xmm0 + xmm4" },
	{ name: "Standard", code: "a += b", via: "RFC 8439, written as math", lean: "a = a + b" },
];
export const verdict = "A proof shows the code matches the standard for every input.";
export const shipped =
	"Rind then checks that the proven assembly is what it ships, byte for byte. The Rust compiler is trusted. Some assembly arrives already proven by other tools. [What the proofs rest on](/rigor#foundations)";

export interface Run {
	name: string;
	code: string;
	// What the CPU model logs when the secret `keep` is 0, and when it is 1.
	logs: [string[], string[]];
	result: string;
	matches: boolean;
}
// `copyTrace` in proofs/Rind/Rust/X86.lean, where `r` is `b` and `d` is `a`.
const copy = ["write stack", "read stack", "read b", "read a", "read a+16", "write a", "read b+16", "write a+16"];
export const runs: Run[] = [
	{
		name: "Leaks",
		code: "if keep == 0 { a = b }",
		logs: [["branch: yes", "read b", "write a", "read b+16", "write a+16"], ["branch: no"]],
		result: "The logs differ, so there is no proof.",
		matches: false,
	},
	{
		name: "Proven",
		code: "mask = -keep\na = b ^ (mask & (a ^ b))",
		logs: [copy, copy],
		result: "The same log, whatever the secret.",
		matches: true,
	},
];
export const runsSource = `The proven log is from Rind’s [\`ct_copy\`](${repoUrl}/blob/main/rind/src/low/generic/ct_copy.rs) and [its proof](${repoUrl}/blob/main/proofs/Rind/Rust/X86.lean) on x86-64.`;

export const constantTime = {
	title: "Constant time",
	lead: "The CPU model logs every branch taken and every address touched. Lean works that log out for every input at once, and proves the secret, here `keep`, never changes it.",
	more: "[How that’s proven, and what isn’t covered](/side-channels)",
};

export const memory = {
	title: "Memory safety",
	lead: "Each assembly routine lists the memory it may use. One access outside it, and there is no proof.",
	regions: [
		{ name: "a", access: "read and write" },
		{ name: "b", access: "read only" },
		{ name: "stack", access: "scratch space" },
	],
	outside: "anything else",
};

export const runsMarkdown = runs
	.map((r) => `- **${r.name}**: \`${r.code.replace("\n", "; ")}\`\n  - \`keep\` = 0 logs: ${r.logs[0].join(", ")}\n  - \`keep\` = 1 logs: ${r.logs[1].join(", ")}\n  - ${r.result}`)
	.join("\n");

export const markdown = (): string[] => [
	`## ${title}`,
	`| | Source | Becomes | In Lean |\n|---|---|---|---|\n${sources.map((s) => `| **${s.name}** | \`${s.code}\` | ${s.via} | ${s.lean} |`).join("\n")}`,
	`${verdict} ${shipped}`,
	`### ${constantTime.title}`,
	constantTime.lead,
	runsMarkdown,
	constantTime.more,
	`### ${memory.title}`,
	`${memory.lead} For \`ct_copy\`: ${memory.regions.map((r) => `${r.name} (${r.access})`).join(", ")}.`,
];
