// How the proofs work, drawn on the homepage by components/How.astro and
// written out in its Markdown twin.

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

export const markdown = (): string[] => [
	`## ${title}`,
	`| | Source | Becomes | In Lean |\n|---|---|---|---|\n${sources.map((s) => `| **${s.name}** | \`${s.code}\` | ${s.via} | ${s.lean} |`).join("\n")}`,
	`${verdict} ${shipped}`,
	`### ${memory.title}`,
	`${memory.lead} For \`ct_copy\`: ${memory.regions.map((r) => `${r.name} (${r.access})`).join(", ")}.`,
];
