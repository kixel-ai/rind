// The page on side channels: how a constant-time proof works, and which leaks
// Rind proves absent, tests for, or leaves alone.
import { runsMarkdown, runsSource } from "./how";
import type { Page } from "./pages";
import { repoUrl } from "./repo";

const blob = `${repoUrl}/blob/main`;

export const title = "Side channels";
export const intro = [
	"**Correct code can still leak its key.**",
	"If a secret decides which way a branch goes or which address is read, someone who times the code, or shares its CPU cache, can work the secret out. Code that avoids this is called constant time.",
];

export const howTitle = "How do you prove nothing leaks?";
export interface Step {
	name: string;
	text: string;
	// Left and right halves of each line the step shows.
	rows: [string, string][];
}
export const steps: Step[] = [
	{
		name: "Log what an attacker could see",
		text: "Rind’s CPU model records every address touched and every branch taken. It doesn’t record values, because timing doesn’t show them.",
		rows: [
			["movdqu (%rdx), %xmm0", "read b"],
			["jne .loop", "branch: yes"],
			["pand %xmm1, %xmm0", "nothing"],
		],
	},
	{
		name: "Work the log out as a formula",
		text: "Nothing runs. Lean steps through the code with every input left as a variable, like algebra.",
		rows: [
			["secret", "keep"],
			["public", "a, b, stack"],
			["log", "[stack, stack, b, a, a+16, …]"],
		],
	},
	{
		name: "Prove the secret never changes it",
		text: "Take any two starting states with the same public inputs. Their logs must be equal, whatever the secrets are.",
		rows: [
			["if", "public₁ = public₂"],
			["then", "log₁ = log₂"],
		],
	},
];
export const example = "The same copy, written two ways";
export const priorArt =
	"The idea isn’t new: [Vale](https://github.com/project-everest/vale) and [s2n-bignum](https://github.com/awslabs/s2n-bignum) also prove that their assembly doesn’t leak, and Rind relies on s2n-bignum’s proof for many of the routines it takes from there.";

export const coverageTitle = "What is covered?";
export type Cover = "Proven and tested" | "Scanned, not proven" | "Wiped and tested" | "Not covered";
export const coverage: { leak: string; cover: Cover; text: string }[] = [
	{
		leak: "Branches and memory addresses",
		cover: "Proven and tested",
		text: `Proofs cover much of the assembly. Tests cover the compiled Rust and the rest, on Linux only. Windows, Apple and Android builds share the assembly but not those tests, and wasm has neither. [What covers each algorithm, gaps included](${blob}/TESTING.md#primitives)`,
	},
	{
		leak: "Instructions with varying speed",
		cover: "Scanned, not proven",
		text: `Division can be slower for some numbers, so Rind scans its Linux release builds for it and anything like it. Other instructions, such as multiplication, are only as steady as the CPU makes them. Rind turns on the settings it can, but recent Intel chips also need one that Linux leaves off. [CPU timing guarantees](${blob}/docs/platforms.md)`,
	},
	{
		leak: "Keys left in memory",
		cover: "Wiped and tested",
		text: `Dropping a key wipes every byte of it. Copies left on the stack, messages and unfinished hashes are not wiped. [What Rind wipes](${repoUrl}#wiping-keys)`,
	},
	{
		leak: "Speculative execution, such as Spectre",
		cover: "Not covered",
		text: "Constant-time code helps, but Rind proves nothing about code the CPU runs by guessing.",
	},
	{
		leak: "Power, radio and physical access",
		cover: "Not covered",
		text: "Rind assumes the attacker can’t touch or measure the machine.",
	},
];

export const limitsTitle = "What should you know?";
export const limits = [
	"**A ✓ doesn’t mean constant time.** The [coverage page](/verified) marks operations proven to give the right result. It doesn’t track timing.",
	"**Compiled Rust is mostly tested, not proven.** A compiler can turn careful Rust into a branch. Only two small functions have a proof about their compiled code, including the copy above.",
	"**The rules for what leaks are unaudited** in the proofs Rind wrote itself. A mistake there could hide a leak, which is why the [tests](/rigor#defense-in-depth) stay.",
	`**Argon2id reads secret-dependent addresses**, because [its standard](https://www.rfc-editor.org/rfc/rfc9106) requires it. It is the [one exception](${blob}/SECURITY.md).`,
];
export const sources = `[Threat model](${blob}/docs/audit/overview.md) · [Report a leak](${blob}/SECURITY.md)`;

export const sideChannels: Page = {
	path: "/side-channels",
	title,
	answers: "How Rind proves that code doesn’t leak secrets through timing, with a worked example, and which side channels are proven absent, tested for, or not covered.",
	markdown: () =>
		[
			`# ${title}`,
			...intro,
			`## ${howTitle}`,
			...steps.map((s, i) => `${i + 1}. **${s.name}.** ${s.text}\n${s.rows.map(([l, r]) => `   - \`${l}\`: \`${r}\``).join("\n")}`),
			`### ${example}`,
			runsMarkdown,
			runsSource,
			priorArt,
			`## ${coverageTitle}`,
			`| Leak | Covered | How |\n|---|---|---|\n${coverage.map((c) => `| ${c.leak} | ${c.cover} | ${c.text} |`).join("\n")}`,
			`## ${limitsTitle}`,
			limits.map((l) => `- ${l}`).join("\n"),
			sources,
		].join("\n\n") + "\n",
};
