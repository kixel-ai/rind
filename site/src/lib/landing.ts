// Quote the README for the theorem, install command and disclosures. The
// benchmarks and proof map use the same report as the README generator.
import type { Tokens } from "marked";
import { close, cpuName, fastest, libraryName, report, total } from "./benchmarks";
import { lex, section } from "./markdown";
import { read, repoUrl } from "./repo";

export const readme = lex(read("README.md"));

export function ref(name: string): string {
	const link = readme.links[name];
	if (!link) throw new Error(`the README defines no [${name}] link`);
	return link.href;
}

const intro = readme
	.filter((t): t is Tokens.HTML => t.type === "html")
	.map((t) => t.raw.match(/<strong>(.+?)<\/strong><br>\s*(.+?)\s*<\/p>/s))
	.find((m) => m !== null);
if (!intro) throw new Error("the README has no <strong> headline with a line under it");
export const headline = intro[1];
export const subline = intro[2];

const install = section(readme, "Install").find((t) => t.type === "code");
if (!install || install.type !== "code") throw new Error("the README has no install command");
export const command = install.text;
export const agent = section(readme, "With an agent");

export const proofTitle = "What does Lean prove?";
const proof = section(readme, proofTitle).filter((t) => t.type !== "space");
const [meaning, example, outcomes, assembly] = proof;
if (meaning?.type !== "paragraph" || example?.type !== "paragraph" || outcomes?.type !== "table" || assembly?.type !== "paragraph") {
	throw new Error("expected a proof explanation, example, outcomes table and assembly check in the README");
}
export const explanation = [meaning, assembly];
export const theorem = outcomes as Tokens.Table;
export const proofText = [meaning, example, outcomes, assembly];

export const candorTitle = "Before you depend on it";
const note = section(readme, candorTitle).find((t) => t.type === "paragraph");
if (!note) throw new Error("the README has no security disclosure");
export const candor = [note];

export const lead = "Rind is a cryptography library for Rust. It ranked first in";
export const result = `${fastest} of ${total} benchmarks`;
export const speed = `Across ${report.hosts.length} CPUs, Rind was fastest or within ${Math.round((report.slower - 1) * 100)}% of the fastest in ${close} of ${total} comparisons.`;
export const chartTitle = "X25519 key exchange";
export const chartNote = "Median time per operation. Lower is better.";

// Scale bars by the report's ratios, which share a denominator even if the
// displayed time switches units. Keep every competitor the host measured.
export const timings = report.hosts.flatMap((host) => {
	const row = host.times["x25519-ecdh"];
	if (!row) return [];
	const bars = row.flatMap((cell, i) => cell ? [{ name: libraryName(host.libraries[i]), time: cell[0], ratio: cell[2] }] : []);
	const max = Math.max(...bars.map((b) => b.ratio));
	return [{ cpu: cpuName(host.cpu), bars: bars.map((b) => ({ ...b, width: 100 * b.ratio / max })) }];
});
if (!timings.length) throw new Error("the benchmark report has no X25519 timings");

export const footer = [
	{ label: "GitHub", href: repoUrl },
	{ label: "crates.io", href: "https://crates.io/crates/rind" },
	{ label: "API docs", href: ref("docs") },
	{ label: "Launch post", href: ref("launch-post") },
	{ label: "MoQ", href: "https://moq.dev" },
];
export const builtBy = { label: "Kixel", href: "https://kixel.ai" };
