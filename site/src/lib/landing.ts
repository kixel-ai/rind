// Quote the README for the proofs, benchmarks and adapters. The
// benchmarks and proof map use the same report as the README generator.
import type { Tokens } from "marked";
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

export const agent = section(readme, "With an agent");
export const useTitle = "Use Rind";
export const adapters = ["ring", "aws-lc-rs", "rustls", "rcgen"].map((name) => {
	const steps = section(readme, name);
	const cargo = steps.find((t) => t.type === "code" && t.lang === "toml");
	const note = steps.find((t) => t.type === "paragraph");
	if (!cargo || cargo.type !== "code" || !note) throw new Error(`missing Cargo.toml or instructions for ${name}`);
	const code = steps.find((t) => t.type === "code" && t.lang === "rust,ignore");
	return { name, cargo: cargo.text, note, code: code?.type === "code" ? code.text : undefined };
});

export const proofTitle = "What does Lean prove?";
const proofBlocks = section(readme, proofTitle).filter((t) => t.type !== "space");
const [scope, model, properties, ...proofTail] = proofBlocks;
const links = proofTail.at(-1);
const caveatBlocks = proofTail.slice(0, -1);
if (
	scope?.type !== "paragraph" ||
	model?.type !== "paragraph" ||
	properties?.type !== "list" ||
	links?.type !== "paragraph" ||
	!links.text.startsWith("[Browse proofs by operation and CPU]") ||
	!caveatBlocks.length ||
	caveatBlocks.some((t) => t.type !== "paragraph")
) {
	throw new Error("expected the proof overview, scope, list of properties, caveats, and links in the README");
}
export const explanation = [scope, model];
export const guarantees = [properties];
export const caveat = caveatBlocks;
export const proofText = [scope, model, properties, ...caveatBlocks];

// The homepage says up front how Rind was made and where it is checked.
export const disclosure = "**LLM Generated**. See [coverage](/verified), [foundations](/foundations), and [rigor](/rigor).";

// The Markdown homepage includes the worked comparison. The detailed tables
// for all processors have their own page at /benchmarks.md.
const benchmarks = section(readme, "Benchmarks");
export const comparison = benchmarks
	.slice(0, benchmarks.findIndex((t) => t.type === "html" && t.raw.startsWith("<!-- end comparison")))
	.filter((t) => t.type === "table" || t.type === "paragraph");

// The same measured speedups, and why Rind is faster, appear above both comparisons.
export const performance = comparison.slice(0, 2);
if (performance.length !== 2 || performance.some((t) => t.type !== "paragraph")) {
	throw new Error("expected the benchmark headline and performance explanation in the README");
}

export const footer = [
	{ label: "GitHub", href: repoUrl },
	{ label: "crates.io", href: "https://crates.io/crates/rind" },
	{ label: "API docs", href: ref("docs") },
	{ label: "Launch post", href: ref("launch-post") },
	{ label: "MoQ", href: "https://moq.dev" },
];
export const builtBy = { label: "Kixel", href: "https://kixel.ai" };
