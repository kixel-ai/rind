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
const [scope, model, trust, marks, properties, links, ...rest] = proofBlocks;
if (
	scope?.type !== "paragraph" ||
	trust?.type !== "paragraph" ||
	model?.type !== "paragraph" ||
	marks?.type !== "paragraph" ||
	properties?.type !== "list" ||
	links?.type !== "paragraph" ||
	!links.text.startsWith("[Browse proofs by operation and CPU]") ||
	rest.length
) {
	throw new Error("expected the proof overview, model, trust, what a ✓ covers, list of properties, and links in the README");
}
export const explanation = [scope, model, trust, marks];
export const guarantees = [properties];
export const proofText = [...explanation, properties];

// The homepage says up front how Rind was made and where it is checked.
export const disclosure = "**LLM Generated**. See [rigor](/rigor).";

// The Markdown homepage includes the worked comparison. The detailed tables
// for all processors have their own page at /benchmarks.md.
const benchmarks = section(readme, "Benchmarks");
const end = benchmarks.findIndex((t) => t.type === "html" && t.raw.startsWith("<!-- end comparison"));
if (end < 0) throw new Error("the README's generated comparison has no end marker");
export const comparison = benchmarks.slice(0, end).filter((t) => t.type === "table" || t.type === "paragraph");

// The README's benchmark notes between the generated comparison and the report links.
const after = benchmarks.slice(end + 1).filter((t) => t.type !== "space");
const report = after.findIndex((t) => t.type === "paragraph" && t.text.startsWith("**[Full benchmark matrix]"));
export const why = after.slice(0, report);
if (report < 1 || why.some((t) => t.type !== "paragraph" && t.type !== "list")) {
	throw new Error("expected benchmark notes and report links after the README's generated comparison");
}

// The measured speedup and benchmark notes appear above both comparisons.
const result = comparison[0];
if (result?.type !== "paragraph" || !result.text.startsWith("Across TLS 1.3 primitives")) {
	throw new Error("expected the benchmark headline first in the README's comparison");
}
export const performance = [result, ...why];

// The hero's speedup over aws-lc-rs, from the benchmark headline above.
const speedup = result.text.match(/(\d+\.\d+×) faster than aws-lc-rs/);
if (!speedup) throw new Error("the README's benchmark headline names no speedup over aws-lc-rs");
export const awsLcSpeedup = speedup[1];

export const footer = [
	{ label: "GitHub", href: repoUrl },
	{ label: "crates.io", href: "https://crates.io/crates/rind" },
	{ label: "API docs", href: ref("docs") },
	{ label: "Launch post", href: ref("launch-post") },
	{ label: "MoQ", href: "https://moq.dev" },
];
export const builtBy = { label: "Kixel", href: "https://kixel.ai" };
