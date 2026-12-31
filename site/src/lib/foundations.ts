// Grouped foundations behind ✓ proofs and the proof-tree inventory of
// unaudited axioms and other ? blockers. `admin/bench-report render --site`
// produces the catalog so HTML and Markdown share one source of truth.
import {
	type AuditFoundation,
	type CatalogFoundation,
	type FoundationCategory,
	type FoundationSource,
	type LedgerAxiomSection,
	report,
} from "./benchmarks";
import { link } from "./markdown";
import type { Page } from "./pages";
import { repoUrl } from "./repo";

export const catalog = report.foundation_catalog;
export const categories = catalog.categories;

export interface FoundationGroup<T extends AuditFoundation = AuditFoundation> {
	category: FoundationCategory;
	slug: string;
	items: T[];
	signed: number;
	awaiting: number;
	loc: number;
}

// GitHub-compatible heading slug for plain ASCII titles.
export const headingSlug = (title: string) =>
	title
		.toLowerCase()
		.replace(/[^a-z0-9 -]/g, "")
		.replaceAll(" ", "-");

// Fenced Lean block that stays valid even when a Lean comment holds backticks.
export function leanFence(text: string): string {
	const fence = "`".repeat(Math.max(3, ...Array.from(text.matchAll(/`+/g), (m) => m[0].length + 1)));
	return `${fence}lean\n${text}\n${fence}`;
}

export function distinctLoc(items: readonly { source: string; own_lines: number }[]): number {
	const seen = new Map<string, number>();
	for (const item of items) seen.set(item.source, item.own_lines);
	let total = 0;
	for (const lines of seen.values()) total += lines;
	return total;
}

export function groupFoundations<T extends AuditFoundation>(
	items: readonly T[],
	cats: readonly FoundationCategory[] = categories,
): FoundationGroup<T>[] {
	const byCategory = new Map<string, T[]>();
	for (const item of items) {
		const list = byCategory.get(item.category) ?? [];
		list.push(item);
		byCategory.set(item.category, list);
	}
	const out: FoundationGroup<T>[] = [];
	const known = new Set<string>();
	for (const category of cats) {
		known.add(category.id);
		const list = byCategory.get(category.id);
		if (!list?.length) continue;
		const signed = list.filter((f) => f.signed).length;
		out.push({
			category,
			slug: headingSlug(category.title),
			items: list,
			signed,
			awaiting: list.length - signed,
			loc: distinctLoc(list),
		});
	}
	for (const [id, list] of byCategory) {
		if (known.has(id) || !list.length) continue;
		const signed = list.filter((f) => f.signed).length;
		out.push({
			category: { id, title: id, axiom: list.some((f) => f.axiom), max_lines: 0, description: "" },
			slug: headingSlug(id),
			items: list,
			signed,
			awaiting: list.length - signed,
			loc: distinctLoc(list),
		});
	}
	return out;
}

export function foundationHeading(f: AuditFoundation): string {
	return f.targets.length ? `\`${f.name}\` (${f.targets.join(", ")})` : `\`${f.name}\``;
}

export function formatSourceMd(s: FoundationSource): string {
	if (!s.href) return s.label;
	return s.kind === "rust" ? link(`\`${s.label}\``, s.href) : link(s.label, s.href);
}

const escapeCell = (c: string) => c.replaceAll("|", "\\|");
const table = (head: string[], rows: string[][]) => [
	`| ${head.map(escapeCell).join(" | ")} |`,
	`|${"---|".repeat(head.length)}`,
	...rows.map((r) => `| ${r.map(escapeCell).join(" | ")} |`),
].join("\n");

export function foundationGroupsMarkdown(
	groups: readonly FoundationGroup[],
	catDepth: 3 | 4 = 3,
	showAudits = false,
): string[] {
	const catPrefix = "#".repeat(catDepth);
	const itemPrefix = "#".repeat(catDepth + 1);
	const out: string[] = [];
	for (const group of groups) {
		const { category, items, signed, awaiting, loc } = group;
		const statusBits = [
			...(signed ? [`${signed} signed`] : []),
			...(awaiting ? [`${awaiting} awaiting signature`] : []),
		].join(", ");
		out.push(
			`${catPrefix} ${category.title}`,
			`${category.axiom ? "Axiom" : "Definition"} · ${items.length} ${items.length === 1 ? "declaration" : "declarations"} (${statusBits}) · ${loc} LOC.${category.description ? ` ${category.description[0].toUpperCase()}${category.description.slice(1)}.` : ""}`,
		);
		for (const f of items) {
			const status = f.signed
				? `Signed by **${f.reviewer}** on ${f.date}`
				: "**Awaiting maintainer signature**";
			const meta = [
				`${status} · \`${f.category}\` · ${f.own_lines} LOC (${f.lines} with dependencies)`,
				`SHA-256 \`${f.sha256}\``,
			];
			const audits = showAudits ? (f as CatalogFoundation).audits : undefined;
			if (audits?.length) {
				meta.push(`Used by: ${audits.map((a) => link(a.title, `/verified/${a.slug}`)).join(", ")}`);
			}
			if (f.justification) meta.push(f.justification);
			if (f.upstream) meta.push(`Upstream pin: ${f.upstream}`);
			if (f.sources.length) meta.push(`Compare with: ${f.sources.map(formatSourceMd).join(" · ")}`);
			out.push(`${itemPrefix} ${foundationHeading(f)}`, ...meta, leanFence(f.source));
		}
	}
	return out;
}

export const axiomSectionTitles: Record<LedgerAxiomSection["id"], string> = {
	unaudited: "Unaudited axioms",
	mixed: "Mixed HOL Light axioms",
	audited: "Quoted upstream axiom inventory",
};

export const axiomSectionSlugs: Record<LedgerAxiomSection["id"], string> = {
	unaudited: headingSlug(axiomSectionTitles.unaudited),
	mixed: headingSlug(axiomSectionTitles.mixed),
	audited: headingSlug(axiomSectionTitles.audited),
};

export const checkmarkGroups = groupFoundations<CatalogFoundation>(catalog.checkmark_foundations);
export const checkmarkStats = (() => {
	const total = catalog.checkmark_foundations.length;
	const signed = catalog.checkmark_foundations.filter((f) => f.signed).length;
	const axioms = catalog.checkmark_foundations.filter((f) => f.axiom).length;
	return {
		total,
		signed,
		awaiting: total - signed,
		axioms,
		loc: catalog.checkmark_loc,
		signedLoc: catalog.signed_loc,
	};
})();

export const axiomTotals = {
	all: catalog.axiom_sections.reduce((n, s) => n + s.axioms, 0),
	files: catalog.axiom_sections.reduce((n, s) => n + s.files, 0),
	unaudited: catalog.axiom_sections.find((s) => s.id === "unaudited")?.axioms ?? 0,
	unauditedFiles: catalog.axiom_sections.find((s) => s.id === "unaudited")?.files ?? 0,
};

export const title = "Foundations";
export const intro = [
	"Every declaration of Rind’s own that today’s **✓** proofs rest on, plus the grouped inventory of unaudited axioms and models keeping **?** proofs short of **✓**.",
	"A **✓** proof rests only on [audited upstream projects](/rigor#foundations) and on Rind’s own axioms, specifications, contracts, and dispatch shims below. Each declaration is pinned by a SHA-256 over itself and everything under it, so any edit voids its review. Declarations from proofs predating the signing rule are shown here as **awaiting signature** until reviewed.",
];

export const foundationsPage: Page = {
	path: "/foundations",
	title,
	answers: "Every Rind-authored axiom, specification, contract, and dispatch shim behind ✓ proofs, grouped by category, plus every unaudited axiom, ungrounded specification, and computing hand model blocking ? proofs.",
	markdown: () => {
		const out: string[] = [
			`# ${title}`,
			...intro,
			"[Coverage](/verified) · [Rigor & upstream foundations](/rigor#foundations)",
			"## Foundations behind proven operations",
		];
		if (checkmarkGroups.length === 0) {
			out.push("No declarations recorded for current ✓ proofs.");
		} else {
			out.push(
				`${checkmarkStats.total} distinct declarations across ${report.audits.length} published ✓ audits (${checkmarkStats.axioms} axioms, ${checkmarkStats.signed} signed, ${checkmarkStats.awaiting} awaiting signature, ${checkmarkStats.loc} lines of Lean). Grouped by category with axioms first.`,
				table(
					["Category", "Kind", "Signed", "Awaiting", "Total", "LOC"],
					checkmarkGroups.map((g) => [
						link(g.category.title, `#${g.slug}`),
						g.category.axiom ? "Axiom" : "Definition",
						String(g.signed),
						String(g.awaiting),
						String(g.items.length),
						String(g.loc),
					]),
				),
				...foundationGroupsMarkdown(checkmarkGroups, 3, true),
			);
		}
		out.push(
			"## Proof-tree axioms",
			`${axiomTotals.all} Lean axioms across ${axiomTotals.files} files under \`proofs/Rind/\`, grouped from the [TCB & Axiom Ledger](${repoUrl}/blob/main/proofs/docs/ledger.md).`,
			table(
				["Section", "Axioms", "Files"],
				catalog.axiom_sections.map((s) => [
					link(axiomSectionTitles[s.id], `#${axiomSectionSlugs[s.id]}`),
					String(s.axioms),
					String(s.files),
				]),
			),
		);
		for (const sec of catalog.axiom_sections) {
			out.push(`### ${axiomSectionTitles[sec.id]}`, `${sec.axioms} axioms across ${sec.files} files. ${sec.lead}`);
			for (const group of sec.groups) {
				out.push(
					`#### ${group.title}`,
					`${group.axioms} ${group.axioms === 1 ? "axiom" : "axioms"} across ${group.files} ${group.files === 1 ? "file" : "files"} · ${group.summary}`,
					group.items
						.map((item) => {
							const decls = item.declarations?.length && item.declarations.length <= 3
								? ` (${item.declarations.map((d) => `\`${d}\``).join(", ")})`
								: "";
							return `- ${link(`\`${item.file}\``, item.href)} — ${item.axioms} ${item.axioms === 1 ? "axiom" : "axioms"}${decls}`;
						})
						.join("\n"),
				);
			}
		}
		out.push(
			"## Other unaudited blockers",
			"Rind-authored specifications and hand models that keep any proof reaching them at **?** regardless of signatures.",
			"### Specifications awaiting external grounding",
			`${catalog.unaudited_specs.length} modules with Rind-authored specifications awaiting proof of equivalence to an audited upstream specification.`,
			table(
				["Module", "Standard", "Definitions"],
				catalog.unaudited_specs.map((s) => [
					link(`\`${s.module}\``, s.href),
					s.standard,
					s.definitions === null ? "all definitions" : s.definitions.map((d) => `\`${d}\``).join(", "),
				]),
			),
			"### Computing hand models",
			`${catalog.computing_models.length} hand-modelled Rust or SIMD files and declarations that compute on data and block **✓** until translated by Aeneas or replaced by proven routines.`,
			catalog.computing_models
				.map((m) => `- ${link(`\`${m.label}\``, m.href)} (${m.kind}): ${m.summary}`)
				.join("\n"),
			`[Coverage](/verified) · [Rigor](/rigor#foundations) · [TCB & Axiom Ledger](${repoUrl}/blob/main/proofs/docs/ledger.md)`,
		);
		return `${out.join("\n\n")}\n`;
	},
};
