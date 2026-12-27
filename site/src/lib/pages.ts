// Every page the site has. Each gets a Markdown twin at its path with `.md`, a
// line in llms.txt, and a sitemap entry; scripts/check.ts fails a built page
// that is missing from here.
import { rigor } from "./rigor";
import { fromPages } from "./from";
import { benchmarks } from "./benchmarks";
import * as how from "./how";
import * as landing from "./landing";
import { blocks, definitions, link, rebase } from "./markdown";
import { warning } from "./replay";
import { origin, read, repoUrl } from "./repo";
import { constantTimeMarkdown, sideChannels } from "./side-channels";
import * as verified from "./verified";

export { origin } from "./repo";

export interface Page {
	// The page's path, without a trailing slash.
	path: string;
	title: string;
	// What the page answers, for llms.txt and the page's description.
	answers: string;
	// The page's content as Markdown, saying what its HTML says.
	markdown: () => string;
}

// The LLM-generated proof project a text names, if any. Rind owns the code it
// vendors from them, so no page credits one (AGENTS.md). admin/audit's
// LLM_PROJECT holds the README to the same names.
export const llmProject = (text: string) => text.match(/verified-garbage|\bBAIF\b|Beneficial[- ]AI/i)?.[0];

// The Markdown twin's path: `/` has no name of its own, so it is `/index.md`.
export const twinPath = (page: Page) => (page.path === "/" ? "/index.md" : `${page.path}.md`);

export const home: Page = {
	path: "/",
	title: "rind",
	answers: `${landing.headline} ${landing.subline}`,
	markdown: () => {
		const quoted = [...landing.proofText, ...landing.adapters.map((a) => a.note)];
		return [
			definitions(quoted, landing.readme),
			"# rind",
			`**${landing.headline}**\n${landing.subline}`,
			landing.disclosure,
			`## ${landing.proofTitle}`,
			blocks(landing.proofText),
			`Progress across ${verified.progress.hosts} benchmark CPUs ([coverage](/verified)):\n\n${verified.progress.rows.map((row) => `- **${row.count}/${verified.progress.total} (${row.percentage})** ${row.glyph ? `${row.glyph} ` : ""}${row.label}: ${row.note}`).join("\n")}`,
			...(warning(verified.replay) ? [warning(verified.replay) as string] : []),
			"[Coverage](/verified) · [Rigor](/rigor)",
			...how.markdown(),
			"## Benchmarks",
			blocks([...landing.comparison, ...landing.why]),
			`[All benchmarks](/benchmarks) · ${link("Methodology", landing.ref("method"))} · ${link("Implementations by CPU", landing.ref("algorithms"))}`,
			...constantTimeMarkdown(),
			`## ${landing.useTitle}`,
			"Update the `[dependencies]` section of your `Cargo.toml`.",
			...landing.adapters.flatMap(({ name, cargo, note, code }) => [
				`### ${name}`,
				blocks([note]),
				`\`\`\`toml\n${cargo}\n\`\`\``,
				...(code ? [`\`\`\`rust\n${code}\n\`\`\``] : []),
				link(`${name} migration guide`, `/from/${name}`),
			]),
			`[All migration guides](/from) · ${link("Rust API", landing.ref("docs"))}`,
			"## Links",
			landing.footer.map((l) => `- ${link(l.label, l.href)}`).join("\n"),
			`Built by ${link(landing.builtBy.label, landing.builtBy.href)}.\n`,
		].join("\n\n");
	},
};

export const verifiedPage: Page = {
	path: "/verified",
	title: verified.title,
	answers: "Which of Rind’s operations run code a published formal proof covers, on which CPU, with a link to each proof, what checks each one’s constant time, and when the proofs last passed their scheduled recheck.",
	markdown: verified.markdown,
};

// Render the same audit in Astro and in the standalone Markdown twin.
export function auditMarkdown(a: verified.Audit, checked = verified.replay): string {
	const stale = warning(checked);
	const lines = `${a.reviewed_loc} lines of human-reviewed Lean`;
	const lean = (text: string) => {
		const fence = "`".repeat(Math.max(3, ...Array.from(text.matchAll(/`+/g), (m) => m[0].length + 1)));
		return `${fence}lean\n${text}\n${fence}`;
	};
	return [
		`# ${a.title}`,
		a.awaiting ? `**Awaiting the maintainer’s signature.** ${lines} recorded so far. Unsigned foundations remain in this proof.` : `**${lines}** in the signed foundations.`,
		...(stale ? [stale] : []),
		a.claim,
		`The [proof inventory](${repoUrl}/blob/main/benchmarks/verified.toml) describes ${a.scope}.`,
		"## Replay",
		a.replay ? `The last full replay [passed on ${a.replay.date}](${a.replay.url}) at \`${a.replay.commit}\`.` : "This build has no record of a passing full replay.",
		a.hol_light === "not used" ? "This proof uses no HOL Light axioms." :
			`[HOL Light replay records](${repoUrl}/blob/main/benchmarks/hol-replays.json) match the checked-out proofs and axioms. The full replay includes HOL Light.`,
		"## Target theorem statements",
		...(a.slug === "x25519-aarch64" ? [
			"On aarch64, the option \`o\` records a CPU check. Whatever its value, [the target definitions](" + repoUrl + "/blob/main/proofs/Rind/Aarch64/S2nCurve25519.lean) use RFC 7748 X25519 and the base point 9.",
		] : []),
		...a.theorems.flatMap((t) => [
			`### \`${t.name}\``,
			`[Target axiom check](${t.link}) · [${t.template ? "Shared template" : "Source"}](${t.source}) ${t.template ? "copied to" : "in"} \`${t.module}\``,
			lean(t.statement),
		]),
		"## Human-reviewed foundations",
		...(a.foundations.length ? a.foundations.flatMap((f) => [
			`### \`${f.module}:${f.declaration}\``,
			`${f.category} · ${f.lines} LOC including dependencies · reviewed by **${f.reviewer}** on ${f.date}`,
			`SHA-256 \`${f.sha256}\``,
			f.justification,
			...(f.upstream ? [`Upstream pin · ${f.upstream}`] : []),
			lean(f.source),
		]) : ["No signed declarations are recorded for this proof."]),
		"## Upstream foundations",
		a.upstream.map((f) => `- [${f.name}](${f.link}) · ${f.owner} · \`${f.revision}\` pinned in \`${f.pin}\``).join("\n"),
		"[All verified operations](/verified) · [What Rind assumes](/rigor#foundations)",
		"",
	].join("\n\n");
}

export const auditPages: Page[] = verified.audits.map((audit) => ({
	path: `/verified/${audit.slug}`,
	title: `Proof audit · ${audit.title}`,
	answers: audit.claim,
	markdown: () => auditMarkdown(audit),
}));

export const cookbook: Page = {
	path: "/cookbook",
	title: "Rind cookbook",
	answers: "Rust recipes for authenticated encryption, key agreement, signatures, and password hashing.",
	markdown: () => rebase(read("docs/cookbook.md"), (href) =>
		href.startsWith("#") ? href : new URL(href, `${repoUrl}/blob/main/docs/cookbook.md`).href,
	),
};

export const pages: Page[] = [home, benchmarks, verifiedPage, ...auditPages, rigor, sideChannels, ...fromPages, cookbook];

// A page's Markdown twin: its Markdown with each link to another of the site's
// pages pointing at that page's twin, so a reader that follows links stays in Markdown.
export function twin(page: Page): string {
	const twins = new Map(pages.map((p) => [p.path, twinPath(p)]));
	return rebase(page.markdown(), (href) => {
		// The README links the site's pages by their full URL.
		const local = href.startsWith(`${origin}/`) ? href.slice(origin.length) : href;
		const [, path = "", rest = ""] = local.match(/^(\/[^#?]*)(.*)$/) ?? [];
		const to = twins.get(path);
		return to === undefined ? href : to + rest;
	});
}
