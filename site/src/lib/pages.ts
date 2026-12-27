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
import { origin } from "./repo";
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

export const pages: Page[] = [home, benchmarks, verifiedPage, rigor, sideChannels, ...fromPages];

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
