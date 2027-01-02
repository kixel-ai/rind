import type { Token, Tokens } from "marked";
import { blocks, definitions, lex, rebase, section, slugger } from "./markdown";
import type { Page } from "./pages";
import { read, repoUrl } from "./repo";

export const guidePath = "docs/migrating/guide.md";
export const survey = "Crates with their own crypto backend";
export const guideUrl = `${repoUrl}/blob/main/${guidePath}`;

const platformUrl = `${repoUrl}/blob/main/docs/platforms.md`;
const randomnessUrl = `${repoUrl}/blob/main/docs/randomness.md`;
const readmeRandomness = `${repoUrl}/blob/main/README.md#supplying-randomness`;
const withoutDefinitions = (tokens: Token[]) => tokens.filter((token) => token.type !== "def");
// The anchors of these blocks' headings. A page that quotes part of a document
// keeps the links to its own headings and sends the others to GitHub.
function anchors(tokens: Token[]): Set<string> {
	const slug = slugger();
	return new Set(tokens.flatMap((token) => token.type === "heading" ? [slug(token as Tokens.Heading)] : []));
}

function apiMapMarkdown(): string {
	const guide = lex(read(guidePath));
	const end = guide.findIndex((token) => token.type === "heading" && token.text === survey);
	if (end < 0) throw new Error(`${guidePath} has no "${survey}" heading`);
	const excerpt = withoutDefinitions(guide.slice(0, end));
	const kept = anchors(excerpt);
	const markdown = [definitions(excerpt, guide), blocks(excerpt)].filter(Boolean).join("\n\n");
	return rebase(markdown, (href) => {
		if (href.startsWith("#")) return kept.has(href.slice(1)) ? href : `${guideUrl}${href}`;
		const target = new URL(href, guideUrl).href;
		if (target === `${platformUrl}#webassembly`) return "/platforms#webassembly";
		if (target === readmeRandomness) return "/platforms#supplying-randomness";
		return target;
	}) + "\n";
}

export const apiMap: Page = {
	path: "/from/api-map",
	title: "Map ring and aws-lc-rs APIs to rind",
	answers: "Which rind APIs replace ring and aws-lc-rs APIs when you migrate code.",
	markdown: apiMapMarkdown,
};

function platformsMarkdown(): string {
	const randomness = lex(read("docs/randomness.md"));
	const randomnessHeading = "Supplying randomness";
	const randomnessBody = withoutDefinitions(section(randomness, randomnessHeading));
	const randomnessText = [definitions(randomnessBody, randomness), blocks(randomnessBody)].filter(Boolean).join("\n\n");
	const platformDoc = lex(read("docs/platforms.md"));
	const topics = ["WebAssembly", "Bare-metal and `no_std` targets", "Debug builds"];
	const platformSections = topics.map((topic) => ({ topic, body: withoutDefinitions(section(platformDoc, topic)) }));
	const platformText = [
		definitions(platformSections.flatMap(({ body }) => body), platformDoc),
		...platformSections.map(({ topic, body }) => `## ${topic}\n\n${blocks(body)}`),
	].filter(Boolean).join("\n\n");

	const randomnessSection = `## ${randomnessHeading}\n\n${randomnessText}`;
	const kept = anchors(lex(`${randomnessSection}\n\n${platformText}`));

	return [
		"# Platforms and setup",
		`See the [full platform guide](${platformUrl}) for tested targets and CPU requirements. This page describes \`main\`, whose version and features the newest release may lack; [docs.rs](https://docs.rs/rind/) describes that release.`,
		rebase(randomnessSection, (href) => href.startsWith("#") && kept.has(href.slice(1)) ? href : new URL(href, randomnessUrl).href),
		rebase(platformText, (href) => {
			if (href.startsWith("#") && kept.has(href.slice(1))) return href;
			const target = new URL(href, platformUrl).href;
			return target === randomnessUrl ? "#supplying-randomness" : target;
		}),
	].filter(Boolean).join("\n\n") + "\n";
}

export const platforms: Page = {
	path: "/platforms",
	title: "Platforms and setup",
	answers: "How to supply randomness and configure WebAssembly, no_std, and debug builds.",
	markdown: platformsMarkdown,
};
