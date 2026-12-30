import { execFileSync } from "node:child_process";
import { link } from "./markdown";
import type { Page } from "./pages";
import { repoUrl, root } from "./repo";

// The same inventory that admin/ledger check builds offline. Each topic gets
// an HTML page and a Markdown twin, including new topics the ledger adds.
const topics: Record<string, string> = JSON.parse(
	execFileSync("python3", ["admin/ledger", "render", "--site"], {
		cwd: root,
		encoding: "utf8",
		maxBuffer: Number.POSITIVE_INFINITY,
	}),
);

const axiomTitle = "Axioms and hand models for ";
const entries: Page[] = Object.entries(topics).map(([name, text]) => {
	const title = text.match(/^# (.+)$/m)?.[1];
	if (!title || !name.endsWith(".md")) throw new Error(`Invalid ledger page ${name}`);
	return {
		path: `/rigor/${name.slice(0, -3)}`,
		title,
		answers: `${title} in Rind’s trusted computing base and axiom ledger.`,
		markdown: () => `${text}\n[TCB & Axiom Ledger](/rigor/ledger)\n`,
	};
});

function topicsList(axioms: boolean): string {
	return entries
		.filter((page) => page.title.startsWith(axiomTitle) === axioms)
		.map(({ title, path }) => `- ${link(axioms ? title.slice(axiomTitle.length) : title, path)}`)
		.join("\n");
}

const ledger: Page = {
	path: "/rigor/ledger",
	title: "TCB & Axiom Ledger",
	answers: "What Rind’s proofs trust, where each axiom comes from, what checks it, and which foundations the maintainer has signed.",
	markdown: () => [
		"# TCB & Axiom Ledger",
		"Every proof relies on a trusted computing base (TCB). The ledger groups Lean axioms by their source, lists hand models of Rust code and records the checks on each foundation.",
		"## Axioms and hand models",
		topicsList(true),
		"## Foundations and reviews",
		topicsList(false),
		`[Checks and their limits](${repoUrl}/blob/main/proofs/docs/ledger.md) · [What a ✓ means](/rigor)`,
		"",
	].join("\n\n"),
};

export interface ReviewItem {
	key: string;
	module: string;
	declaration: string;
	short: string;
	category: string;
	category_what: string;
	tier: "axioms" | "specs" | "contracts" | "shims";
	axiom: boolean;
	reviewer: string;
	date: string;
	sha256: string;
	justification: string;
	upstream: string;
	covered: string[];
	targets: string[];
	algorithms: string[];
	lines: number;
	source: string;
	source_lines: number;
}

export interface ReviewTier {
	id: "axioms" | "specs" | "contracts" | "shims";
	label: string;
	description: string;
	items: ReviewItem[];
}

export interface ReviewGroup {
	name: string;
	slug: string;
	total: number;
	counts: Partial<Record<ReviewTier["id"], number>>;
	audits: { label: string; href: string }[];
	tiers: ReviewTier[];
}

export interface ReviewsData {
	total: number;
	axioms: number;
	algorithms: number;
	exempt_stand_ins: number;
	exempt_aliases: number;
	awaiting: string[];
	groups: ReviewGroup[];
}

export const reviewsData: ReviewsData = JSON.parse(
	execFileSync("python3", ["admin/ledger", "render", "--reviews"], {
		cwd: root,
		encoding: "utf8",
		maxBuffer: Number.POSITIVE_INFINITY,
	}),
);

export const ledgerPages = [ledger, ...entries];
export const reviewsPage = entries.find((p) => p.path === "/rigor/reviews")!;
