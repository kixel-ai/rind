// The ledger of what the proofs trust, and what the maintainer signed of it, as
// `admin/ledger render --site` reads them from the Lean files. Rendered here
// rather than committed, where any two proofs that change it would conflict.
import { execFileSync } from "node:child_process";
import { link } from "./markdown";
import type { Page } from "./pages";
import { repoUrl, root } from "./repo";

const rendered = JSON.parse(
	execFileSync("python3", ["admin/ledger", "render", "--site"], {
		cwd: root,
		encoding: "utf8",
		maxBuffer: Number.POSITIVE_INFINITY,
	}),
) as Record<string, string>;
const { "reviews.md": signed, ...trusted } = rendered;
if (!signed || Object.keys(trusted).length === 0) throw new Error("admin/ledger renders no reviews, or nothing else");

// Every part is a document of its own, so its headings go one deeper here.
const nested = (markdown: string) => markdown.trim().replace(/^(?=#+ )/gm, "#");

const title = "What the proofs trust";
export const ledger: Page = {
	path: "/rigor/ledger",
	title,
	answers: "Every axiom, hand model, ungrounded specification and compiled-code override that Rind’s Lean proofs trust, and how far each is checked.",
	markdown: () =>
		`${[
			`# ${title}`,
			`${link("The TCB & Axiom Ledger", `${repoUrl}/blob/main/proofs/docs/ledger.md`)} explains what checks each kind of item, and ${link("Signed foundations", "/rigor/reviews")} lists what the maintainer has read.`,
			...Object.values(trusted).map(nested),
		].join("\n\n")}\n`,
};

export const reviews: Page = {
	path: "/rigor/reviews",
	title: "Signed foundations",
	answers: "The Lean declarations of Rind’s own that a ✓ rests on and the maintainer has read against their source, and the proofs that still await a signature.",
	markdown: () => signed,
};
