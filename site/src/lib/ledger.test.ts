import { expect, test } from "bun:test";
import { ledgerPages, reviewsData, reviewsPage } from "./ledger";
import { hrefs, lex } from "./markdown";
import { pages, twin } from "./pages";
import { rigor } from "./rigor";

test("rigor links the ledger and reviews in HTML and Markdown", () => {
	const [index, ...topics] = ledgerPages;
	const links = hrefs(lex(rigor.markdown()));
	expect(links).toContain(index.path);
	expect(links).toContain("/rigor/reviews");
	const contents = hrefs(lex(twin(index)));
	for (const topic of topics) {
		expect(pages).toContain(topic);
		expect(contents).toContain(`${topic.path}.md`);
		expect(twin(topic)).toContain("](/rigor/ledger.md)");
	}
	expect(topics.find((p) => p.path === "/rigor/reviews")?.title).toBe("Signed foundations");
	expect(topics.find((p) => p.path === "/rigor/x86_64")?.markdown()).toContain("Lean axioms grouped by source");
});

test("signed foundations are grouped by algorithm with axioms first and trivial aliases exempt", () => {
	const names = reviewsData.groups.map((g) => g.name);
	expect(names).toContain("X25519");
	expect(names).toContain("SHA-3");
	expect(names).toContain("MD5");
	// `Pre-signed` holds what no ✓ rests on, after the rest, whenever there is any.
	expect(names.filter((n) => n !== "Pre-signed").at(-1)).toBe("Shared across algorithms");
	expect(names.slice(0, -1)).not.toContain("Pre-signed");
	for (const algo of ["X25519", "SHA-3"]) {
		const group = reviewsData.groups.find((g) => g.name === algo)!;
		expect(group.tiers[0].id).toBe("axioms");
		expect(group.audits.length).toBeGreaterThan(0);
	}
	const keys = reviewsData.groups.flatMap((g) => g.tiers.flatMap((t) => t.items.map((i) => i.key)));
	expect(keys).not.toContain("Rind.Aarch64.DerLink:rind.aarch64.asn1ErrOfDer");
	expect(keys).toContain("Rind.X86_64.Sha3:rind.x86_64.sha3Family");
	expect(reviewsData.exempt_aliases).toBeGreaterThan(0);
	const md = reviewsPage.markdown();
	expect(md).toContain("## X25519");
	expect(md).toContain("## SHA-3");
	expect(md).toContain("## MD5");
});
