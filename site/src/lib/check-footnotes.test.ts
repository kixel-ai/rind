import { expect, test } from "bun:test";
import { checkFootnotes } from "./check-footnotes";
import { repoUrl } from "./repo";

test("a source link has to appear under its own footnote", () => {
	const file = "proofs/Rind/A.lean";
	const files = { abi: { [file]: ["a"] } };
	const href = `${repoUrl}/blob/main/${file}`;
	const link = `<a href="${href}">A</a>`;
	const page = `<section id="trust-base-footnotes"><div id="footnote-abi">${link}</div></section>`;
	const check = (html: string) => checkFootnotes(html, ["abi"], files);
	check(page);
	expect(() => checkFootnotes(page, ["abi"], {})).toThrow("no sources");
	expect(() => checkFootnotes(page, ["abi"], { abi: {} })).toThrow("no sources");
	for (const invalid of [
		page.replace("trust-base-footnotes", "removed"),
		page.replace("footnote-abi", "footnote-sail"),
		page.replace(link, "") + link,
		page.replace(href, `${repoUrl}/blob/main/proofs/Rind/B.lean`),
	]) expect(() => check(invalid)).toThrow("missing footnote");
});
