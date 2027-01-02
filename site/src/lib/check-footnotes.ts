import type { FootnoteSources } from "./benchmarks";
import { repoUrl } from "./repo";

// The ordinary link checker catches dangling destinations. Compare to the
// report too, so removing a working link or moving it to another row fails.
export function checkFootnotes(html: string, ids: string[], sources: FootnoteSources) {
	const page = new HTMLRewriter();
	const missing = new Set(["trust-base-footnotes"]);
	page.on("#trust-base-footnotes", { element() { missing.delete("trust-base-footnotes"); } });
	for (const id of ids) {
		const files = Object.keys(sources[id] ?? {});
		if (!files.length) throw new Error(`no sources for footnote ${id}`);
		const row = `#trust-base-footnotes #footnote-${id}`;
		for (const file of files) missing.add(`${id} ${repoUrl}/blob/main/${file}`);
		page.on(`${row} a[href]`, {
			element(a) {
				missing.delete(`${id} ${a.getAttribute("href")}`);
			},
		});
	}
	page.transform(html);
	if (missing.size) throw new Error(`missing footnote link or anchor: ${[...missing].join(", ")}`);
}
