import type { FootnoteSources } from "./benchmarks";
import { link } from "./markdown";
import { repoUrl } from "./repo";

// The URL must retain the repository path, including the vendored tree.
// Public labels describe the model and omit the project name.
export function sourceLinks(files: FootnoteSources[string]) {
	return Object.entries(files).map(([file, declarations]) => ({
		href: `${repoUrl}/blob/main/${file}`,
		label: file.replace(/^proofs\/(?:verified-garbage\/)?(?:VerifiedGarbage\/)?/, ""),
		declarations,
	}));
}

export function sourceMarkdown(id: string, files: FootnoteSources[string]) {
	return `<a id="footnote-${id}"></a>` + sourceLinks(files).map((s) => link(s.label, s.href)).join(" · ");
}
