import { headline, subline } from "./landing";
import { link } from "./markdown";
import type { Page } from "./pages";
import { published } from "./registry";
import { origin, repoUrl } from "./repo";
import { routes, twinPath } from "./routes";

const direct = new Set(["/", "/platforms", "/cookbook"]);

export async function llmsText(pages: Page[], release = published): Promise<string> {
	// Of the published rind, which an agent adds, not of `main`.
	const rind = await release("rind");
	const code = (value: string) => `\`${value}\``;
	const publicFeatures = Object.keys(rind?.features ?? {}).filter((name) => name !== "default" && !name.startsWith("__")).sort();
	const defaults = (rind?.features.default ?? []).map(code).join(", ") || "none";
	const crates = await Promise.all(["rind", ...routes.map((route) => route.crate)].map(async (name) => {
		const found = await release(name);
		return found ? [code(`${name}@${found.version}`)] : [];
	}));
	const pageLink = (page: Page) => `- ${link(page.title, origin + twinPath(page))}: ${page.answers}`;
	const migration = (page: Page) => page.path === "/from" || page.path.startsWith("/from/");
	const metadata = [
		...(rind?.msrv ? [`- Minimum Rust version ${code(rind.msrv)}`] : []),
		...(publicFeatures.length ? [`- Public Cargo features of ${code(`rind@${rind?.version}`)}: ${publicFeatures.map(code).join(", ")} (default: ${defaults})`] : []),
		...(crates.flat().length ? [`- Published crates ${crates.flat().join(", ")}`] : []),
	].join("\n");
	return [
		"# rind",
		`> ${headline} ${subline}`,
		...(metadata ? [metadata] : []),
		"## Integrate rind directly",
		["- [Rust API documentation](https://docs.rs/rind)", ...pages.filter((page) => direct.has(page.path)).map(pageLink)].join("\n"),
		"## Drop-in migration",
		[
			`- ${link("Migration guide for agents", `${repoUrl}/blob/main/docs/migrating/agent-playbook.md`)}`,
			...pages.filter(migration).map(pageLink),
		].join("\n"),
		"## Verification and benchmarks",
		pages.filter((page) => !direct.has(page.path) && !migration(page)).map(pageLink).join("\n"),
	].join("\n\n") + "\n";
}
