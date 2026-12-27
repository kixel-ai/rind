import { headline, subline } from "./landing";
import { link } from "./markdown";
import type { Page } from "./pages";
import { publishedVersion } from "./registry";
import { origin, read, repoUrl } from "./repo";
import { routes, twinPath } from "./routes";

const direct = new Set(["/", "/platforms", "/cookbook"]);

export async function llmsText(pages: Page[], version = publishedVersion): Promise<string> {
	const { workspace } = Bun.TOML.parse(read("Cargo.toml")) as { workspace: { package: { "rust-version": string } } };
	const { features } = Bun.TOML.parse(read("rind/Cargo.toml")) as { features: Record<string, string[]> };
	const msrv = workspace.package["rust-version"];
	const code = (value: string) => `\`${value}\``;
	const publicFeatures = Object.keys(features).filter((name) => name !== "default" && !name.startsWith("__")).sort();
	const defaults = (features.default ?? []).map(code).join(", ") || "none";
	const crates = await Promise.all(["rind", ...routes.map((route) => route.crate)].map(async (name) => {
		const published = await version(name);
		return published ? [code(`${name}@${published}`)] : [];
	}));
	const pageLink = (page: Page) => `- ${link(page.title, origin + twinPath(page))}: ${page.answers}`;
	const migration = (page: Page) => page.path === "/from" || page.path.startsWith("/from/");
	const published = crates.flat().join(", ");
	const metadata = [
		`- Minimum Rust version ${code(msrv)}`,
		`- Public Cargo features ${publicFeatures.map(code).join(", ")} (default: ${defaults})`,
		...(published ? [`- Published crates ${published}`] : []),
	].join("\n");
	return [
		"# rind",
		`> ${headline} ${subline}`,
		metadata,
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
