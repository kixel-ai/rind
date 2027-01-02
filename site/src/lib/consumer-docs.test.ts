import { expect, test } from "bun:test";
import type { Token, Tokens } from "marked";
import { apiMap, guidePath, platforms, survey } from "./consumer-docs";
import { cookbook as cookbookPage } from "./pages";
import { llmsText } from "./llms";
import { hrefs, lex, section, slugger } from "./markdown";
import { origin, read, repoUrl } from "./repo";

test("the API map keeps every heading before the backend survey", () => {
	const source = lex(read(guidePath));
	const end = source.findIndex((token) => token.type === "heading" && token.text === survey);
	const headings = (tokens: Token[]) =>
		tokens.flatMap((token) => token.type === "heading" ? [token.text] : []);
	expect(end).toBeGreaterThan(0);
	const map = lex(apiMap.markdown());
	expect(headings(map)).toEqual(headings(source.slice(0, end)));
	expect(hrefs(map)).toContain("#rind-ring");
	expect(hrefs(map)).toContain("/platforms#supplying-randomness");
	expect(hrefs(map)).toContain("/platforms#webassembly");
	// Sections that page leaves out.
	expect(hrefs(map)).toContain(`${repoUrl}/blob/main/docs/platforms.md#ci-target-coverage`);
	expect(hrefs(map)).toContain(`${repoUrl}/blob/main/docs/platforms.md#backends-and-cpu-tiers`);
	expect(hrefs(map)).toContain(`${repoUrl}/blob/main/rind-ring/README.md`);
	expect(hrefs(map).some((href) => href.startsWith("../"))).toBe(false);
});

test("pages that quote documents link only to headings they have", () => {
	const local = Object.fromEntries([apiMap, platforms, cookbookPage].map((page) => {
		const doc = lex(page.markdown());
		const slug = slugger();
		const own = doc.flatMap((token) => token.type === "heading" ? [`#${slug(token as Tokens.Heading)}`] : []);
		const links = [...new Set(hrefs(doc).filter((href) => href.startsWith("#")))].sort();
		expect(links.filter((href) => !own.includes(href))).toEqual([]);
		return [page.path, links];
	}));
	// The links each page keeps, so that one sent to GitHub by mistake shows too.
	expect(local).toEqual({
		"/cookbook": ["#integrations"],
		"/from/api-map": [
			"#argon2", "#ecdsa", "#ed25519", "#error", "#hpke", "#ml_dsa", "#rand", "#rind-aws-lc-rs", "#rind-ring", "#rsa", "#signature", "#slh_dsa",
		],
		"/platforms": ["#supplying-randomness"],
	});
});

test("the cookbook links the site's pages for what they cover", () => {
	const links = hrefs(lex(cookbookPage.markdown()));
	for (const href of ["/from/rustls", "/from/rcgen", "/platforms", "/platforms#supplying-randomness"]) expect(links).toContain(href);
	expect(links).toContain(`${repoUrl}/blob/main/patch/fixture/Cargo.toml`);
	expect(links.filter((href) => href.startsWith("../") || href.endsWith("/README.md"))).toEqual([]);
});

test("platforms quotes the consumer setup without the assembly inventory", () => {
	const markdown = platforms.markdown();
	const doc = lex(markdown);
	for (const topic of ["Supplying randomness", "WebAssembly", "Bare-metal and `no_std` targets", "Debug builds"]) {
		expect(section(doc, topic).length).toBeGreaterThan(0);
	}
	expect(markdown).toContain("This page describes `main`");
	expect(markdown).toContain("thumbv6m-none-eabi");
	expect(markdown).toContain("Xtensa");
	expect(markdown).toContain("32-bit RISC-V");
	expect(hrefs(doc)).toContain(`${repoUrl}/blob/main/docs/platforms.md#constant-time-hardware-assumptions`);
	expect(hrefs(doc)).toContain(`${repoUrl}/blob/main/docs/platforms.md`);
	expect(hrefs(doc)).toContain("#supplying-randomness");
	expect(hrefs(doc)).toContain(`${repoUrl}/blob/main/admin/wasm-fixture/Cargo.toml`);
	expect(markdown).not.toMatch(/verified-garbage|Intel MCDT/);
});

test("llms.txt groups page twins and lists published versions and Cargo metadata", async () => {
	const bench = { path: "/benchmarks", title: "Benchmarks", answers: "Performance.", markdown: () => "" };
	const cookbook = { path: "/cookbook", title: "Cookbook", answers: "Recipes.", markdown: () => "" };
	const render = await llmsText([apiMap, platforms, bench, cookbook], async (name) =>
		name === "rind" ? { version: "0.5.0", features: { default: ["ml-dsa"], "ml-dsa": [], zeroize: [], __ctgrind: [] }, msrv: "1.90" }
			: name === "rind-ring" ? { version: "0.17.5", features: {} } : null,
	);
	const doc = lex(render);
	const direct = hrefs(section(doc, "Integrate rind directly"));
	const migration = hrefs(section(doc, "Drop-in migration"));
	const verification = hrefs(section(doc, "Verification and benchmarks"));
	expect(direct).toEqual(["https://docs.rs/rind", `${origin}/platforms.md`, `${origin}/cookbook.md`]);
	expect(migration).toEqual(["https://raw.githubusercontent.com/kixel-ai/rind/main/docs/migrating/agent-playbook.md", `${origin}/from/api-map.md`]);
	expect(verification).toEqual([`${origin}/benchmarks.md`]);
	expect(render).toContain("Published crates `rind@0.5.0`, `rind-ring@0.17.5`");
	expect(render).toContain("Minimum Rust version of `rind@0.5.0`: `1.90`");
	// The release's, not `main`'s, which has others.
	expect(render).toContain("Public Cargo features of `rind@0.5.0`: `ml-dsa`, `zeroize` (default: `ml-dsa`)");
	expect(render).not.toContain("__ctgrind");
	expect(render).not.toContain("rind-aws-lc-rs@");
});
