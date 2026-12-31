import { expect, test } from "bun:test";
import type { Token } from "marked";
import { apiMap, guidePath, platforms, survey } from "./consumer-docs";
import { llmsText } from "./llms";
import { hrefs, lex, section } from "./markdown";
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
	expect(hrefs(map)).toContain(`${repoUrl}/blob/main/rind-ring/README.md`);
	expect(hrefs(map).some((href) => href.startsWith("../"))).toBe(false);
});

test("platforms quotes the consumer setup without the assembly inventory", () => {
	const markdown = platforms.markdown();
	const doc = lex(markdown);
	for (const topic of ["Supplying randomness", "WebAssembly", "Bare-metal and `no_std` targets", "Debug builds"]) {
		expect(section(doc, topic).length).toBeGreaterThan(0);
	}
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
		name === "rind" ? "0.5.0" : name === "rind-ring" ? "0.17.5" : null,
	);
	const doc = lex(render);
	const direct = hrefs(section(doc, "Integrate rind directly"));
	const migration = hrefs(section(doc, "Drop-in migration"));
	const verification = hrefs(section(doc, "Verification and benchmarks"));
	expect(direct).toEqual(["https://docs.rs/rind", `${origin}/platforms.md`, `${origin}/cookbook.md`]);
	expect(migration).toEqual([`${repoUrl}/blob/main/docs/migrating/agent-playbook.md`, `${origin}/from/api-map.md`]);
	expect(verification).toEqual([`${origin}/benchmarks.md`]);
	expect(render).toContain("Published crates `rind@0.5.0`, `rind-ring@0.17.5`");
	expect(render).toMatch(/Minimum Rust version `\d+\.\d+`/);
	expect(render).toContain("Public Cargo features");
	expect(render).not.toContain("__ctgrind");
	expect(render).not.toContain("rind-aws-lc-rs@");
});
