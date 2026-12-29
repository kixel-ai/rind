import { expect, test } from "bun:test";
import { type Build, buildMarkdown, buildTable, escapeCell, proofHref, proofId, proofMark, report, tierMarkdown, tiers } from "./benchmarks";

test("CPU tiers explain which features the benchmarks disable", () => {
	expect(tierMarkdown).toContain("no AVX-512");
	expect(tierMarkdown).toContain("no SHA-3");
	expect(tierMarkdown.includes("--cfg rind_portable")).toBe(tiers.columns.some((t) => t.tier === "portable"));
	expect(tierMarkdown).not.toContain("The run below");
});

const common = {
	date: "2026-12-01",
	commit: "89abcdef0123456789abcdef0123456789abcdef",
	target: "x86_64-unknown-linux-gnu",
	rustc: "rustc 1.98.1",
	cc: "clang version 21.1.8",
};
const row = { name: "ring", library: "ring", stripped_mb: 0.64, tools: ["cc"], crates: 9 };

// A dedicated host's build cost has times; a shared host's has only sizes and tools.
test("build cost renders with and without times", () => {
	const host = report.hosts[0];
	const dedicated: Build = {
		...common,
		mode: "dedicated",
		jobs: "4",
		builds: [{ ...row, seconds: 8.1, low: 8.1, high: 8.3, cpu_seconds: 10 }],
	};
	expect(buildTable(dedicated)).toEqual({
		head: ["Build", "Wall s (range)", "CPU s", "Stripped MB", "Tools needed", "Crates"],
		rows: [{ library: "ring", cells: ["ring", "8.1 (8.1 to 8.3)", "10", "0.64", "cc", "9"] }],
	});
	expect(buildMarkdown({ ...host, build: dedicated })).toContain("with rustc 1.98.1, clang version 21.1.8, and 4 jobs.");

	const shared: Build = { ...common, mode: "shared", builds: [row] };
	expect(buildTable(shared)).toEqual({
		head: ["Build", "Stripped MB", "Tools needed", "Crates"],
		rows: [{ library: "ring", cells: ["ring", "0.64", "cc", "9"] }],
	});
	const md = buildMarkdown({ ...host, build: shared });
	expect(md).toContain(
		"Measured 2026-12-01 at [89abcdef](https://github.com/kixel-ai/rind/commit/89abcdef0123456789abcdef0123456789abcdef) for `x86_64-unknown-linux-gnu`, with rustc 1.98.1 and clang version 21.1.8, on a shared host, so untimed.",
	);
	expect(md).toContain("| ring | 0.64 | cc | 9 |");
	expect(md).not.toContain("Wall s");

	expect(buildMarkdown({ ...host, build: undefined })).toEndWith("Not measured.");
	expect(buildMarkdown({ ...host, build: { reason: "error: host is busy" } })).toEndWith("Not measured: error: host is busy");
});

// A pipe already escaped stays as it is; a bare one, or one after an escaped
// backslash, is escaped.
test("escapeCell escapes only bare pipes", () => {
	expect(escapeCell("a | b")).toBe("a \\| b");
	expect(escapeCell("a \\| b")).toBe("a \\| b");
	expect(escapeCell("a \\\\| b")).toBe("a \\\\\\| b");
});

// Every proof's status has a mark, and every one short of a ✓ says why.
test("each proof has a mark, and a note unless full", () => {
	for (const [i, v] of report.verified.entries()) {
		expect(proofMark(i).glyph).toBeTruthy();
		expect(v.note === undefined).toBe(v.status === "full");
	}
	expect(Object.values(report.marks).map((m) => m.glyph)).toEqual(["✓", "?", "◐"]);
});

test("benchmark marks link to audits, coverage anchors or upstream proofs", () => {
	for (const [index, proof] of report.verified.entries()) {
		if (proof.library !== "rind") {
			expect(proof.id).toBeUndefined();
			expect(() => proofId(index)).toThrow();
			expect(proofHref(index)).toBe(proof.link);
			continue;
		}
		expect(proofId(index)).toBe(proof.id);
		expect(proofId(index)).not.toMatch(/^proof-\d+$/);
		const audit = report.audits.find((a) => a.index === index);
		expect(proofHref(index)).toBe(audit ? `/verified/${audit.slug}` : `/verified#${proof.id}`);
	}
});
