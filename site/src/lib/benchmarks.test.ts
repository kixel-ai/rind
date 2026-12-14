import { expect, test } from "bun:test";
import { cellText, escapeCell, marks, proofId, proofMark, report, type Tier } from "./benchmarks";

// A tier column's proofs, in the shape admin/bench-report writes them (by row,
// then library, as a host's), mark rind's cell and no other library's.
test("a tier's proofs mark rind's cell", () => {
	const row = "aes128-ctr/*/32B";
	const tier: Tier = {
		name: "armv7",
		tier: "armv7",
		cpu: "Neoverse-N2",
		libraries: ["rind", "aws-lc-rs"],
		rivals: ["rind", "aws-lc-rs"],
		times: { [row]: [["90 ns", 0, 1], ["100 ns", 0, 1.11]] },
		fastest: { [row]: "rind" },
		gaps: {},
		proofs: { [row]: { rind: 0 } },
	};
	expect(marks(tier, row, "rind").proof).toBe(0);
	expect(marks(tier, row, "aws-lc-rs").proof).toBeUndefined();
	expect(cellText(tier, row, "rind", tier.times[row][0])).toContain(`[${proofMark(0).glyph}](/verified#${proofId(0)})`);
	expect(cellText(tier, row, "aws-lc-rs", tier.times[row][1])).not.toContain("/verified#");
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
