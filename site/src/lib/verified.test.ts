import { expect, test } from "bun:test";
import { execFileSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { fullReplay, type Report, report, staleProof } from "./benchmarks";
import { llmProject } from "./pages";
import { badge, badgeFor } from "./constant-time";
import { freshness, kernels, type Replay, type Run, warning } from "./replay";
import { root } from "./repo";
import { hosts, marks, progress, proofs, sections, show } from "./verified";

// A cell a proof covers shows that proof's mark, styled and labelled by its status.
test("a proof's cell shows its status's mark", () => {
	const statuses = new Set(proofs.filter((p) => !p.os).map((p) => p.status));
	expect(statuses.size).toBeGreaterThan(0);
	for (const status of statuses) {
		const n = proofs.findIndex((p) => p.status === status && !p.os);
		const shown = show(proofs[n].index, hosts[0]);
		expect(shown.kind).toBe(status);
		expect(shown.text).toBe(`${marks[status].glyph} ${n + 1}`);
		expect(shown.label).toStartWith(marks[status].meaning);
		expect(shown.title.includes("Not a ✓")).toBe(status !== "full");
	}
});

// A link into the repository shows its file, not the entry's own words, which
// may name a project no page does.
test("a proof linked in the repository is named by its file", () => {
	const proof = proofs.find((p) => p.link.includes("/curve25519-dalek.md#"))!;
	expect(proof.proof).toBe("curve25519-dalek.md");
	for (const p of proofs) expect(p.proof).not.toContain("#");
});

test("a shared proof names the generated target alongside the template", () => {
	const index = report.verified.findIndex((p) => p.copy === "Rind.Portable.Sha3");
	expect(proofs.find((p) => p.index === index)?.proof).toBe("Sha3.lean, copied to Rind.Portable.Sha3");
});

test("a shared entry lists each generated target", () => {
	const md5 = proofs.find((p) => p.link.endsWith("/X86_64/Md5.lean"));
	expect(md5?.proof).toBe("Md5.lean, copied to Rind.Aarch64.Md5, Rind.Armv7.Md5, Rind.Mcu.Md5, Rind.Portable.Md5");
});

test("finds an LLM-generated project's name", () => {
	for (const name of ["verified-garbage", "Verified-Garbage", "BAIF", "Beneficial AI"]) expect(llmProject(`Proven by ${name}'s Lean.`)).toBe(name);
	for (const text of ["curve25519-dalek.md", "s2n-bignum", "baifs"]) expect(llmProject(text)).toBeUndefined();
});

test("progress counts every timed primitive cell across benchmark hosts", () => {
	const counted = (id: string) => !id.startsWith("rustls-") && !id.startsWith("dit-per-call/");
	const cells = report.sections
		.flatMap((s) => s.operations.filter((op) => counted(op.id)))
		.flatMap((op) => report.hosts.map((h, i) => show(h.grid[op.id].rind, hosts[i]).kind));
	expect(progress.total).toBe(cells.filter((kind) => kind !== "untimed" && kind !== "refused").length);
	expect(progress.rows.find((row) => row.kind === "full")!.count).toBe(cells.filter((kind) => kind === "full").length);
	expect(progress.hosts).toBe(hosts.length);
	expect(progress.rows.reduce((sum, row) => sum + row.count, 0)).toBe(progress.total);
	expect(progress.rows).toHaveLength(4);
	for (const row of progress.rows) expect(row.percentage).toMatch(/^\d+\.\d%$/);
	// QUIC header protection is a primitive, and the tables keep every row.
	const operations = report.sections.flatMap((s) => s.operations);
	expect(operations.filter((op) => op.id.startsWith("quic-header-protection/")).every((op) => op.primitive)).toBe(true);
	expect(sections.flatMap((s) => s.rows)).toHaveLength(operations.length);
	expect(operations.some((op) => !op.primitive)).toBe(true);
});

const run = (n: number): Run => ({ commit: `${n}`.repeat(40), date: `2026-12-0${n}`, url: `https://example.com/${n}` });
// What admin/replay_status.py says after a Sunday run and a night passed, then `failures` runs didn't.
const replay = (state: Replay["state"], failures: number): Replay => ({
	state,
	failures,
	passed: run(2),
	full: run(1),
	failed: failures ? run(2 + failures) : null,
	kernels: { latest: null, passed: null },
});
const fresh = replay("fresh", 0);
const stale = replay("stale", 1);
const demoted = replay("demoted", 2);

// The report as a build after those rechecks reads it.
function rendered(state: Replay): Report {
	const dir = mkdtempSync(path.join(tmpdir(), "rind-replay-"));
	try {
		const file = path.join(dir, "replay.json");
		writeFileSync(file, JSON.stringify(state));
		return JSON.parse(
			execFileSync("python3", ["admin/bench-report", "render", "--site", "--replay", file], { cwd: root, encoding: "utf8", maxBuffer: Number.POSITIVE_INFINITY }),
		);
	} finally {
		rmSync(dir, { recursive: true });
	}
}

test("a stale recheck shows beside Rind's ✓ alone and links the run that didn't pass", () => {
	for (const p of proofs) {
		expect(show(p.index, hosts[0], stale).stale).toEqual(p.status === "full" ? run(3) : undefined);
		for (const state of [null, fresh, demoted]) expect(show(p.index, hosts[0], state).stale).toBeUndefined();
		// The mark itself stays until a second recheck doesn't pass.
		expect(show(p.index, hosts[0], stale).text).toBe(show(p.index, hosts[0], fresh).text);
	}
	for (const [index, proof] of report.verified.entries()) {
		expect(staleProof(index, stale)).toEqual(proof.library === "rind" && proof.status === "full" ? run(3) : undefined);
	}
	expect(freshness(stale)).toContain("[scheduled recheck](https://example.com/3)");
});

test("a Rind proof shows the last full replay commit", () => {
	for (const p of proofs) {
		const shown = show(p.index, hosts[0], fresh);
		expect(shown.replay).toEqual(p.status === "full" ? fresh.full : undefined);
		expect(show(p.index, hosts[0], { ...fresh, full: null }).replay).toBeUndefined();
	}
	for (const [index, p] of report.verified.entries()) {
		expect(fullReplay(index, stale)).toEqual(p.library === "rind" && p.status === "full" ? stale.full : undefined);
		expect(fullReplay(index, demoted)).toBeUndefined();
	}
});

test("two rechecks that didn't pass demote Rind's ✓s and no other library's", { timeout: 30000 }, () => {
	const others = (r: Report) => r.verified.filter((v) => v.library !== "rind");
	const rind = (r: Report) => r.verified.filter((v) => v.library === "rind").map((v) => v.status);
	expect(rind(rendered(stale))).toEqual(rind(report));
	const after = rendered(demoted);
	expect(others(report).some((v) => v.status === "full")).toBe(true);
	expect(others(after)).toEqual(others(report));
	expect(rind(after)).toEqual(rind(report).map((status) => (status === "full" ? "assumed" : status)));
});

test("the page says when the proofs last passed, and only what it knows", () => {
	expect(freshness(fresh)).toContain(`[passed](https://example.com/2) on 2026-12-02 at [\`222222222\`](https://github.com/kixel-ai/rind/commit/${"2".repeat(40)})`);
	expect(freshness(fresh)).toContain("HOL Light included, last [passed](https://example.com/1) on 2026-12-01");
	expect(freshness({ ...fresh, full: null })).toContain("No recent full recheck");
	expect(freshness({ ...demoted, passed: null, full: null })).toContain("None has passed recently.");
	expect(freshness(demoted)).toContain("[the latest](https://example.com/4)");
	expect(freshness(null)).not.toContain("passed");
	expect([null, fresh, stale, demoted].map((state) => warning(state) !== undefined)).toEqual([false, false, true, true]);
});

test("nanoda is never said to pass before it has", () => {
	const failed = { latest: { ...run(2), passed: false }, passed: null };
	expect(kernels({ ...fresh, kernels: failed })).toStartWith("It hasn’t passed yet");
	expect(kernels({ ...fresh, kernels: { ...failed, passed: run(1) } })).toStartWith("It last [passed](https://example.com/1)");
	expect(kernels({ ...fresh, kernels: { latest: { ...run(2), passed: true }, passed: run(2) } })).toEndWith("passed");
	for (const unknown of [null, fresh]) expect(kernels(unknown)).not.toContain("passed");
});

test("constant time has its own badge, apart from the proof mark", () => {
	const linux = hosts.findIndex((h) => h.os === "linux" && h.arch === "aarch64");
	const mac = hosts.findIndex((h) => h.os === "macos");
	expect(badgeFor("sha3-256/16KB", linux)).toMatchObject({ status: "proven", text: "CT proven" });
	// The same operation has a proof on the Mac, where nothing checks its timing.
	expect(report.hosts[mac].grid["sha3-256/16KB"].rind).toBeNumber();
	expect(badgeFor("sha3-256/16KB", mac)).toEqual({ ...badge(null), text: "CT unchecked" });
	expect(badgeFor("ed25519-verify", mac)).toMatchObject({ text: "no secret" });
	expect(badgeFor("argon2id-64MiB-t3-p4", linux)?.title).toContain("RFC 9106");
	for (const [i, entry] of report.constant_time.entries.entries()) {
		const shown = badge(i);
		expect(shown.href === undefined).toBe(entry.status === "public");
		expect(shown.text).not.toMatch(/[✓?]/);
	}
});
