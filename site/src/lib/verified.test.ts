import { expect, test } from "bun:test";
import { execFileSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { proofHref as benchmarkHref, fullReplay, type Report, proofId, proofNumber, report, staleProof } from "./benchmarks";
import { axiomTotals, catalog, checkmarkGroups, foundationsPage, groupFoundations } from "./foundations";
import { html, lex } from "./markdown";
import { auditMarkdown, auditPages, llmProject, twin } from "./pages";
import { badge, badgeFor } from "./constant-time";
import { freshness, type Replay, type Run, warning } from "./replay";
import { read, root } from "./repo";
import { audits, auditFor, markdown, hosts, marks, progress, proofHref, proofs, sections, show } from "./verified";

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

test("proof IDs stay separate from visual numbering", () => {
	const coverage = markdown();
	for (const [position, { index }] of proofs.entries()) {
		const id = report.verified[index].id;
		const audit = auditFor(index);
		expect(proofNumber(index)).toBe(position + 1);
		expect(proofId(index)).toBe(id);
		expect(coverage).toContain(`${position + 1}. <a id="${id}"></a>`);
		expect(proofHref(index)).toBe(audit ? `/verified/${audit.slug}` : `#${id}`);
	}
	const links = twin({ path: "/", title: "", answers: "", markdown: () =>
		"[coverage](/verified#x25519-portable) [audit](/verified/sha-3-portable)" });
	expect(links).toContain("[coverage](/verified.md#x25519-portable) [audit](/verified/sha-3-portable.md)");
});

// A link into the repository shows its file, not the entry's own words, which
// may name a project no page does.
test("a proof linked in the repository is named by its file", () => {
	const proof = proofs.find((p) => p.link.endsWith("/Portable/Curve25519/Ladder.lean"))!;
	expect(proof.proof).toBe("Ladder.lean");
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

test("every full Rind proof has an audit with its kernel verdicts and signed source", () => {
	const full = proofs.filter((p) => p.status === "full");
	expect(audits.map((a) => a.index)).toEqual(full.map((p) => p.index));
	expect(new Set(audits.map((a) => a.slug)).size).toBe(full.length);
	const coverage = markdown();
	for (const proof of full) {
		const audit = auditFor(proof.index)!;
		const page = auditMarkdown(audit);
		expect(coverage).toContain(`/verified/${audit.slug}`);
		expect(audit.claim).toContain("Functional correctness and Rust panic-freedom");
		expect(audit.claim).toContain("entry checks must pass");
		expect(page.includes("Awaiting the maintainer")).toBe(audit.awaiting && (audit.total_count === 0 || audit.signed_count < audit.total_count));
		expect(audit.theorems.length).toBeGreaterThan(0);
		for (const t of audit.theorems) {
			const arch = t.name.split(".")[1];
			expect(t.module.split(".")[1].toLowerCase()).toBe(arch);
			expect(t.link).toMatch(/\/benchmarks\/lean-proofs\/[a-z0-9_]+\/[a-z0-9]+\.json#L\d+$/);
			if (arch !== "x86_64") expect(t.link).not.toContain("X86_64/");
			for (const [url, expected] of [[t.link, JSON.stringify(t.name)], [t.source, `theorem ${t.name.split(".").at(-1)} `]]) {
				const [file, line] = url.split("/blob/main/")[1].split("#L");
				expect(read(file).split("\n")[Number(line) - 1]).toContain(expected);
				expect(page).toContain(url);
			}
			expect(page).toContain(t.statement);
			expect(t.statement).not.toContain(":= by");
		}
		for (const f of audit.foundations) {
			if (f.signed) expect(f.reviewer).toBeTruthy();
			expect(f.sha256).toMatch(/^[0-9a-f]{64}$/);
			expect(f.source).toBeTruthy();
			expect(page).toContain(f.source);
		}
	}
});

test("the target statement keeps hypotheses and nested assignments, and portable SHA-3 uses no HOL Light", () => {
	const generate = audits.flatMap((a) => a.theorems).find((t) => t.name === "rind.aarch64.x25519_generate")!;
	expect(generate.statement).toContain("low.aarch64.");
	expect(generate.statement).toContain("(hi : CurveIfma o)");
	expect(generate.statement).toContain("generalizing := false");
	expect(generate.statement).toEndWith("error.Error.RngFailed ⦄");
	const portable = audits.find((a) => a.slug === "sha-3-portable")!;
	expect(portable.hol_light).toBe("not used");
	// Rind.Exec.Keccak transliterates s2n-bignum's keccak_spec.ml, so s2n-bignum
	// appears in upstream while HOL Light stays absent.
	expect(portable.upstream.map((f) => f.name)).toEqual(["Aeneas", "Charon", "Lean", "Mathlib", "SymCrypt", "s2n-bignum"]);
});

test("the signed declaration is verbatim even with a Markdown fence in its comment", () => {
	const f = {
		name: "Example:value",
		module: "Example",
		declaration: "value",
		targets: [],
		category: "tiny-spec",
		axiom: false,
		signed: true,
		lines: 5,
		own_lines: 1,
		reviewer: "@reviewer",
		sha256: "1".repeat(64),
		date: "2026-12-20",
		justification: "Test",
		source: "/-\n```\n-/\ndef value := 3",
		sources: [],
		upstream: "https://example.com/pin",
	};
	const page = auditMarkdown({
		...audits[0],
		foundations: [f],
		reviewed_loc: 1,
		total_loc: 1,
		signed_count: 1,
		total_count: 1,
		awaiting: true,
	});
	for (const field of [f.reviewer, f.sha256, f.date, f.category, f.upstream, f.source]) expect(page).toContain(field);
	expect(page).not.toContain("Awaiting the maintainer’s signature.");
	expect(html(lex(page))).toContain(f.source);
});

test("foundations group axioms first and expose the /foundations catalog cleanly", () => {
	const axiom = {
		name: "Rind.X86_64.Generated.S2nSha3:rind.x86_64.sha3_keccak_f1600_spec_generated",
		module: "Rind.X86_64.Generated.S2nSha3",
		declaration: "rind.x86_64.sha3_keccak_f1600_spec_generated",
		targets: [],
		category: "generated-hol-axiom",
		axiom: true,
		signed: false,
		lines: 12,
		own_lines: 10,
		sha256: "2".repeat(64),
		source: "axiom foo : True",
		sources: [{ kind: "upstream" as const, label: "s2n-bignum", href: "https://example.com/s2n" }],
	};
	const shim = {
		name: "Rind.*.FunsExternal:rind.*.core.slice.Slice.len",
		module: "Rind.*.FunsExternal",
		declaration: "rind.*.core.slice.Slice.len",
		targets: ["Aarch64", "X86_64"],
		category: "core-or-shim",
		axiom: false,
		signed: false,
		lines: 3,
		own_lines: 2,
		sha256: "3".repeat(64),
		source: "def len := 0",
		sources: [{ kind: "rust" as const, label: "Slice::len (rind/src/lib.rs)", href: "https://github.com/kixel-ai/rind/blob/main/rind/src/lib.rs" }],
	};
	const grouped = groupFoundations([shim, axiom]);
	expect(grouped.map((g) => g.category.id)).toEqual(["generated-hol-axiom", "core-or-shim"]);
	expect(grouped[0].category.axiom).toBe(true);
	expect(grouped[1].awaiting).toBe(1);

	const md = foundationsPage.markdown();
	expect(md).toContain("## Foundations behind proven operations");
	expect(md).toContain("## Proof-tree axioms");
	expect(md).toContain("### Unaudited axioms");
	expect(md).toContain("## Other unaudited blockers");
	expect(axiomTotals.all).toBeGreaterThan(0);
	expect(axiomTotals.unaudited).toBeGreaterThan(0);
	expect(catalog.unaudited_specs.length).toBeGreaterThan(0);
	expect(catalog.computing_models.length).toBeGreaterThan(0);
	expect(llmProject(md)).toBeUndefined();
	if (checkmarkGroups.length > 0) {
		expect(checkmarkGroups[0].category.axiom).toBe(true);
	}
});

test("finds an LLM-generated project's name", () => {
	for (const name of ["verified-garbage", "Verified-Garbage", "BAIF", "Beneficial AI"]) expect(llmProject(`Proven by ${name}'s Lean.`)).toBe(name);
	for (const text of ["curve25519-dalek", "s2n-bignum", "baifs"]) expect(llmProject(text)).toBeUndefined();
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
});
const fresh = replay("fresh", 0);
const stale = replay("stale", 1);
const demoted = replay("demoted", 2);

// The reports as builds after those rechecks read them. One process renders them
// all, since a render's cost is checking the proof tree, which no recheck changes.
function rendered(states: Replay[]): Report[] {
	const dir = mkdtempSync(path.join(tmpdir(), "rind-replay-"));
	try {
		const replays = states.flatMap((state) => {
			const file = path.join(dir, `${state.state}.json`);
			writeFileSync(file, JSON.stringify(state));
			return ["--replay", file];
		});
		const lines = execFileSync("python3", ["admin/bench-report", "render", "--site", ...replays], { cwd: root, encoding: "utf8", maxBuffer: Number.POSITIVE_INFINITY });
		return lines.trimEnd().split("\n").map((line) => JSON.parse(line));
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

test("replay failures keep audit pages and demote only Rind's ✓s after two failures", { timeout: 30000 }, () => {
	const others = (r: Report) => r.verified.filter((v) => v.library !== "rind");
	const rind = (r: Report) => r.verified.filter((v) => v.library === "rind").map((v) => v.status);
	const expectedPaths = auditPages.map(({ path }) => path);
	for (const slug of ["x25519-aarch64", "md5-any-architecture", "sha-3-x86-64", "sha-3-aarch64", "sha-3-portable"]) {
		expect(expectedPaths).toContain(`/verified/${slug}`);
	}
	expect(others(report).some((v) => v.status === "full")).toBe(true);
	const states = [fresh, stale, demoted];
	const reports = rendered(states);
	expect(reports.map((data) => data.replay)).toEqual(states);
	for (const [i, checked] of states.entries()) {
		const data = reports[i];
		expect(data.audits.map(({ slug }) => `/verified/${slug}`)).toEqual(expectedPaths);
		expect(others(data)).toEqual(others(report));
		expect(rind(data)).toEqual(rind(report).map((status) =>
			checked.state === "demoted" && status === "full" ? "assumed" : status));
		for (const audit of data.audits) {
			expect(data.verified[audit.index].id).toBe(proofId(audit.index));
			expect(benchmarkHref(audit.index, "", data)).toBe(`/verified/${audit.slug}`);
			const page = auditMarkdown(audit, data.replay);
			const firstParagraph = page.split("\n\n")[1];
			expect(page).toContain(checked.full!.commit);
			if (checked.failed) {
				expect(firstParagraph).toStartWith(`**${checked.state.toUpperCase()}.**`);
				expect(firstParagraph).toContain(checked.failed.url);
				expect(firstParagraph).toContain(checked.passed!.date);
				expect(firstParagraph).toContain(checked.passed!.commit);
			} else {
				expect(firstParagraph).not.toMatch(/STALE|DEMOTED/);
			}
		}
	}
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

test("constant time has its own badge, apart from the proof mark", () => {
	const linux = hosts.findIndex((h) => h.os === "linux" && h.arch === "aarch64");
	const mac = hosts.findIndex((h) => h.os === "macos");
	expect(badgeFor("sha3-256/16KB", linux)).toMatchObject({ status: "proven", text: "CT proven" });
	// The same operation has a proof on the Mac, where nothing checks its timing.
	expect(report.hosts[mac].grid["sha3-256/16KB"].rind).toBeNumber();
	expect(badgeFor("sha3-256/16KB", mac)).toEqual({ ...badge(null), text: "CT unchecked" });
	expect(badgeFor("ed25519-verify", mac)).toMatchObject({ text: "no secret" });
	for (const [i, entry] of report.constant_time.entries.entries()) {
		const shown = badge(i);
		expect(shown.href === undefined).toBe(entry.status === "public");
		expect(shown.text).not.toMatch(/[✓?]/);
	}
});
