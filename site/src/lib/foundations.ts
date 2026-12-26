import { execFileSync } from "node:child_process";
import type { Page } from "./pages";
import { link } from "./markdown";
import { root, repoUrl } from "./repo";

type SymbolRow = {
	architecture: string;
	kind: string;
	rust: string;
	routine: string;
	source: string;
	lean: string[];
	object_bytes: Record<string, string>;
	constant_time: string;
	drop_zeroing: string;
};
type AxiomRow = { name: string; classification: string; pin_status: string; dependent_operations: string[] };
const table = (head: string[], rows: string[][]) => {
	const line = (cells: string[]) => `| ${cells.map((c) => c.replaceAll("|", "\\|")).join(" | ")} |`;
	return [line(head), `|${"---|".repeat(head.length)}`, ...rows.map(line)].join("\n");
};

function report<T>(command: string): T {
	return JSON.parse(execFileSync("python3", ["admin/ledger", command, "--json"], { cwd: root, encoding: "utf8", maxBuffer: Number.POSITIVE_INFINITY }));
}

export const symbols = report<{ symbols: SymbolRow[] }>("symbols").symbols;
export const axioms = report<{ axioms: AxiomRow[] }>("axioms").axioms;

export const symbolsPage: Page = {
	path: "/symbols",
	title: "Symbol map",
	answers: "How verified Rust entry points connect to assembly routines, Lean proofs, byte checks, constant-time checks, and release drop checks.",
	markdown: () => [
		"# Symbol map",
		"Each row joins the committed Rust and assembly inventory to its proof and release checks. Links point to the proof source where the inventory identifies one.",
		table(["Architecture", "Rust entry point", "Assembly routine", "Lean proof", "Object bytes", "Constant time", "Drop zeroing"], symbols.map((s) => [s.architecture, `\`${s.rust}\``, `\`${s.routine}\``, s.lean.length ? s.lean.map((l) => link("proof", l)).join(", ") : "unlinked", `${s.object_bytes.linux_elf} / ${s.object_bytes.macos_macho}`, s.constant_time, s.drop_zeroing])),
		`[Proof inventory](${repoUrl}/blob/main/benchmarks/verified.toml)`,
	].join("\n\n") + "\n",
};

export const axiomsPage: Page = {
	path: "/axioms",
	title: "Axiom index",
	answers: "Which non-standard Lean axioms are used, how each is classified and pinned, and which benchmark operations depend on it.",
	markdown: () => [
		"# Axiom index",
		"This index lists every non-standard axiom in the allowed inventory. Filter the table in the HTML view by classification or search text.",
		table(["Axiom", "Classification", "Pin or review", "Dependent benchmark operations"], axioms.map((a) => [`\`${a.name}\``, a.classification, a.pin_status, a.dependent_operations.join(", ") || "none"])),
		`[Allowed axiom inventory](${repoUrl}/blob/main/proofs/allowed-axioms.jsonl)`,
	].join("\n\n") + "\n",
};

