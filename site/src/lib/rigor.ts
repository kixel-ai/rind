import type { Page } from "./pages";
import { builtBy, ref } from "./landing";
import { repoUrl } from "./repo";

const title = "Rigor";
const testing = (anchor: string) => `${repoUrl}/blob/main/TESTING.md#${anchor}`;

export const intro =
	"**Rind was entirely written by LLMs.** We rely on a plethora of tools written by smarter humans to build confidence.";

export interface Tool {
	name: string;
	href: string;
	role: string;
}

export const groups: { name: string; lead: string; tools: Tool[] }[] = [
	{
		name: "Proofs",
		lead: "Machine-checked theorems that the code computes the specified result for every input.",
		tools: [
			{ name: "Lean", href: "https://lean-lang.org/", role: "checks every Rind theorem" },
			{ name: "Mathlib", href: "https://github.com/leanprover-community/mathlib4", role: "Lean’s library of mathematics" },
			{ name: "nanoda", href: "https://github.com/ammkrn/nanoda_lib", role: "an independent Lean kernel that rechecks Rind’s proofs weekly" },
			{ name: "con-leche", href: "https://github.com/leanprover/con-leche", role: "rechecks weekly exports that use only standard Lean axioms" },
			{ name: "HOL Light", href: "https://github.com/jrh13/hol-light", role: "checks the imported assembly proofs" },
			{ name: "Charon", href: "https://github.com/AeneasVerif/charon", role: "extracts Rust’s compiled intermediate code" },
			{ name: "Aeneas", href: "https://github.com/AeneasVerif/aeneas", role: "translates it into Lean" },
		],
	},
	{
		name: "Proven code",
		lead: "Routines and proofs we import, then bind to the exact bytes Rind ships.",
		tools: [
			{ name: "s2n-bignum", href: "https://github.com/awslabs/s2n-bignum", role: "big-number, elliptic-curve, AES, ML-KEM and ML-DSA assembly with HOL Light proofs, and the x86-64 and Arm models they use" },
			{ name: "mlkem-native", href: "https://github.com/pq-code-package/mlkem-native", role: "ML-KEM assembly with HOL Light proofs" },
			{ name: "HACL* and Vale", href: "https://github.com/hacl-star/hacl-star", role: "Vale’s proven x86-64 AES-GCM assembly" },
			{ name: "fiat-crypto", href: "https://github.com/mit-plv/fiat-crypto", role: "field arithmetic synthesized with its proofs" },
			{ name: "aws-lc-verification", href: "https://github.com/awslabs/aws-lc-verification", role: "SAW and NSym proofs of SHA-512" },
			{ name: "curve25519-dalek proofs", href: "https://github.com/Beneficial-AI-Foundation/curve25519-dalek-fork", role: "the Beneficial AI Foundation’s Lean proofs of curve25519-dalek, for X25519 and Ed25519 without assembly" },
		],
	},
	{
		name: "Instruction models",
		lead: "A proof about assembly is only as good as its model of the CPU, so we run the models against real hardware.",
		tools: [
			{ name: "Sail", href: "https://github.com/rems-project/sail-arm", role: "Arm’s architecture specification, against which we prove some AArch64 instruction models" },
			{ name: "Intel SDE", href: "https://www.intel.com/content/www/us/en/developer/articles/tool/software-development-emulator.html", role: "runs x86-64 extensions our machines lack" },
			{ name: "QEMU", href: "https://www.qemu.org/", role: "runs the other architectures" },
		],
	},
	{
		name: "Constant time",
		lead: "No branch, memory address or variable-time instruction may depend on a secret, except Argon2id's data-dependent addressing, which RFC 9106 specifies.",
		tools: [
			{ name: "Valgrind", href: "https://valgrind.org/", role: "fails any test whose branches or addresses depend on a marked secret (ctgrind)" },
			{ name: "BINSEC", href: "https://github.com/binsec/binsec", role: "explores each harness symbolically, for every secret value at once" },
			{ name: "Trace comparison", href: testing("testing"), role: "compares Intel SDE and QEMU traces for two secrets, for code Valgrind cannot run" },
			{ name: "Instruction scan", href: testing("testing"), role: "scans release builds for variable-time instructions" },
		],
	},
	{
		name: "Test vectors",
		lead: "Published known-answer tests, run on every CPU tier and the portable backend.",
		tools: [
			{ name: "Wycheproof", href: "https://github.com/C2SP/wycheproof", role: "edge cases and known attacks for most primitives" },
			{ name: "NIST ACVP and CAVP", href: "https://github.com/usnistgov/ACVP-Server", role: "the validation program’s sample sets" },
			{ name: "CCTV", href: "https://github.com/C2SP/CCTV", role: "community vectors, including ML-KEM’s accumulated tests" },
			{ name: "aws-lc and BoringSSL", href: testing("vector-suites"), role: "their test files for the algorithms Rind supports" },
		],
	},
	{
		name: "Differential testing",
		lead: "Every primitive is compared with aws-lc-rs where it has the algorithm, and with an implementation that shares no code with Rind’s path.",
		tools: [
			{ name: "aws-lc-rs", href: "https://github.com/aws/aws-lc-rs", role: "decides what to accept and reject" },
			{ name: "RustCrypto", href: "https://github.com/RustCrypto", role: "independent oracles for most primitives" },
			{ name: "libcrux", href: "https://github.com/cryspen/libcrux", role: "independent oracles for X25519, Ed25519 and P-256" },
			{ name: "cargo-fuzz", href: "https://github.com/rust-fuzz/cargo-fuzz", role: "fuzzes each comparison weekly, then replays the corpus on every CPU tier" },
			{ name: "Lean spec fuzzing", href: testing("lean-spec-fuzzing"), role: "fuzzes Rind against the executable Lean specifications" },
		],
	},
	{
		name: "Memory safety",
		lead: "Hostile keys, signatures and ciphertexts must return an error, never crash or read out of bounds.",
		tools: [
			{ name: "Miri", href: "https://github.com/rust-lang/miri", role: "finds undefined behavior in the portable backend, including on big-endian and 32-bit targets" },
			{ name: "AddressSanitizer", href: testing("sanitizers"), role: "catches out-of-bounds and freed accesses in the native backends’ Rust" },
			{ name: "ThreadSanitizer", href: testing("sanitizers"), role: "catches data races" },
			{ name: "Guard pages", href: testing("testing"), role: "fault any assembly access outside a caller’s buffer" },
			{ name: "Clippy", href: "https://github.com/rust-lang/rust-clippy", role: "panic lints reject unchecked indexing, unwraps and explicit panics" },
		],
	},
	{
		name: "Zeroing",
		lead: "Keys are wiped when dropped.",
		tools: [
			{ name: "Zeroing tests", href: `${repoUrl}/blob/main/rind-tests/tests/zeroing.rs`, role: "fail on any byte a dropped key leaves nonzero" },
			{ name: "Heap scratch tests", href: `${repoUrl}/blob/main/rind-tests/tests/heap_scratch.rs`, role: "fail on freed memory that varies with the private key" },
		],
	},
	{
		name: "Supply chain",
		lead: "Every dependency version needs an audit, a trusted publisher or a recorded exemption before it builds.",
		tools: [
			{ name: "cargo-vet", href: "https://github.com/mozilla/cargo-vet", role: "tracks an audit or exemption for every dependency" },
			{ name: "cargo-deny", href: "https://github.com/EmbarkStudios/cargo-deny", role: "checks licenses, security advisories, banned crates and sources" },
			{ name: "cargo-semver-checks", href: "https://github.com/obi1kenobi/cargo-semver-checks", role: "catches breaking API changes" },
		],
	},
];

export const certificationTitle = "Not FIPS 140-3 certified";
export const certification = `Rind has no FIPS 140-3 validation and has had no independent security audit. Validation is expensive. If your organization needs it, [please sponsor it](${builtBy.href}).`;

export const sources = `[How each primitive is tested](${testing("primitives")}) · [Security review](${ref("audit")}) · [Report a vulnerability](${ref("security")})`;

export const rigor: Page = {
	path: "/rigor",
	title,
	answers: "Every tool that checks Rind: proofs, instruction models, constant-time analysis, test vectors, differential testing and fuzzing, memory safety, zeroing and supply chain, and its certification status.",
	markdown: () =>
		[
			`# ${title}`,
			intro,
			...groups.map(
				({ name, lead, tools }) =>
					`## ${name}\n\n${lead}\n\n${tools.map((t) => `- [${t.name}](${t.href}): ${t.role}`).join("\n")}`,
			),
			`## ${certificationTitle}`,
			certification,
			sources,
		].join("\n\n") + "\n",
};
