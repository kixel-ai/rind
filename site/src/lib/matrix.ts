// The homepage groups related operations, like the comparison in MoQ's
// verified-garbage post. Every measured operation must have exactly one row.
import { cpuName, report } from "./benchmarks";
import { proofId } from "./verified";

const sections: Record<string, Record<string, RegExp>> = {
	"Symmetric encryption": {
		"AES-GCM": /^aes\d+-gcm/,
		"ChaCha20-Poly1305": /^chacha20poly1305\//,
		"XChaCha20-Poly1305": /^xchacha20poly1305\//,
		"QUIC headers": /^quic-header-protection\//,
	},
	"Hashes and key derivation": {
		"SHA-256": /^sha256\//,
		"SHA-512": /^sha512\//,
		"SHA-3": /^sha3-/,
		HMAC: /^hmac-/,
		HKDF: /^hkdf-/,
		Argon2id: /^argon2id-/,
	},
	"Public key": {
		X25519: /^x25519-/,
		Ed25519: /^ed25519-/,
		"P-256": /^p256-/,
		"P-384": /^p384-/,
		"P-521": /^p521-/,
		RSA: /^rsa\d+-/,
	},
	"Post-quantum": {
		"ML-KEM": /^mlkem\d+-/,
		"X-Wing": /^xwing-/,
		"ML-DSA": /^mldsa\d+-/,
		"SLH-DSA": /^slhdsa-/,
	},
	Protocols: {
		HPKE: /^hpke-/,
		"Blind RSA": /^blind-rsa/,
		"OPRF / VOPRF": /^v?oprf-/,
		ECVRF: /^vrf-/,
		"SPAKE2+": /^spake2plus-/,
	},
	"TLS 1.3 with rustls": {
		Handshakes: /^rustls-.*-handshake/,
		Transfers: /^rustls-bulk\//,
		Records: /^rustls-records\//,
	},
	"Apple silicon": {
		"DIT per call": /^dit-per-call\//,
	},
};

const timed = report.sections.flatMap((s) => s.operations).filter((op) => report.hosts.some((h) => op.id in h.times));
const groups = Object.entries(sections).map(([name, families]) => ({
	name,
	families: Object.entries(families).map(([label, pattern]) => ({
		label,
		operations: timed.filter((op) => pattern.test(op.id)),
	})),
}));
const rows = groups.flatMap((g) => g.families);
for (const op of timed) {
	if (rows.filter((row) => row.operations.includes(op)).length !== 1) {
		throw new Error(`Expected one homepage benchmark row for ${op.id}`);
	}
}

// Only ship the data the visitor can explore, leaving the proof texts,
// compiler versions, build costs and gap decisions on the detailed pages.
export const matrix = {
	groups,
	libraries: report.libraries.filter((l) => report.hosts.some((h) => h.libraries.includes(l.id))),
	hosts: report.hosts.map(({ name, cpu, date, libraries, times, proofs }) => ({
		name, cpu: cpuName(cpu), date, libraries, times, proofs,
	})),
	proofs: report.verified.map((v, i) => ({ status: v.status, href: `/verified#${proofId(i)}` })),
	marks: report.marks,
	bins: report.bins,
};
