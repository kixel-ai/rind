// What checks each operation's constant time on each host, which the coverage
// page shows under its proof mark. benchmarks/constant-time.toml holds the
// statuses, and admin/constant_time.py what each means.
import { report } from "./benchmarks";
import { repoUrl } from "./repo";

export type CtStatus = "proven" | "unaudited" | "tested" | "exception" | "public" | "unchecked";

export interface ConstantTime {
	rule: string;
	statuses: Record<CtStatus, { text: string; meaning: string }>;
	entries: {
		status: CtStatus;
		// The repository file and anchor that lists the checks, and the primitive it lists.
		evidence: string;
		primitive: string;
		// What an exception's standard requires.
		note?: string;
	}[];
}

export interface Badge {
	status: CtStatus;
	text: string;
	title: string;
	// The evidence, where there is some.
	href?: string;
}

const { rule, statuses, entries } = report.constant_time;
export { rule };

// What a badge says: an operation without a secret has no constant time to check.
const text = (status: CtStatus) => (status === "public" ? statuses[status].text : `CT ${statuses[status].text}`);

// The badge for an entry's index, or for null, which nothing checks.
export function badge(index: number | null): Badge {
	if (index === null) return { status: "unchecked", text: text("unchecked"), title: `Constant time: ${statuses.unchecked.meaning}` };
	const { status, evidence, primitive, note } = entries[index];
	return {
		status,
		text: text(status),
		title: `Constant time: ${note ?? statuses[status].meaning}${status === "public" ? "" : ` See ${primitive}’s checks.`}`,
		...(status === "public" ? {} : { href: `${repoUrl}/blob/main/${evidence}` }),
	};
}

// An operation's badge on a host, by its index in the report, or undefined where the host doesn't run it.
export function badgeFor(operation: string, host: number): Badge | undefined {
	const index = report.hosts[host].constant_time[operation];
	return index === undefined ? undefined : badge(index);
}

const used = new Set(report.hosts.flatMap((h) => Object.values(h.constant_time).map((i) => badge(i).status)));
export const legend: [string, string][] = (Object.keys(statuses) as CtStatus[])
	.filter((status) => used.has(status))
	.map((status) => [text(status), statuses[status].meaning]);
