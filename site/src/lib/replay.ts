// Whether Rind's proofs still pass their scheduled rechecks on main.
// `admin/replay_status.py` reads the runs from GitHub and decides, and
// `admin/bench-report` turns Rind's ✓s to ? where it says so. A build that
// didn't ask GitHub, such as a local one, says that instead.
import { link } from "./markdown";
import { repoUrl } from "./repo";

export interface Run {
	commit: string;
	date: string;
	url: string;
}

export interface Replay {
	// `stale` after one recheck that didn't pass, `demoted` after two.
	state: "fresh" | "stale" | "demoted";
	failures: number;
	// The newest recheck that passed: a nightly check or Sunday's full replay.
	passed: Run | null;
	// The newest that passed in full, HOL Light included.
	full: Run | null;
	// The newest that didn't pass and that no later one has cleared.
	failed: Run | null;
	// nanoda and con-leche's own weekly run.
	kernels: { latest: (Run & { passed: boolean }) | null; passed: Run | null };
}

const runs = (workflow: string) => `${repoUrl}/actions/workflows/${workflow}`;
const at = (run: Run) => `on ${run.date} at ${link(`\`${run.commit.slice(0, 9)}\``, `${repoUrl}/commit/${run.commit}`)}`;

// When the proofs last passed, in Markdown.
function lastPassed({ passed, full }: Replay): string {
	if (passed === null) return "None has passed recently.";
	if (full?.url === passed.url) return `All of Rind’s proofs last ${link("passed", passed.url)} ${at(passed)}.`;
	const rest = full === null ? "No recent full recheck, HOL Light included, has passed." : `The full set, HOL Light included, last ${link("passed", full.url)} ${at(full)}.`;
	return `Rind’s nightly proof checks last ${link("passed", passed.url)} ${at(passed)}. ${rest}`;
}

// What the coverage page says of the proofs' last rechecks, in Markdown.
export function freshness(replay: Replay | null): string {
	if (replay === null) return `This build of the site doesn’t know when Rind’s proofs were last rechecked. ${link("See the weekly runs", runs("weekly.yml"))} or ${link("nightly runs", runs("nightly.yml"))}.`;
	const { state, failed } = replay;
	if (state === "fresh" || failed === null) return `**Rechecked on schedule.** ${lastPassed(replay)}`;
	if (state === "stale") return `**STALE.** A ${link("scheduled recheck", failed.url)} on ${failed.date} didn’t pass, and none since has cleared it. ${lastPassed(replay)}`;
	return `**DEMOTED.** Rind’s ✓ marks show as ? after at least two scheduled rechecks didn’t pass, including ${link("the latest", failed.url)} on ${failed.date}. The marks return once the proofs pass again. ${lastPassed(replay)}`;
}

// The same, only where the rechecks count against the marks, for pages that show them in passing.
export const warning = (replay: Replay | null): string | undefined =>
	replay === null || replay.state === "fresh" ? undefined : freshness(replay);

// The run that makes Rind's ✓s stale, if one does.
export const staleRun = (replay: Replay | null): Run | undefined =>
	replay?.state === "stale" ? (replay.failed ?? undefined) : undefined;

// What nanoda's own runs have shown, in Markdown.
export function kernels(replay: Replay | null): string {
	if (!replay?.kernels.latest) return `${link("See its runs", runs("nanoda.yml"))}`;
	const { latest, passed } = replay.kernels;
	if (latest.passed) return `Its ${link("latest run", latest.url)}, on ${latest.date}, passed`;
	const before = passed === null ? "It hasn’t passed yet" : `It last ${link("passed", passed.url)} on ${passed.date}`;
	return `${before}: its ${link("latest run", latest.url)}, on ${latest.date}, didn’t`;
}
