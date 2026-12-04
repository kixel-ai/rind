# [S] Report Bun.WebView stalls upstream if approved

## Goal

The maintainer decides whether to report Bun.WebView's Chrome renderer crash and click timeout behavior upstream. Record the choices and reasons in this quest's history.

## Plan

The site check hung for 44 minutes before cancellation. [rind's proposed workaround](https://github.com/kixel-ai/rind/pull/1171) bounds its calls with an outer deadline and handles `Inspector.targetCrashed`. The maintainer asked to verify the bug on the latest stable Bun before sending anything upstream. [Maintainer decision](https://github.com/kixel-ai/rind/pull/1171#issuecomment-7251931701)

The original run used Bun 1.4.4+38afee6c8 and Chromium 157.0.8103.78 on Linux x64. On 2026-12-02, the rerun used Bun 1.4.5+a7733435c and Chrome for Testing 158.0.8127.91 on Windows x64. On 2026-12-03, it was rerun with Bun 1.4.5+a7733435c, still the latest stable release, and Chrome for Testing 158.0.8127.107 on Linux x64, with the same results. [Bun release](https://github.com/oven-sh/bun/releases/tag/bun-v1.4.5) · [Chrome for Testing versions](https://googlechromelabs.github.io/chrome-for-testing/)

- After `Inspector.targetCrashed`, the in-flight `evaluate()`, `cdp("Page.crash")`, and a subsequent `click("#b", { timeout: 1000 })` were still pending 10 seconds later. Each deadline starts when the event arrives, so the evaluate that never settles on its own shows Bun did not reject it on the crash.
- While a synchronous local request blocked the page's main thread for 13 seconds, a click with a 1-second timeout and an evaluation were still pending at 10 seconds. The evaluation resolved when the page resumed, and the click rejected roughly a second later. The healthy-page click rejected after about 1 second.
- Searched oven-sh/bun issues for `WebView` with `crash`, `pending`, `hang`, and `timeout`. The exact renderer-crash behavior is described in a fix PR closed as stale without merging. The open click issue covers absent animation frames, and its proposed fix uses a page-side timer, which also has to wait for a blocked main thread. [Renderer crash PR](https://github.com/oven-sh/bun/pull/42159) · [Click timeout issue](https://github.com/oven-sh/bun/issues/46146) · [Click timeout PR](https://github.com/oven-sh/bun/pull/46368)
- Bun's docs describe selector actionability as page-side polling via `requestAnimationFrame` and say `click()` rejects within the supplied timeout. They specify rejection when the browser subprocess dies. A tab's renderer can crash while that subprocess remains alive, and the docs give no settlement rule for that event. Bun 1.4.5's Chrome backend rejects the view's pending work on `Target.detachedFromTarget` and forwards `Inspector.targetCrashed` as an event. [WebView docs](https://bun.com/docs/runtime/webview) · [Bun 1.4.5 Chrome backend](https://github.com/oven-sh/bun/blob/bun-v1.4.5/src/runtime/webview/ChromeBackend.cpp)

oven-sh/bun is outside [the orgs AGENTS.md lists](/AGENTS.md#development): whichever option the maintainer picks below, an agent posts there only final text the maintainer approved.

### Reproduction

Point `BUN_CHROME_PATH` at the Chrome for Testing executable, save this as `repro.ts`, and run `bun repro.ts`. The script serves a page on loopback and uses a disposable Chrome instance.

```ts
import { platform, arch } from "node:os";

function observe<T>(operation: Promise<T>, timeout = 10_000): Promise<string> {
  return new Promise((resolve) => {
    const started = performance.now();
    const finish = (outcome: string) => {
      clearTimeout(timer);
      resolve(`${outcome} after ${Math.round(performance.now() - started)} ms`);
    };
    const timer = setTimeout(() => finish("still pending"), timeout);
    operation.then(
      (value) => finish(`resolved: ${JSON.stringify(value)}`),
      (error) => finish(`rejected: ${error}`),
    );
  });
}

function deadline<T>(operation: Promise<T>, name: string): Promise<T> {
  let timer!: ReturnType<typeof setTimeout>;
  const limit = new Promise<never>((_, reject) => {
    timer = setTimeout(() => reject(new Error(`${name} exceeded 10 s`)), 10_000);
  });
  return Promise.race([operation, limit]).finally(() => clearTimeout(timer));
}

const blocked = Promise.withResolvers<void>();
const evaluating = Promise.withResolvers<void>();
const server = Bun.serve({
  hostname: "127.0.0.1",
  port: 0,
  idleTimeout: 20,
  async fetch(request) {
    switch (new URL(request.url).pathname) {
      case "/block":
        blocked.resolve();
        await Bun.sleep(13_000);
        return new Response("unblocked");
      case "/evaluating":
        evaluating.resolve();
        return new Response("started");
      default:
        return new Response("<button id=b>button</button>", {
          headers: { "content-type": "text/html" },
        });
    }
  },
});
const page = server.url.href;

function open() {
  return new Bun.WebView({ backend: { type: "chrome", url: false, argv: ["--no-sandbox"] } });
}

try {
  console.log(`Bun ${Bun.revision} ${platform()} ${arch()}`);
  {
    using view = open();
    await deadline(view.navigate(page), "busy navigation");
    console.log("Chrome:", await deadline(view.cdp("Browser.getVersion"), "Browser.getVersion"));
    console.log("healthy: click with timeout 1000:", await observe(view.click("#missing", { timeout: 1000 })));

    await deadline(view.evaluate(`void setTimeout(() => {
      const request = new XMLHttpRequest();
      request.open("GET", "/block", false);
      request.send();
    }, 0)`), "schedule block");
    await deadline(blocked.promise, "renderer entered synchronous request");
    const click = view.click("#missing", { timeout: 1000 });
    const evaluate = view.evaluate("1 + 1");
    const [clickOutcome, evalOutcome] = await Promise.all([observe(click), observe(evaluate)]);
    console.log("busy: click with timeout 1000:", clickOutcome);
    console.log("busy: evaluate:", evalOutcome);
    const [clickAfter, evaluateAfter] = await Promise.all([observe(click, 6_000), observe(evaluate, 6_000)]);
    console.log("busy: click once renderer resumes:", clickAfter);
    console.log("busy: evaluate once renderer resumes:", evaluateAfter);
  }

  {
    using view = open();
    await deadline(view.navigate(page), "crash navigation");
    const crashed = Promise.withResolvers<void>();
    view.addEventListener("Inspector.targetCrashed", () => {
      console.log("crash: Inspector.targetCrashed received");
      crashed.resolve();
    });
    await deadline(view.cdp("Inspector.enable"), "Inspector.enable");
    // Each deadline starts when the crash event arrives; earlier settlement would show as 0 ms.
    const evaluate = view.evaluate(`new Promise(() => { void fetch("/evaluating"); })`);
    evaluate.catch(() => {});
    await deadline(evaluating.promise, "renderer entered pending evaluate");
    const crash = view.cdp("Page.crash");
    crash.catch(() => {});
    await deadline(crashed.promise, "Inspector.targetCrashed");
    const evaluateOutcome = observe(evaluate);
    const crashOutcome = observe(crash);
    const clickOutcome = observe(view.click("#b", { timeout: 1000 }));
    console.log("crash: pending evaluate:", await evaluateOutcome);
    console.log("crash: Page.crash:", await crashOutcome);
    console.log("crash: later click with timeout 1000:", await clickOutcome);
  }
} finally {
  server.stop(true);
}
```

Output on Linux x64 with Bun 1.4.5+a7733435c and Chrome for Testing 158.0.8127.107, with version output omitted. The Windows x64 run on 2026-12-02 gave the same outcomes, though it timed the crash calls from their start rather than from the event.

```text
healthy: click with timeout 1000: rejected: Error: timeout waiting for '#missing' to be actionable after 1023 ms
busy: click with timeout 1000: still pending after 10000 ms
busy: evaluate: still pending after 10000 ms
busy: click once renderer resumes: rejected: Error: timeout waiting for '#missing' to be actionable after 4004 ms
busy: evaluate once renderer resumes: resolved: 2 after 3003 ms
crash: Inspector.targetCrashed received
crash: pending evaluate: still pending after 10000 ms
crash: Page.crash: still pending after 10000 ms
crash: later click with timeout 1000: still pending after 10000 ms
```

### Draft issue for oven-sh/bun

> **Bun.WebView Chrome renderer crash leaves evaluate, cdp and click pending**
>
> On Bun 1.4.5+a7733435c with Chrome for Testing 158.0.8127.107 (Linux x64), pending work on a WebView stays pending after that view receives `Inspector.targetCrashed`. The browser subprocess remains alive.
>
> In the crash section of the attached `repro.ts`, start an evaluation that waits on a promise, call `view.cdp("Page.crash")`, and wait for `Inspector.targetCrashed` before calling `view.click("#b", { timeout: 1000 })`. All three calls are still pending 10 seconds after the event.
>
> Expected behavior is for Bun to reject in-flight renderer work when it receives the crash event and for a subsequent click on that renderer to fail promptly.
>
> [The closed renderer-crash PR](https://github.com/oven-sh/bun/pull/42159) describes the same failure and proposes settling the pending work on the crash event. A site check using WebView stayed hung for 44 minutes before the CI job was cancelled.

### Draft comment on the existing click issue

> I observed a related case on Bun 1.4.5+a7733435c with Chrome for Testing 158.0.8127.107 on Linux x64 (and 158.0.8127.91 on Windows x64). With the renderer's main thread blocked in a synchronous request to a loopback server for 13 seconds, `click("#missing", { timeout: 1000 })` was still pending after 10 seconds. The same call on a healthy page rejected after about 1 second. The evaluation resolved when the page resumed, and the click rejected roughly a second later. A page-side timer would also wait for the main thread to resume in this case. The attached `repro.ts` uses a bounded request delay.

## Waiting

- Maintainer: how should the latest renderer-crash reproduction be shared with oven-sh/bun?
  - File the drafted issue (Recommended) - the matching fix PR was closed without merging, and a new issue gives upstream an open place to track the current failure
  - Draft a comment on the closed fix PR for the maintainer to approve before posting - the previous investigation and fix stay together
  - Keep the findings in rind - the site check has a proposed local workaround
- Maintainer: should we add the busy-renderer reproduction to the existing oven-sh/bun click timeout issue?
  - Post the drafted comment (Recommended) - it gives upstream a case where a page-side timer also waits
  - Leave the existing issue as is - the current report focuses on a renderer that can run timers but produces no frames

## Related

- [Upstream reports](/quest/m2/upstream-reports.md) - tracks the separate batch of reports from `UPSTREAM.md`
