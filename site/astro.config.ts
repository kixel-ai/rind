import path from "node:path";
import svelte from "@astrojs/svelte";
import { defineConfig } from "astro/config";
import { covers, origin, root, sources } from "./src/lib/repo";

export default defineConfig({
	site: origin,
	output: "static",
	// `/` writes index.html, and a later `/from/ring` writes from/ring.html,
	// beside its twin from/ring.md.
	build: { format: "file" },
	integrations: [svelte()],
	devToolbar: { enabled: false },
	// The browser refuses anything not from the site itself. Astro writes the
	// policy as a <meta> on each page, adding the hashes of its inline scripts
	// and styles. scripts/check.ts checks the policy on every page.
	security: {
		csp: { directives: ["default-src 'self'", "base-uri 'none'", "form-action 'none'"] },
	},
	vite: {
		plugins: [
			{
				// The dev server watches only site/, and the modules that read a
				// repository file keep what they read, so a change to one re-runs
				// them all and reloads the page.
				name: "repo-sources",
				configureServer(server) {
					const files = sources.map((f) => path.join(root, f));
					server.watcher.add(files);
					server.watcher.on("change", (file) => {
						const relative = path.relative(root, file).split(path.sep).join("/");
						if (!covers(sources, relative)) return;
						for (const env of Object.values(server.environments)) env.moduleGraph.invalidateAll();
						server.ws.send({ type: "full-reload" });
					});
				},
			},
		],
	},
});
