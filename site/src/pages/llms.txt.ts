// The index an agent reads first, in llmstxt.org's format: each page's
// Markdown twin and what it answers.
import type { APIRoute } from "astro";
import { llmsText } from "../lib/llms";
import { pages } from "../lib/pages";

export const GET: APIRoute = async () =>
	new Response(await llmsText(pages), { headers: { "Content-Type": "text/plain; charset=utf-8" } });
