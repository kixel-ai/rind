// admin/'s logo, served from the site for the adapters' READMEs and docs.
import type { APIRoute } from "astro";
import { bytes } from "../lib/repo";

export const GET: APIRoute = () => new Response(bytes("admin/logo.png"), { headers: { "Content-Type": "image/png" } });
