import { expect, spyOn, test } from "bun:test";
import { published, untar } from "./registry";

// One ustar entry: a 512-byte header, then the body padded to 512.
function entry(name: string, body: string, size = body.length.toString(8).padStart(11, "0")): Uint8Array {
	const header = new Uint8Array(512);
	const put = (text: string, at: number) => header.set(new TextEncoder().encode(text), at);
	put(name, 0);
	put(`${size}\0`, 124);
	header[156] = 0x30;
	const data = new Uint8Array(Math.ceil(body.length / 512) * 512);
	data.set(new TextEncoder().encode(body));
	return Uint8Array.from([...header, ...data]);
}
const archive = (...entries: Uint8Array[]) => Uint8Array.from([...entries.flatMap((e) => [...e]), ...new Uint8Array(1024)]);

test("untar reads the wanted file after others", () => {
	const tar = archive(entry("x/Cargo.toml", "a".repeat(600)), entry("x/README.md", "# Hi\n"));
	expect(untar(tar, "x/README.md")).toBe("# Hi\n");
});

test("untar says a missing file is missing", () => {
	expect(untar(archive(entry("x/Cargo.toml", "a")), "x/README.md")).toBeUndefined();
});

test("untar calls a size that is not octal a corrupt archive", () => {
	expect(() => untar(archive(entry("x/Cargo.toml", "a", "zzzz"), entry("x/README.md", "b")), "x/README.md")).toThrow(
		"the crate archive is corrupt",
	);
});

test("published describes the newest non-yanked stable release without fetching an archive", async () => {
	const fetch = spyOn(globalThis, "fetch").mockResolvedValueOnce(new Response([
		{ vers: "1.4.0", yanked: false, features: { default: ["a"], a: [] }, features2: { b: ["dep:b"] }, rust_version: "1.90" },
		{ vers: "1.5.0", yanked: true },
		{ vers: "1.6.0-rc.1", yanked: false },
		{ vers: "1.2.0", yanked: false },
	].map((entry) => JSON.stringify(entry)).join("\n")));
	try {
		const want = { version: "1.4.0", features: { default: ["a"], a: [], b: ["dep:b"] }, msrv: "1.90" };
		expect(await published("fixture-rind")).toEqual(want);
		expect(await published("fixture-rind")).toEqual(want);
		expect(fetch).toHaveBeenCalledTimes(1);
		expect(fetch.mock.calls[0]?.[0]).toBe("https://index.crates.io/fi/xt/fixture-rind");
	} finally {
		fetch.mockRestore();
	}
});
