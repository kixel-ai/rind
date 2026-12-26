import { expect, test } from "bun:test";
import { axioms, axiomsPage, symbols, symbolsPage } from "./foundations";

test("symbol and axiom inventories are populated and linked", () => {
	expect(symbols.length).toBeGreaterThan(0);
	expect(symbolsPage.markdown()).toContain("# Symbol map");
	expect(axioms.length).toBeGreaterThan(0);
	expect(axioms.every((a) => a.name && a.classification && Array.isArray(a.dependent_operations))).toBe(true);
	expect(axiomsPage.markdown()).toContain("# Axiom index");
});
