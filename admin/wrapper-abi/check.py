#!/usr/bin/env python3
"""Cross-check the pilot's ABI, secrecy, and BINSEC descriptors.

This is intentionally a small, non-trusted checker.  It prevents a contract
from drifting silently while the Lean and Rust canary checks remain the
authoritative proofs and tests of their own layers.
"""

import pathlib
import re
import runpy
import sys
import importlib.util

ROOT = pathlib.Path(__file__).resolve().parents[2]


def _fail(message):
    raise ValueError(f"wrapper-abi: {message}")


def _canary_calls():
    source = (ROOT / "rind/src/low/abi_inventory.rs").read_text()
    calls = {}
    for name in ("vg_chacha20_init", "vg_chacha20_apply_neon", "vg_chacha20_apply_sve2"):
        matches = re.findall(rf"abi::call!\(unsafe extern \"C\" {name},([\s\S]*?)\);", source)
        if len(matches) != 1:
            _fail(f"{name}: expected one low::abi::call! canary entry, found {len(matches)} asm calls")
        args = [arg.strip() for arg in matches[0].split(",") if arg.strip()]
        calls[name] = {"args": len(args), "calling_conv": "C"}
    return calls


def _contract_rows():
    source = (ROOT / "admin/ct-binsec").read_text()
    # ct-binsec is an executable script and calls main unconditionally.  Load
    # its descriptor declarations without launching a build or BINSEC.
    prefix = source.rsplit("\nmain()\n", 1)[0]
    ct = {}
    exec(compile(prefix, str(ROOT / "admin/ct-binsec"), "exec"), ct)
    return ct["CONTRACTS"]["aarch64"]["ct_binsec_chacha20_vg"]


def check_pilot(*, ranges=None, metadata=None, outputs=None, canaries=None, contracts=None):
    family = runpy.run_path(str(ROOT / "admin/wrapper-abi/families/Aarch64/VgChaCha20.py"))
    ranges = family["PUBLIC_RANGES"] if ranges is None else ranges
    metadata = family["PUBLIC_METADATA"] if metadata is None else metadata
    outputs = family["OUTPUT_LENGTHS"] if outputs is None else outputs
    canaries = _canary_calls() if canaries is None else canaries
    contracts = _contract_rows() if contracts is None else contracts
    manifest_spec = importlib.util.spec_from_file_location("wrapper_abi_manifest", ROOT / "admin/wrapper-abi/manifest.py")
    manifest = importlib.util.module_from_spec(manifest_spec)
    manifest_spec.loader.exec_module(manifest)
    ranges = {
        name: manifest.public_ranges(args=len(entries), ranges=entries)
        for name, entries in ranges.items()
    }
    expected = {"vg_chacha20_init", "vg_chacha20_apply_neon", "vg_chacha20_apply_sve2"}
    if set(ranges) != expected or set(metadata) != expected or set(outputs) != expected:
        _fail("pilot descriptor names do not match the three AArch64 routines")
    if set(canaries) != expected or set(contracts) != expected:
        _fail("pilot routines are missing from canaries or CONTRACTS")
    for name in sorted(expected):
        kinds, contract_outputs, leaked = contracts[name]
        if canaries[name] != {"args": len(kinds), "calling_conv": "C"}:
            _fail(f"{name}: calling convention or argument count drifted")
        if len(ranges[name]) != len(kinds):
            _fail(f"{name}: public range count does not match ABI arguments")
        actual_leaked = tuple((arg, off, length) for arg, entries in enumerate(ranges[name])
                              for off, length in entries)
        if actual_leaked != tuple(leaked):
            _fail(f"{name}: public byte ranges differ from ct-binsec observations")
        actual_outputs = tuple(outputs[name])
        if actual_outputs != tuple(contract_outputs):
            _fail(f"{name}: output lengths differ from ct-binsec contract")
        pointer_args = tuple(i for i, kind in enumerate(kinds) if kind == "ptr" or isinstance(kind, int))
        length_args = tuple(i for i, kind in enumerate(kinds) if kind == "len")
        if metadata[name] != {"pointer_args": pointer_args, "length_args": length_args}:
            _fail(f"{name}: public pointer/length metadata differs from ct-binsec ABI")
    return True


if __name__ == "__main__":
    try:
        check_pilot()
    except ValueError as error:
        sys.exit(str(error))
