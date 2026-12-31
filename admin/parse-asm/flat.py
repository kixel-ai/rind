"""Emit whole SysV functions for the x86 scalar multiplication pilot."""

import re
import subprocess
import sys
from pathlib import Path

from driver import generated
from parse import unroll_repeats

ROOT = Path(__file__).resolve().parents[2]
S2N = ROOT / ".tmp/upstream/s2n-bignum-fork"


def instructions(path, name):
    # Use the ELF spelling everywhere. Numeric local labels and Rust sym
    # operands let LLVM supply the Mach-O and COFF symbol spellings.
    text = subprocess.check_output(
        ["cpp", "-P", "-undef", "-D__linux__", "-D__ELF__", "-DWINDOWS_ABI=0",
         f"-I{S2N}/include", path],
        text=True,
    )
    body = text.split(f"\n{name}:\n", 1)[1].split(".section", 1)[0]
    alias = name.replace("x25519base", "x25519base_byte") + ":"
    code = []
    for line in unroll_repeats(body.replace(";", "\n").splitlines()):
        line = line.strip()
        if not line or line.startswith((".cfi_", ".size ", ".type ")) or line == alias:
            continue
        if line == ".byte 0xf3,0x0f,0x1e,0xfa":
            line = "endbr64"
        if line.startswith("."):
            raise ValueError(f"{path}: unexpected directive {line}")
        code.append(line)
    if code[0] != "endbr64" or code[-1] != "ret":
        raise ValueError(f"{path}: missing landing pad or return")

    labels = [s[:-1] for s in code if s.endswith(":")]
    numbers = {label: str(i) for i, label in enumerate(labels, 20)}
    seen = set()

    def reference(match):
        label = match[0]
        return numbers[label] + ("b" if label in seen else "f")

    for line in code:
        if line.endswith(":"):
            seen.add(line[:-1])
            yield numbers[line[:-1]] + ":"
        else:
            line = re.sub(r"\bL\w+", reference, line)
            yield "    " + line.replace(name + "_constant", "{" + name + "_constant}")


def table(text, symbol):
    """Keep the precomputation comments beside the words they describe."""
    lines = []
    count = 0
    for line in text.split(f"S2N_BN_SYMBOL({symbol}):", 1)[1].splitlines():
        line = line.strip()
        if line.startswith("//"):
            lines.append("    " + line)
        elif line:
            word = re.fullmatch(r"\.quad\s+(0x[0-9a-fA-F]+)", line)
            if not word:
                raise ValueError(f"{symbol}: unexpected table entry {line}")
            lines.append(f"    {word[1]},")
            count += 1
    return (
        '\n#[expect(non_upper_case_globals, reason = "upstream table symbol")]\n'
        f"pub(super) static {symbol}: [u64; {count}] = [\n"
        + "\n".join(lines) + "\n];\n"
    )


def emit(family, name, result, scalar, point=None):
    source = f"x86/{family}/{name}.S"
    text = (S2N / source).read_text()
    header = text.split("#include", 1)[0]
    module = ROOT / "rind/src/low/x86_64" / name
    params = [("res", result), ("scalar", scalar)]
    if point:
        params.append(("point", point))
    args = ", ".join(arg for arg, _ in params)
    signature = ", ".join(
        f"{arg}: &{'mut ' if arg == 'res' else ''}[u64; {size}]" for arg, size in params
    )
    pointers = signature.replace("&mut ", "*mut ").replace("&", "*const ")
    operand = data = ""
    if family == "curve25519":
        symbol = name + "_constant"
        base = name.removesuffix("_alt")
        if base == name:
            data = table(text, symbol)
            operand = f", {symbol} = sym {symbol}"
        else:
            operand = f", {symbol} = sym super::{base}::{base}_constant"

    # Exercise the call through asm_call!'s ABI trampoline, including the
    # alternative implementation on machines with ADX and BMI2.
    guard = "" if name.endswith("_alt") else """
    if !(std::arch::is_x86_feature_detected!("adx") && std::arch::is_x86_feature_detected!("bmi2")) {
        return;
    }"""
    zeros = ", ".join(
        f"&{'mut ' if arg == 'res' else ''}crate::low::abi::Aligned([0; {size}]).0"
        for arg, size in params
    )
    with generated(str(module) + ".s") as asm, generated(str(module) + ".rs") as rust:
        print("// generated source. do not edit.", *header.splitlines()[:2], sep="\n", file=asm)
        print(*instructions(S2N / source, name), sep="\n", file=asm)
        rust.write(f'''// generated source. do not edit.
{header}// Transliterated from s2n-bignum's {source}.
pub(crate) fn {name}({signature}) {{
    // SAFETY: The arrays cover all reads and writes and the output is
    // disjoint. Dispatch checks BMI2 and ADX for the accelerated variant.
    unsafe {{ asm_call!(unsafe extern "sysv64" {name}_asm({args})) }}
}}

#[unsafe(naked)]
unsafe extern "sysv64" fn {name}_asm({pointers}) {{
    core::arch::naked_asm!(include_str!("{name}.s"){operand});
}}
{data}
#[cfg(all(test, rind_abi_check, rind_std))]
#[test]
fn abi() {{{guard}
    {name}({zeros});
}}
''')
        rust.close()
        subprocess.run(["rustfmt", rust.name], check=True)


if __name__ == "__main__":
    pilots = {
        "p256": ("p256", "p256_scalarmul", 8, 4, 8),
        "p384": ("p384", "p384_montjscalarmul", 18, 6, 18),
        "p521": ("p521", "p521_jscalarmul", 27, 9, 27),
        "x25519": ("curve25519", "curve25519_x25519base", 4, 4),
        "ed25519": ("curve25519", "edwards25519_scalarmulbase", 8, 4),
    }
    for driver in sys.argv[1:] or pilots:
        if driver in pilots:
            family, name, *sizes = pilots[driver]
            # curve25519_x25519base_alt stays inline asm! (driver.x25519.py). See
            # UPSTREAM.md, "s2n-bignum's `curve25519_x25519base_alt` theorems overstate its length".
            for suffix in ("",) if driver == "x25519" else ("", "_alt"):
                emit(family, name + suffix, *sizes)
