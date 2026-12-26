#!/usr/bin/env bash
# Implementation for dispatch task cross.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:cross)
            # The tests too, in the shells whose C toolchain builds their
            # aws-lc-rs dev-dependency, so test code that only these targets
            # compile is checked before it lands. aarch64 in release, as
            # sh/qemu.sh explains: nixpkgs' cross gcc fails aws-lc's -O0 probes.
            # Those shells are Linux-only, so elsewhere the library alone.
            if [[ $(uname -s) == Linux ]]; then
                run sh/subshell.sh aarch64 -- cargo clippy -p rind -p rind-tests --all-targets --locked --release \
                    --target aarch64-unknown-linux-gnu -- --deny warnings
                run sh/subshell.sh armv7 -- cargo clippy -p rind -p rind-tests --all-targets --locked \
                    --target armv7-unknown-linux-gnueabihf -- --deny warnings
            else
                run cargo clippy -p rind --lib --locked --target aarch64-unknown-linux-gnu -- --deny warnings
                run cargo clippy -p rind --lib --locked --target armv7-unknown-linux-gnueabihf -- --deny warnings
            fi
            # The portable backend, forced on a target; an explicit target keeps
            # its builds apart from the host's, and its build scripts unflagged.
            local portable
            portable=$(<sh/portable.rustflags)
            CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS="$portable" \
                run cargo clippy -p rind --lib --locked --target x86_64-unknown-linux-gnu -- --deny warnings
            # And on a 32-bit target, whose Poly1305 and GHASH differ.
            CARGO_TARGET_ARMV7_UNKNOWN_LINUX_GNUEABIHF_RUSTFLAGS="$portable" \
                run cargo clippy -p rind --lib --locked --target armv7-unknown-linux-gnueabihf -- --deny warnings
            # wasm32 compiles on the portable backend; the browser target
            # needs getrandom's JavaScript source, WASI has its own.
            run cargo clippy -p rind --lib --locked --target wasm32-wasip2 -- --deny warnings
            run cargo clippy -p rind --lib --locked --target wasm32-unknown-unknown \
                --features getrandom/wasm_js -- --deny warnings
            # The library clippy never builds rind's test binaries for
            # wasm, whose `it` (its `cctv`) and `heap_scratch` carry
            # wasm-only code in place of aws-lc; the nightly `just wasm`
            # runs them.
            run cargo clippy -p rind-tests --test heap_scratch --test it --locked \
                --target wasm32-wasip2 -- --deny warnings
            # A target with no `std` for each architecture rind has assembly
            # for; x86_64's, which disables SSE2, runs the portable backend.
            # Without an OS getrandom has no source but the one its caller
            # supplies, which a library build need not link. Built as well as
            # linted, since codegen can fail where a check passes: on
            # x86_64-unknown-none, curve25519-dalek compiles its AVX2 backend,
            # which crashes LLVM there, unless the caller picks `serial`.
            # See UPSTREAM.md, "curve25519-dalek cannot compile without SSE".
            local rustflags
            # The last two have no compare-and-swap, on 32-bit Arm and RISC-V
            # (docs/platforms.md).
            for target in aarch64-unknown-none armv7a-none-eabi x86_64-unknown-none \
                thumbv6m-none-eabi riscv32imc-unknown-none-elf; do
                rustflags='--cfg getrandom_backend="custom"'
                [[ $target != x86_64* ]] || rustflags+=' --cfg curve25519_dalek_backend="serial"'
                RUSTFLAGS="$rustflags" \
                    run cargo clippy -p rind --lib --locked --target "$target" -- --deny warnings
                RUSTFLAGS="$rustflags --deny warnings" \
                    run cargo build -p rind --lib --locked --target "$target"
            done
            # Exercise the refusal without installing a second RISC-V target.
            # An unrelated build failure must not count as the expected error.
            if RUSTFLAGS='--cfg getrandom_backend="custom" -Ctarget-feature=-m' \
                run cargo check -p rind --lib --locked --target riscv32imc-unknown-none-elf \
                --color never 2>"$logs/no-m.log"; then
                echo "error: rind built for 32-bit RISC-V without M" >&2
                return 1
            fi
            if ! grep -qF 'error: rind needs a hardware multiply on 32-bit RISC-V' "$logs/no-m.log"; then
                cat "$logs/no-m.log" >&2
                return 1
            fi
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
