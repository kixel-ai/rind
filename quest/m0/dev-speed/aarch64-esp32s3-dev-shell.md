# [XS] Skip the esp32s3 poly1305 task where the flake has no esp32s3 shell

## Goal

`just ci` passes on an aarch64-linux host: `esp32s3-poly1305` currently fails there with "flake does not provide attribute `devShells.aarch64-linux.esp32s3`" (found while running `just ci` for [kixel-ai/rind#1898](https://github.com/kixel-ai/rind/pull/1898)), so the task either runs on a system that has the shell or is not selected where the flake lacks it.

## Plan

- Check which systems `flake.nix` defines `esp32s3` for and where `quest.toml` selects `esp32s3-poly1305`; restrict the task to those hosts, or add the shell for aarch64-linux if its toolchain exists there.
