# [XS] Isolate Dart source-build assets per deployment target configuration

## Goal

`rind-dart/hook/build.dart`'s `build_from_source` path returns a final native library inside the configuration-specific `input.outputDirectory` (never overwriting another configuration's cached asset in `outputDirectoryShared`) and invalidates Cargo cleanly when Android API levels or Apple deployment target versions change.

## Plan

- `rind-dart/hook/build.dart:140, 190-191, 223` currently returns `outputDirectoryShared/target/$target/release/<dylib>` directly as `CodeAsset.file`. Because Dart's `package:hooks` caches `BuildOutput` per configuration hash while `outputDirectoryShared` is shared across configurations, building two different `targetNdkApi` or Apple deployment versions overwrites the first configuration's cached artifact (and parallel flavor builds race on the same path).
- Keep Cargo's shared compilation cache in `outputDirectoryShared/target/` for fast incremental builds, then copy the built dylib into the configuration-specific `input.outputDirectory` and return that path in `CodeAsset.file` (matching standard `package:hooks` practice).
- Check Cargo invalidation for Apple deployment targets: Cargo's fingerprint tracks Android's `-Clink-arg=--target=...` automatically, but does not automatically invalidate when only `MACOSX_DEPLOYMENT_TARGET` or `IPHONEOS_DEPLOYMENT_TARGET` environment variables change. Pass the Apple minimum version through Cargo's linker arguments (e.g., `-Clink-arg=-m...version-min=...`) or separate per-target profiles/flags so Cargo actually relinks when the deployment target changes.
- Verify by building two configurations for the same architecture with different deployment minima, revisiting the first, and inspecting the bundled binary's minimum deployment version (`otool -l` / `vtool` on Apple or `readelf` / API check on Android).

## Closes

- [#1322](https://github.com/kixel-ai/rind/issues/1322)
