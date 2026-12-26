#!/usr/bin/env bash
# As docs.rs runs rustdoc: with `cfg(docsrs)`, whose `doc_cfg` feature needs a
# nightly compiler or this variable. Set for rustdoc alone, since a change to
# it rebuilds every dependency whose build script reads it.
RUSTC_BOOTSTRAP=1 exec rustdoc --cfg docsrs "$@"
