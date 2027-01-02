//! rind's integration tests, which `tests/` and `thumbv6m/` hold, and the examples
//! in the cookbook.
#![cfg_attr(target_os = "none", no_std)]

// The cookbook uses the default ml-dsa feature for its signing recipe.
#[cfg(all(doctest, feature = "ml-dsa"))]
#[doc = include_str!("../../docs/cookbook.md")]
mod cookbook {}
