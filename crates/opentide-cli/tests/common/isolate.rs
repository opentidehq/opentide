//! Keeps git, and what runs it, to the test's own scratch folders:
//! `crates/testdata/git.rs`, which other crates' tests share, under the name
//! this crate's tests know it by.

#[path = "../../../testdata/git.rs"]
mod shared;

#[allow(unused_imports, reason = "each test binary uses part of the helpers")]
pub use shared::{ceilings, command, command_at, env, env_at, git, git_dated, git_output};
