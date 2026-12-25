//! Loading a Tide workspace once, in parallel, into the index the CLI, the
//! SDK, `serve`, MCP and the language server share (plan §4,
//! `opentide-workspace`; UC-2.1, #816).
//!
//! - [`root`]: where the workspace is (`--repo`, `OPENTIDE_REPO_ROOT`, the
//!   working directory, `.opentide/` or `objects/`, the git top level).
//! - [`config`]: the configuration, resolved once
//!   (`opentide_schema::configuration`) and shared immutably.
//! - [`discover`]: which files are objects (direct children of the
//!   `paths.toml` folders, `.yaml` and `.yml`, debug output left out; files in
//!   subfolders are listed as nested, #615).
//! - [`load`]: one file, read once and parsed once as YAML 1.2.
//! - [`index`]: objects by family and UUID, duplicates, load errors,
//!   references, signals and chaining.
//! - [`Workspace`]: the whole, with [`Workspace::invalidate`] for the hosts
//!   that keep it between runs; [`session`], workspaces kept warm between
//!   `serve`'s runs.
//!
//! - [`validate`]: every check of `opentide validate`, reported as
//!   [`Diagnostic`]s, the one finding type of the CLI, the SDK, MCP and the
//!   language server (UC-2.2).
//!
//! - [`views`]: the chains and the object page `opentide tui` shows (UC-3.6d).
//!
//! Every read goes through a [`FileSystem`]: [`OsFs`] on disk,
//! [`MemoryFs`] in memory. [`Stats`] counts the reads, parses and
//! configuration resolutions.
//!
//! Internal to opentide, with no stability promise: depend on the
//! [`opentide`](https://docs.rs/opentide) crate, its Rust SDK, instead.

#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#![cfg_attr(not(test), warn(clippy::disallowed_methods))]

pub mod catalogs;
pub mod catalogue;
pub mod config;
pub mod coverage;
pub mod diagnostic;
pub mod discover;
pub mod exclusions;
pub mod fields;
pub mod fix;
pub mod fs;
pub mod index;
pub mod info;
pub mod json_node;
pub mod lint;
pub mod load;
mod paths;
pub mod review;
pub mod root;
pub mod session;
pub mod signals;
pub mod splunk_macros;
pub mod state;
pub mod sysdig_falco;
pub mod validate;
pub mod views;
pub mod vocabularies;
pub mod watch;
mod workspace;

pub use config::{ConfigError, Configuration};
pub use diagnostic::{Diagnostic, Fix, Severity, TextEdit};
pub use fs::{
    FileSystem, MemoryFs, OsFs, Scratch, Stamp, WriteError, WriteFs, check_file_len, read_bounded,
};
pub use index::{Index, Object};
pub use root::RootOptions;
pub use session::{Session, SessionStats};
pub use signals::effective_signals;
pub use workspace::{
    Change, ChangeKind, Crossed, Invalidation, OpenError, Options, Renamed, Stats, Workspace,
};

use opentide_core::text::cut;
