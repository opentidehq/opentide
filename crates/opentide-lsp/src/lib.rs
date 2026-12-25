//! The opentide language server as a library, for hosts that run it in their
//! own process. The command line (`opentide-cli`) serves it as `opentide lsp
//! start`, in the binary and the Python and npm launchers alike; the
//! `opentide-lsp` binary is the other host.
//!
//! [`run_stdio`] speaks LSP on the process's stdin and stdout until the client
//! sends `exit` or closes stdin. Nothing else may write to stdout meanwhile.
//! [`MessageSession`] is the same server for a host with no stdio (the
//! browser build, `opentide-wasm`): one JSON-RPC message in, its replies out.
//!
//! Internal to opentide, with no stability promise: depend on the
//! [`opentide`](https://docs.rs/opentide) crate, its Rust SDK, instead (its
//! `lsp` feature).

#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

mod blocks;
mod checks;
mod drift_config;
mod edit;
mod exclusions;
mod falco_config;
mod fixes;
mod frame;
mod handlers;
mod index;
mod models;
mod protocol;
mod reply;
mod rewrite;
pub mod server;
mod session;
mod splunk_config;
#[cfg(target_os = "wasi")]
mod stdin;
mod timing;
pub mod uri;

pub use handlers::{DIAGNOSTICS_DOCS, SHOW_REFERENCES};
pub use server::{
    MessageSession, ObjectFindings, host_info, run_listen, run_stdio, run_stdio_status, serve,
    serve_with_status, set_drift_policy_check, set_host_info, set_read_base, use_host_catalogs,
};

/// The server's version: the one every `opentide-*` build reports
/// ([`opentide_core::VERSION`]): the crate version, or the release
/// candidate's when the build sets `OPENTIDE_BUILD_VERSION`.
pub const VERSION: &str = opentide_core::VERSION;

use opentide_core::text::cut;
