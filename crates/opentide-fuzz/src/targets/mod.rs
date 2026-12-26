//! The targets, by what they exercise. Each area holds a `TARGETS` list;
//! [`crate::all`] joins them. An area with no target yet is empty.

pub mod builtin;
pub mod cli;
pub mod connectors;
pub mod core;
pub mod lang;
pub mod lower;
pub mod lsp;
pub mod parse;
pub mod tide;
