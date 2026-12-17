//! The repository's Rust tooling, run as `cargo xtask <command>`
//! (`.cargo/config.toml`). `xtask/AGENTS.md` describes the commands.
//!
//! The library holds what the commands compute, so that tests drive it
//! without a workspace or a subprocess; `main.rs` reads the inputs and prints.

pub mod astgen;
pub mod bench;
pub mod cassettes;
pub mod codegen;
pub mod conformance;
pub mod corpus;
pub mod coverage;
pub mod files;
pub mod fuzz;
pub mod fuzz_floors;
pub mod languages;
pub mod layers;
pub mod lsp;
pub mod parallel;
pub mod pymodels;
pub(crate) mod recorded;
pub mod route_proxy;
#[cfg(unix)]
pub mod script;
pub mod spec_fields;
pub mod stubs;
pub mod throughput;
pub mod toml_values;
#[cfg(test)]
mod verdict;
pub mod vocab;
pub mod yara_modules;

/// Parses `argv` (without the program name) as the subcommands `C`, as
/// `cargo xtask` does, for the command modules' tests.
#[cfg(test)]
pub(crate) fn parse_subcommand<C: clap::Subcommand + clap::FromArgMatches>(
    argv: &[&str],
) -> Result<C, clap::Error> {
    let command = C::augment_subcommands(
        clap::Command::new("xtask")
            .subcommand_required(true)
            .arg_required_else_help(true),
    );
    let matches =
        command.try_get_matches_from(std::iter::once("xtask").chain(argv.iter().copied()))?;
    C::from_arg_matches(&matches)
}

/// Parses `argv` (without the program name) as the options `A`, for the
/// command modules' tests.
#[cfg(test)]
pub(crate) fn parse_args<A: clap::Args + clap::FromArgMatches>(
    argv: &[&str],
) -> Result<A, clap::Error> {
    let command = A::augment_args(clap::Command::new("xtask"));
    let matches =
        command.try_get_matches_from(std::iter::once("xtask").chain(argv.iter().copied()))?;
    A::from_arg_matches(&matches)
}
