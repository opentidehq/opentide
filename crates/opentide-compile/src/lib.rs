//! Deploy compile and plan (plan §4, `opentide-compile`; UC-3.1, #823): what
//! `opentide deploy` would send, computed locally.
//!
//! - [`strategy`]: status strategies, `--strategy`, the configured statuses.
//! - [`sentinel`], [`elastic`], [`sysdig`]: the request bodies of the platforms whose body
//!   is built from the rule alone (`compile_offline`), with their keys in the
//!   order they are built in ([`json::Json`] keeps it), so a rule compiles to
//!   the same bytes on every run.
//! - [`microsoft_defender`], [`splunk`], [`sentinel_one`], [`crowdstrike`],
//!   [`harfanglab`], [`carbon_black`]: the writes a deployer sends for a rule
//!   to one tenant, built from the tenant and the deployment state
//!   ([`deploy`]: create, update or delete).
//! - [`compiler`]: the one compile entry point per platform the dry run and
//!   the deploy share (`Compiler`).
//! - [`promotion`]: the status promotion of a RELEASE deploy on a push.
//! - [`preview`]: a dry run's payload entries; where the dry run builds no
//!   body, the block serialised from opentide-schema's model.
//! - [`rule_query`]: the queries a rule sends to a platform, which a search
//!   runs and a tenant checks.
//! - [`state_plan`]: what a rule does on a tenant that keeps ids, from deployment
//!   state alone, and why a rule is refused before any request.
//! - [`backtest`]: the offline core of `opentide backtest`: schedules, alert models,
//!   the simulator, budgets and the gate (epic #3632).
//! - [`derived`]: the address a deploy derives for a rule on the platforms that
//!   keep no id in deployment state.
//! - [`duration`], [`attack`]: what the compilers share.
//!
//! The crate does no I/O: the workspace (`opentide-workspace`) is loaded by
//! the caller.
//!
//! Internal to opentide, with no stability promise: depend on the
//! [`opentide`](https://docs.rs/opentide) crate, its Rust SDK, instead.

#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#![cfg_attr(not(test), warn(clippy::disallowed_methods))]

pub mod attack;
pub mod backend;
#[doc(hidden)]
pub mod backtest;
pub mod bitdefender;
pub mod carbon_black;
pub mod ci;
pub mod compiler;
pub mod config;
pub mod crowdstrike;
pub mod datadog;
pub mod delete_facts;
pub mod deploy;
pub mod derived;
pub mod dry_run;
pub mod duration;
pub mod elastic;
pub mod exabeam;
pub mod exclusions;
pub mod generate;
pub mod git;
pub mod google_secops;
pub mod graylog;
pub mod harfanglab;
pub mod json;
pub mod marker;
pub mod microsoft_defender;
pub mod modifiers;
pub mod path;
pub mod plan;
pub mod preview;
pub mod promotion;
#[cfg(verus_keep_ghost)]
pub mod proofs;
pub mod request;
pub mod rule;
pub mod rule_query;
pub mod sentinel;
pub mod sentinel_one;
pub mod splunk;
pub mod state_plan;
pub mod strategy;
pub mod sysdig;
mod typed;
pub(crate) mod unique;
pub mod validate;
pub mod write_back;

pub use json::Json;
pub use rule::{CompileCode, CompileError, Rule};
pub use rule_query::{RuleQuery, RuleQueryError, rule_queries};

use opentide_schema::vocab::Vocabularies;
use opentide_workspace::Index;

/// What a compiler reads besides the rule: the workspace's index (techniques
/// a rule inherits), the `att&ck` vocabulary and the configured statuses.
pub struct Context<'a> {
    /// The workspace's index.
    pub index: &'a Index,
    /// The `att&ck` vocabulary.
    pub attack: &'a attack::Attack,
    /// The configured statuses.
    pub statuses: &'a strategy::Statuses,
    /// The resolved configuration: the platforms' tenants and modifiers, and
    /// what `deployment.toml` sets, read once ([`config::Config`]).
    pub config: &'a config::Config,
    /// The policy types of each Sysdig tenant's snapshot (`opentide sync
    /// sysdig`), which a Sysdig rule's policies are resolved against offline
    /// (`sysdig_policy_required`); empty where the caller reads none, and the
    /// check is then silent.
    pub sysdig_policy_types: &'a opentide_core::sysdig::PolicyTypes,
    /// The run's date (UTC), which an exclusion's `expires` is compared with:
    /// read once, the same for every rule and tenant of the run.
    pub today: jiff::civil::Date,
}

/// Everything a [`Context`] borrows, owned.
pub struct Owned {
    /// The `att&ck` vocabulary.
    pub attack: attack::Attack,
    /// The configured statuses.
    pub statuses: strategy::Statuses,
    /// The resolved configuration, typed.
    pub config: config::Config,
    /// The Sysdig tenants' policy types ([`Context::sysdig_policy_types`]);
    /// none until [`Owned::with_sysdig_policy_types`].
    pub sysdig_policy_types: opentide_core::sysdig::PolicyTypes,
    /// [`Context::today`]: today, until [`Owned::with_today`].
    pub today: jiff::civil::Date,
}

impl Owned {
    /// The vocabulary of `vocabularies`, the statuses of `resolved` and its
    /// configuration, read once.
    ///
    /// # Errors
    ///
    /// [`config::ConfigError`] when a configuration file holds a key no model
    /// names or a value of the wrong type, naming the file and the key.
    pub fn new(
        vocabularies: &Vocabularies,
        resolved: &opentide_schema::configuration::resolve::Resolved,
    ) -> Result<Self, config::ConfigError> {
        let config = config::Config::from_resolved(resolved)?;
        Ok(Self::over(vocabularies, resolved, config))
    }

    /// [`Owned::new`] over [`config::Config::lenient`]: for `validate`'s own
    /// checks, whose `configuration` check reports a key no model names.
    ///
    /// # Errors
    ///
    /// [`config::ConfigError`] when a configuration file holds a key of the
    /// wrong type, naming the file and the key.
    pub fn lenient(
        vocabularies: &Vocabularies,
        resolved: &opentide_schema::configuration::resolve::Resolved,
    ) -> Result<Self, config::ConfigError> {
        let config = config::Config::lenient(resolved)?;
        Ok(Self::over(vocabularies, resolved, config))
    }

    fn over(
        vocabularies: &Vocabularies,
        resolved: &opentide_schema::configuration::resolve::Resolved,
        config: config::Config,
    ) -> Self {
        Self {
            attack: attack::Attack::new(vocabularies),
            statuses: strategy::Statuses::from_resolved(resolved),
            config,
            sysdig_policy_types: opentide_core::sysdig::PolicyTypes::new(),
            today: opentide_schema::configuration::backtest::today_utc(),
        }
    }

    /// The same, resolving a Sysdig rule's policies offline against
    /// `types`, the tenants' snapshots' policy types.
    #[must_use]
    pub fn with_sysdig_policy_types(mut self, types: opentide_core::sysdig::PolicyTypes) -> Self {
        self.sysdig_policy_types = types;
        self
    }

    /// The same, compiling for `date`.
    #[must_use]
    pub fn with_today(mut self, date: jiff::civil::Date) -> Self {
        self.today = date;
        self
    }

    /// The context over `index`.
    pub fn context<'a>(&'a self, index: &'a Index) -> Context<'a> {
        Context {
            index,
            attack: &self.attack,
            statuses: &self.statuses,
            config: &self.config,
            sysdig_policy_types: &self.sysdig_policy_types,
            today: self.today,
        }
    }
}
