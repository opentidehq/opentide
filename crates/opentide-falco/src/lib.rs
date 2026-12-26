//! I/O-free Falco rule condition engine: parse, compile-time checks, Falco's
//! rule-loader checks, highlighting, hover, and completion. Falco conditions
//! are what Sysdig Secure runs (`configurations.sysdig`, sysdig-1.0).
//!
//! The verdicts follow the sources Falco itself runs, not documentation:
//!
//! - the grammar (`cst`) follows libsinsp's filter parser to its verdict,
//!   message and cursor, and the checks read libsinsp's AST ([`expr`]) off its
//!   tree; libs' own parser tests (`crates/testdata/conformance/libsinsp/parser.json`)
//!   all agree;
//! - [`compile`] is what libsinsp's filter compiler checks next: field
//!   resolution and arguments, operator and type, values, transformers,
//!   right-hand side fields, compile warnings; libs' compiler tests
//!   (`compiler.json`) agree;
//! - `loader` adds Falco's rule loader: lists are expanded as text before
//!   the parse (`resolve_list`), macros resolve by name and a tuning's
//!   condition is appended to the tuned rule's; `check` reports what the
//!   loader finds, deprecated fields and `<NA>` checks warn, and a syscall
//!   rule whose event types cannot be narrowed warns (`LOAD_NO_EVTTYPE`, as
//!   Sysdig's backend does, from `event_types`).
//!
//! What depends on the agent (fields and macros the catalogue does not know)
//! is a warning; what Falco refuses to load is an error. See `docs/engine/FALCO.md`.
//!
//! Internal to opentide, with no stability promise: depend on the
//! [`opentide`](https://docs.rs/opentide) crate, its Rust SDK, instead.

#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#![expect(
    missing_docs,
    reason = "imported from language-server with public items undocumented: crates/AGENTS.md, Lints"
)]
use opentide_core::platform::PlatformId;
use opentide_core::{Severity, codes};
use std::collections::BTreeMap;

mod assist;
mod check;
mod cst;
mod event_types;
#[cfg(verus_keep_ghost)]
mod grammar;
mod highlight;
mod lexer;
mod loader;
mod lower;
mod syntax;
#[cfg(test)]
mod tests;
mod utf8;

/// The typed AST `cargo xtask codegen` writes from `falco.ungram`: what the
/// analysis reads the tree through (`lower`). Public but hidden, for the
/// crate's conformance tests (`tests/ast_conformance.rs`). Not an API.
#[doc(hidden)]
#[path = "generated/ast.rs"]
pub mod ast;
#[doc(hidden)]
pub use syntax::{Falco as Lang, SyntaxKind, SyntaxNode, SyntaxToken};

pub mod catalog;
mod catalog_model;
pub mod compile;
pub mod exceptions;
pub mod expr;

#[doc(hidden)]
pub use assist::hover_target;
pub use assist::{completions, hover, output_completions};
pub use catalog::{Catalog, DEFAULT_SOURCE, Field, Kind, Lookup, Validates};
pub use check::near_miss;
#[doc(hidden)]
pub use cst::{debug_parse, tree_fields, tree_has_error};
#[doc(hidden)]
pub use highlight::highlight_captures;
pub use loader::{Lists, check_position_names, occurs_delimited};

use opentide_core::text::cut;

/// The operators a modifier (`oneof`, `anyof`, `allof`) can follow: Falco's
/// `cmpop_supports_modifier`.
const MODIFIABLE: &[&str] = &[
    "=",
    "==",
    "!=",
    "contains",
    "icontains",
    "bcontains",
    "startswith",
    "bstartswith",
    "endswith",
    "glob",
    "iglob",
    "regex",
];

const FALCO_DOCS: &str = "https://falco.org/docs/concepts/rules/conditions/";

/// What surrounds the condition: the rule block's event source and its own
/// macros and lists (sysdig-1.0 `source`, `macros`, `lists`).
#[derive(Debug, Clone, Default)]
pub struct Context {
    /// Event source; `None` is [`DEFAULT_SOURCE`].
    pub source: Option<String>,
    /// The block's macros: name to condition.
    pub macros: BTreeMap<String, String>,
    /// The block's lists: name to items.
    pub lists: BTreeMap<String, Vec<String>>,
    /// `Some(true)` for a tuning's condition (`append_to_rule`), `Some(false)`
    /// for a new rule's condition or a macro's; `None` (a raw `.falco` file)
    /// accepts both.
    pub append: Option<bool>,
    /// A macro's condition (`macros[].condition`): Falco checks event types on
    /// rules only.
    pub macro_condition: bool,
    /// The rule a tuning extends (`append_to_rule`). When it is a Falco default
    /// rule, the tuning's event types are judged on the combined condition.
    pub tuned_rule: Option<String>,
    /// The block's list names in block order (Falco's load order for them).
    /// Empty: `lists` in name order.
    pub list_order: Vec<String>,
    /// The condition is a Sysdig block's (sysdig-1.1): its fields are the
    /// Sysdig agent's profile of the source where one extends it
    /// ([`Context::field_source`]), an unknown event type is a warning, a
    /// bare name in a value list may be a tenant list, and findings and
    /// hover name a source as Sysdig does (`awscloudtrail`). `false`: plain
    /// Falco (a raw `.falco` file).
    pub sysdig: bool,
    /// The snapshotted tenants the rule deploys to, each with what its
    /// committed snapshot defines (sysdig-1.1 1.7, #3493). Not empty: a bare
    /// name resolves against the block and every one of them, never the
    /// bundled Falco defaults, and one that a tenant lacks is an error that
    /// names it. Empty (no snapshot): the bundled defaults, and a warning.
    pub tenants: Vec<(String, std::sync::Arc<opentide_core::sysdig::TenantNames>)>,
    /// The workspace's `[[macros]]` and `[[lists]]` of `sysdig.toml` (sysdig-1.1 1.13;
    /// #3493): a bare name resolves against them after the block, before
    /// the snapshot. Empty: no definitions.
    pub definitions: Option<std::sync::Arc<[opentide_core::sysdig::Definition]>>,
    /// The tenants the block's `tenants` key names, when it names any:
    /// without a snapshot, the definitions must deploy to these.
    pub block_tenants: Option<Vec<String>>,
    /// The workspace's configured Sysdig tenants (`platforms/sysdig.toml`):
    /// a rule whose block names no `tenants` reaches every one of them.
    pub configured_tenants: Vec<String>,
}

/// Whether the workspace's definitions define a name for the rule's tenants
/// ([`Context::workspace_macro`], [`Context::workspace_list`]).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WorkspaceName<'a> {
    /// No workspace definition has the name: resolution goes on to the
    /// snapshot.
    Undefined,
    /// A definition of the name deploys to every tenant the rule reaches.
    Deployed,
    /// Definitions have the name, but none deploys to these tenants (empty:
    /// to no tenant at all): `sysdig_falco_not_deployed`.
    NotDeployed(Vec<&'a str>),
}

impl Context {
    pub fn source(&self) -> &str {
        self.source.as_deref().unwrap_or(DEFAULT_SOURCE)
    }

    /// The catalogue key a field is resolved against: a Sysdig block's
    /// profile of its source when one extends it (`syscall+sysdig`),
    /// otherwise the source.
    pub fn field_source(&self) -> std::borrow::Cow<'_, str> {
        if self.sysdig {
            let key = catalog::sysdig_key(self.source());
            if Catalog::cached().sysdig.contains_key(&key) {
                return std::borrow::Cow::Owned(key);
            }
        }
        std::borrow::Cow::Borrowed(self.source())
    }

    /// The block defines the macro, or the default rules do for this source: a
    /// default macro of another source (`kall` of `k8s_audit`) is not one here.
    /// A source the catalogue does not know (a plugin's) is not judged: any
    /// default macro may be the one it uses.
    fn is_macro(&self, name: &str) -> bool {
        if self.macros.contains_key(name) {
            return true;
        }
        match self.workspace_macro(name) {
            WorkspaceName::Deployed => return true,
            // Reported as `sysdig_falco_not_deployed`, not as unknown.
            WorkspaceName::NotDeployed(_) => return false,
            WorkspaceName::Undefined => {}
        }
        if self.snapshotted() || self.workspace_reach() {
            return self.lacking_macro(name).is_empty();
        }
        self.default_macro(name)
    }

    /// A bundled default macro of this source.
    fn default_macro(&self, name: &str) -> bool {
        Catalog::cached()
            .macros
            .get(name)
            .is_some_and(|m| !self.known_source() || m.source == self.source())
    }

    /// The rule's tenants are those of a workspace with entries: a tenant
    /// without a snapshot is one of them, and resolves against the defaults
    /// (sysdig-1.1 1.13 step 4).
    fn workspace_reach(&self) -> bool {
        self.definitions.is_some() && self.reached().is_some()
    }

    fn is_list(&self, name: &str) -> bool {
        if self.lists.contains_key(name) {
            return true;
        }
        match self.workspace_list(name) {
            WorkspaceName::Deployed => return true,
            WorkspaceName::NotDeployed(_) => return false,
            WorkspaceName::Undefined => {}
        }
        if self.snapshotted() || self.workspace_reach() {
            return self.lacking_list(name).is_empty();
        }
        Catalog::cached().lists.contains_key(name)
    }

    /// With a snapshot, a name among a list operator's values in
    /// parentheses that reads as a list, one of the bundled defaults or of
    /// some tenant, but that the block or some tenant lacks: that tenant
    /// compares it as the value itself (sysdig-1.1 1.7). Without a snapshot
    /// a name in parentheses is a value.
    pub(crate) fn unknown_listed(&self, name: &str) -> bool {
        self.snapshotted()
            && !self.is_list(name)
            // `sysdig_falco_not_deployed` says it, once.
            && !matches!(self.workspace_list(name), WorkspaceName::NotDeployed(_))
            && (Catalog::cached().lists.contains_key(name)
                || self
                    .tenants
                    .iter()
                    .any(|(_, names)| names.lists.contains_key(name)))
    }

    /// Some tenant the rule deploys to has a committed snapshot
    /// ([`Context::tenants`]).
    pub fn snapshotted(&self) -> bool {
        !self.tenants.is_empty()
    }

    /// The tenants the rule reaches that define no macro `name` outside the
    /// block and the workspace: a snapshotted tenant whose snapshot lacks it,
    /// and, where the workspace has entries, one without a snapshot whose
    /// bundled defaults lack it.
    pub fn lacking_macro(&self, name: &str) -> Vec<&str> {
        self.lacking(name, false)
    }

    /// As [`Context::lacking_macro`], for the list `name`.
    pub fn lacking_list(&self, name: &str) -> Vec<&str> {
        self.lacking(name, true)
    }

    fn lacking(&self, name: &str, list: bool) -> Vec<&str> {
        let held = |names: &opentide_core::sysdig::TenantNames| {
            if list {
                names.lists.contains_key(name)
            } else {
                names.macros.contains_key(name)
            }
        };
        let mut out: Vec<&str> = self
            .tenants
            .iter()
            .filter(|(_, names)| !held(names))
            .map(|(tenant, _)| tenant.as_str())
            .collect();
        if self.workspace_reach() {
            let default_held = if list {
                Catalog::cached().lists.contains_key(name)
            } else {
                self.default_macro(name)
            };
            if !default_held {
                for tenant in self.reached().unwrap_or_default() {
                    if !self.tenants.iter().any(|(t, _)| t == tenant) && !out.contains(&tenant) {
                        out.push(tenant);
                    }
                }
            }
        }
        out
    }

    /// What the snapshotted tenants define as the macro `name`: each
    /// distinct condition, with the tenants that give it, in tenant order.
    /// Empty when no tenant defines it.
    pub fn tenant_macro(&self, name: &str) -> Vec<(&str, Vec<&str>)> {
        self.tenant_definitions(|names| names.macros.get(name).map(String::as_str))
    }

    /// What the snapshotted tenants define as the list `name`: each
    /// distinct list of items, with the tenants that give it, in tenant
    /// order. Empty when no tenant defines it.
    pub fn tenant_list(&self, name: &str) -> Vec<(&[String], Vec<&str>)> {
        self.tenant_definitions(|names| names.lists.get(name).map(Vec::as_slice))
    }

    fn tenant_definitions<'a, T: PartialEq + ?Sized>(
        &'a self,
        get: impl Fn(&'a opentide_core::sysdig::TenantNames) -> Option<&'a T>,
    ) -> Vec<(&'a T, Vec<&'a str>)> {
        let mut out: Vec<(&T, Vec<&str>)> = Vec::new();
        for (tenant, names) in &self.tenants {
            let Some(definition) = get(names) else {
                continue;
            };
            match out.iter_mut().find(|(seen, _)| *seen == definition) {
                Some((_, tenants)) => tenants.push(tenant),
                None => out.push((definition, vec![tenant.as_str()])),
            }
        }
        out
    }

    /// Whether the workspace's macro definitions define `name` for the
    /// tenants the rule reaches ([`WorkspaceName`]).
    pub fn workspace_macro(&self, name: &str) -> WorkspaceName<'_> {
        self.workspace_name(opentide_core::sysdig::DefinitionKind::Macro, name)
    }

    /// Whether the workspace's list definitions define `name` for the
    /// tenants the rule reaches ([`WorkspaceName`]).
    pub fn workspace_list(&self, name: &str) -> WorkspaceName<'_> {
        self.workspace_name(opentide_core::sysdig::DefinitionKind::List, name)
    }

    /// The workspace's definitions: none when the context has none.
    pub fn definitions(&self) -> &[opentide_core::sysdig::Definition] {
        self.definitions.as_deref().unwrap_or_default()
    }

    /// The pieces of the text `name` has on `tenant` (`None`: every entry of
    /// the file, with no snapshot), as Sysdig joins them (sysdig-falco 1.0,
    /// Resolution): a macro's conditions or a list's items, in this order:
    ///
    /// 1. the base: the file's enabled base for the tenant, else the
    ///    snapshot's own text (its base entry, or its joined text when the
    ///    snapshot has no entries), else, for a tenant without a snapshot, the
    ///    bundled default's;
    /// 2. the snapshot's appends the tenant's state file does not record (it
    ///    holds the ones deploy wrote, which the file's entries stand for);
    /// 3. the file's appends for the tenant, in file order (the files' own
    ///    order, which deploy follows).
    ///
    /// `None` when no base defines the name for the tenant: an append alone
    /// defines nothing.
    pub fn workspace_pieces(
        &self,
        kind: opentide_core::sysdig::DefinitionKind,
        name: &str,
        tenant: Option<&str>,
    ) -> Option<Vec<String>> {
        use opentide_core::sysdig::DefinitionKind;
        let pieces = |condition: &str, items: &[String]| -> Vec<String> {
            match kind {
                DefinitionKind::Macro => vec![condition.to_owned()],
                DefinitionKind::List => items.to_vec(),
            }
        };
        let entries: Vec<&opentide_core::sysdig::Definition> = self
            .workspace_definitions(kind, name)
            .filter(|d| tenant.is_none_or(|t| d.deploys_to(t)))
            .collect();
        let snapshot = tenant.and_then(|t| self.tenants.iter().find(|(s, _)| s == t));
        let held = snapshot.and_then(|(_, names)| match kind {
            DefinitionKind::Macro => names.macros.contains_key(name).then_some(names),
            DefinitionKind::List => names.lists.contains_key(name).then_some(names),
        });
        let recorded = |names: &opentide_core::sysdig::TenantNames, id: Option<i64>| {
            names
                .recorded
                .iter()
                .any(|r| r.kind == kind && r.name == name && id.map_or(r.append, |id| r.id == id))
        };
        // The snapshot's entries of the name, by id; its joined text when it
        // has none.
        let snapshot_entries = held.and_then(|names| match kind {
            DefinitionKind::Macro => names.macro_entries.get(name),
            DefinitionKind::List => names.list_entries.get(name),
        });
        let mut parts: Vec<String> = Vec::new();
        let mut file_appends = true;
        let file_base: Vec<String> = entries
            .iter()
            .filter(|d| !d.append)
            .flat_map(|d| pieces(&d.condition, &d.items))
            .collect();
        if !file_base.is_empty() || entries.iter().any(|d| !d.append) {
            parts = file_base;
            if let (Some(names), Some(snapshot_entries)) = (held, snapshot_entries) {
                parts.extend(
                    snapshot_entries
                        .iter()
                        .filter(|e| e.append && !recorded(names, Some(e.id)))
                        .flat_map(|e| pieces(&e.condition, &e.items)),
                );
            }
        } else if let Some(names) = held {
            if let Some(snapshot_entries) = snapshot_entries {
                // The base's own text, then the appends not recorded.
                parts.extend(
                    snapshot_entries
                        .iter()
                        .filter(|e| !e.append)
                        .flat_map(|e| pieces(&e.condition, &e.items)),
                );
                parts.extend(
                    snapshot_entries
                        .iter()
                        .filter(|e| e.append && !recorded(names, Some(e.id)))
                        .flat_map(|e| pieces(&e.condition, &e.items)),
                );
            } else {
                parts = match kind {
                    DefinitionKind::Macro => names
                        .macros
                        .get(name)
                        .map(|c| pieces(c, &[]))
                        .unwrap_or_default(),
                    DefinitionKind::List => names.lists.get(name).cloned().unwrap_or_default(),
                };
                // The joined text holds the appends deploy wrote.
                file_appends = !recorded(names, None);
            }
        } else if snapshot.is_none() {
            // A tenant without a snapshot: the bundled default is the base.
            let catalog = Catalog::cached();
            match kind {
                DefinitionKind::Macro => {
                    let default = catalog.macros.get(name)?;
                    parts = vec![default.condition.clone()];
                }
                DefinitionKind::List => parts.clone_from(&catalog.lists.get(name)?.items),
            }
        } else {
            return None;
        }
        if file_appends {
            parts.extend(
                entries
                    .iter()
                    .filter(|d| d.append)
                    .flat_map(|d| pieces(&d.condition, &d.items)),
            );
        }
        Some(parts)
    }

    /// The definition `d` deploys to some tenant the rule reaches.
    pub fn workspace_reaches(&self, d: &opentide_core::sysdig::Definition) -> bool {
        self.reached()
            .is_none_or(|reached| reached.iter().any(|t| d.deploys_to(t)))
    }

    /// The workspace definitions of `kind` named `name`, in workspace order
    /// (the files' workspace-relative paths, compared as byte strings).
    pub fn workspace_definitions(
        &self,
        kind: opentide_core::sysdig::DefinitionKind,
        name: &str,
    ) -> impl Iterator<Item = &opentide_core::sysdig::Definition> {
        self.definitions()
            .iter()
            .filter(move |d| d.kind == kind && d.name == name)
    }

    /// The tenants the rule reaches: those its block's `tenants` names, else
    /// every tenant the workspace configures for Sysdig (a rule that names
    /// none deploys to all of them, a tenant without a snapshot included; a
    /// snapshot of a tenant that is not configured is no tenant of the rule).
    /// Without a configuration, the snapshotted tenants; `None` when no
    /// tenant is known anywhere: every tenant.
    pub(crate) fn reached(&self) -> Option<Vec<&str>> {
        if let Some(named) = &self.block_tenants {
            return Some(named.iter().map(String::as_str).collect());
        }
        let mut out: Vec<&str> = Vec::new();
        if self.configured_tenants.is_empty() {
            for (tenant, _) in &self.tenants {
                if !out.contains(&tenant.as_str()) {
                    out.push(tenant);
                }
            }
        } else {
            for tenant in &self.configured_tenants {
                if !out.contains(&tenant.as_str()) {
                    out.push(tenant);
                }
            }
        }
        (!out.is_empty()).then_some(out)
    }

    fn workspace_name(
        &self,
        kind: opentide_core::sysdig::DefinitionKind,
        name: &str,
    ) -> WorkspaceName<'_> {
        // Nothing the workspace defines: nothing to work out, which costs
        // every name of every rule nothing.
        if self.definitions.is_none() {
            return WorkspaceName::Undefined;
        }
        workspace_verdict(
            self.definitions(),
            &self.tenants,
            kind,
            name,
            self.reached(),
        )
    }

    /// The source is one the catalogue knows, so its fields can be checked.
    fn known_source(&self) -> bool {
        Catalog::cached().source(self.source()).is_some()
    }
}

pub use opentide_highlight::AnalyzeResult;

/// Analyze a condition with no block around it (a raw `.falco` file).
pub fn analyze(source: &str) -> AnalyzeResult {
    analyze_with(source, &Context::default())
}

/// The Falco condition [`QueryEngine`](opentide_highlight::QueryEngine) (#1953):
/// [`analyze`] behind the shared interface.
#[derive(Debug, Clone, Copy, Default)]
pub struct Engine;

impl opentide_highlight::QueryEngine for Engine {
    fn language(&self) -> opentide_core::LanguageId {
        opentide_core::LanguageId::Falco
    }

    fn analyze_for(
        &self,
        source: &str,
        setting: &opentide_highlight::Setting<'_>,
    ) -> AnalyzeResult {
        analyze_with(source, &setting_context(setting))
    }

    fn hover(
        &self,
        source: &str,
        offset: usize,
        setting: &opentide_highlight::Setting<'_>,
    ) -> Option<String> {
        hover(source, offset, &setting_context(setting))
    }

    fn completions(
        &self,
        source: &str,
        offset: usize,
        setting: &opentide_highlight::Setting<'_>,
    ) -> Vec<opentide_core::CompletionItem> {
        completions(source, offset, &setting_context(setting))
    }
}

/// The context a condition on its own is checked in: a Sysdig rule's
/// (`platform: sysdig` in the rule profile) is a new rule's condition in a
/// block with no source, macros or lists, under the Sysdig agent's profile,
/// so it is checked as the block checks it; anything else is a raw `.falco`
/// file.
fn setting_context(setting: &opentide_highlight::Setting<'_>) -> Context {
    if PlatformId::parse(setting.platform) == Some(PlatformId::Sysdig)
        && setting.profile == opentide_highlight::Profile::Rule
    {
        Context {
            sysdig: true,
            append: Some(false),
            ..Context::default()
        }
    } else {
        Context::default()
    }
}

/// Whether `definitions` define `name` (a macro or list, `kind`) for the
/// tenants `reached` (`None`: every tenant) ([`WorkspaceName`]), resolving
/// per tenant (sysdig-1.1 1.13): the tenant has the name when an enabled
/// base of `platforms/sysdig.toml` is for it, or else its snapshot
/// defines it, or, for a tenant without a snapshot, a bundled default of the
/// name does (an entry for other tenants does not hide a tenant's own). An append is no
/// definition: with no base definition at all (only appends) the workspace
/// does not define the name: [`WorkspaceName::Undefined`], and resolution
/// goes on, so the name is an unknown macro or list unless the snapshot or
/// the defaults have it.
pub(crate) fn workspace_verdict<'a>(
    definitions: &[opentide_core::sysdig::Definition],
    snapshots: &[(String, std::sync::Arc<opentide_core::sysdig::TenantNames>)],
    kind: opentide_core::sysdig::DefinitionKind,
    name: &str,
    reached: Option<Vec<&'a str>>,
) -> WorkspaceName<'a> {
    use opentide_core::sysdig::DefinitionKind;
    let defined: Vec<&opentide_core::sysdig::Definition> = definitions
        .iter()
        .filter(|d| d.kind == kind && d.name == name)
        .collect();
    if !defined.iter().any(|d| !d.append) {
        return WorkspaceName::Undefined;
    }
    let catalog = Catalog::cached();
    let default_has = match kind {
        DefinitionKind::Macro => catalog.macros.contains_key(name),
        DefinitionKind::List => catalog.lists.contains_key(name),
    };
    // `Some(has)`: the tenant has a snapshot, which defines the name or not.
    let snapshot = |tenant: &str| -> Option<bool> {
        snapshots
            .iter()
            .find(|(t, _)| t == tenant)
            .map(|(_, n)| match kind {
                DefinitionKind::Macro => n.macros.contains_key(name),
                DefinitionKind::List => n.lists.contains_key(name),
            })
    };
    let has = |tenant: &str| {
        defined.iter().any(|d| !d.append && d.deploys_to(tenant))
            || snapshot(tenant).unwrap_or(default_has)
    };
    match reached {
        Some(reached) => {
            let lacking: Vec<&str> = reached.into_iter().filter(|tenant| !has(tenant)).collect();
            if lacking.is_empty() {
                WorkspaceName::Deployed
            } else {
                WorkspaceName::NotDeployed(lacking)
            }
        }
        // No tenant known anywhere: every tenant, which an entry for some
        // tenant (the base is there) does not leave out.
        None => WorkspaceName::Deployed,
    }
}

/// The `sysdig_falco_not_deployed` message for the macro or list (`what`)
/// `name`, which `platforms/sysdig.toml` defines for other tenants but
/// not for `tenants`, where no snapshot or default defines it either.
pub(crate) fn not_deployed(name: &str, what: &str, tenants: &[&str]) -> String {
    format!(
        "`{name}` is a Falco {what} that `platforms/sysdig.toml` defines for other tenants, not for {}: add the tenant to its entry's `tenants`, or define it there",
        tenants_shown(tenants)
    )
}

/// Tenants as a finding names them: `` tenant `eu3` `` or
/// `` tenants `eu3`, `us2` ``.
pub fn tenants_shown(tenants: &[&str]) -> String {
    let names: Vec<String> = tenants.iter().map(|t| format!("`{t}`")).collect();
    if names.len() == 1 {
        format!("tenant {}", names[0])
    } else {
        format!("tenants {}", names.join(", "))
    }
}

/// Analyze a condition where `ctx` says it runs. The findings' ranges come
/// from one line table ([`opentide_core::with_line_index`]).
pub fn analyze_with(text: &str, ctx: &Context) -> AnalyzeResult {
    opentide_core::with_line_index(text, || check::analyze_lines(text, ctx))
}

/// Every field a condition mentions, in source order, deduplicated.
pub fn fields(text: &str) -> Vec<String> {
    tree_fields(text)
}

/// Diagnostics for an output template (`output:`), as libsinsp's formatter
/// (`eventformatter.cpp`) reads it: an optional leading `*`; each `%` takes an
/// optional length, then the longest text that parses as a field or a
/// transformer and compiles (so `%proc.namex` is `proc.name` then `x`).
pub fn analyze_output(text: &str, ctx: &Context) -> AnalyzeResult {
    opentide_core::with_line_index(text, || check::analyze_output_lines(text, ctx))
}

/// Severity of every code this engine emits, for documentation and tests.
pub const CODES: &[(&str, Severity)] = &[
    (codes::FALCO_PARSE_ERROR, Severity::Error),
    (codes::FALCO_UNKNOWN_FIELD, Severity::Error),
    (codes::FALCO_UNKNOWN_MACRO, Severity::Warning),
    (codes::FALCO_UNKNOWN_LIST, Severity::Warning),
    (codes::FALCO_MISPLACED_LIST, Severity::Error),
    (codes::FALCO_FIELD_ARGUMENT, Severity::Error),
    (codes::FALCO_OPERATOR_TYPE, Severity::Error),
    (codes::FALCO_VALUE_TYPE, Severity::Error),
    (codes::FALCO_TRANSFORMER, Severity::Error),
    (codes::FALCO_RHS_FIELD, Severity::Error),
    (codes::FALCO_INVALID_REGEX, Severity::Error),
    (codes::FALCO_UNKNOWN_EVENT, Severity::Error),
    (codes::FALCO_APPEND_CONDITION, Severity::Error),
    (codes::FALCO_UNKNOWN_RULE, Severity::Warning),
    (codes::FALCO_BARE_LIST_OPERAND, Severity::Error),
    (codes::FALCO_OUTPUT_SYNTAX, Severity::Error),
    (codes::FALCO_EXCEPTION, Severity::Error),
    (codes::FALCO_REGEX_SIMPLE, Severity::Warning),
    (codes::FALCO_FIELD_AS_VALUE, Severity::Warning),
    (codes::FALCO_TRANSFORMER_AS_VALUE, Severity::Warning),
    (codes::FALCO_DEPRECATED_FIELD, Severity::Warning),
    (codes::FALCO_UNSAFE_NA_CHECK, Severity::Warning),
    (codes::FALCO_NO_EVTTYPE, Severity::Warning),
    (codes::FALCO_NEWER_SYNTAX, Severity::Warning),
    (codes::FALCO_MODIFIER_UNSUPPORTED, Severity::Error),
];

/// Whether `source` parses without an error: the parse alone, with no
/// analysis, for the throughput benchmark (`cargo bench --bench throughput`, ADR
/// 0014). Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn parses(source: &str) -> bool {
    cst::parse(source).1.errors.is_empty()
}

/// The lexemes of `source`, each its kind and byte range: what `tests/lexer_corpus.rs`
/// reads. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_lex(source: &str) -> Vec<(SyntaxKind, std::ops::Range<usize>)> {
    lexer::lex(source)
        .into_iter()
        .map(|l| (SyntaxKind::from_raw(l.kind), l.range.into()))
        .collect()
}

/// The text of `source`'s tree, its syntax errors and its depth in nodes: what
/// `tests/parser_corpus.rs` and `tests/parser_depth.rs` read. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_roundtrip(source: &str) -> (String, Vec<opentide_parse::SyntaxError>, usize) {
    let (root, parse, _) = cst::parse(source);
    (root.to_string(), parse.errors, parse.depth)
}

/// The tree's nesting limit (`cst.rs`): what `tests/parser_depth.rs` holds the grammar to.
/// Not part of the API.
#[doc(hidden)]
pub const MAX_DEPTH: u32 = cst::MAX_DEPTH;

vstd::prelude::verus! {

/// The name a tuning's fragment is read after ([`condition`]).
pub const TUNED_RULE: &str = "tuned_rule_condition";

} // verus!
/// The condition `source` as libsinsp's parser reads it, with the place of each
/// part, or its refusal. What `opentide-lower` makes a module from.
///
/// A text that starts with `and` or `or` is a tuning's fragment: libsinsp reads
/// it after the condition of the rule it tunes. It is read as if that condition
/// were the name [`TUNED_RULE`] and a blank stood after it, and the second value
/// is how many bytes every place is then further on than in `source`. It is 0
/// for any other condition.
///
/// # Errors
///
/// When libsinsp would not read it: what it says, and where in `source`.
pub fn condition(source: &str) -> Result<(expr::Expr, usize), expr::ParseError> {
    use opentide_parse::ast::AstNode as _;
    let parsed = cst::parse(source);
    let fragment = ast::SourceFile::cast(parsed.0.clone())
        .is_some_and(|file| file.append_fragment().is_some());
    let shift = if fragment { TUNED_RULE.len() + 1 } else { 0 };
    lower::lower(&parsed, source).map(|expr| (expr, shift))
}

/// The condition Falco compiles for `source` with these lists: it puts each
/// list's items in place of its name, as text, and parses that
/// ([`condition`]). Every place, a refusal's too, is in `source`: what an
/// expansion wrote has the place of the name it replaced.
///
/// # Errors
///
/// When libsinsp would not read the expanded text. And where the lists take it
/// past what opentide expands, which Falco does not limit: a text longer than
/// 8 MiB, more than 256 MiB of text written over all the lists replaced in it,
/// or a list whose items come to more than 8 MiB.
// unproved(no-decision): `condition_reading` without the names
pub fn condition_with(
    source: &str,
    lists: &Lists,
) -> Result<(expr::Expr, usize), expr::ParseError> {
    loader::condition_reading(source, lists).map(|(expr, shift, _)| (expr, shift))
}

/// [`condition_with`], with the names of the lists it read: those whose names
/// the text has, and those whose items they take.
///
/// # Errors
///
/// As [`condition_with`], with its limits: 8 MiB of expanded text, 256 MiB
/// written over the lists replaced, 8 MiB of items in one list.
pub fn condition_and_lists(
    source: &str,
    lists: &Lists,
) -> Result<(expr::Expr, usize, Vec<String>), expr::ParseError> {
    loader::condition_reading(source, lists)
}

/// libsinsp's AST of `source` read off its tree, as the analysis reads it,
/// or its refusal (message and cursor): what `tests/lowering.rs` holds to
/// libsinsp's parser. A tuning's fragment is read after the tuned rule's
/// condition, unless `plain`. Not part of the API.
#[doc(hidden)]
pub fn debug_lower(source: &str, plain: bool) -> Result<expr::Expr, (String, usize)> {
    if plain {
        lower::parse_plain(source)
    } else {
        lower::parse(source)
    }
    .map_err(|r| (r.message, r.offset))
}

/// Falco's list expansion of `source` under the block lists `lists`, read
/// off the AST of `source` (`loader::expand_in_ast`), and the AST of the
/// expanded text parsed, its spans in `source`: what `tests/list_expansion.rs`
/// holds equal. `None` where no list expands or `source` does not parse;
/// the first `None` where the expansion is not read off the AST. Not part of
/// the API.
#[doc(hidden)]
#[must_use]
pub fn debug_expansion(
    source: &str,
    lists: &[(String, Vec<String>)],
) -> Option<(Option<expr::Expr>, Result<expr::Expr, String>)> {
    let ctx = Context {
        lists: lists.iter().cloned().collect(),
        list_order: lists.iter().map(|(n, _)| n.clone()).collect(),
        ..Context::default()
    };
    let ast = lower::parse_plain(source).ok()?;
    let expanded = loader::expand_lists(source, &ctx);
    if expanded.text() == source {
        return None;
    }
    let in_place = loader::expand_in_ast(&ast, source, &expanded, &ctx);
    let parsed = lower::parse_plain(expanded.text())
        .map(|e| {
            e.map_spans(&|s| {
                let (start, end) = expanded.original(s);
                expr::Span { start, end }
            })
        })
        .map_err(|e| e.message);
    Some((in_place, parsed))
}

/// The field or transformer libsinsp's formatter reads at the start of
/// `source`, and the bytes it read, off the tree: what
/// `tests/output_operands.rs` holds to libsinsp's parser. Not part of the
/// API.
#[doc(hidden)]
#[must_use]
pub fn debug_operand(source: &str) -> Option<(expr::Expr, usize)> {
    lower::operand(source)
}

/// libsinsp's refusal of `source`, read off its parse: its message and its
/// cursor, or `None` where libsinsp accepts the text. A tuning's fragment is
/// judged after the tuned rule's condition, its offset in `source`. What
/// `tests/tree_verdicts.rs` holds to libsinsp's parser. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_refusal(source: &str) -> Option<(String, usize)> {
    cst::parse_memo(source)
        .2
        .map(|r| (r.message(source), r.offset))
}

/// Where the tree of `source` departs from `falco.ungram`, one line each
/// (`opentide_parse::conformance::check`): what `tests/ast_conformance.rs`
/// holds empty. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_conformance(source: &str) -> Vec<String> {
    opentide_parse::conformance::check(&cst::parse(source).0, ast::RULES, cst::GRAMMAR)
        .iter()
        .map(ToString::to_string)
        .collect()
}

/// What reading every accessor of the typed AST over the tree of `source`
/// found (the generated `exercise`). Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_accessor_visits(source: &str) -> opentide_parse::conformance::Visits {
    ast::exercise(&cst::parse(source).0, cst::GRAMMAR)
}

/// Whether the grammar reports an error in `source`, and the `Debug` names of
/// the kinds of its tree, nodes and tokens in preorder: what the corpus gate of
/// `opentide-analysis` reads. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_kinds(source: &str) -> (bool, Vec<String>) {
    opentide_parse::debug_kinds::<syntax::Falco>(&cst::parse(source).1)
}

/// For each syntax error of `source`, the `Debug` names of the nodes it was recorded in: what
/// the corpus gate of `opentide-analysis` reads to check that an invalid fixture fails in
/// the production it names. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_error_kinds(source: &str) -> Vec<Vec<String>> {
    opentide_parse::debug_error_kinds::<syntax::Falco>(&cst::parse(source).1)
}

/// The `Debug` names of the node kinds the grammar declares, the error node
/// left out: the productions the corpus gate of `opentide-analysis` asks a
/// fixture of. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_node_kinds() -> Vec<String> {
    syntax::node_kinds()
}
