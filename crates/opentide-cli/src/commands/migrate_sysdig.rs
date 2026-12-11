//! `opentide migrate sysdig` (#3447; sysdig-1.1, Upgrade from 1.0): rewrite
//! the rules' Sysdig blocks once for sysdig-1.1. Each block's `schema`
//! `platform::sysdig::1.0` becomes `platform::sysdig::1.1`, a `source` the
//! registry refuses with a fix (`aws_cloudtrail`) becomes the fix, and, with
//! `--live`, each policy name becomes its Sysdig policy id, the name kept as
//! a trailing comment.
//!
//! A name is resolved on every tenant the block deploys to (its `tenants`,
//! else every Sysdig tenant), by name and by the policy type of the block's
//! source, among the policies Sysdig does not manage. A name with no match,
//! with two matches on one tenant, or with different ids on two tenants
//! leaves the whole file unchanged, reported for a person (exit 2 unless
//! `--force`). Offline, the schema and the source are still rewritten, and
//! the names are reported. It never writes to a tenant; the decisions and
//! the span edits are `opentide_schema::migration::sysdig`.

use std::collections::BTreeMap;
use std::path::Path;

use indexmap::IndexMap;
use opentide_connectors::sysdig::PolicySummary;
use opentide_schema::migration::sysdig::{
    Block, NamedTenant, Plan, TenantPolicy, block, named_tenants, rewrite, rewrite_tenants, verify,
};

use super::migrate::{collect_yaml, int, issues, read_document, relative};
use super::result::ExitCode;
use super::{ISSUES_FOUND, Report, placement};
use crate::env::Env;
use crate::json::{Json, Object};
use crate::render::outcome::OutcomeKind;

const COMMAND: &str = "migrate sysdig";

/// The parsed options.
#[derive(Debug, Clone, Default)]
pub struct Args {
    /// `--apply`: write the files (default: report only).
    pub apply: bool,
    /// `--live`: resolve policy names on the tenants.
    pub live: bool,
    /// `--force`: exit 0 even when names are left for a person.
    pub force: bool,
}

impl From<&crate::tree::MigrateSysdigArgs> for Args {
    fn from(args: &crate::tree::MigrateSysdigArgs) -> Self {
        Self {
            apply: args.apply,
            live: args.live,
            force: args.force,
        }
    }
}

/// A Sysdig tenant: its name and its setup.
#[derive(Debug, Clone)]
pub struct SysdigTenant {
    /// `name`.
    pub name: String,
    /// `setup`.
    pub setup: opentide_core::json::Object,
}

/// Lists a tenant's policies (`--live`), or says why it cannot.
pub type Lister<'a> = dyn FnMut(&SysdigTenant) -> Result<Vec<PolicySummary>, String> + 'a;

/// A whole run's outcome.
#[derive(Debug, Default)]
struct Migration {
    applied: bool,
    scanned: usize,
    changed_files: Vec<String>,
    /// Relative path -> what a person must decide, in the order found.
    blocked: IndexMap<String, Vec<String>>,
    /// Relative path -> why it could not be rewritten safely.
    failed_files: IndexMap<String, String>,
    /// Policy names resolved, `name -> id`, across the run.
    resolved: BTreeMap<String, i64>,
    /// Matches skipped because Sysdig manages them, as messages.
    skipped: Vec<String>,
}

/// Runs the command in the workspace `repo`, `env` and `cwd` place.
pub fn run(args: &Args, repo: Option<&str>, env: &Env, cwd: &Path, proxy: Option<&str>) -> Report {
    if let Some(refused) = super::no_workspace(COMMAND, repo, env, cwd) {
        return refused;
    }
    let (shown, options) = placement(repo, env, cwd);
    let root = cwd.join(&shown);
    let tenants = match tenants_of(options) {
        Ok(tenants) => tenants,
        Err(message) => return Report::error(COMMAND, message),
    };
    let environment = opentide_connectors::Environment::from_pairs(env.iter());
    let mut live = |tenant: &SysdigTenant| list(tenant, &environment, proxy);
    let lister: Option<&mut Lister<'_>> = args.live.then_some(&mut live as &mut Lister<'_>);
    match migrate(&root, &tenants, lister, args.apply) {
        Ok(migration) => report(&migration, args),
        Err(message) => Report::error(COMMAND, message),
    }
}

/// The workspace's Sysdig tenants.
fn tenants_of(options: opentide_workspace::RootOptions) -> Result<Vec<SysdigTenant>, String> {
    let workspace = super::open(options)?;
    let config =
        opentide_compile::config::Config::from_resolved(&workspace.configuration().resolved)
            .map_err(|error| error.to_string())?;
    Ok(config
        .tenants("sysdig")
        .iter()
        .map(|tenant| SysdigTenant {
            name: tenant.name.clone(),
            setup: tenant.setup.as_object().cloned().unwrap_or_default(),
        })
        .collect())
}

/// `tenant`'s policies, read as a deploy reaches it; nothing is written.
fn list(
    tenant: &SysdigTenant,
    environment: &opentide_connectors::Environment,
    proxy: Option<&str>,
) -> Result<Vec<PolicySummary>, String> {
    let (connected, http) = opentide_connectors::deploy_connection(
        "sysdig",
        &tenant.name,
        &tenant.setup,
        environment,
        opentide_connectors::credentials::Mode::Required,
        proxy,
    )
    .map_err(|error| error.to_string())?;
    let cancel = tokio_util::sync::CancellationToken::new();
    let cx = opentide_connectors::connector::TenantContext {
        tenant: &connected,
        http: &http,
        cancel: &cancel,
    };
    opentide_connectors::runtime::block_on(opentide_connectors::sysdig::list_policies(cx))
        .map_err(|error| error.to_string())?
        .map_err(|error| error.failure.message)
}

/// Each tenant's listing, read once for the run.
struct Listings<'a, 'l> {
    lister: Option<&'a mut Lister<'l>>,
    listed: BTreeMap<String, Result<Vec<PolicySummary>, String>>,
}

impl Listings<'_, '_> {
    fn of(&mut self, tenant: &SysdigTenant) -> Option<&Result<Vec<PolicySummary>, String>> {
        let lister = self.lister.as_mut()?;
        Some(
            self.listed
                .entry(tenant.name.clone())
                .or_insert_with(|| lister(tenant)),
        )
    }
}

/// The ids `block`'s names resolve to on its tenants, or what a person must
/// decide; managed matches skipped go to `skipped`.
fn resolve(
    block: &Block,
    tenants: &[SysdigTenant],
    listings: &mut Listings<'_, '_>,
    skipped: &mut Vec<String>,
) -> Result<BTreeMap<String, i64>, Vec<String>> {
    // The source the block has once migrated: its fix, else as written, else
    // `syscall` (sysdig-1.1, Source registry).
    let source = block
        .source_fix
        .map(str::to_owned)
        .or_else(|| block.source.clone())
        .unwrap_or_else(|| "syscall".to_owned());
    let Some(kind) = opentide_core::sysdig::policy_type(&source) else {
        return Err(vec![format!(
            "source {source:?} joins no policy type, so its policy names cannot be resolved"
        )]);
    };
    let targets: Vec<&SysdigTenant> = if block.tenants.is_empty() {
        tenants.iter().collect()
    } else {
        tenants
            .iter()
            .filter(|tenant| block.tenants.contains(&tenant.name))
            .collect()
    };
    if targets.is_empty() {
        return Err(vec![
            "no Sysdig tenant is configured for this block, so its policy names cannot be \
             resolved"
                .to_owned(),
        ]);
    }
    let mut problems = Vec::new();
    let mut ids = BTreeMap::new();
    for name in &block.names {
        let mut found: Option<(i64, String)> = None;
        for tenant in &targets {
            let listed = match listings.of(tenant) {
                Some(Ok(listed)) => listed,
                Some(Err(reason)) => {
                    problems.push(format!("tenant {}: {reason}", tenant.name));
                    continue;
                }
                None => {
                    problems.push(format!(
                        "policy {name:?} is a name; pass --live to resolve it to its id"
                    ));
                    break;
                }
            };
            let matches: Vec<&PolicySummary> = listed
                .iter()
                .filter(|policy| policy.name == *name && policy.kind == kind)
                .collect();
            for managed in matches.iter().filter(|policy| policy.managed) {
                skipped.push(format!(
                    "tenant {}: policy {name:?} ({}) is Sysdig-managed and cannot take a custom \
                     rule; skipped",
                    tenant.name, managed.id
                ));
            }
            let custom: Vec<i64> = matches
                .iter()
                .filter(|policy| !policy.managed)
                .map(|policy| policy.id)
                .collect();
            match (custom.as_slice(), &found) {
                ([], _) => problems.push(format!(
                    "tenant {}: no {kind} policy named {name:?} that is not Sysdig-managed",
                    tenant.name
                )),
                ([_, _, ..], _) => problems.push(format!(
                    "tenant {}: {} {kind} policies are named {name:?} ({})",
                    tenant.name,
                    custom.len(),
                    custom
                        .iter()
                        .map(i64::to_string)
                        .collect::<Vec<_>>()
                        .join(", ")
                )),
                ([id], Some((other, first))) if id != other => problems.push(format!(
                    "policy {name:?} is {other} on tenant {first} and {id} on tenant {}",
                    tenant.name
                )),
                ([id], _) => found = Some((*id, tenant.name.clone())),
            }
        }
        if let Some((id, _)) = found {
            ids.insert(name.clone(), id);
        }
    }
    if problems.is_empty() {
        Ok(ids)
    } else {
        Err(problems)
    }
}

/// Reads every object, plans each Sysdig block, and writes the files it may
/// (with `apply`).
fn migrate(
    root: &Path,
    tenants: &[SysdigTenant],
    lister: Option<&mut Lister<'_>>,
    apply: bool,
) -> Result<Migration, String> {
    let mut migration = Migration {
        applied: apply,
        ..Migration::default()
    };
    let mut listings = Listings {
        lister,
        listed: BTreeMap::new(),
    };
    let mut paths = Vec::new();
    collect_yaml(&root.join("objects"), &mut paths);
    paths.sort_by(|a, b| a.components().cmp(b.components()));
    for path in paths {
        let relative = relative(&path, root);
        let (bom, document) = read_document(&path);
        let document = match document {
            Ok(document) => document,
            Err(reason) => {
                migration
                    .failed_files
                    .insert(relative, format!("unreadable: {reason}"));
                continue;
            }
        };
        migration.scanned += 1;
        let Some(found) = block(&document).filter(Block::needs_migration) else {
            continue;
        };
        let mut plan = Plan {
            schema: found.old_schema.is_some(),
            source: found.source_fix,
            ids: BTreeMap::new(),
        };
        if !found.names.is_empty() {
            let offline = listings.lister.is_none();
            match resolve(&found, tenants, &mut listings, &mut migration.skipped) {
                Ok(ids) => {
                    migration.resolved.extend(ids.clone());
                    plan.ids = ids;
                }
                Err(problems) => {
                    migration.blocked.insert(relative.clone(), problems);
                    // Offline, the rest is still rewritten; a name that did
                    // not resolve leaves the whole file as it is.
                    if !offline {
                        continue;
                    }
                }
            }
        }
        if plan.is_empty() {
            continue;
        }
        let updated = rewrite(&document, &plan);
        if let Some(problem) = verify(&document, &updated, &plan) {
            migration.failed_files.insert(relative, problem);
            continue;
        }
        migration.changed_files.push(relative);
        if apply {
            let mut text = String::new();
            text.extend(bom);
            text.push_str(&updated);
            opentide_workspace::fs::write_durable(&path, &text)
                .map_err(|error| format!("{}: {error}", path.display()))?;
        }
    }
    migrate_tenant_file(root, tenants, &mut listings, apply, &mut migration)?;
    if !migration.changed_files.is_empty() {
        tracing::info!(
            applied = apply,
            files = migration.changed_files.len(),
            blocked = migration.blocked.len(),
            "sysdig_migration"
        );
    }
    Ok(migration)
}

/// The workspace's Sysdig tenant file, relative to its root.
const TENANT_FILE: &str = ".opentide/configurations/platforms/sysdig.toml";

/// sysdig-1.1, Upgrade from 1.0: each tenant whose setup lists its policies
/// by name gets `[tenants.setup.policies]`, keyed by type, of `{ id, name }`,
/// each name resolved by name on that tenant's listing, its type the
/// matched policy's own. A name with no match or with several leaves the
/// whole file unchanged, reported for a person; offline the names are
/// reported.
fn migrate_tenant_file(
    root: &Path,
    tenants: &[SysdigTenant],
    listings: &mut Listings<'_, '_>,
    apply: bool,
    migration: &mut Migration,
) -> Result<(), String> {
    let path = root.join(TENANT_FILE);
    let Ok(text) = std::fs::read_to_string(&path) else {
        return Ok(());
    };
    let named = match named_tenants(&text) {
        Ok(named) => named,
        Err(reason) => {
            migration
                .failed_files
                .insert(TENANT_FILE.to_owned(), format!("unreadable: {reason}"));
            return Ok(());
        }
    };
    if named.is_empty() {
        return Ok(());
    }
    let mut problems = Vec::new();
    let mut resolved = BTreeMap::new();
    for found in &named {
        match resolve_tenant(found, tenants, listings, &mut migration.skipped) {
            Ok(policies) => {
                for policy in &policies {
                    migration.resolved.insert(policy.name.clone(), policy.id);
                }
                resolved.insert(found.index, policies);
            }
            Err(mut more) => problems.append(&mut more),
        }
    }
    if !problems.is_empty() {
        migration.blocked.insert(TENANT_FILE.to_owned(), problems);
        return Ok(());
    }
    let updated = match rewrite_tenants(&text, &resolved) {
        Ok(updated) if named_tenants(&updated).is_ok_and(|left| left.is_empty()) => updated,
        Ok(_) => {
            migration.failed_files.insert(
                TENANT_FILE.to_owned(),
                "the rewrite left a tenant naming its policies".to_owned(),
            );
            return Ok(());
        }
        Err(reason) => {
            migration
                .failed_files
                .insert(TENANT_FILE.to_owned(), reason);
            return Ok(());
        }
    };
    migration.changed_files.push(TENANT_FILE.to_owned());
    if apply {
        opentide_workspace::fs::write_durable(&path, &updated)
            .map_err(|error| format!("{}: {error}", path.display()))?;
    }
    Ok(())
}

/// The policies a tenant's names resolve to on its listing, or what a
/// person must decide; managed matches skipped go to `skipped`.
fn resolve_tenant(
    found: &NamedTenant,
    tenants: &[SysdigTenant],
    listings: &mut Listings<'_, '_>,
    skipped: &mut Vec<String>,
) -> Result<Vec<TenantPolicy>, Vec<String>> {
    let tenant = found.name.as_str();
    let Some(configured) = tenants.iter().find(|held| held.name == tenant) else {
        return Err(vec![format!(
            "tenant {tenant}: it is not a configured Sysdig tenant"
        )]);
    };
    let listed = match listings.of(configured) {
        Some(Ok(listed)) => listed,
        Some(Err(reason)) => return Err(vec![format!("tenant {tenant}: {reason}")]),
        None => {
            return Err(vec![format!(
                "tenant {tenant}: its policies {} are names; pass --live to resolve them to ids",
                found
                    .names
                    .iter()
                    .map(|name| format!("{name:?}"))
                    .collect::<Vec<_>>()
                    .join(", ")
            )]);
        }
    };
    let mut problems = Vec::new();
    let mut policies = Vec::new();
    for name in &found.names {
        let matches: Vec<&PolicySummary> = listed
            .iter()
            .filter(|policy| policy.name == *name && opentide_core::sysdig::is_target(&policy.kind))
            .collect();
        for managed in matches.iter().filter(|policy| policy.managed) {
            skipped.push(format!(
                "tenant {tenant}: policy {name:?} ({}) is Sysdig-managed and cannot take a custom \
                 rule; skipped",
                managed.id
            ));
        }
        let custom: Vec<&&PolicySummary> =
            matches.iter().filter(|policy| !policy.managed).collect();
        match custom.as_slice() {
            [] => problems.push(format!(
                "tenant {tenant}: no policy named {name:?} that is not Sysdig-managed"
            )),
            [policy] => policies.push(TenantPolicy {
                kind: policy.kind.clone(),
                id: policy.id,
                name: name.clone(),
            }),
            several => problems.push(format!(
                "tenant {tenant}: {} policies are named {name:?} ({})",
                several.len(),
                several
                    .iter()
                    .map(|policy| format!("{} {}", policy.kind, policy.id))
                    .collect::<Vec<_>>()
                    .join(", ")
            )),
        }
    }
    if problems.is_empty() {
        Ok(policies)
    } else {
        Err(problems)
    }
}

fn report(migration: &Migration, args: &Args) -> Report {
    let data = vec![
        ("applied".to_owned(), Json::Bool(migration.applied)),
        ("live".to_owned(), Json::Bool(args.live)),
        ("scanned".to_owned(), int(migration.scanned)),
        (
            "changed_files".to_owned(),
            Json::Array(migration.changed_files.iter().map(Json::str).collect()),
        ),
        (
            "blocked_files".to_owned(),
            Json::Object(
                migration
                    .blocked
                    .iter()
                    .map(|(path, problems)| {
                        (
                            path.clone(),
                            Json::Array(problems.iter().map(Json::str).collect()),
                        )
                    })
                    .collect(),
            ),
        ),
        (
            "failed_files".to_owned(),
            Json::Object(
                migration
                    .failed_files
                    .iter()
                    .map(|(path, reason)| (path.clone(), Json::str(reason)))
                    .collect(),
            ),
        ),
        (
            "policies".to_owned(),
            Json::Object(
                migration
                    .resolved
                    .iter()
                    .map(|(name, id)| (name.clone(), Json::Int(*id)))
                    .collect(),
            ),
        ),
    ];
    let mut report = Report::completed(COMMAND, data);
    let mut warnings: Vec<String> = migration.skipped.clone();
    warnings.extend(migration.blocked.iter().flat_map(|(path, problems)| {
        problems
            .iter()
            .map(move |problem| format!("{path}: {problem}"))
    }));
    warnings.extend(
        migration
            .failed_files
            .iter()
            .map(|(path, reason)| format!("{path}: {reason}")),
    );
    report.warnings = warnings;
    let verb = if args.apply {
        "Rewrote"
    } else {
        "Would rewrite"
    };
    let files = super::counted(migration.changed_files.len(), "file");
    report.outcome.message = format!("{verb} {files} · {} scanned", migration.scanned);
    report.outcome.summary = Object::from([
        ("files".to_owned(), int(migration.changed_files.len())),
        ("blocked".to_owned(), int(migration.blocked.len())),
        ("scanned".to_owned(), int(migration.scanned)),
    ]);
    if !migration.failed_files.is_empty() {
        let message = format!(
            "{} file(s) could not be migrated safely and were left unchanged.",
            migration.failed_files.len()
        );
        issues(&mut report, message, ExitCode::Failure, ISSUES_FOUND);
    } else if !migration.blocked.is_empty() && !args.force {
        let hint = if args.live {
            "Fix each policy on the tenant or in the block by hand, then re-run."
        } else {
            "Re-run with --live to resolve policy names on the tenants."
        };
        let message = format!(
            "{verb} {files}; {} file(s) name policies that could not be resolved to ids. {hint} \
             Pass --force to treat this as success.",
            migration.blocked.len()
        );
        issues(
            &mut report,
            message,
            ExitCode::Usage,
            super::migrate::NEEDS_HUMAN_DECISION,
        );
    } else if !args.apply {
        report.outcome_kind = Some(OutcomeKind::Plan);
    }
    report
}

#[cfg(test)]
mod tests {
    use super::*;

    fn workspace(files: &[(&str, &str)]) -> tempfile::TempDir {
        let dir = tempfile::tempdir().unwrap();
        for (path, text) in files {
            let path = dir.path().join(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        }
        dir
    }

    fn tenant(name: &str) -> SysdigTenant {
        SysdigTenant {
            name: name.to_owned(),
            setup: opentide_core::json::Object::new(),
        }
    }

    fn policy(id: i64, name: &str, kind: &str, managed: bool) -> PolicySummary {
        PolicySummary {
            id,
            name: name.to_owned(),
            kind: kind.to_owned(),
            managed,
        }
    }

    const RULE: &str = "name: R\nconfigurations:\n  sysdig:\n    schema: platform::sysdig::1.0\n    \
                        status: STAGING\n    condition: proc.name = sh\n    policies:\n      \
                        - Runtime\n";

    fn listing(
        by_tenant: BTreeMap<&'static str, Vec<PolicySummary>>,
    ) -> impl FnMut(&SysdigTenant) -> Result<Vec<PolicySummary>, String> {
        move |tenant: &SysdigTenant| {
            by_tenant
                .get(tenant.name.as_str())
                .cloned()
                .ok_or_else(|| "unreachable".to_owned())
        }
    }

    #[test]
    fn live_names_become_ids_on_every_tenant_and_the_file_is_written() {
        let dir = workspace(&[("objects/rules/r.yaml", RULE)]);
        let tenants = [tenant("eu"), tenant("us")];
        let mut lister = listing(BTreeMap::from([
            (
                "eu",
                vec![
                    policy(101, "Runtime", "falco", false),
                    policy(5, "Runtime", "awscloudtrail", false),
                    policy(6, "Runtime", "falco", true),
                ],
            ),
            ("us", vec![policy(101, "Runtime", "falco", false)]),
        ]));
        let migration = migrate(dir.path(), &tenants, Some(&mut lister), true).unwrap();
        assert!(migration.applied);
        assert_eq!(migration.changed_files, ["objects/rules/r.yaml"]);
        assert!(migration.blocked.is_empty(), "{:?}", migration.blocked);
        assert_eq!(
            migration.resolved,
            BTreeMap::from([("Runtime".to_owned(), 101)])
        );
        assert_eq!(migration.skipped.len(), 1, "{:?}", migration.skipped);
        let written = std::fs::read_to_string(dir.path().join("objects/rules/r.yaml")).unwrap();
        assert!(
            written.contains("schema: platform::sysdig::1.1"),
            "{written}"
        );
        assert!(written.contains("- 101  # Runtime"), "{written}");
        let report = report(
            &migration,
            &Args {
                apply: true,
                live: true,
                force: false,
            },
        );
        assert_eq!(report.outcome.exit_code, ExitCode::Success);
    }

    #[test]
    fn a_name_two_tenants_disagree_on_or_none_has_leaves_the_file_unchanged() {
        for (eu, us, expected) in [
            (
                vec![policy(101, "Runtime", "falco", false)],
                vec![policy(202, "Runtime", "falco", false)],
                "policy \"Runtime\" is 101 on tenant eu and 202 on tenant us",
            ),
            (
                vec![policy(101, "Runtime", "falco", false)],
                vec![policy(1, "Other", "falco", false)],
                "tenant us: no falco policy named \"Runtime\" that is not Sysdig-managed",
            ),
            (
                vec![
                    policy(101, "Runtime", "falco", false),
                    policy(102, "Runtime", "falco", false),
                ],
                vec![policy(101, "Runtime", "falco", false)],
                "tenant eu: 2 falco policies are named \"Runtime\" (101, 102)",
            ),
        ] {
            let dir = workspace(&[("objects/rules/r.yaml", RULE)]);
            let tenants = [tenant("eu"), tenant("us")];
            let mut lister = listing(BTreeMap::from([("eu", eu), ("us", us)]));
            let migration = migrate(dir.path(), &tenants, Some(&mut lister), true).unwrap();
            assert!(migration.changed_files.is_empty());
            assert_eq!(
                migration.blocked["objects/rules/r.yaml"],
                [expected.to_owned()]
            );
            let unchanged =
                std::fs::read_to_string(dir.path().join("objects/rules/r.yaml")).unwrap();
            assert_eq!(unchanged, RULE);
            let report = report(&migration, &Args::default());
            assert_eq!(report.outcome.exit_code, ExitCode::Usage);
        }
    }

    #[test]
    fn a_block_limited_to_one_tenant_resolves_there_only() {
        let rule = RULE.replace("    policies:", "    tenants: [eu]\n    policies:");
        let dir = workspace(&[("objects/rules/r.yaml", &rule)]);
        let tenants = [tenant("eu"), tenant("us")];
        let mut lister = listing(BTreeMap::from([(
            "eu",
            vec![policy(101, "Runtime", "falco", false)],
        )]));
        let migration = migrate(dir.path(), &tenants, Some(&mut lister), false).unwrap();
        assert_eq!(migration.changed_files, ["objects/rules/r.yaml"]);
        // A dry run writes nothing.
        let kept = std::fs::read_to_string(dir.path().join("objects/rules/r.yaml")).unwrap();
        assert_eq!(kept, rule);
    }

    #[test]
    fn offline_the_schema_and_source_are_rewritten_and_the_names_reported() {
        let rule = RULE.replace(
            "    condition: proc.name = sh\n",
            "    source: aws_cloudtrail\n    condition: ct.name = x\n",
        );
        let dir = workspace(&[
            ("objects/rules/r.yaml", &rule),
            ("objects/rules/other.yaml", "name: O\n"),
        ]);
        let migration = migrate(dir.path(), &[tenant("eu")], None, true).unwrap();
        assert_eq!(migration.scanned, 2);
        assert_eq!(migration.changed_files, ["objects/rules/r.yaml"]);
        assert_eq!(
            migration.blocked["objects/rules/r.yaml"],
            ["policy \"Runtime\" is a name; pass --live to resolve it to its id"]
        );
        let written = std::fs::read_to_string(dir.path().join("objects/rules/r.yaml")).unwrap();
        assert!(
            written.contains("schema: platform::sysdig::1.1"),
            "{written}"
        );
        assert!(written.contains("source: awscloudtrail"), "{written}");
        assert!(written.contains("- Runtime\n"), "{written}");
        let forced = report(
            &migration,
            &Args {
                apply: true,
                live: false,
                force: true,
            },
        );
        assert_eq!(forced.outcome.exit_code, ExitCode::Success);
    }

    #[test]
    fn an_unreachable_tenant_or_a_source_with_no_policy_type_blocks_the_file() {
        let dir = workspace(&[("objects/rules/r.yaml", RULE)]);
        let mut lister = listing(BTreeMap::new());
        let migration = migrate(dir.path(), &[tenant("eu")], Some(&mut lister), true).unwrap();
        assert_eq!(
            migration.blocked["objects/rules/r.yaml"],
            ["tenant eu: unreachable"]
        );
        let none = migrate(dir.path(), &[], Some(&mut lister), true).unwrap();
        assert!(none.blocked["objects/rules/r.yaml"][0].starts_with("no Sysdig tenant"));
    }

    /// The command as a person runs it: the workspace's Sysdig tenants read
    /// from `platforms/sysdig.toml`, and each one's policies listed over
    /// HTTP with the tenant's token; nothing is written to the tenant.
    #[test]
    fn run_reads_the_workspaces_tenants_and_lists_their_policies() {
        let rt = tokio::runtime::Runtime::new().unwrap();
        let server = rt.block_on(wiremock::MockServer::start());
        rt.block_on(
            wiremock::Mock::given(wiremock::matchers::method("GET"))
                .and(wiremock::matchers::path("/api/v2/policies"))
                .and(wiremock::matchers::header(
                    "authorization",
                    "Bearer migrate-test-token",
                ))
                .respond_with(wiremock::ResponseTemplate::new(200).set_body_json(
                    serde_json::json!([
                        {"id": 101, "name": "Runtime", "type": "falco", "templateId": 0},
                    ]),
                ))
                .mount(&server),
        );
        let setup = format!(
            "[platform]\nenabled = true\nname = \"Sysdig Secure\"\n\n[[tenants]]\nname = \
             \"eu\"\nstrategies = [\"PREVIEW\"]\n[tenants.setup]\nssl = false\nurl = \
             \"{}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\n",
            server.uri()
        );
        let dir = workspace(&[
            (".opentide/configurations/platforms/sysdig.toml", &setup),
            ("objects/rules/r.yaml", RULE),
        ]);
        let env = Env::from_pairs([("SYSDIG_SECURE_API_TOKEN", "migrate-test-token")]);
        let args = Args {
            apply: true,
            live: true,
            force: false,
        };
        let report = run(&args, None, &env, dir.path(), None);
        assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
        let written = std::fs::read_to_string(dir.path().join("objects/rules/r.yaml")).unwrap();
        assert!(written.contains("- 101  # Runtime"), "{written}");
        let requests = rt.block_on(server.received_requests()).unwrap();
        assert!(
            requests
                .iter()
                .all(|request| request.method.as_str() == "GET"),
            "{requests:?}"
        );
    }

    /// Without `--apply` the run is a plan: nothing is written, and the
    /// outcome says so.
    #[test]
    fn a_run_without_apply_is_a_plan() {
        let dir = workspace(&[("objects/rules/r.yaml", RULE)]);
        let tenants = [tenant("eu")];
        let mut lister = listing(BTreeMap::from([(
            "eu",
            vec![policy(101, "Runtime", "falco", false)],
        )]));
        let migration = migrate(dir.path(), &tenants, Some(&mut lister), false).unwrap();
        assert!(!migration.applied);
        assert_eq!(migration.changed_files, ["objects/rules/r.yaml"]);
        assert_eq!(
            std::fs::read_to_string(dir.path().join("objects/rules/r.yaml")).unwrap(),
            RULE
        );
        let args = Args {
            apply: false,
            live: true,
            force: false,
        };
        assert_eq!(
            report(&migration, &args).outcome_kind,
            Some(OutcomeKind::Plan)
        );
        let applied = Args {
            apply: true,
            ..args
        };
        assert_eq!(report(&migration, &applied).outcome_kind, None);
    }

    const TENANT_FILE_TEXT: &str = "[platform]\nenabled = true\n\n[[tenants]]\nname = \"eu\"\n\
                                    [tenants.setup]\nurl = \"https://e\"\npolicies = \
                                    [\"Runtime\", \"AWS\"]\n";

    /// sysdig-1.1, Upgrade from 1.0: a tenant's names become
    /// `[tenants.setup.policies]`, each name's type the matched policy's
    /// own, a Sysdig-managed match skipped.
    #[test]
    fn live_a_tenants_policy_names_become_policies_keyed_by_type() {
        let dir = workspace(&[(TENANT_FILE, TENANT_FILE_TEXT)]);
        let tenants = [tenant("eu")];
        let mut lister = listing(BTreeMap::from([(
            "eu",
            vec![
                policy(101, "Runtime", "falco", false),
                policy(102, "AWS", "awscloudtrail", false),
                policy(5, "AWS", "awscloudtrail", true),
                policy(6, "Runtime", "malware", false),
            ],
        )]));
        let migration = migrate(dir.path(), &tenants, Some(&mut lister), true).unwrap();
        assert_eq!(migration.changed_files, [TENANT_FILE]);
        assert!(migration.blocked.is_empty(), "{:?}", migration.blocked);
        assert_eq!(migration.skipped.len(), 1, "{:?}", migration.skipped);
        let written = std::fs::read_to_string(dir.path().join(TENANT_FILE)).unwrap();
        assert!(
            written.contains(
                "policies = { falco = [{ id = 101, name = \"Runtime\" }], awscloudtrail = [{ id \
                 = 102, name = \"AWS\" }] }"
            ),
            "{written}"
        );
    }

    /// A tenant name with two custom matches, or none, leaves the file as it
    /// is, for a person; offline, its names are reported with `--live`.
    #[test]
    fn a_tenant_name_with_two_matches_or_none_leaves_the_file_unchanged() {
        for (listed, expected) in [
            (
                vec![
                    policy(101, "Runtime", "falco", false),
                    policy(103, "Runtime", "k8s_audit", false),
                    policy(102, "AWS", "awscloudtrail", false),
                ],
                "tenant eu: 2 policies are named \"Runtime\" (falco 101, k8s_audit 103)",
            ),
            (
                vec![policy(101, "Runtime", "falco", false)],
                "tenant eu: no policy named \"AWS\" that is not Sysdig-managed",
            ),
        ] {
            let dir = workspace(&[(TENANT_FILE, TENANT_FILE_TEXT)]);
            let mut lister = listing(BTreeMap::from([("eu", listed)]));
            let migration = migrate(dir.path(), &[tenant("eu")], Some(&mut lister), true).unwrap();
            assert!(migration.changed_files.is_empty());
            assert_eq!(migration.blocked[TENANT_FILE], [expected]);
            assert_eq!(
                std::fs::read_to_string(dir.path().join(TENANT_FILE)).unwrap(),
                TENANT_FILE_TEXT
            );
        }
        let dir = workspace(&[(TENANT_FILE, TENANT_FILE_TEXT)]);
        let migration = migrate(dir.path(), &[tenant("eu")], None, true).unwrap();
        assert_eq!(
            migration.blocked[TENANT_FILE],
            [
                "tenant eu: its policies \"Runtime\", \"AWS\" are names; pass --live to resolve \
              them to ids"
            ]
        );
        let migration = migrate(dir.path(), &[], None, true).unwrap();
        assert_eq!(
            migration.blocked[TENANT_FILE],
            ["tenant eu: it is not a configured Sysdig tenant"]
        );
        let dir = workspace(&[(TENANT_FILE, "[[tenants]\n")]);
        let migration = migrate(dir.path(), &[], None, true).unwrap();
        assert!(migration.failed_files[TENANT_FILE].starts_with("unreadable: "));
    }
}
