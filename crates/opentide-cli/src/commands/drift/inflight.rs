//! Inflight reconciliation (specifications `specs/drift.md`, *Inflight*).
//!
//! The staging job deploys a pull request's rules with `--strategy PREVIEW`
//! and commits that pull request's objects to `.opentide/inflight/`. A tenant
//! that accepts only `PREVIEW` therefore holds the last pull request's
//! version of a rule: not the committed one, and not drift. For each rule
//! with a shard, this module plans the rule a second time, from the shard's
//! object laid over the committed one (the overlay rule of the workspace
//! spec, read by [`opentide_compile::generate::inflight`], the reader
//! `generate inflight` and the explorer use), and drift reads the tenant
//! against both expectations.
//!
//! Nothing here writes: the shard's object is served to a second, in-memory
//! workspace over the disk, never to a file.

use std::collections::HashSet;
use std::path::PathBuf;
use std::sync::Arc;

use indexmap::IndexMap;
use opentide_compile::dry_run::{self, Request};
use opentide_compile::generate::inflight::{self, Shard};
use opentide_compile::plan::Tenant;
use opentide_compile::strategy::StatusStrategy;
use opentide_compile::{Json as Plain, Owned};
use opentide_connectors::drift::Difference;
use opentide_workspace::Workspace;

use super::{Expected, expectations, not_compiled, only_rules_failed};
use crate::commands::promotion_preview::Overlay;
use crate::json::{Json, Object};

/// The note of a finding whose rule has a shard older than `inflight_max_age`.
pub const STALE_INFLIGHT: &str = "stale_inflight";

/// `inflight_max_age`'s default, in days.
pub const DEFAULT_MAX_AGE: u32 = 14;

/// The pull request a shard comes from: what an `inflight` finding names.
#[derive(Clone, Debug, PartialEq)]
pub struct Change {
    /// `change.number`.
    pub number: Json,
    /// `change.url`.
    pub url: Json,
    /// The shard's `written_at`.
    pub written_at: String,
    /// For a `drifted` finding that matched neither expectation: the
    /// differences against the shard's expectation, beside the committed ones.
    pub differences: Option<Vec<Difference>>,
}

impl Change {
    /// The finding's `inflight` object.
    pub fn to_json(&self) -> Json {
        let mut row = Object::new();
        row.insert("number".into(), self.number.clone());
        row.insert("url".into(), self.url.clone());
        row.insert("written_at".into(), Json::str(&self.written_at));
        if let Some(differences) = &self.differences {
            row.insert(
                "differences".into(),
                Json::Array(differences.iter().map(Difference::to_json).collect()),
            );
        }
        Json::Object(row)
    }
}

/// One rule on one tenant, as a shard's version of it expects.
#[derive(Debug)]
pub struct Alternative {
    /// The shard's expectation.
    pub expected: Expected,
    /// The shard's pull request.
    pub change: Change,
    /// Whether the committed objects hold no such rule: the shard adds it.
    pub added: bool,
}

/// What the shards of a workspace add to a run: the expectations they make
/// on the tenants that take a shard, and the rules whose shard is stale.
#[derive(Debug, Default)]
pub struct Inflight {
    alternatives: IndexMap<(String, String, String), Alternative>,
    stale: HashSet<(String, String, String)>,
    /// What the run says about the shards it could not apply.
    pub warnings: Vec<String>,
}

impl Inflight {
    /// The shard's expectation of `rule`, if its tenant takes the shard.
    pub fn of(&self, rule: &Expected) -> Option<&Alternative> {
        self.alternatives.get(&key(rule))
    }

    /// Whether `rule`'s tenant would take a shard, but the shard is stale.
    pub fn is_stale(&self, rule: &Expected) -> bool {
        self.stale.contains(&key(rule))
    }

    /// The rules only a shard holds, to be expected beside the committed
    /// ones.
    pub fn added(&self) -> Vec<Expected> {
        self.alternatives
            .values()
            .filter(|alternative| alternative.added)
            .map(|alternative| alternative.expected.clone())
            .collect()
    }
}

fn key(rule: &Expected) -> (String, String, String) {
    (
        rule.platform.clone(),
        rule.tenant.clone(),
        rule.uuid.clone(),
    )
}

/// Whether `tenant` of `platform` accepts `PREVIEW` and nothing else: the
/// only tenant a shard applies to.
pub fn takes_shards(owned: &Owned, platform: &str, tenant: &str) -> bool {
    opentide_compile::plan::tenants(
        &owned.config,
        &opentide_schema::platforms::PlatformKey::new(platform),
    )
    .iter()
    .find(|table| table.name == tenant)
    .is_some_and(|table| Tenant::from_config(table).strategies == [StatusStrategy::Preview])
}

/// Whether a status deploys under every strategy: a rule of it reaches the
/// production tenants whatever they accept, so no shard applies.
fn is_universal(owned: &Owned, status: &str) -> bool {
    owned
        .statuses
        .strategy(status)
        .is_ok_and(|strategy| strategy == StatusStrategy::Universal)
}

/// Whole days from the ISO-8601 `written_at` to `now`; `None` when it does
/// not read.
fn age_days(written_at: &str, now: jiff::Timestamp) -> Option<i64> {
    let written: jiff::Timestamp = written_at.parse().ok().or_else(|| {
        // A date alone, or a time with no offset, is read as UTC.
        let text = if written_at.contains('T') {
            format!("{written_at}Z")
        } else {
            format!("{written_at}T00:00:00Z")
        };
        text.parse().ok()
    })?;
    Some(now.duration_since(written).as_secs().div_euclid(86_400))
}

/// The pull request of a wrapped shard.
fn change_of(shard: &Shard, written_at: String) -> Change {
    let change = shard.root().and_then(|root| root.get("change"));
    let field = |name: &str| {
        change
            .and_then(|change| change.get(name))
            .map_or(Json::Null, Json::from_node)
    };
    Change {
        number: field("number"),
        url: field("url"),
        written_at,
        differences: None,
    }
}

/// The dry run a run plans with, and what drift is asked: the inputs of
/// [`read`] that [`dry_run::run`] takes.
pub struct Plan<'a> {
    /// The workspace on the disk.
    pub workspace: &'a Workspace,
    /// Its configuration.
    pub owned: &'a Owned,
    /// The request the committed plan was made from.
    pub request: &'a Request,
    /// The git scope (a dry run with `--all` asks none).
    pub scope: dry_run::ChangedScope<'a>,
    /// Whether an environment variable is set.
    pub is_set: &'a dyn Fn(&str) -> bool,
    /// The moment the shards' ages are told from.
    pub now: jiff::Timestamp,
    /// `inflight_max_age`, in days.
    pub max_age: u32,
}

/// The shards a run applies: the files that lay them over the disk, the pull
/// request of each, and the rules whose shard is stale or adds the rule.
#[derive(Default)]
struct Applied {
    files: Vec<(PathBuf, Vec<u8>)>,
    pulls: IndexMap<String, Change>,
    stale: HashSet<String>,
    added: HashSet<String>,
    warnings: Vec<String>,
}

/// Which shards of `.opentide/inflight/` apply: those of a rule that pass
/// the overlay rule and the model check, and are not older than `max_age`.
/// A shard whose `written_at` does not read is stale: its age cannot be
/// shown, and a shard that hid drift for ever is what staleness exists to
/// stop.
fn apply(plan: &Plan<'_>) -> Applied {
    let workspace = plan.workspace;
    let root = workspace.root().to_path_buf();
    let shards = inflight::load(&root.join(".opentide").join("inflight"));
    let mut applied = Applied::default();
    if shards.is_empty() {
        return applied;
    }
    let (_, skipped) = inflight::overlay(workspace.index(), &shards);
    applied
        .warnings
        .extend(skipped.iter().map(|skipped| skipped.warning(&root)));
    let left_out: HashSet<&str> = skipped
        .iter()
        .map(|skipped| skipped.uuid.as_str())
        .collect();
    let (folder, _) = dry_run::rules_folder(workspace);
    for preview in inflight::previews(workspace.index(), &shards) {
        if preview.family != "rule" || left_out.contains(preview.uuid.as_str()) {
            continue;
        }
        let (Some(shard), Some(object)) = (shards.get(&preview.uuid), preview.document.root_node())
        else {
            continue;
        };
        let written_at = shard
            .root()
            .and_then(|root| root.get("written_at"))
            .and_then(opentide_schema::tree::Node::as_str)
            .unwrap_or_default()
            .to_owned();
        let old = age_days(&written_at, plan.now).is_none_or(|days| days > i64::from(plan.max_age));
        if old {
            applied.stale.insert(preview.uuid.clone());
            continue;
        }
        // The shard's object is served where the committed rule's file is,
        // or where a new rule's file would be.
        let committed = workspace
            .index()
            .get("rule", &preview.uuid)
            .map(|object| object.path.clone());
        if committed.is_none() {
            applied.added.insert(preview.uuid.clone());
        }
        applied.files.push((
            committed.unwrap_or_else(|| folder.join(format!("{}.yaml", preview.uuid))),
            Plain::from_node(object).to_compact().into_bytes(),
        ));
        applied
            .pulls
            .insert(preview.uuid.clone(), change_of(shard, written_at));
    }
    applied
}

/// What a run reads of the shards in `.opentide/inflight/`: the second plan
/// over the preview overlay, and the rules a shard cannot apply to.
/// `finish` completes each expectation of the second plan as the committed
/// ones were (`with_compiled`), against the workspace the plan was made on.
pub fn read(
    plan: &Plan<'_>,
    committed: &[Expected],
    finish: impl Fn(&Workspace, Vec<Expected>) -> Vec<Expected>,
) -> Inflight {
    let owned = plan.owned;
    let applied = apply(plan);
    let mut found = Inflight {
        warnings: applied.warnings,
        ..Inflight::default()
    };
    // A stale shard's rule is compared with the committed object alone, on
    // the tenants that would have taken the shard.
    for rule in committed {
        if applied.stale.contains(&rule.uuid) && takes_shards(owned, &rule.platform, &rule.tenant) {
            found.stale.insert(key(rule));
        }
    }
    if applied.files.is_empty() {
        return found;
    }
    let Ok(overlaid) = Workspace::open(
        Arc::new(Overlay::new(applied.files)),
        opentide_workspace::Options {
            roots: plan.workspace.options().roots.clone(),
        },
    ) else {
        found
            .warnings
            .push("inflight shards were not applied: the workspace did not open with them".into());
        return found;
    };
    let outcome = dry_run::run(&overlaid, owned, plan.request, plan.scope, plan.is_set);
    // A rule that does not compile, with the shards or without, fails the plan: only such a
    // failure leaves the rest of the shards applicable, and that rule takes none (#4223).
    if outcome.usage.is_some() || (outcome.exit_code != 0 && !only_rules_failed(&outcome)) {
        found.warnings.push(
            "inflight shards were not applied: the plan with them failed, so every rule is \
             compared with its committed object"
                .into(),
        );
        return found;
    }
    let planned = expectations(&outcome.payload);
    let failed = not_compiled(&outcome.payload, &planned);
    let compiled = planned
        .into_iter()
        .zip(failed)
        .filter_map(|(rule, failed)| failed.is_none().then_some(rule))
        .collect();
    for expected in finish(&overlaid, compiled) {
        let Some(pull) = applied.pulls.get(&expected.uuid) else {
            continue;
        };
        let held = committed.iter().find(|rule| key(rule) == key(&expected));
        if !takes_shards(owned, &expected.platform, &expected.tenant)
            || is_universal(owned, &expected.status)
            || held.is_some_and(|rule| is_universal(owned, &rule.status))
        {
            continue;
        }
        found.alternatives.insert(
            key(&expected),
            Alternative {
                added: held.is_none() || applied.added.contains(&expected.uuid),
                change: pull.clone(),
                expected,
            },
        );
    }
    found
}

#[cfg(test)]
mod age_tests {
    use super::age_days;

    #[test]
    fn a_time_with_no_offset_or_a_date_alone_is_read_as_utc() {
        let now: jiff::Timestamp = "2026-01-03T12:00:00Z".parse().unwrap();
        for (written, days) in [
            ("2026-01-01T12:00:00Z", Some(2)),
            ("2026-01-01T12:00:00", Some(2)),
            ("2026-01-01T13:00:00", Some(1)),
            ("2026-01-01", Some(2)),
            ("yesterday", None),
        ] {
            assert_eq!(age_days(written, now), days, "{written}");
        }
    }
}
