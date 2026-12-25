//! `opentide lint --plan <file>`: the level each lint has on one object, and
//! the setting it came from (`specs/linting.md`, "Which level applies").
//!
//! Verus: pending #5360

use std::path::Path;

use opentide_schema::configuration::conditions::{Object, Text};
use opentide_schema::configuration::level::Level;
use opentide_schema::configuration::lint::LintConfig;
use opentide_schema::configuration::lints::{CATALOGUE, Entry, Judged};
use opentide_schema::configuration::resolver::{Finding, Resolver};
use opentide_schema::platforms::PLATFORMS;
use serde::Serialize;

use super::levels::{Reading, TenantReach, has_visibility, object_facts};
use super::{LintCheck, Tree, enabled_checks, folder_of, kind_of, relative};
use crate::fields;

/// The levels of the lints on one object.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[non_exhaustive]
pub struct Plan {
    /// Its file, relative to the workspace.
    pub path: String,
    /// `threat`, `objective` or `rule`.
    pub kind: String,
    /// Its name; empty when it has none.
    pub name: String,
    /// A rule's platform blocks; one part without a platform for an object that
    /// has none.
    pub blocks: Vec<Part>,
}

/// One platform block, or the whole of an object without one.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[non_exhaustive]
pub struct Part {
    /// The block's platform.
    pub platform: Option<String>,
    /// Its alert severity.
    pub severity: Option<String>,
    /// Its status.
    pub status: Option<String>,
    /// The tenants it deploys to.
    pub tenants: Vec<String>,
    /// Every lint that can report something here, in the catalogue's order.
    pub lints: Vec<Planned>,
}

/// The level of one lint.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[non_exhaustive]
pub struct Planned {
    /// Its code.
    pub code: String,
    /// Its group.
    pub group: String,
    /// Its check.
    pub check: String,
    /// Its level.
    pub level: &'static str,
    /// The setting that decided.
    pub from: String,
    /// Whether a comment may allow a finding.
    pub allow: bool,
}

/// The language prefixes of codes that are no language's name, with the
/// platform that reads them.
const SHARED_PREFIXES: [(&str, &str); 2] = [("ecs", "elastic"), ("cbc", "carbon_black_cloud")];

/// The lints of an Elastic block's own keys, whose codes have no prefix.
const ELASTIC_CODES: [&str; 4] = [
    "lookback_zero",
    "lookback_long",
    "threshold_lookback",
    "risk_band",
];

/// Whether `code` can be found in a block of `platform`: a code that starts
/// with the name of a language or a platform is that one's.
// unproved(pending #5360)
fn concerns(code: &str, platform: &str) -> bool {
    if ELASTIC_CODES.contains(&code) {
        return platform == "elastic";
    }
    let names = |name: &str| {
        code.strip_prefix(name)
            .is_some_and(|rest| rest.starts_with('_'))
    };
    let mut owned = false;
    for row in PLATFORMS {
        let id = row.id;
        let own = names(id)
            || row.offline_languages.iter().any(|language| names(language))
            || SHARED_PREFIXES
                .iter()
                .any(|(prefix, reader)| *reader == id && names(prefix));
        if own && id == platform {
            return true;
        }
        owned |= own;
    }
    !owned
}

// unproved(pending #5360)
fn written(values: &[Text]) -> Option<String> {
    values.first().map(|value| value.iter().collect())
}

/// What one part of a plan is asked with.
struct Asked<'a> {
    resolver: &'a Resolver,
    enabled: &'a [LintCheck],
    object: &'a Object,
    block: Option<usize>,
    platform: Option<&'a str>,
}

impl Asked<'_> {
    /// Every lint that can report something here, with its level.
    // unproved(pending #5360)
    fn lints(&self) -> Vec<Planned> {
        CATALOGUE
            .lints
            .values()
            .filter(|lint| lint.is_reported())
            .filter(|lint| match self.platform {
                Some(platform) => concerns(&lint.code, platform),
                None => lint.judged == Judged::Object,
            })
            .flat_map(|lint| self.lint(lint))
            .collect()
    }

    /// The level of `lint`, then of each of its cases whose level is another.
    // unproved(pending #5360)
    fn lint(&self, lint: &Entry) -> Vec<Planned> {
        // A check this version does not have reports nothing to turn off.
        let runs = LintCheck::parse(&lint.check).is_none_or(|check| self.enabled.contains(&check));
        if !runs {
            let from = format!("[{}] enabled", lint.check);
            return vec![planned(lint, Level::Off, from, true)];
        }
        let block = self.block.filter(|_| lint.judged != Judged::Object);
        let level = |case: Option<&str>| {
            self.resolver.resolve(
                &Finding {
                    code: &lint.code,
                    case,
                    language: None,
                    platform: self.platform,
                    block,
                },
                self.object,
            )
        };
        let mut all: Vec<Planned> = Vec::new();
        // Whether the workspace has a visibility.toml is known: the resolver
        // gives that case's level by itself where it applies.
        let cases = lint.cases.iter().filter(|case| !case.no_visibility);
        let cases = cases.map(|case| Some(case.when.as_str()));
        for found in std::iter::once(None).chain(cases).filter_map(level) {
            let name = found.level.name();
            if all.first().is_none_or(|own| own.level != name) {
                all.push(planned(lint, found.level, found.from, found.allow));
            }
        }
        all
    }
}

fn planned(lint: &Entry, level: Level, from: String, allow: bool) -> Planned {
    Planned {
        code: lint.code.clone(),
        group: lint.group.clone(),
        check: lint.check.clone(),
        level: level.name(),
        from,
        allow,
    }
}

impl crate::Workspace {
    /// The levels `config` gives the lints on the object in `file`, which is
    /// absolute. `None` for a file that is no object of the workspace.
    #[must_use]
    // unproved(pending #5360)
    pub fn lint_plan(
        &self,
        config: &LintConfig,
        file: &Path,
        reach: Option<&dyn TenantReach>,
    ) -> Option<Plan> {
        let fs = self.fs();
        let tree = Tree::of(self);
        let wanted = fs.resolve(file);
        let source = self
            .index()
            .sources
            .iter()
            .find(|source| fs.resolve(&source.path) == wanted)?;
        let kind = kind_of(folder_of(&tree.folders, &source.path)?.kind);
        let path = relative(&fs.resolve(tree.root), &source.path);
        let root = self.document(&source.path)?.root_node()?;
        let reading = Reading {
            index: Some(self.index().as_ref()),
            reach,
        };
        let object = object_facts(kind, &path, Some(root), reading);
        let visibility = has_visibility(fs.as_ref(), self.root());
        let resolver = Resolver::new(config).with_visibility(visibility);
        let enabled = enabled_checks(config);
        let asked = |block: Option<usize>, platform: Option<&str>| {
            Asked {
                resolver: &resolver,
                enabled: &enabled,
                object: &object,
                block,
                platform,
            }
            .lints()
        };
        let mut blocks: Vec<Part> = object
            .blocks
            .iter()
            .enumerate()
            .map(|(at, block)| {
                let platform = written(&block.platforms);
                Part {
                    lints: asked(Some(at), platform.as_deref()),
                    platform,
                    severity: written(&block.severity),
                    status: written(&block.status),
                    tenants: block
                        .tenants
                        .iter()
                        .map(|tenant| tenant.iter().collect())
                        .collect(),
                }
            })
            .collect();
        if blocks.is_empty() {
            blocks.push(Part {
                platform: None,
                severity: None,
                status: None,
                tenants: Vec::new(),
                lints: asked(None, None),
            });
        }
        Some(Plan {
            path,
            kind: kind.to_owned(),
            name: fields::text(root.get("name")).unwrap_or_default(),
            blocks,
        })
    }
}
