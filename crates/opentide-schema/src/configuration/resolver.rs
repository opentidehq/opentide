//! The one resolver of a finding's level: [`Resolver`] holds a read
//! `lint.toml` ([`LintConfig`]) and answers for `lint`, `validate`, the
//! language server and MCP alike.
//!
//! The decision is [`level::resolve_level`]'s, which is proved. This module
//! gives the catalogue's names their numbers, writes a setting on a replaced
//! code under the code that replaced it, and words where the level came from.
//!
//! Verus: pending #5360

use super::conditions::{Object, Text, text};
use super::level::{self, CheckLevel, From, Level, Name, Policy, Set};
use super::lint::{CHECK_NAMES, Conditions, Levels, LintConfig};
use super::lints::{CATALOGUE, Entry, GROUPS};

/// A finding, as far as its level goes.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Finding<'a> {
    /// The lint's code.
    pub code: &'a str,
    /// The case of the lint it is (its `when`), if it is one.
    pub case: Option<&'a str>,
    /// The language of its query.
    pub language: Option<&'a str>,
    /// The platform of its block.
    pub platform: Option<&'a str>,
    /// Its block's place among the object's; `None` for a finding on the whole
    /// object.
    pub block: Option<usize>,
}

/// The level of a finding.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Resolution {
    /// The level.
    pub level: Level,
    /// The setting that decided, as `lint --plan` prints it.
    pub from: String,
    /// Whether a comment may allow the finding.
    pub allow: bool,
}

/// A read `lint.toml`, ready to answer.
#[derive(Debug, Clone, Default)]
pub struct Resolver {
    severity: Vec<CheckLevel>,
    codes: Levels,
    overrides: Vec<Entries>,
    undeclared: bool,
}

/// An `[[overrides]]` entry, with the levels as they were written.
#[derive(Debug, Clone)]
struct Entries {
    name: String,
    written: Levels,
    entry: level::Override,
}

/// The place of an item in a list no longer than the catalogue.
// unproved(pending #5360)
fn number(at: Option<usize>) -> Option<u32> {
    at.and_then(|at| u32::try_from(at).ok())
}

fn code_number(code: &str) -> Option<u32> {
    number(CATALOGUE.lints.get_index_of(code))
}

// unproved(pending #5360)
fn group_number(group: &str) -> Option<u32> {
    number(GROUPS.iter().position(|known| *known == group))
}

// unproved(pending #5360)
fn check_number(check: &str) -> Option<u32> {
    number(CHECK_NAMES.iter().position(|known| *known == check))
}

/// A table of levels under the numbers of its names.
// unproved(pending #5360)
fn sets(levels: &Levels) -> Vec<Set> {
    levels
        .iter()
        .filter_map(|(name, level)| {
            let name = group_number(name)
                .map(Name::Group)
                .or_else(|| code_number(name).map(Name::Code))?;
            Some(Set {
                name,
                level: *level,
            })
        })
        .collect()
}

/// What `levels` says of a code that `lint` replaced in the finding's language
/// or on its platform: the most severe, when the table does not set `lint`.
// unproved(pending #5360)
fn replaced<'l>(
    levels: &'l Levels,
    lint: &Entry,
    finding: &Finding<'_>,
) -> Option<(&'l str, Level)> {
    if levels.iter().any(|(name, _)| *name == lint.code) {
        return None;
    }
    let mut found: Option<(&str, Level)> = None;
    for old in lint.replaced(finding.language, finding.platform) {
        let Some((name, level)) = levels.iter().find(|(name, _)| name == old) else {
            continue;
        };
        if found.is_none_or(|(_, known)| known.most_severe(*level) != known) {
            found = Some((name, *level));
        }
    }
    found
}

// unproved(pending #5360)
fn texts(values: Option<&Vec<String>>) -> Option<Vec<Text>> {
    values.map(|values| values.iter().map(|value| text(value)).collect())
}

impl Conditions {
    /// The conditions as the matcher reads them.
    fn shared(&self) -> super::conditions::Conditions {
        super::conditions::Conditions {
            kinds: texts(self.kinds.as_ref()),
            paths: texts(self.paths.as_ref()),
            objective_priority: texts(self.objective_priority.as_ref()),
            platforms: texts(self.platforms.as_ref()),
            tenants: texts(self.tenants.as_ref()),
            severity: texts(self.severity.as_ref()),
            status: texts(self.status.as_ref()),
            flags: texts(self.flags.as_ref()),
            uses: texts(self.uses.as_ref()),
        }
    }
}

/// The level of a finding on the workspace, from its level at each place it was
/// found. A place that is off is left out, and the finding is gone when fewer
/// than `needs` are left; its level is the highest of the rest.
#[must_use]
// unproved(pending #5360)
pub fn highest(places: Vec<Resolution>, needs: usize) -> Option<Resolution> {
    let levels: Vec<Level> = places.iter().map(|place| place.level).collect();
    let at = level::highest(&levels, needs)?;
    places.into_iter().nth(at)
}

impl Resolver {
    /// The resolver of `config`.
    #[must_use]
    // unproved(pending #5360)
    pub fn new(config: &LintConfig) -> Self {
        Self {
            severity: config
                .checks
                .iter()
                .filter_map(|(name, check)| {
                    Some(CheckLevel {
                        check: check_number(name)?,
                        level: check.severity?,
                    })
                })
                .collect(),
            codes: config.codes.clone(),
            overrides: config
                .overrides
                .iter()
                .map(|entry| Entries {
                    name: entry.name.clone(),
                    written: entry.codes.clone(),
                    entry: level::Override {
                        name: text(&entry.name),
                        conditions: entry.conditions.shared(),
                        codes: sets(&entry.codes),
                        allow: entry.allow,
                    },
                })
                .collect(),
            undeclared: false,
        }
    }

    /// The resolver for a workspace that has a `visibility.toml`, or has none:
    /// a lint may have a level of its own for the second.
    #[must_use]
    pub const fn with_visibility(mut self, has: bool) -> Self {
        self.undeclared = !has;
        self
    }

    /// Whether a level can depend on the object: without an `[[overrides]]`
    /// entry nothing of it need be read.
    #[must_use]
    pub fn reads_objects(&self) -> bool {
        !self.overrides.is_empty()
    }

    /// The level of `finding` on `object`. `None` for a code that is no lint's:
    /// the finding keeps the level it has.
    #[must_use]
    // unproved(pending #5360)
    pub fn resolve(&self, finding: &Finding<'_>, object: &Object) -> Option<Resolution> {
        let entry = CATALOGUE.lint(finding.code)?;
        let lint = level::Lint {
            code: code_number(&entry.code)?,
            group: group_number(&entry.group)?,
            check: check_number(&entry.check)?,
            level: entry.level,
        };
        let case = match finding.case {
            Some(when) => entry.cases.iter().find(|case| case.when == when),
            None => entry.undeclared_case().filter(|_| self.undeclared),
        };
        // A replaced code's level, written under the code that replaced it.
        let under = |levels: &Levels| {
            replaced(levels, entry, finding).map(|(_, level)| Set {
                name: Name::Code(lint.code),
                level,
            })
        };
        let mut codes = sets(&self.codes);
        codes.extend(under(&self.codes));
        let overrides: Vec<level::Override> = self
            .overrides
            .iter()
            .map(|own| {
                let mut entry = own.entry.clone();
                entry.codes.extend(under(&own.written));
                entry
            })
            .collect();
        let policy = Policy {
            severity: self.severity.clone(),
            codes,
            overrides: overrides.iter().collect(),
        };
        // A block the object does not have is not judged by another's.
        let block = finding.block.filter(|at| *at < object.blocks.len());
        let decision =
            level::resolve_level(&policy, &lint, case.map(|case| case.level), object, block);
        let written = |levels: &Levels, name: Name| match name {
            Name::Group(_) => entry.group.clone(),
            Name::Code(_) => replaced(levels, entry, finding)
                .map_or_else(|| entry.code.clone(), |(old, _)| old.to_owned()),
        };
        let from = match decision.from {
            From::Default => case.map_or_else(
                || "default".to_owned(),
                |case| format!("default: {}", case.when),
            ),
            From::Check => format!("[{}] severity", entry.check),
            From::Codes(name) => format!("[codes] {}", written(&self.codes, name)),
            From::Override(at, _) => format!(
                "override {}",
                self.overrides.get(at).map_or("", |own| own.name.as_str())
            ),
        };
        Some(Resolution {
            level: decision.level,
            from,
            allow: decision.allow,
        })
    }
}
