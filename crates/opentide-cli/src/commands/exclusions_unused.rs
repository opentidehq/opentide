//! `opentide exclusions hygiene --unused <window>`: the exclusions that
//! removed nothing over the window, on every tenant they reach, from a
//! backtest of the deployed rules ([`super::backtest`], `--exclusions`).
//!
//! An entry listed here is one a person may delete, so it is listed only when
//! every rule and tenant it applies to was measured and says so. One that a
//! measurement does not settle is counted as not judged.
//!
//! Verus: out of scope (rule 4): reads a backtest's rows and matches them with entries by name.

use std::collections::{BTreeMap, BTreeSet};

use opentide_compile::backtest::exclusions::Outcome;
use opentide_compile::exclusions::{RULE_SOURCE, WORKSPACE_SOURCE, hygiene};
use opentide_compile::{Owned, dry_run, plan};
use opentide_connectors::Registry;
use opentide_schema::configuration::backtest::{MAX_WINDOW_DAYS, Window};
use opentide_workspace::Workspace;

use super::Report;
use super::backtest;
use super::exclusions_hygiene::{COMMAND, Context, deployable};
use super::result::ExitCode;
use crate::json::Json;

/// What `--unused` found.
#[derive(Debug, Default, PartialEq, Eq)]
pub(super) struct Unused {
    /// The window, as given.
    pub window: String,
    /// The entries that removed nothing wherever they apply, by owner.
    pub entries: Vec<hygiene::Entry>,
    /// How many entries that apply a measurement did not settle.
    pub not_judged: usize,
}

/// The usage error of a `--unused` that is no window.
pub(super) fn check(window: &str) -> Option<Report> {
    if Window::parse(window).is_some() {
        return None;
    }
    Some(Report::usage(
        COMMAND,
        format!(
            "--unused must be whole days from 1d to {MAX_WINDOW_DAYS}d, like 30d, not {window}"
        ),
        "usage_invalid_value",
        "--unused",
        Some(window),
        &[],
    ))
}

/// Measures every exclusion of the deployed rules over `window` and judges
/// `written`, each entry with the uuid of its rule (`None` in
/// `exclusions.toml`). `Err` says why nothing was measured.
pub(super) fn measure(
    window: &str,
    cx: &Context<'_>,
    registry: &Registry,
    workspace: &Workspace,
    owned: &Owned,
    written: Vec<(Option<String>, hygiene::Entry)>,
) -> Result<Unused, String> {
    // Only the platforms a deploy sends to. Without one, an empty list would
    // mean every platform.
    let platforms = plan::enabled_with(&owned.config, &crate::plugins::plugin_ids());
    if platforms.is_empty() || written.is_empty() {
        return Ok(Unused {
            window: window.to_owned(),
            ..Unused::default()
        });
    }
    let report = backtest::run_with(
        &backtest::Args {
            platforms,
            all: true,
            window: Some(window.to_owned()),
            no_base: true,
            as_deployed: true,
            exclusions: true,
            ..backtest::Args::default()
        },
        &backtest::Context {
            repo: cx.repo,
            env: cx.env,
            cwd: cx.cwd,
            proxy: cx.proxy,
            version: cx.version,
            interrupted: cx.interrupted,
            now: cx.now,
        },
        registry,
    );
    // Exit 1 is a rule over its budget: measured all the same.
    if report.outcome.exit_code == ExitCode::Usage {
        return Err(report.outcome.failure.map_or_else(
            || "the backtest did not run".to_owned(),
            |failure| failure.message,
        ));
    }
    let results = report
        .outcome
        .data
        .get("results")
        .and_then(Json::as_array)
        .ok_or("the backtest has no results")?;
    let (rules_dir, folder) = dry_run::rules_folder(workspace);
    let files = plan::local_scope(workspace.fs().as_ref(), &rules_dir, &folder).files;
    let every_rule_read = files.len() == deployable(workspace).len();
    Ok(judge(window, results, every_rule_read, written))
}

/// What names one entry: the rule and platform it is written in (both empty in
/// `exclusions.toml`), then its name.
type Key = (String, String, String);

/// Judges `written` from the `results` of a backtest. A file entry may apply
/// to a rule that does not read, so without `every_rule_read` none is judged.
fn judge(
    window: &str,
    results: &[Json],
    every_rule_read: bool,
    written: Vec<(Option<String>, hygiene::Entry)>,
) -> Unused {
    let text = |value: &Json, key: &str| {
        value
            .get(key)
            .and_then(Json::as_str)
            .unwrap_or_default()
            .to_owned()
    };
    let mut outcomes: BTreeMap<Key, BTreeSet<String>> = BTreeMap::new();
    // The rules, by uuid and platform, with a result that does not name the
    // exclusions that apply.
    let mut unnamed: BTreeSet<(String, String)> = BTreeSet::new();
    for result in results {
        let uuid = result
            .get("rule")
            .map(|rule| text(rule, "uuid"))
            .unwrap_or_default();
        let platform = text(result, "platform");
        let Some(effects) = result.get("exclusions").and_then(Json::as_array) else {
            // A skipped rule is one that is not deployed.
            if text(result, "status") != "skipped" {
                unnamed.insert((uuid, platform));
            }
            continue;
        };
        for effect in effects {
            let (rule, on) = if text(effect, "source") == WORKSPACE_SOURCE {
                (String::new(), String::new())
            } else {
                debug_assert_eq!(text(effect, "source"), RULE_SOURCE);
                (uuid.clone(), platform.clone())
            };
            outcomes
                .entry((rule, on, text(effect, "name")))
                .or_default()
                .insert(text(effect, "outcome"));
        }
    }
    let mut found = Unused {
        window: window.to_owned(),
        ..Unused::default()
    };
    for (uuid, entry) in written {
        let rule = uuid.unwrap_or_default();
        let platform = entry.platform.clone().unwrap_or_default();
        let whole = if entry.platform.is_some() {
            !unnamed.contains(&(rule.clone(), platform.clone()))
        } else {
            every_rule_read && unnamed.is_empty()
        };
        let seen = outcomes.get(&(rule, platform, entry.name.clone()));
        let is = |outcome: Outcome| seen.is_some_and(|seen| seen.contains(outcome.name()));
        if is(Outcome::Removes) || is(Outcome::Overlaps) {
            continue;
        }
        if is(Outcome::Unknown) || !whole {
            found.not_judged += 1;
        } else if is(Outcome::RemovesNothing) {
            found.entries.push(entry);
        }
    }
    found.entries.sort();
    found
}

#[cfg(test)]
mod tests {
    use super::*;

    fn entry(rule: Option<&str>, name: &str) -> (Option<String>, hygiene::Entry) {
        (
            rule.map(str::to_owned),
            hygiene::Entry {
                owner: "soc".into(),
                expires: None,
                name: name.into(),
                rule: rule.map(|_| "R".into()),
                platform: rule.map(|_| "sentinel".into()),
            },
        )
    }

    /// One result of rule `uuid`: `(source, name, outcome)` of each exclusion,
    /// or no `exclusions` key.
    fn result(uuid: &str, status: &str, effects: Option<&[(&str, &str, &str)]>) -> Json {
        let mut result = vec![
            ("rule", Json::object([("uuid", Json::str(uuid))])),
            ("platform", Json::str("sentinel")),
            ("status", Json::str(status)),
        ];
        if let Some(effects) = effects {
            result.push((
                "exclusions",
                Json::Array(
                    effects
                        .iter()
                        .map(|(source, name, outcome)| {
                            Json::object([
                                ("source", Json::str(*source)),
                                ("name", Json::str(*name)),
                                ("outcome", Json::str(*outcome)),
                            ])
                        })
                        .collect(),
                ),
            ));
        }
        Json::object(result)
    }

    fn judged(
        results: &[Json],
        written: Vec<(Option<String>, hygiene::Entry)>,
    ) -> (Vec<String>, usize) {
        let found = judge("30d", results, true, written);
        (
            found.entries.into_iter().map(|entry| entry.name).collect(),
            found.not_judged,
        )
    }

    const NOTHING: &str = "removes_nothing";

    #[test]
    fn an_entry_is_listed_only_when_every_tenant_says_it_removed_nothing() {
        for (second, listed, not_judged) in [
            (NOTHING, true, 0),
            ("removes", false, 0),
            ("overlaps", false, 0),
            ("unknown", false, 1),
        ] {
            for (rule, source) in [(Some("1"), "rule"), (None, "workspace")] {
                let results = [
                    result("1", "within", Some(&[(source, "a", NOTHING)])),
                    result("1", "within", Some(&[(source, "a", second)])),
                ];
                let expected = if listed { vec!["a".to_owned()] } else { vec![] };
                assert_eq!(
                    judged(&results, vec![entry(rule, "a")]),
                    (expected, not_judged),
                    "{second} {source}"
                );
            }
        }
    }

    #[test]
    fn a_removal_on_one_tenant_settles_an_unknown_on_another() {
        let results = [
            result("1", "within", Some(&[("rule", "a", "unknown")])),
            result("1", "within", Some(&[("rule", "a", "removes")])),
        ];
        assert_eq!(judged(&results, vec![entry(Some("1"), "a")]), (vec![], 0));
    }

    #[test]
    fn entries_of_one_name_in_two_rules_and_the_file_are_judged_apart() {
        let results = [
            result("1", "within", Some(&[("rule", "a", NOTHING)])),
            result(
                "2",
                "within",
                Some(&[("rule", "a", "removes"), ("workspace", "a", "unknown")]),
            ),
        ];
        let written = vec![
            entry(Some("1"), "a"),
            entry(Some("2"), "a"),
            entry(None, "a"),
        ];
        assert_eq!(judged(&results, written), (vec!["a".to_owned()], 1));
    }

    #[test]
    fn an_entry_that_applies_nowhere_is_neither_listed_nor_counted() {
        let results = [result("1", "within", Some(&[]))];
        let written = vec![entry(Some("1"), "expired"), entry(None, "elsewhere")];
        assert_eq!(judged(&results, written), (vec![], 0));
    }

    #[test]
    fn a_result_that_names_no_exclusions_leaves_what_may_apply_not_judged() {
        let known = result(
            "1",
            "within",
            Some(&[("rule", "a", NOTHING), ("workspace", "f", NOTHING)]),
        );
        let written = || vec![entry(Some("1"), "a"), entry(None, "f")];
        let other = result("2", "unreachable", None);
        assert_eq!(
            judged(&[known.clone(), other], written()),
            (vec!["a".to_owned()], 1)
        );
        let own = result("1", "unreachable", None);
        assert_eq!(judged(&[known.clone(), own], written()), (vec![], 2));
        // A retired rule is not deployed: it says nothing against them.
        let retired = result("2", "skipped", None);
        assert_eq!(
            judged(&[known.clone(), retired], written()),
            (vec!["a".to_owned(), "f".to_owned()], 0)
        );
        // A rule file that does not read may be one the file entry applies to.
        let found = judge("30d", &[known], false, written());
        assert_eq!((found.entries.len(), found.not_judged), (1, 1));
    }

    #[test]
    fn the_window_is_whole_days_in_range() {
        assert!(check("1d").is_none() && check("90d").is_none());
        for wrong in ["0d", "91d", "30", "", "4w"] {
            assert!(check(wrong).is_some(), "{wrong}");
        }
    }
}
