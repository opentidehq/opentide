//! `cargo xtask check-duties`: what every platform owes, one row a [`Duty`],
//! one [`Cell`] a platform of the registry (`opentide_schema::platforms`).
//!
//! A cell names the test that holds the duty, or says why there is none. The
//! check fails on a platform without a cell, so a new platform answers every
//! row; on a named test that is gone, `#[ignore]`d, asserts nothing or does not
//! mention its platform; on a kept exception whose section is gone or does not
//! name the platform; and on a [`Cell::Missing`] once a test called
//! `duty_<duty>_<platform>` exists ([`Duty::test_name`]), so the gap is
//! replaced by the test that closed it.
//!
//! The check does not read behaviour: that a named test holds its duty is the
//! reviewer's to check when the cell is written.

use opentide_schema::platforms::PLATFORMS;
use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

/// One thing every platform owes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Duty {
    /// A deploy that deletes a rule the tenant no longer has does not fail (a
    /// `404` or its like, read as the rule's own).
    RemovedRuleGone,
    /// A deploy of a rule the tenant already holds as sent does not write it.
    UnchangedNotWritten,
    /// An `opentide query` answer the vendor calls incomplete says `partial`.
    IncompleteIsPartial,
    /// A deploy clears a setting the block stopped sending: the tenant does
    /// not keep its old value.
    SettingCleared,
    /// A name or count limit the vendor documents is checked (or applied)
    /// before the rule is sent.
    LimitsChecked,
    /// A `401` or a `403` to a live check is the tenant's failure, not a
    /// refusal of the query.
    RefusalIsTenants,
}

impl Duty {
    /// Every duty: each has one row in [`TABLE`].
    pub const ALL: &'static [Self] = &[
        Self::RemovedRuleGone,
        Self::UnchangedNotWritten,
        Self::IncompleteIsPartial,
        Self::SettingCleared,
        Self::LimitsChecked,
        Self::RefusalIsTenants,
    ];

    /// The duty's name in messages and test names.
    #[must_use]
    pub const fn slug(self) -> &'static str {
        match self {
            Self::RemovedRuleGone => "removed_rule_gone",
            Self::UnchangedNotWritten => "unchanged_not_written",
            Self::IncompleteIsPartial => "incomplete_is_partial",
            Self::SettingCleared => "setting_cleared",
            Self::LimitsChecked => "limits_checked",
            Self::RefusalIsTenants => "refusal_is_tenants",
        }
    }

    /// The name a test that closes a [`Cell::Missing`] takes.
    #[must_use]
    pub fn test_name(self, platform: &str) -> String {
        format!("duty_{}_{platform}", self.slug())
    }
}

/// What a platform has for a duty.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Cell {
    /// `<file>::<test function>`, from the repository root.
    Test(&'static str),
    /// `<file>::<test function>` of one test over a table of platforms: the
    /// table is outside the function, so its file quotes the platform's id.
    Walks(&'static str),
    /// The platform cannot owe it, and why.
    NotApplicable(&'static str),
    /// The platform does not do it, by a documented decision:
    /// `<file>#<heading anchor>`.
    Kept(&'static str),
    /// No test holds it: the gap, after the issue that owns it if one does.
    Missing(&'static str),
}

/// One duty's cells, by platform id.
#[derive(Debug, Clone, Copy)]
pub struct Row {
    /// The duty.
    pub duty: Duty,
    /// One cell a platform.
    pub cells: &'static [(&'static str, Cell)],
}

use Cell::{Kept, Missing, NotApplicable, Test, Walks};

const NO_LIVE_CHECK: Cell = NotApplicable("no `validate query --live`");
const NO_LIMIT: Cell = Missing("no name or count limit is checked, and none is recorded here");
const UNCHANGED_KEPT: Cell = Kept("docs/cli/deploy.md#unchanged-rules");
const NO_QUERY: Cell = NotApplicable("no `opentide query`");
const PARTIAL: Cell = Walks(
    "crates/opentide-connectors/tests/query_completeness.rs::every_runner_says_whether_its_answer_is_complete",
);
/// The platform has no signal of an incomplete answer that is known.
const NO_SIGNAL: Cell = Kept("docs/cli/query.md#output");
const CREDENTIAL: Cell = Walks(
    "crates/opentide-connectors/tests/query_completeness.rs::a_refused_credential_is_never_a_refused_query",
);

/// The table. A cell is written after reading the test it names.
#[rustfmt::skip]
pub const TABLE: &[Row] = &[
    Row { duty: Duty::RemovedRuleGone, cells: &[
        ("sentinel", Test("crates/opentide-connectors/tests/sentinel.rs::sentinel_a_delete_of_a_rule_the_workspace_does_not_hold_sends_nothing")),
        // The connector fails the delete with the `404`, which the command line reads as absent: the
        // `gone` row. Which `404` is the rule's own is the connector's test's.
        ("microsoft_defender", Test("crates/opentide-cli/tests/deploy_send.rs::a_defender_rule_another_rule_blocks_fails_with_its_code")),
        ("splunk", Test("crates/opentide-connectors/tests/splunk_renamed.rs::a_delete_of_a_saved_search_the_tenant_does_not_hold_is_gone")),
        ("sentinel_one", Test("crates/opentide-connectors/tests/sentinel_one_failures.rs::a_delete_of_a_rule_the_read_confirms_gone_is_gone")),
        ("crowdstrike", Test("crates/opentide-connectors/tests/crowdstrike.rs::crowdstrike_a_delete_of_a_rule_the_read_confirms_gone_is_gone")),
        // A YARA file; a Sigma rule's deploy delete has no test that asserts `gone`.
        ("harfanglab", Test("crates/opentide-connectors/tests/harfanglab_yara.rs::a_delete_of_a_file_listed_nowhere_counts_as_deleted")),
        ("carbon_black_cloud", Test("crates/opentide-connectors/tests/carbon_black.rs::carbon_black_a_delete_whose_report_the_watchlist_lacks_is_gone")),
        ("elastic", Test("crates/opentide-connectors/tests/elastic.rs::a_delete_is_gone_only_for_kibanas_rule_not_found")),
        ("sysdig", Test("crates/opentide-connectors/tests/sysdig_reconcile.rs::a_delete_of_a_rule_sysdig_no_longer_has_writes_nothing_and_is_gone")),
        ("bitdefender", Test("crates/opentide-connectors/tests/bitdefender.rs::deletion_deletes_and_forgets_even_a_rule_already_gone")),
        ("graylog", Test("crates/opentide-connectors/tests/graylog.rs::the_platform_reports_a_definition_graylog_does_not_have_as_gone")),
        ("exabeam", Test("crates/opentide-connectors/tests/exabeam.rs::a_404_to_a_delete_or_a_disable_the_rule_list_confirms_is_gone")),
        ("google_secops", Test("crates/opentide-connectors/tests/google_secops_failures.rs::a_deletion_of_a_rule_google_no_longer_has_is_gone")),
        ("datadog", Test("crates/opentide-connectors/tests/datadog.rs::disabling_or_deleting_a_rule_gone_forgets_it")),
    ]},
    Row { duty: Duty::UnchangedNotWritten, cells: &[
        ("sentinel", Test("crates/opentide-connectors/tests/sentinel.rs::sentinel_a_rule_the_workspace_holds_as_sent_is_unchanged_and_not_written")),
        ("microsoft_defender", Test("crates/opentide-connectors/tests/microsoft_defender.rs::microsoft_defender_a_rule_the_tenant_holds_is_unchanged_and_not_written")),
        ("splunk", Test("crates/opentide-connectors/tests/splunk.rs::splunk_saved_search_writes_are_the_recorded_ones")),
        ("sentinel_one", UNCHANGED_KEPT),
        ("crowdstrike", Test("crates/opentide-connectors/tests/crowdstrike.rs::crowdstrike_an_update_the_tenant_already_holds_is_not_sent")),
        ("harfanglab", UNCHANGED_KEPT),
        ("carbon_black_cloud", Test("crates/opentide-connectors/tests/carbon_black.rs::carbon_black_a_report_held_as_sent_is_read_and_not_written")),
        ("elastic", Test("crates/opentide-cli/tests/deploy_send.rs::a_redeploy_with_nothing_changed_writes_nothing_and_reports_unchanged")),
        ("sysdig", Test("crates/opentide-connectors/tests/sysdig.rs::sysdig_an_unchanged_rule_is_sent_no_put")),
        ("bitdefender", UNCHANGED_KEPT),
        ("graylog", UNCHANGED_KEPT),
        ("exabeam", UNCHANGED_KEPT),
        ("google_secops", Test("crates/opentide-connectors/tests/google_secops_failures.rs::the_deployer_trait_reports_a_rule_held_as_sent_as_unchanged")),
        ("datadog", Test("crates/opentide-connectors/tests/datadog.rs::an_unchanged_rule_sends_no_put")),
    ]},
    Row { duty: Duty::IncompleteIsPartial, cells: &[
        ("sentinel", PARTIAL),
        ("microsoft_defender", PARTIAL),
        ("splunk", PARTIAL),
        ("sentinel_one", NO_SIGNAL),
        ("crowdstrike", PARTIAL),
        ("harfanglab", NO_SIGNAL),
        ("carbon_black_cloud", PARTIAL),
        ("elastic", PARTIAL),
        ("sysdig", NO_QUERY),
        ("bitdefender", NO_QUERY),
        ("graylog", PARTIAL),
        ("exabeam", PARTIAL),
        ("google_secops", NO_SIGNAL),
        ("datadog", PARTIAL),
    ]},
    Row { duty: Duty::SettingCleared, cells: &[
        ("sentinel", Test("crates/opentide-connectors/tests/sentinel.rs::sentinel_a_member_no_longer_sent_is_a_difference")),
        ("microsoft_defender", Test("crates/opentide-connectors/tests/microsoft_defender.rs::microsoft_defender_a_recommendation_the_block_dropped_is_cleared_on_the_tenant")),
        // A typed setting. An `advanced` key is kept: docs/cli/deploy.md#unchanged-rules.
        ("splunk", Test("crates/opentide-connectors/tests/splunk_renamed.rs::a_removed_typed_setting_is_written_back_to_its_default")),
        // That the console's `PUT` replaces the rule is assumed.
        ("sentinel_one", Test("crates/opentide-connectors/tests/sentinel_one_failures.rs::an_update_is_one_put_of_the_compiled_body")),
        ("crowdstrike", Test("crates/opentide-connectors/tests/crowdstrike.rs::crowdstrike_a_removed_stop_deletes_the_rule_and_creates_it_again")),
        ("harfanglab", Test("crates/opentide-compile/src/harfanglab.rs::an_override_the_author_did_not_set_is_sent_null")),
        ("carbon_black_cloud", Test("crates/opentide-connectors/src/carbon_black.rs::a_report_is_replaced_by_the_rules_own_fields_and_its_ioc_alone")),
        ("elastic", Test("crates/opentide-connectors/src/elastic.rs::a_field_a_block_table_no_longer_sends_is_dropped_not_kept")),
        ("sysdig", Test("crates/opentide-connectors/tests/sysdig.rs::sysdig_a_rule_that_dropped_its_exception_or_engine_version_is_updated")),
        ("bitdefender", Test("crates/opentide-connectors/tests/bitdefender.rs::an_update_sends_what_the_block_no_longer_sets_empty")),
        ("graylog", Test("crates/opentide-connectors/tests/graylog.rs::an_update_replaces_the_definition_and_sends_back_nothing_it_held")),
        // A schedule stays, with a warning.
        ("exabeam", Kept("docs/cli/diagnostics.md#exabeam_schedule_retained")),
        // A `run_frequency` the block no longer names is Google's to keep (deploy.md#unchanged-rules).
        ("google_secops", Test("crates/opentide-connectors/tests/google_secops_failures.rs::a_scope_the_block_no_longer_names_is_cleared")),
        ("datadog", Test("crates/opentide-connectors/tests/datadog.rs::an_update_clears_what_the_rule_no_longer_has")),
    ]},
    Row { duty: Duty::LimitsChecked, cells: &[
        ("sentinel", Test("crates/opentide-schema/src/objects/platform/sentinel.rs::entity_mapping_limits")),
        ("microsoft_defender", Test("crates/opentide-schema/tests/microsoft_defender.rs::custom_details_past_the_limits_are_an_error")),
        ("splunk", NO_LIMIT),
        ("sentinel_one", NO_LIMIT),
        ("crowdstrike", NO_LIMIT),
        ("harfanglab", Test("crates/opentide-schema/src/objects/platform/harfanglab/tests.rs::a_sigma_rule_name_is_at_most_100_characters")),
        ("carbon_black_cloud", NO_LIMIT),
        ("elastic", NO_LIMIT),
        ("sysdig", NO_LIMIT),
        ("bitdefender", Test("crates/opentide-compile/src/bitdefender.rs::the_yara_rule_limit_is_fifty")),
        ("graylog", Test("crates/opentide-compile/tests/graylog.rs::tags_are_normalised_unique_and_capped")),
        ("exabeam", Test("crates/opentide-schema/src/objects/platform/exabeam_tests.rs::duplicate_names_compare_case_insensitively_among_enabled_blocks")),
        ("google_secops", NO_LIMIT),
        ("datadog", Test("crates/opentide-schema/src/objects/platform/datadog/tests.rs::tags")),
    ]},
    Row { duty: Duty::RefusalIsTenants, cells: &[
        // A `403` can be one table's or one stream's on Sentinel and Graylog, so it fails that
        // query (docs/cli/validate.md); their `401` is the tenant's.
        ("sentinel", CREDENTIAL),
        ("microsoft_defender", CREDENTIAL),
        ("splunk", CREDENTIAL),
        ("sentinel_one", CREDENTIAL),
        ("crowdstrike", NO_LIVE_CHECK),
        ("harfanglab", CREDENTIAL),
        ("carbon_black_cloud", CREDENTIAL),
        ("elastic", CREDENTIAL),
        ("sysdig", NO_LIVE_CHECK),
        ("bitdefender", NO_LIVE_CHECK),
        ("graylog", CREDENTIAL),
        ("exabeam", CREDENTIAL),
        ("google_secops", CREDENTIAL),
        ("datadog", CREDENTIAL),
    ]},
];

/// The names a platform goes by in test names and files.
fn names(platform: &str) -> [&str; 2] {
    match platform {
        "carbon_black_cloud" => [platform, "carbon_black"],
        _ => [platform, platform],
    }
}

/// Whether `text` names the platform, as its id or its product name
/// (`sentinel_one`, `SentinelOne`). `sentinel_one` does not name `sentinel`.
fn mentions(text: &str, platform: &str) -> bool {
    let bare = |text: &str| -> String {
        let letters = text.chars().filter(char::is_ascii_alphanumeric);
        letters.map(|c| c.to_ascii_lowercase()).collect()
    };
    let text = bare(text);
    names(platform).iter().any(|name| {
        let name = bare(name);
        text.match_indices(&name).any(|(at, _)| {
            let rest = text.get(at + name.len()..).unwrap_or_default();
            !(name == "sentinel" && rest.starts_with("one"))
        })
    })
}

/// The test function `name` of `source`, from its `fn` line to the brace that
/// closes it; `None` when there is no such function, or it is no test or one
/// that is `#[ignore]`d.
fn test_body<'s>(source: &'s str, name: &str) -> Option<&'s str> {
    let plain = format!("fn {name}(");
    let mut offset = 0;
    // The attributes and comments above a function, up to a blank line or the
    // brace that closes the item before.
    let (mut test, mut ignored) = (false, false);
    for line in source.split_inclusive('\n') {
        let code = line.trim_start();
        let function = code.strip_prefix("async ").unwrap_or(code);
        if function.starts_with(&plain) {
            if !test || ignored {
                return None;
            }
            let indent = line.get(..line.len() - code.len()).unwrap_or_default();
            let rest = source.get(offset..).unwrap_or_default();
            let close = format!("\n{indent}}}");
            let end = rest.find(&close).map_or(rest.len(), |at| at + close.len());
            return rest.get(..end);
        }
        if code.trim_end().is_empty() || code.starts_with('}') {
            (test, ignored) = (false, false);
        }
        test |= code.starts_with("#[test]") || code.starts_with("#[tokio::test");
        ignored |= code.starts_with("#[ignore");
        offset += line.len();
    }
    None
}

/// GitHub's anchor of a Markdown heading.
fn anchor(heading: &str) -> String {
    heading
        .trim()
        .to_lowercase()
        .chars()
        .filter(|c| c.is_alphanumeric() || matches!(c, ' ' | '-' | '_'))
        .map(|c| if c == ' ' { '-' } else { c })
        .collect()
}

/// What is wrong with the test *reference* names for *platform*: a
/// [`Cell::Walks`] when *table*, else a [`Cell::Test`].
fn test_problem(root: &Path, platform: &str, reference: &str, table: bool) -> Option<String> {
    let Some((file, name)) = reference.split_once("::") else {
        return Some(format!("`{reference}` is not `<file>::<test>`"));
    };
    let source = match fs::read_to_string(root.join(file)) {
        Ok(source) => source,
        Err(error) => return Some(format!("cannot read {file}: {error}")),
    };
    let Some(body) = test_body(&source, name) else {
        return Some(format!("{file} has no test `{name}` that runs"));
    };
    if !body.contains("assert") && !body.contains("verify(") {
        return Some(format!("`{reference}` asserts nothing itself"));
    }
    let named = if table {
        source.contains(&format!("\"{platform}\""))
    } else {
        let stem = Path::new(file).file_stem().and_then(|stem| stem.to_str());
        mentions(body, platform) || stem.is_some_and(|stem| mentions(stem, platform))
    };
    (!named).then(|| format!("`{reference}` does not mention {platform}"))
}

/// What is wrong with the section *link* names for *platform*.
fn kept_problem(root: &Path, platform: &str, link: &str) -> Option<String> {
    let Some((file, wanted)) = link.split_once('#') else {
        return Some(format!("`{link}` is not `<file>#<anchor>`"));
    };
    let text = match fs::read_to_string(root.join(file)) {
        Ok(text) => text,
        Err(error) => return Some(format!("cannot read {file}: {error}")),
    };
    let level = |line: &str| line.len() - line.trim_start_matches('#').len();
    let mut lines = text.lines();
    let Some(heading) =
        lines.find(|line| level(line) > 0 && anchor(line.trim_start_matches('#')) == wanted)
    else {
        return Some(format!("{file} has no heading #{wanted}"));
    };
    let mut fenced = false;
    let section = lines.take_while(|line| {
        fenced ^= line.trim_start().starts_with("```");
        fenced || level(line) == 0 || level(line) > level(heading)
    });
    let named = std::iter::once(heading)
        .chain(section)
        .any(|line| mentions(line, platform));
    (!named).then(|| format!("{link} does not mention {platform}"))
}

/// Every Rust file under `directory`.
fn rust_files(directory: &Path, into: &mut Vec<std::path::PathBuf>) -> std::io::Result<()> {
    for entry in fs::read_dir(directory)? {
        let path = entry?.path();
        if path.is_dir() {
            rust_files(&path, into)?;
        } else if path.extension().is_some_and(|extension| extension == "rs") {
            into.push(path);
        }
    }
    Ok(())
}

/// The `duty_…` functions the crates hold, by name.
fn closing_tests(root: &Path) -> std::io::Result<BTreeSet<String>> {
    let mut files = Vec::new();
    rust_files(&root.join("crates"), &mut files)?;
    let mut found = BTreeSet::new();
    for file in files {
        for line in fs::read_to_string(file)?.lines() {
            let code = line.trim_start();
            let code = code.strip_prefix("async ").unwrap_or(code);
            if let Some((name, _)) = code
                .strip_prefix("fn duty_")
                .and_then(|c| c.split_once('('))
            {
                found.insert(format!("duty_{name}"));
            }
        }
    }
    Ok(found)
}

/// What is wrong with `table` for the repository at `root`: nothing when it
/// passes.
///
/// # Errors
///
/// When `crates/` cannot be read.
pub fn check(root: &Path, table: &[Row]) -> std::io::Result<Vec<String>> {
    let closing = closing_tests(root)?;
    let mut problems = Vec::new();
    for &duty in Duty::ALL {
        let rows = table.iter().filter(|row| row.duty == duty).count();
        if rows != 1 {
            problems.push(format!("{}: {rows} rows, not one", duty.slug()));
        }
    }
    for row in table {
        let slug = row.duty.slug();
        for (id, _) in row.cells {
            if !PLATFORMS.iter().any(|platform| platform.id == *id) {
                problems.push(format!("{slug}: {id} is no platform of the registry"));
            }
        }
        // A duty is a deploy's: a platform opentide does not deploy to owes none.
        for platform in PLATFORMS.iter().filter(|platform| platform.deploys) {
            let id = platform.id;
            let mut cells = row.cells.iter().filter(|(held, _)| *held == id);
            let (Some(&(_, cell)), None) = (cells.next(), cells.next()) else {
                problems.push(format!("{slug}: {id} needs exactly one cell"));
                continue;
            };
            let problem = match cell {
                Cell::Test(reference) => test_problem(root, id, reference, false),
                Cell::Walks(reference) => test_problem(root, id, reference, true),
                Cell::Kept(link) => kept_problem(root, id, link),
                Cell::NotApplicable(why) | Cell::Missing(why) if why.trim().is_empty() => {
                    Some("says nothing".to_owned())
                }
                Cell::Missing(_) => {
                    let name = row.duty.test_name(id);
                    closing
                        .contains(&name)
                        .then(|| format!("Missing, but `{name}` exists: name it in the cell"))
                }
                Cell::NotApplicable(_) => None,
            };
            if let Some(problem) = problem {
                problems.push(format!("{slug}: {id}: {problem}"));
            }
            let owed = match row.duty {
                Duty::IncompleteIsPartial => Some((platform.query_runner, "query_runner")),
                Duty::RefusalIsTenants => Some((platform.live_check, "live_check")),
                _ => None,
            };
            if let Some((has, capability)) = owed
                && has == matches!(cell, Cell::NotApplicable(_))
            {
                problems.push(format!(
                    "{slug}: {id}: NotApplicable exactly where the registry has no {capability}"
                ));
            }
        }
    }
    Ok(problems)
}
