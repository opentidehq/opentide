//! `query_slow_measured`: a rule whose query the platform says ran longer than
//! `[queries] max_runtime`. `opentide validate query --live` and `opentide
//! backtest` ask a tenant and make its findings ([`Budget`]); `opentide lint`
//! asks none, and lists it as skipped.
//!
//! Verus: out of scope (rule 1): one comparison of two durations, and texts.

use std::time::Duration;

use opentide_schema::configuration::level::Level;
use opentide_schema::configuration::lint::LintConfig;
use opentide_schema::configuration::resolver::Resolver;
use opentide_schema::platforms::{self, RunTime};
use opentide_schema::tree::{Node, Value};
use serde::Serialize;

use super::levels::{Levels, TenantReach, level_of, severity_of};
use super::{LintCheck, LintFinding, Object, Skipped, enabled_checks};
use crate::Workspace;
use crate::diagnostic::Diagnostic;
use crate::fields;

/// The lint's code.
pub const CODE: &str = "query_slow_measured";

const HELP: &str = "Filter earlier and read fewer sources or a shorter range. Start with the \
                    performance findings beside this one.";

/// One run of a query on a tenant, timed by its platform.
#[derive(Debug, Clone)]
pub struct Measured {
    /// The query's file, relative to the workspace, `/` separated.
    pub path: String,
    /// The line of the query, from 1.
    pub line: Option<usize>,
    /// The rule's UUID; `None` for a query file.
    pub uuid: Option<String>,
    /// The rule's name, or the query file's.
    pub name: String,
    /// The platform that ran it.
    pub platform: String,
    /// Whether the query is the rule's block's, not a hunt's or a file's.
    pub in_block: bool,
    /// The tenant that ran it.
    pub tenant: String,
    /// The slowest run the platform reported.
    pub run_time: Duration,
}

/// A finding, as an entry of `lints`.
#[derive(Debug, Clone, PartialEq, Serialize)]
pub struct SlowQuery {
    /// The finding, with the keys of `lint --json`.
    #[serde(flatten)]
    pub finding: LintFinding,
    /// The name of the rule or of the query file.
    #[serde(skip)]
    pub name: String,
    /// The tenant that ran the query.
    pub tenant: String,
    /// How long it ran, in milliseconds.
    pub run_time_ms: u64,
    /// `max_runtime`, in milliseconds.
    pub max_runtime_ms: u64,
}

/// The team's `max_runtime`, and the level of the lint on each object.
#[derive(Debug)]
pub struct Budget<'w> {
    max: Duration,
    levels: Levels,
    workspace: &'w Workspace,
}

impl<'w> Budget<'w> {
    /// The budget of `workspace`: none without a `max_runtime`, with the
    /// queries check off, or for a `lint.toml` that cannot be used.
    // unproved(pending #5360)
    #[must_use]
    pub fn of(workspace: &'w Workspace, reach: Option<&dyn TenantReach>) -> Option<Self> {
        let config = workspace.configuration().resolved.lint_config().ok()?;
        let max = config
            .max_runtime
            .filter(|_| enabled_checks(&config).contains(&LintCheck::Queries))?;
        Some(Self {
            max,
            levels: Levels::of(workspace, None, reach),
            workspace,
        })
    }

    /// The finding of `measured`, when it ran longer than the budget and the
    /// lint is on there.
    // unproved(pending #5360)
    #[must_use]
    pub fn finding(&self, measured: &Measured) -> Option<SlowQuery> {
        if measured.run_time <= self.max {
            return None;
        }
        let field_path = if measured.in_block {
            block_path(&measured.platform)
        } else {
            Vec::new()
        };
        let file = self.workspace.root().join(&measured.path);
        let level = self.levels.level_of(
            Some(&self.workspace.fs().resolve(&file)),
            CODE,
            false,
            &field_path,
            Some(&measured.platform),
        )?;
        let mut diagnostic = Diagnostic::new(
            CODE,
            severity_of(level.level)?,
            format!(
                "The query ran for {}, over the `max_runtime` of {}",
                time_text(measured.run_time),
                time_text(self.max)
            ),
        );
        diagnostic.line = measured.line;
        diagnostic.field_path = field_path;
        diagnostic.help = Some(HELP.to_owned());
        let mut finding =
            LintFinding::from_engine(&measured.path, measured.uuid.as_deref(), diagnostic);
        finding.level_from = level.from;
        Some(SlowQuery {
            finding,
            name: measured.name.clone(),
            tenant: measured.tenant.clone(),
            run_time_ms: millis(measured.run_time),
            max_runtime_ms: millis(self.max),
        })
    }
}

fn millis(time: Duration) -> u64 {
    u64::try_from(time.as_millis()).unwrap_or(u64::MAX)
}

/// `time` as a person writes it, to the millisecond: `0.25s`, `45s`, `2m`,
/// `1m 30.5s`.
// unproved(pending #5360)
fn time_text(time: Duration) -> String {
    let (minutes, rest) = (time.as_secs() / 60, millis(time) % 60_000);
    let seconds = format!("{}s", Duration::from_millis(rest).as_secs_f64());
    match (minutes, rest) {
        (0, _) => seconds,
        (_, 0) => format!("{minutes}m"),
        _ => format!("{minutes}m {seconds}"),
    }
}

fn block_path(platform: &str) -> Vec<String> {
    vec!["configurations".to_owned(), platform.to_owned()]
}

/// The platforms of the blocks of `root` that the lint is on for.
// unproved(pending #5360)
pub(super) fn blocks(root: Node<'_>, resolver: &Resolver, object: &Object) -> Vec<&'static str> {
    let Some(Value::Map(blocks)) = fields::mapping(root, "configurations").map(Node::value) else {
        return Vec::new();
    };
    blocks
        .iter()
        .filter(|block| matches!(block.value.value(), Value::Map(_)))
        .filter_map(|block| Some(platforms::get(&block.key.to_string())?.id))
        .filter(|platform| {
            level_of(resolver, CODE, false, &block_path(platform), None, object)
                .is_some_and(|found| found.level != Level::Off)
        })
        .collect()
}

/// What `opentide lint` says of the lint: it asks no tenant. `blocks` are the
/// platforms of the blocks it is on for, one a block.
// unproved(pending #5360)
pub(super) fn skipped(config: &LintConfig, blocks: &[&str]) -> Vec<Skipped> {
    if blocks.is_empty() {
        return Vec::new();
    }
    let entry = |needs, reason| Skipped {
        codes: vec![CODE.to_owned()],
        name: String::new(),
        platform: None,
        needs,
        reason,
        blocks: None,
    };
    if config.max_runtime.is_none() {
        let reason = "`[queries] max_runtime` is not set in lint.toml, so no run is too long";
        return vec![entry("max_runtime", reason.to_owned())];
    }
    platforms::PLATFORMS
        .iter()
        .filter_map(|platform| {
            let count = blocks.iter().filter(|id| **id == platform.id).count();
            let reason = match platform.run_time {
                RunTime::Unreported => {
                    format!("{} reports no run time", platform.label)
                }
                RunTime::Backtest => {
                    "`opentide backtest` compares each run it measures with `max_runtime`"
                        .to_owned()
                }
                RunTime::LiveAndBacktest => {
                    "`opentide validate query --live` and `opentide backtest` compare each run \
                     they measure with `max_runtime`"
                        .to_owned()
                }
            };
            (count > 0).then(|| Skipped {
                platform: Some(platform.id),
                blocks: Some(count),
                ..entry("tenant", reason)
            })
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;
    use std::sync::Arc;

    use opentide_schema::configuration::lint::parse_lint_config;
    use opentide_schema::configuration::toml;

    use super::*;
    use crate::{MemoryFs, Options, RootOptions, Severity};

    const RULE: &str = "objects/rules/a.yaml";

    fn workspace(lint: &str) -> Workspace {
        let fs = MemoryFs::new();
        fs.create_dir("/ws/.opentide/configurations");
        fs.write("/ws/.opentide/configurations/lint.toml", lint);
        fs.create_dir("/ws/objects/rules");
        fs.write(
            "/ws/objects/rules/a.yaml",
            "name: A\nmetadata:\n  uuid: 11111111-1111-4111-8111-111111111111\n  schema: rule::1.0\n\
             response:\n  alert_severity: High\nconfigurations:\n  sentinel:\n    status: PRODUCTION\n    \
             query: T\n  splunk:\n    status: PRODUCTION\n    query: index=a\n",
        );
        Workspace::open(
            Arc::new(fs),
            Options {
                roots: RootOptions {
                    repo: Some(PathBuf::from("/ws")),
                    cwd: PathBuf::from("/ws"),
                    ..RootOptions::default()
                },
            },
        )
        .unwrap()
    }

    fn measured(run_time: Duration) -> Measured {
        Measured {
            path: RULE.into(),
            line: Some(10),
            uuid: Some("11111111-1111-4111-8111-111111111111".into()),
            name: "A".into(),
            platform: "sentinel".into(),
            in_block: true,
            tenant: "lab".into(),
            run_time,
        }
    }

    #[test]
    fn a_run_is_slow_only_past_max_runtime() {
        let workspace = workspace("[queries]\nmax_runtime = \"30s\"\n");
        let budget = Budget::of(&workspace, None).unwrap();
        assert_eq!(budget.finding(&measured(Duration::from_secs(30))), None);
        let slow = budget
            .finding(&measured(Duration::from_millis(30_001)))
            .unwrap();
        assert_eq!(slow.finding.code(), CODE);
        assert_eq!(slow.finding.check, LintCheck::Queries);
        assert_eq!(slow.finding.group, "performance");
        assert_eq!(slow.finding.path(), RULE);
        let diagnostic = &slow.finding.diagnostic;
        assert_eq!(diagnostic.severity, Severity::Advisory);
        assert_eq!(diagnostic.line, Some(10));
        assert_eq!(diagnostic.field_path, ["configurations", "sentinel"]);
        assert_eq!(diagnostic.help.as_deref(), Some(HELP));
        assert_eq!(
            diagnostic.message,
            "The query ran for 30.001s, over the `max_runtime` of 30s"
        );
        assert_eq!(slow.finding.level_from, "default");
        assert_eq!((slow.name.as_str(), slow.tenant.as_str()), ("A", "lab"));
        assert_eq!((slow.run_time_ms, slow.max_runtime_ms), (30_001, 30_000));
    }

    #[test]
    fn there_is_no_budget_without_max_runtime_or_with_the_queries_check_off() {
        for lint in [
            "",
            "[queries]\nenabled = false\nmax_runtime = \"30s\"\n",
            "[queries]\nmax_runtime = \"never\"\n",
        ] {
            assert!(Budget::of(&workspace(lint), None).is_none(), "{lint}");
        }
    }

    /// An override of one platform's blocks, and one of a rule's severity:
    /// a hunt has the level of its platform and of its rule.
    #[test]
    fn the_level_is_the_one_lint_toml_gives_the_block() {
        let workspace = workspace(&format!(
            "[queries]\nmax_runtime = \"1s\"\n\n[codes]\n{CODE} = \"info\"\n\n[[overrides]]\nname = \
             \"splunk\"\nconditions = {{ platforms = [\"splunk\"] }}\ncodes = {{ {CODE} = \"off\" }}\n\n\
             [[overrides]]\nname = \"high\"\nconditions = {{ severity = [\"High\"], platforms = \
             [\"sentinel\"] }}\ncodes = {{ {CODE} = \"error\" }}\n"
        ));
        let budget = Budget::of(&workspace, None).unwrap();
        let level = |change: &dyn Fn(&mut Measured)| {
            let mut run = measured(Duration::from_secs(2));
            change(&mut run);
            let found = budget.finding(&run)?;
            assert_eq!(
                found.finding.diagnostic.field_path.is_empty(),
                !run.in_block
            );
            Some((
                found.finding.diagnostic.severity,
                found.finding.level_from.clone(),
            ))
        };
        let error = Some((Severity::Error, "override high".to_owned()));
        assert_eq!(level(&|_| {}), error);
        assert_eq!(level(&|run| run.in_block = false), error);
        assert_eq!(level(&|run| run.platform = "splunk".into()), None);
        assert_eq!(
            level(&|run| {
                run.path = "other.kql".into();
                run.uuid = None;
                run.in_block = false;
            }),
            Some((Severity::Info, format!("[codes] {CODE}")))
        );
    }

    #[test]
    fn a_time_is_written_as_a_person_writes_it() {
        for (time, text) in [
            (0, "0s"),
            (250, "0.25s"),
            (45_000, "45s"),
            (60_000, "1m"),
            (90_500, "1m 30.5s"),
            (7_200_000, "120m"),
        ] {
            assert_eq!(time_text(Duration::from_millis(time)), text);
        }
        assert_eq!(millis(Duration::MAX), u64::MAX);
    }

    fn platforms_of(yaml: &str, lint: &str) -> Vec<&'static str> {
        let config = parse_lint_config(Some(toml::parse(lint).unwrap().node())).unwrap();
        let root = opentide_schema::node::load(yaml).unwrap();
        blocks(
            root.root_node().unwrap(),
            &Resolver::new(&config),
            &Object::default(),
        )
    }

    #[test]
    fn the_blocks_not_judged_are_those_the_lint_is_on_for() {
        let yaml = "configurations:\n  sentinel:\n    query: T\n  splunk:\n    query: a\n  nowhere:\n    \
                    query: b\n  elastic: text\n";
        assert_eq!(platforms_of(yaml, ""), ["sentinel", "splunk"]);
        let off = format!("[codes]\n{CODE} = \"off\"\n");
        assert!(platforms_of(yaml, &off).is_empty());
        assert!(platforms_of("name: A\n", "").is_empty());
    }

    #[test]
    fn lint_says_once_a_platform_why_it_measured_no_run() {
        let config =
            |text: &str| parse_lint_config(Some(toml::parse(text).unwrap().node())).unwrap();
        let set = config("[queries]\nmax_runtime = \"30s\"\n");
        let found = skipped(&set, &["splunk", "sentinel", "splunk", "graylog"]);
        let said: Vec<_> = found
            .iter()
            .map(|entry| {
                assert_eq!(entry.codes, [CODE]);
                assert_eq!(entry.needs, "tenant");
                assert_eq!(entry.name, "");
                (entry.platform.unwrap(), entry.blocks.unwrap())
            })
            .collect();
        let mut sorted = said.clone();
        sorted.sort_unstable();
        assert_eq!(sorted, [("graylog", 1), ("sentinel", 1), ("splunk", 2)]);
        let reason = |id: &str| {
            let entry = found.iter().find(|entry| entry.platform == Some(id));
            entry.unwrap().reason.as_str()
        };
        assert_eq!(reason("graylog"), "Graylog reports no run time");
        assert!(reason("splunk").starts_with("`opentide backtest` compares"));
        assert!(reason("sentinel").starts_with("`opentide validate query --live` and"));

        let unset = skipped(&config(""), &["splunk", "sentinel"]);
        assert_eq!(unset.len(), 1);
        assert_eq!(unset[0].needs, "max_runtime");
        assert_eq!((unset[0].platform, unset[0].blocks), (None, None));
        assert!(unset[0].reason.contains("is not set in lint.toml"));
        assert!(skipped(&set, &[]).is_empty());
        assert!(skipped(&config(""), &[]).is_empty());
    }
}
