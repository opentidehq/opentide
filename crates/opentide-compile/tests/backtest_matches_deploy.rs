//! A backtest replays the schedule a deploy sends (#4687): on every platform
//! whose rules state one, the block's extraction and the request deploy
//! compiles from the same block say the same schedule. Splunk's extraction read
//! the block on its own, and modelled `frequency: 45m` as 32 runs a day where
//! deploy sent a cron that runs 48 times.
//!
//! The expected side is read from the request, never from the block, in the
//! vendor's own notation; [`every_platform_with_a_backtest_is_held_or_named`]
//! fails when a platform gains a backtest and no case here.

#![expect(
    clippy::unwrap_used,
    clippy::panic,
    reason = "a test: a failed set-up is a failure"
)]

use std::path::PathBuf;
use std::sync::Arc;
use std::time::Duration;

use opentide_compile::backtest::Window;
use opentide_compile::backtest::extract::extract;
use opentide_compile::backtest::schedule::Schedule;
use opentide_compile::compiler::{TenantView, request};
use opentide_compile::config::Tenant;
use opentide_compile::preview::Inputs;
use opentide_compile::{Json, Owned, Rule};
use opentide_schema::platforms::{BacktestSupport, PLATFORMS, PlatformId};
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions, Workspace};

const UUID: &str = "00000000-0000-4000-8099-000000000187";

/// The schedule the backtest replays and the request a deploy sends for the
/// rule with `block`, on a tenant with `setup`.
fn sides(platform: PlatformId, block: &str, setup: &str) -> (Schedule, Json) {
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations/platforms");
    fs.create_dir("/ws/objects/rules");
    fs.write(
        "/ws/objects/rules/r.yaml",
        format!(
            "name: Scheduled rule\nmetadata:\n  uuid: {UUID}\n  schema: rule::1.0\n  version: 1\n  \
             created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\n  author: Ana\n\
             description: A rule.\ntechniques: [T1059.001]\nresponse:\n  alert_severity: High\n  \
             procedure:\n    analysis: Look at it.\nconfigurations:\n  {platform}: {block}\n"
        ),
    );
    let workspace = Workspace::open(
        fs as Arc<dyn FileSystem>,
        Options {
            roots: RootOptions {
                repo: Some(PathBuf::from("/ws")),
                cwd: PathBuf::from("/ws"),
                ..RootOptions::default()
            },
        },
    )
    .unwrap();
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap();
    let index = workspace.index().clone();
    let cx = owned.context(&index);
    let rule = Rule::new(index.get("rule", UUID).unwrap().root().unwrap(), None);
    let tenant = Tenant {
        name: "prod".into(),
        setup: Json::parse(setup).unwrap(),
        ..Tenant::default()
    };
    let inputs = Inputs::dry_run(None);
    let view = TenantView {
        name: "prod",
        table: Some(&tenant),
        inputs: &inputs,
    };
    let sent = request(&cx, platform, &rule, Some(view))
        .unwrap_or_else(|error| panic!("{platform} {block}: {error}"));
    let written = rule.block(platform.as_str()).unwrap();
    let extracted = extract(platform, &rule.uuid, written, &tenant.setup)
        .unwrap_or_else(|error| panic!("{platform} {block}: {error}"));
    (extracted.schedule, sent)
}

/// The last value of `key` anywhere in `sent`: a later write wins, as Splunk's
/// second update does.
fn last<'a>(sent: &'a Json, key: &str) -> Option<&'a Json> {
    match sent {
        Json::Object(members) => members
            .iter()
            .filter_map(|(name, value)| last(value, key).or_else(|| (name == key).then_some(value)))
            .next_back(),
        Json::Array(items) => items.iter().filter_map(|item| last(item, key)).next_back(),
        _ => None,
    }
}

fn text(sent: &Json, key: &str) -> String {
    last(sent, key)
        .unwrap_or_else(|| panic!("no {key} in {}", sent.to_compact()))
        .to_text()
}

/// `PT1H30M`, `P1D`, `45m`, `2h`: a span in the notations the requests use.
fn span(written: &str) -> Duration {
    let mut seconds = 0;
    let mut count = String::new();
    let mut time = !written.starts_with('P');
    for c in written.trim_start_matches('P').chars() {
        match c.to_ascii_lowercase() {
            't' => time = true,
            digit if digit.is_ascii_digit() => count.push(digit),
            unit => {
                let unit = match (unit, time) {
                    ('d', _) => 86_400,
                    ('h', true) => 3_600,
                    ('m', true) => 60,
                    ('s', true) => 1,
                    _ => panic!("{written}: no unit {unit}"),
                };
                seconds += std::mem::take(&mut count).parse::<u64>().unwrap() * unit;
            }
        }
    }
    assert!(count.is_empty(), "{written}");
    Duration::from_secs(seconds)
}

fn seconds(sent: &Json, key: &str) -> Duration {
    Duration::from_secs(text(sent, key).parse().unwrap())
}

fn millis(sent: &Json, key: &str) -> Duration {
    Duration::from_millis(text(sent, key).parse().unwrap())
}

/// How many runs the schedule has over a week.
fn weekly(schedule: &Schedule) -> usize {
    let window = Window::new(
        "2026-12-07T00:00:00Z".parse().unwrap(),
        "2026-12-14T00:00:00Z".parse().unwrap(),
    )
    .unwrap();
    schedule.runs(&window, Duration::ZERO).unwrap().len()
}

/// The minutes a cron's minute, hour and day-of-month fields (`*/n` or one
/// number) fire at over the week of 7 to 13 December 2026, counted here and not
/// by the module under test.
fn cron_runs(expression: &str) -> usize {
    let fields: Vec<&str> = expression.split(' ').collect();
    assert_eq!(&fields[3..], ["*", "*"], "{expression}");
    let fires = |field: &str, value: usize, low: usize| {
        field.strip_prefix("*/").map_or_else(
            || field.parse::<usize>().unwrap() == value,
            |step| (value - low).is_multiple_of(step.parse::<usize>().unwrap()),
        ) || field == "*"
    };
    let field = |index: usize| match fields[index] {
        "*" => "*/1",
        other => other,
    };
    (7..14)
        .flat_map(|day| {
            (0..24).flat_map(move |hour| (0..60).map(move |minute| (day, hour, minute)))
        })
        .filter(|(day, hour, minute)| {
            fires(field(0), *minute, 0) && fires(field(1), *hour, 0) && fires(field(2), *day, 1)
        })
        .count()
}

/// Every frequency the documentation gives, on every scheduling mode, and an
/// `advanced` schedule.
#[test]
fn splunk_runs_when_the_saved_search_does() {
    let documented = (1..60)
        .map(|n| format!("{n}m"))
        .chain((1..24).map(|n| format!("{n}h")))
        .chain((1..31).map(|n| format!("{n}d")));
    for frequency in documented {
        let block = format!(
            r#"{{"status":"PRODUCTION","query":"index=main","scheduling":{{"schedule":{{"frequency":"{frequency}"}},"timerange":{{"lookback":"90m"}}}}}}"#
        );
        for setup in [
            r#"{"allow_skew":"10%","schedule_offset":5}"#,
            r#"{"frequency_scheduling":"current"}"#,
        ] {
            let (schedule, sent) = sides(PlatformId::Splunk, &block, setup);
            let cron = text(&sent, "cron_schedule")
                .replace("<send-time:minute>", "0")
                .replace("<send-time:hour>", "0");
            assert_eq!(
                schedule.pattern(),
                Some(("cron", cron.as_str(), "UTC")),
                "{frequency}"
            );
            assert_eq!(weekly(&schedule), cron_runs(&cron), "{frequency}: {cron}");
            let earliest = text(&sent, "dispatch.earliest_time");
            let earliest = earliest.trim_start_matches('-').trim_end_matches("@m");
            assert_eq!(schedule.lookback(), span(earliest), "{frequency}");
        }
    }
    let (schedule, sent) = sides(
        PlatformId::Splunk,
        r#"{"status":"PRODUCTION","query":"index=main","scheduling":{"schedule":{"frequency":"1h"},"timerange":{"lookback":"1h"}},"advanced":{"cron_schedule":"*/20 * * * *","dispatch.earliest_time":"-25m"}}"#,
        "{}",
    );
    let cron = text(&sent, "cron_schedule");
    assert_eq!(cron, "*/20 * * * *");
    assert_eq!(schedule.pattern(), Some(("cron", cron.as_str(), "UTC")));
    assert_eq!(
        schedule.lookback(),
        span(text(&sent, "dispatch.earliest_time").trim_start_matches('-'))
    );
}

#[test]
fn sentinel_runs_when_the_analytics_rule_does() {
    for (frequency, lookback) in [
        ("PT1H", "PT1H"),
        ("45m", "2h"),
        ("PT5H", "P1D"),
        ("1d", "14d"),
    ] {
        let (schedule, sent) = sides(
            PlatformId::Sentinel,
            &format!(
                r#"{{"status":"PRODUCTION","query":"SecurityEvent","scheduling":{{"frequency":"{frequency}","lookback":"{lookback}"}},"trigger":{{"operator":"GreaterThan","threshold":0}},"alert":{{}},"grouping":{{"event":"SingleAlert","alert":{{"enabled":false}}}}}}"#
            ),
            "{}",
        );
        assert_eq!(schedule.every(), Some(span(&text(&sent, "queryFrequency"))));
        assert_eq!(schedule.lookback(), span(&text(&sent, "queryPeriod")));
    }
}

#[test]
fn defender_runs_when_the_custom_detection_does() {
    for (frequency, lookback) in [
        ("1H", ""),
        ("3H", ""),
        ("24H", ""),
        ("5H", "7H"),
        ("2D", "3D"),
    ] {
        let own = if lookback.is_empty() {
            String::new()
        } else {
            format!(r#","lookback":"{lookback}""#)
        };
        let (schedule, sent) = sides(
            PlatformId::MicrosoftDefender,
            &format!(
                r#"{{"status":"PRODUCTION","query":"DeviceProcessEvents","schedule":{{"frequency":"{frequency}"{own}}},"entities":{{"hosts":[{{"device_id":"DeviceId"}}]}}}}"#
            ),
            "{}",
        );
        assert_eq!(schedule.every(), Some(span(&text(&sent, "frequency"))));
        // A create leaves Defender's own lookback out; an update sends it.
        if let Some(sent) = last(&sent, "lookback") {
            assert_eq!(schedule.lookback(), span(&sent.to_text()), "{frequency}");
        } else {
            assert!(lookback.is_empty());
        }
    }
}

#[test]
fn elastic_runs_when_the_detection_rule_does() {
    for scheduling in [
        "",
        r#","scheduling":{"interval":"45m","lookback":"10m"}"#,
        r#","scheduling":{"interval":"5h","lookback":"0s"}"#,
        r#","scheduling":{"interval":"PT30M"}"#,
    ] {
        let (schedule, sent) = sides(
            PlatformId::Elastic,
            &format!(
                r#"{{"status":"PRODUCTION","name":"R","type":"query","query":"event.code: 1"{scheduling}}}"#
            ),
            "{}",
        );
        assert_eq!(schedule.every(), Some(span(&text(&sent, "interval"))));
        let from = text(&sent, "from");
        assert_eq!(
            schedule.lookback(),
            span(from.strip_prefix("now-").unwrap()),
            "{scheduling}"
        );
    }
}

#[test]
fn crowdstrike_runs_when_the_correlation_rule_does() {
    for (frequency, lookback) in [("5m", "10m"), ("45m", "1h"), ("5h", "24h")] {
        let (schedule, sent) = sides(
            PlatformId::Crowdstrike,
            &format!(
                r##"{{"status":"PRODUCTION","query":"#event_simpleName=ProcessRollup2","details":{{"trigger":"summary","outcome":"detection"}},"schedule":{{"frequency":"{frequency}","lookback":"{lookback}"}}}}"##
            ),
            r#"{"api":"EU-1","customer_id":"0"}"#,
        );
        let definition = text(&sent, "definition");
        assert_eq!(
            schedule.every(),
            Some(span(definition.strip_prefix("@every ").unwrap()))
        );
        assert_eq!(schedule.lookback(), span(&text(&sent, "lookback")));
    }
}

#[test]
fn graylog_runs_when_the_event_definition_does() {
    for schedule in [
        "",
        r#","schedule":{"every":"45m"}"#,
        r#","schedule":{"every":"5m","window":"1h"}"#,
    ] {
        let (schedule, sent) = sides(
            PlatformId::Graylog,
            &format!(r#"{{"status":"PRODUCTION","query":"action:deny"{schedule}}}"#),
            "{}",
        );
        assert_eq!(schedule.every(), Some(millis(&sent, "execute_every_ms")));
        assert_eq!(schedule.lookback(), millis(&sent, "search_within_ms"));
    }
    let (schedule, sent) = sides(
        PlatformId::Graylog,
        r#"{"status":"PRODUCTION","query":"action:deny","schedule":{"cron":"0 */45 * * * ?","timezone":"Europe/Brussels","window":"1h"}}"#,
        "{}",
    );
    let (cron, zone) = (text(&sent, "cron_expression"), text(&sent, "cron_timezone"));
    assert_eq!(
        schedule.pattern(),
        Some(("cron", cron.as_str(), zone.as_str()))
    );
    assert_eq!(schedule.lookback(), millis(&sent, "search_within_ms"));
}

#[test]
fn exabeam_reads_as_late_as_the_correlation_rule_does() {
    for (delay, minutes) in [
        ("", None),
        (r#","delay":"45m""#, Some(45)),
        (r#","delay":"2h""#, Some(120)),
    ] {
        let (schedule, sent) = sides(
            PlatformId::Exabeam,
            &format!(r#"{{"status":"PRODUCTION","sequences":[{{"query":"user:\"a\""}}]{delay}}}"#),
            "{}",
        );
        let sent = last(&sent, "delayTimeInMinutes").map(|minutes| minutes.as_u64().unwrap());
        assert_eq!(sent, minutes);
        // None sent is Exabeam's own 7 minutes.
        assert_eq!(schedule.delay(), Duration::from_mins(sent.unwrap_or(7)));
    }
}

#[test]
fn datadog_reads_the_window_the_detection_rule_does() {
    for detection in ["", r#","detection":{"window":"15m"}"#] {
        let (schedule, sent) = sides(
            PlatformId::Datadog,
            &format!(
                r#"{{"status":"PRODUCTION","queries":[{{"query":"service:auth"}}],"cases":[{{"condition":"a > 5"}}]{detection}}}"#
            ),
            "{}",
        );
        assert_eq!(schedule.lookback(), seconds(&sent, "evaluationWindow"));
    }
    let (schedule, sent) = sides(
        PlatformId::Datadog,
        r#"{"status":"PRODUCTION","queries":[{"query":"service:auth"}],"cases":[{"condition":"a > 5"}],"detection":{"window":"1h"},"schedule":{"rrule":"FREQ=HOURLY;INTERVAL=5","timezone":"UTC","start":"2026-12-01T00:00:00"}}"#,
        "{}",
    );
    let (rrule, zone) = (text(&sent, "rrule"), text(&sent, "timezone"));
    assert_eq!(
        schedule.pattern(),
        Some(("rrule", rrule.as_str(), zone.as_str()))
    );
    assert_eq!(schedule.lookback(), seconds(&sent, "evaluationWindow"));
}

/// Google's run frequencies are words, of which the hourly and the daily are
/// intervals and the live ones are not.
#[test]
fn google_secops_runs_when_the_rule_deployment_does() {
    for (frequency, every) in [
        ("LIVE", None),
        ("LIVE_CUSTOMIZABLE", None),
        ("HOURLY_CUSTOMIZABLE", Some(3_600)),
        ("DAILY", Some(86_400)),
    ] {
        let (schedule, sent) = sides(
            PlatformId::GoogleSecops,
            &format!(
                r#"{{"status":"PRODUCTION","events":"$e.metadata.event_type = \"USER_LOGIN\"","condition":"$e","run_frequency":"{frequency}"}}"#
            ),
            "{}",
        );
        assert_eq!(text(&sent, "run_frequency"), frequency);
        assert_eq!(
            schedule.every(),
            every.map(Duration::from_secs),
            "{frequency}"
        );
        assert_eq!(schedule.is_streaming(), every.is_none(), "{frequency}");
    }
}

/// The platforms above, and the two whose rules state no schedule (a STAR rule
/// and a watchlist are evaluated as events arrive), are all that have a backtest.
#[test]
fn every_platform_with_a_backtest_is_held_or_named() {
    let held = [
        PlatformId::Splunk,
        PlatformId::Sentinel,
        PlatformId::MicrosoftDefender,
        PlatformId::Elastic,
        PlatformId::Crowdstrike,
        PlatformId::Graylog,
        PlatformId::Exabeam,
        PlatformId::Datadog,
        PlatformId::GoogleSecops,
    ];
    let no_schedule = [PlatformId::SentinelOne, PlatformId::CarbonBlackCloud];
    for (platform, row) in PlatformId::ALL.into_iter().zip(PLATFORMS) {
        assert_eq!(
            row.backtest != BacktestSupport::Unsupported,
            held.contains(&platform) || no_schedule.contains(&platform),
            "{platform}: add a test of its schedule against its request"
        );
    }
}
