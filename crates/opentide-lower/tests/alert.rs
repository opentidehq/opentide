//! A rule that uses every setting of the alert level gets its module.
//!
//! What a module says of a rule is proved for one that the checker takes. That it takes
//! it, whatever the rule sets, is what this holds.

use std::time::Duration;

use opentide_kql::Dialect;
use opentide_lower::alert::{
    Alert, Calendar, Cap, Count, Days, Dedup, Grammar, Guardrail, Hours, Schedule, Setting, Shown,
    Stops, Suppression, Unit, When,
};
use opentide_lower::form::Unknown;
use opentide_lower::kql;
use opentide_lower::words::{Edges, MissingKey, PastCap, TriggerOp};
use serde_json::{Value, json};

const HOUR: u64 = 3_600;

fn long(seconds: u64) -> Setting<Duration> {
    Setting::rule(Duration::from_secs(seconds))
}

fn unsaid(key: &str) -> Unknown {
    Unknown::new(&format!("toy::{key}"), "the page does not say")
}

fn open<T>(key: &str, shown: Option<T>) -> Setting<T> {
    Setting::Open(unsaid(key), shown)
}

fn names(of: &[&str]) -> Vec<String> {
    of.iter().map(|&one| one.to_owned()).collect()
}

fn hours(days: Days) -> Hours {
    Hours {
        days,
        from: "08:00".to_owned(),
        to: "17:00".to_owned(),
        zone: "Europe/Paris".to_owned(),
    }
}

/// The alert level of the module that has this one.
fn written(alert: Alert) -> Value {
    let module = kql::lower("T | project a, b, c", Dialect::Sentinel)
        .unwrap_or_else(|e| panic!("{e}"))
        .with_alert(alert)
        .unwrap_or_else(|e| panic!("the checker refuses it: {e}"));
    let module: Value = serde_json::from_str(&module.write()).unwrap_or_else(|e| panic!("{e}"));
    module["alert"].clone()
}

/// Every key there is, each with a value of its own.
#[test]
fn a_rule_that_sets_everything() {
    let mut schedule = Schedule::new(When::Every(long(HOUR)), Some(long(2 * HOUR)));
    schedule.delay = Some(long(60));
    schedule.snap = Some(long(30));
    schedule.edges = Some(Edges::Closed);
    schedule.reruns = vec![long(3 * HOUR), long(4 * HOUR)];
    schedule.begins = Some("2026-01-01T00:00:00Z".to_owned());
    schedule.ends = Some("2027-01-01T00:00:00Z".to_owned());
    let mut alert = Alert::new(schedule, Unit::Group(names(&["a", "b"])));
    alert.active = vec![
        hours(Days::Week(vec![1, 5])),
        hours(Days::Month(vec![15], true)),
    ];
    alert.trigger = Some((TriggerOp::Ge, Setting::rule(Count(7))));
    alert.cap = Some(Cap {
        n: Setting::rule(20),
        past: PastCap::Rest,
    });
    alert.dedup = Some(Dedup::Columns(names(&["b"]), Some(long(5 * HOUR))));
    alert.consumes = Some(names(&["a"]));
    alert.suppression = Some(Suppression {
        lasts: long(6 * HOUR),
        by: names(&["c"]),
        missing_key: Ok(MissingKey::Alone),
        stops: Stops::Notification,
    });
    alert.guardrails = vec![
        Guardrail {
            n: Setting::rule(50),
            per: long(300),
        },
        Guardrail {
            n: Setting::rule(100),
            per: long(24 * HOUR),
        },
    ];
    alert.payload = vec![
        ("host".to_owned(), Shown::Column("c".to_owned())),
        ("title".to_owned(), Shown::Text("a title".to_owned())),
        ("lost".to_owned(), Shown::Unreachable),
    ];
    assert_eq!(alert.columns(), ["a", "b", "c"]);
    let set = |value: Value| json!({ "from": "rule", "value": value });
    let of = written(alert);
    assert_eq!(
        of["schedule"],
        json!({
            "every": set(json!("1h")),
            "lookback": set(json!("2h")),
            "delay": set(json!("1m")),
            "snap": set(json!("30s")),
            "edges": "[]",
            "reruns": [set(json!("3h")), set(json!("4h"))],
            "begins": "2026-01-01T00:00:00Z",
            "ends": "2027-01-01T00:00:00Z",
        })
    );
    let zone = "Europe/Paris";
    let wanted = json!({
        "schedule": of["schedule"],
        "active": [
            { "days": [1, 5], "from": "08:00", "to": "17:00", "zone": zone },
            { "dates": [15, "last"], "from": "08:00", "to": "17:00", "zone": zone },
        ],
        "unit": "group",
        "group_by": [{ "field": "a" }, { "field": "b" }],
        "trigger": { "op": "ge", "count": set(json!(7)) },
        "cap": { "n": set(json!(20)), "past": "rest" },
        "dedup": { "by": [{ "field": "b" }], "for": set(json!("5h")) },
        "consumes": { "per": [{ "field": "a" }] },
        "suppression": {
            "for": set(json!("6h")),
            "by": [{ "field": "c" }],
            "missing_key": "alone",
            "what": "notification",
        },
        "guardrails": [
            { "n": set(json!(50)), "per": set(json!("5m")) },
            { "n": set(json!(100)), "per": set(json!("1d")) },
        ],
        "payload": [
            ["host", { "field": "c" }],
            ["title", { "const": "a title" }],
            ["lost", { "const": null }],
        ],
    });
    assert_eq!(of, wanted);
}

/// A calendar in each grammar, a stream, and each other word.
#[test]
fn a_rule_of_every_other_kind() {
    let calendar = |grammar, text: &str| Calendar {
        grammar,
        text: text.to_owned(),
        zone: Ok("UTC".to_owned()),
        start: None,
    };
    let recurrence = Calendar {
        zone: Err((unsaid("zone"), "UTC".to_owned())),
        start: Some("2026-01-01T08:00:00".to_owned()),
        ..calendar(Grammar::Rrule, "FREQ=DAILY")
    };
    let times = [
        calendar(Grammar::Cron, "0 8 * * *"),
        calendar(Grammar::Quartz, "0 0 8 * * ?"),
        recurrence,
    ];
    for calendar in times {
        let schedule = Schedule::new(When::Times(calendar), Some(long(HOUR)));
        for (unit, past) in [(Unit::Run, PastCap::Drop), (Unit::Row, PastCap::All)] {
            let mut alert = Alert::new(schedule.clone(), unit);
            alert.cap = Some(Cap {
                n: Setting::engine(1),
                past,
            });
            alert.dedup = Some(Dedup::Events);
            written(alert);
        }
    }
    let mut stream = Alert::new(Schedule::new(When::Stream, None), Unit::Event);
    stream.dedup = Some(Dedup::Open {
        open_for: long(HOUR),
        at_most: long(2 * HOUR),
        by: names(&["a"]),
    });
    stream.suppression = Some(Suppression {
        lasts: long(HOUR),
        by: Vec::new(),
        missing_key: Ok(MissingKey::Drop),
        stops: Stops::Alert,
    });
    let of = written(stream);
    assert_eq!(of["schedule"], json!({ "stream": true }));
}

/// What nobody states is open, with and without what the vendor shows.
#[test]
fn a_rule_of_which_everything_is_open() {
    for shown in [None, Some(Duration::from_secs(HOUR))] {
        let time = |key| open(key, shown);
        let many = |key| open(key, shown.map(|_| 5_u32));
        let mut schedule = Schedule::new(When::Every(time("every")), Some(time("lookback")));
        schedule.delay = Some(time("delay"));
        schedule.snap = Some(time("snap"));
        schedule.reruns = vec![time("rerun")];
        let mut alert = Alert::new(schedule, Unit::Row);
        alert.trigger = Some((TriggerOp::Lt, open("count", shown.map(|_| Count(5)))));
        alert.cap = Some(Cap {
            n: many("cap"),
            past: PastCap::Fold,
        });
        alert.dedup = Some(Dedup::Open {
            open_for: time("open_for"),
            at_most: time("at_most"),
            by: Vec::new(),
        });
        alert.suppression = Some(Suppression {
            lasts: time("suppression"),
            by: names(&["a"]),
            missing_key: Err(unsaid("missing_key")),
            stops: Stops::Alert,
        });
        alert.guardrails = vec![Guardrail {
            n: many("guardrail"),
            per: time("per"),
        }];
        written(alert);
    }
}

/// What a module can't hold is the largest that it can.
#[test]
fn a_rule_with_more_than_a_module_holds() {
    let schedule = Schedule::new(
        When::Every(Setting::rule(Duration::MAX)),
        Some(Setting::rule(Duration::from_nanos(1))),
    );
    let mut alert = Alert::new(schedule, Unit::Run);
    alert.trigger = Some((TriggerOp::Ne, Setting::rule(Count(u64::MAX))));
    let of = written(alert);
    assert_eq!(of["trigger"]["count"]["value"], json!(i64::MAX));
    let longest = json!("106751d23h47m16s854ms775us807ns");
    assert_eq!(of["schedule"]["every"]["value"], longest);
    assert_eq!(of["schedule"]["lookback"]["value"], json!("1ns"));
}

/// The columns that an alert reads come from its unit, dedup, consumes, suppression and payload,
/// each once, in that order: a column that only the payload shows is one of them.
#[test]
fn the_columns_of_an_alert_are_each_read_once_from_every_place_that_names_one() {
    let mut alert = Alert::new(
        Schedule::new(When::Every(long(HOUR)), None),
        Unit::Group(names(&["a", "a"])),
    );
    assert_eq!(alert.columns(), ["a"]);
    alert.dedup = Some(Dedup::Open {
        open_for: long(HOUR),
        at_most: long(2 * HOUR),
        by: names(&["b", "a"]),
    });
    assert_eq!(alert.columns(), ["a", "b"]);
    alert.consumes = Some(names(&["c"]));
    alert.suppression = Some(Suppression {
        lasts: long(HOUR),
        by: names(&["d", "c"]),
        missing_key: Ok(MissingKey::Alone),
        stops: Stops::Alert,
    });
    assert_eq!(alert.columns(), ["a", "b", "c", "d"]);
    alert.payload = vec![
        ("title".to_owned(), Shown::Text("e".to_owned())),
        ("one".to_owned(), Shown::Column("e".to_owned())),
        ("two".to_owned(), Shown::Column("f".to_owned())),
        ("again".to_owned(), Shown::Column("a".to_owned())),
        ("lost".to_owned(), Shown::Unreachable),
        ("three".to_owned(), Shown::Column("g".to_owned())),
    ];
    assert_eq!(alert.columns(), ["a", "b", "c", "d", "e", "f", "g"]);
    let events = Alert::new(Schedule::new(When::Stream, None), Unit::Event);
    assert_eq!(events.columns(), Vec::<&str>::new());
}

/// A setting that the vendor leaves open has the example that the vendor shows, if it shows one.
#[test]
fn a_setting_has_the_value_it_is_or_the_example_it_shows() {
    assert_eq!(Setting::rule(7_u32).value(), Some(&7));
    assert_eq!(Setting::default(8_u32).value(), Some(&8));
    assert_eq!(Setting::engine(9_u32).value(), Some(&9));
    assert_eq!(open("x", Some(5_u32)).value(), Some(&5));
    assert_eq!(open::<u32>("x", None).value(), None);
}
