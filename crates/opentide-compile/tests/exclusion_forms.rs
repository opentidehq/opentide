//! What an exclusion reaches (`specs/exclusions.md`, "What an exclusion
//! reaches"): every case of the spec's `fixtures/exclusions/forms.yaml`, copied
//! to `tests/fixtures/exclusions/`. A rule form takes an entry, which then
//! compiles, or refuses it with `exclusion_adds_alerts`, whose message quotes
//! the rule and gives its row's advice. The file is the spec's: change it by
//! copying again, not by editing.

#![expect(
    clippy::unwrap_used,
    reason = "a fixture file that does not read fails the test"
)]

use opentide_compile::exclusions::{Target, compile_written, compiles, read};
use opentide_compile::json::Json;
use opentide_schema::platforms::PlatformId;

const FORMS: &str = include_str!("fixtures/exclusions/forms.yaml");

/// "What to do instead" of each row, as the spec's table says it.
fn advice(row: &str, platform: PlatformId) -> &'static str {
    match (row, platform) {
        ("missing", PlatformId::GoogleSecops) => "exclude on an event variable the condition needs",
        ("missing", _) => {
            "write the exception in the query, on a step that has to happen, not on the \
             missing event or `until`; or exclude on a key"
        }
        ("pipe", _) => "remove the pipe",
        ("new_terms", _) => "exclude on a field of `new_terms.fields`",
        ("trigger", _) => {
            "move the test into the query (`| where Total < 3`) and alert on more than 0 \
             results; the entry then removes result rows, on a column the query returns"
        }
        ("too_few", _) => {
            "take the source out of the rule's query, if the rule is not to watch it at all"
        }
        ("statistic", _) => {
            "alert on a count or a maximum; or write the condition in the query, if the rule \
             is not to measure those events at all"
        }
        ("learned", _) => {
            "write the condition in the query, if the rule is not to learn from those events \
             at all"
        }
        ("unjudged", _) => "use a form of the first table",
        _ => panic!("unknown row {row}"),
    }
}

/// The cases of the file whose rule offers nothing for their row's option (no
/// key, no event variable an entry would be taken on): the message gives the
/// advice without that option, since following it would be refused too.
const NOTHING_TO_OFFER: [(&str, &str); 4] = [
    ("a key of one step only", NO_KEY),
    ("a key ECS does not define", NO_KEY),
    ("new terms and a list", NO_FIELD),
    ("at most so many", NO_EVENT),
];

const NO_KEY: &str = "write the exception in the query, on a step that has to happen, not on the \
    missing event or `until` (no field of the rule qualifies as a key to exclude on)";

const NO_FIELD: &str = "write the condition in the query, if the rule is not to learn from those \
    events at all (no field of `new_terms.fields` qualifies for an exclusion)";

const NO_EVENT: &str = "take the source out of the rule's query, if the rule is not to watch it at \
    all (no event variable of the rule's condition qualifies for an exclusion)";

/// Why `case` is not answered as the spec says, or `None`.
fn mismatch(case: &serde_json::Value) -> Option<String> {
    let name = case["name"].as_str().unwrap();
    let platform = PlatformId::parse(case["platform"].as_str().unwrap()).unwrap();
    let block = Json::from(&case["block"]);
    let target = Target::of(platform, Some(&block), "\"R\"");
    let written = Json::from(&serde_json::json!([{
        "name": "e", "reason": "r", "owner": "o",
        "match": [{"field": case["field"], "is": probe(case["field"].as_str().unwrap_or_default())}],
    }]));
    let base = case["block"]["query"]
        .as_str()
        .or_else(|| case["block"]["events"].as_str())
        .unwrap_or("x");
    let date = jiff::civil::date(2026, 12, 24);
    let refusals: Vec<(String, String)> = if compiles(platform) {
        compile_written(base, Some(&written), &target, "contoso", date)
            .err()
            .unwrap_or_default()
            .into_iter()
            .map(|finding| (finding.code.to_owned(), finding.message))
            .collect()
    } else {
        // Exabeam's exclusions are not compiled yet: the form is judged alone.
        read(Some(&written), platform)
            .unwrap()
            .iter()
            .filter_map(|entry| target.adds_alerts(entry, false))
            .map(|message| ("exclusion_adds_alerts".to_owned(), message))
            .collect()
    };
    let Some(names) = case["names"].as_str() else {
        assert!(case["instead"].is_null(), "{name}");
        return (!refusals.is_empty()).then(|| format!("{name}: taken, but {refusals:?}"));
    };
    let advice = NOTHING_TO_OFFER
        .iter()
        .find(|(case, _)| *case == name)
        .map_or_else(
            || advice(case["instead"].as_str().unwrap(), platform),
            |(_, without)| without,
        );
    let answered = matches!(refusals.as_slice(), [(code, message)]
        if code == "exclusion_adds_alerts"
            && message.starts_with("exclusion `e` cannot be applied to rule \"R\": ")
            && message.contains(names)
            && message.contains(&format!(". Instead: {advice}")));
    (!answered).then(|| format!("{name}: expected `{names}` and {advice:?}, found {refusals:?}"))
}

#[test]
fn every_form_of_the_spec_is_taken_or_refused_as_it_says() {
    let document = opentide_schema::node::load(FORMS).unwrap();
    let forms = serde_json::to_value(Json::from_node(document.root_node().unwrap())).unwrap();
    let cases = forms["forms"].as_array().unwrap();
    assert_eq!(cases.len(), 43);
    let found: Vec<String> = cases.iter().filter_map(mismatch).collect();
    assert!(found.is_empty(), "{}", found.join("\n"));
}

/// Why `entry` is refused on the `platform` block `block`, or `None`.
fn refused(platform: PlatformId, block: &serde_json::Value, entry: &str) -> Option<String> {
    let mut written: serde_json::Value = serde_json::from_str(entry).unwrap();
    written["name"] = "e".into();
    written["reason"] = "r".into();
    written["owner"] = "o".into();
    let written = Json::from(&serde_json::json!([written]));
    let entries = read(Some(&written), platform).unwrap();
    Target::of(platform, Some(&Json::from(block)), "\"R\"").adds_alerts(&entries[0], false)
}

/// The field-`is` entry of each case below.
fn on(field: &str) -> String {
    let value = probe(field);
    format!(r#"{{"match":[{{"field":"{field}","is":{value}}}]}}"#)
}

/// A value the field's type can hold, so that only the rule's form decides:
/// an address on an ECS `ip` field, which refuses a number, else a number.
fn probe(field: &str) -> serde_json::Value {
    if matches!(field, "source.ip" | "host.ip") {
        "10.0.0.7".into()
    } else {
        7.into()
    }
}

/// A platform, a block, an entry, and the text the entry's refusal holds, or
/// `None` for a form that is taken.
type Case = (
    (PlatformId, serde_json::Value, String),
    Option<&'static str>,
);

fn judged(cases: &[Case]) {
    let found: Vec<String> = cases
        .iter()
        .filter_map(|((platform, block, entry), expected)| {
            let found = refused(*platform, block, entry);
            let answered = match (&found, expected) {
                (None, None) => true,
                (Some(message), Some(text)) => message.contains(text),
                _ => false,
            };
            (!answered).then(|| format!("{block}: expected {expected:?}, found {found:?}"))
        })
        .collect();
    assert!(found.is_empty(), "{}", found.join("\n"));
}

/// Forms the spec's table implies and its file has no case of: Sentinel's and
/// Splunk's triggers, where `advanced` is what deploy writes last.
#[test]
fn the_edges_of_a_trigger_are_judged() {
    use serde_json::json;

    use PlatformId::{Sentinel, Splunk};
    let splunk = |block: serde_json::Value| (Splunk, block, on("user"));
    judged(&[
        (
            splunk(json!({"trigger": {"when": "number of hosts", "comparator": "greater than"}})),
            None,
        ),
        (
            splunk(json!({"trigger": {"when": "number of events"}})),
            Some("with no `comparator`"),
        ),
        (
            splunk(json!({"trigger": {"condition": "custom"}})),
            Some("`condition: custom`"),
        ),
        (
            splunk(json!({"trigger": {"custom_condition": "search n < 1"}})),
            Some("`custom_condition: search n < 1`"),
        ),
        (
            splunk(json!({"advanced": {"alert_condition": "search n < 1"}})),
            Some("`advanced.alert_condition: search n < 1`"),
        ),
        (
            splunk(json!({"advanced": {"counttype": "custom"}})),
            Some("`advanced.counttype: custom`"),
        ),
        (
            splunk(
                json!({"trigger": {"when": "number of events", "comparator": "greater than"}, "advanced": {"alert_comparator": "less than"}}),
            ),
            Some("`advanced.alert_comparator: less than`"),
        ),
        (
            splunk(
                json!({"trigger": {"when": "number of events", "comparator": "greater than"}, "advanced": {"relation": "drops by"}}),
            ),
            Some("`advanced.relation: drops by`"),
        ),
        (splunk(json!({"advanced": {"alert_type": "always"}})), None),
        (
            (
                Sentinel,
                json!({"trigger": {"threshold": 1}}),
                on("Account"),
            ),
            Some("has no `operator`"),
        ),
    ]);
}

/// The same of a Google SecOps `condition`.
#[test]
fn the_edges_of_a_secops_condition_are_judged() {
    use serde_json::json;

    use PlatformId::GoogleSecops;
    let secops = |condition: &str, outcome: Option<&str>, windowed: bool| {
        let mut block = json!({"events": "$a.x = \"1\" $b.x = \"2\"", "condition": condition});
        if let Some(outcome) = outcome {
            block["outcome"] = outcome.into();
        }
        if windowed {
            block["match"] = json!({"u": "1h"});
        }
        (GoogleSecops, block, on("$a.principal.ip"))
    };
    judged(&[
        (secops("0 < #a", None, true), None),
        (secops("5 > #a", None, true), Some("`5 > #a`")),
        (secops("($a or $b) and #a >= 1", None, true), None),
        (
            secops("$a and #a > #b", None, true),
            Some("not one value with a number"),
        ),
        (
            secops("$a and not (#b > 1)", None, true),
            Some("not (#b > 1)"),
        ),
        (
            secops("$a and $n", Some("$n = count($a.x)"), true),
            Some("reads the outcome `$n` on its own"),
        ),
        (
            secops("$a and $n < 5", Some("$n = max($a.x)"), true),
            Some("is a `max` over the events"),
        ),
        (secops("$a and $n < 5", Some("$n = max($a.x)"), false), None),
        (
            secops("$a and $n > 5", Some("$n = max($a.x) - 1"), true),
            Some("is not one `count`"),
        ),
        (
            secops(
                "$a and $n > 5",
                Some("$n = count($a.x) $n = max($a.x)"),
                true,
            ),
            Some("is not one `count`"),
        ),
        (secops("$a and", None, true), Some("`condition: $a and`")),
    ]);
}

/// The same of Datadog's and Graylog's conditions.
#[test]
fn the_edges_of_a_datadog_and_a_graylog_condition_are_judged() {
    use serde_json::json;

    use PlatformId::{Datadog, Graylog};
    let datadog = |block: serde_json::Value| (Datadog, block, on("@usr.id"));
    judged(&[
        (
            datadog(json!({"detection": {"method": "third_party"}, "cases": [{"status": "low"}]})),
            None,
        ),
        (
            datadog(json!({"detection": {"method": "later"}, "cases": [{"condition": "a > 0"}]})),
            Some("`detection.method: later`"),
        ),
        (
            datadog(json!({"queries": [{"query": "a"}]})),
            Some("has no `cases`"),
        ),
        (
            datadog(json!({"cases": [{"status": "low"}]})),
            Some("with no `condition`"),
        ),
        (
            datadog(json!({"cases": [{"condition": "a ="}]})),
            Some("`condition: a =`"),
        ),
        (
            (Graylog, json!({"aggregation": {"series": []}}), on("user")),
            Some("has no `condition`"),
        ),
    ]);
}

/// The same of an Elastic rule.
#[test]
fn the_edges_of_an_elastic_rule_are_judged() {
    use serde_json::json;

    use PlatformId::Elastic;
    let eql =
        |query: &str, field: &str| (Elastic, json!({"type": "eql", "query": query}), on(field));
    judged(&[
        (eql("any where (", "user.name"), Some("does not parse")),
        // A pipe picks other events whatever the entry is on.
        (
            eql(
                "sequence by user.name [any where true] ![any where true] | head 1",
                "user.name",
            ),
            Some("`| head 1`"),
        ),
        (
            (Elastic, json!({"query": "*"}), on("user.name")),
            Some("has no `type`"),
        ),
        // A `raw` filter is on no key.
        (
            (
                Elastic,
                json!({"type": "new_terms", "new_terms": {"fields": ["host.name"]}}),
                r#"{"raw":"x"}"#.to_owned(),
            ),
            Some("`type: new_terms`"),
        ),
    ]);
}

/// The advice names only what an entry would be taken on, and drops the option
/// when the rule has none.
#[test]
fn the_advice_names_only_what_an_entry_would_be_taken_on() {
    use serde_json::json;

    use PlatformId::{Elastic, GoogleSecops};
    let new_terms = |fields: &[&str], on_field: &str| {
        (
            Elastic,
            json!({"type": "new_terms", "new_terms": {"fields": fields}}),
            on(on_field),
        )
    };
    let eql = |query: &str, on_field: &str| {
        (
            Elastic,
            json!({"type": "eql", "query": query}),
            on(on_field),
        )
    };
    let secops = |condition: &str, on_field: &str| {
        let events = "$a.x = \"1\" $b.x = \"2\" $c.x = \"3\"";
        (
            GoogleSecops,
            json!({"events": events, "match": {"u": "1h"}, "condition": condition}),
            on(on_field),
        )
    };
    judged(&[
        // The refused field is the only one.
        (
            new_terms(&["host.ip"], "host.ip"),
            Some("(no field of `new_terms.fields` qualifies for an exclusion)."),
        ),
        // Another one qualifies.
        (
            new_terms(&["host.ip", "host.name"], "host.ip"),
            Some("exclude on a field of `new_terms.fields` (`host.name`)."),
        ),
        // A sequence with no `by` has no key at all.
        (
            eql(
                "sequence with maxspan=1h [any where true] ![any where true]",
                "user.name",
            ),
            Some("or `until` (no field of the rule qualifies as a key to exclude on)."),
        ),
        (
            eql(
                "sequence by user.name [any where true] ![any where true]",
                "host.name",
            ),
            Some("; or exclude on a key (`user.name`)."),
        ),
        // Only the events an entry would be taken on, a counted one included.
        (
            secops("$a and #b > 2 and not $c", "$c.principal.ip"),
            Some("not on the missing one (`$a`, `$b`)."),
        ),
        // A count from above refuses every entry.
        (
            secops("$a and #b < 2", "$b.principal.ip"),
            Some("(no event variable of the rule's condition qualifies for an exclusion)."),
        ),
    ]);
}
