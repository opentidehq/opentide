//! What an alert of a rule shows of its rows (`payload` in `specs/mir.md`, "The
//! alert level"): the columns that the rule's block maps to entities, details
//! and overrides, and those its texts name.
//!
//! A name is the block's own word for the place: `Account.1.FullName` for the
//! first account of a Sentinel rule, `custom_details.User`, `title.Host` for a
//! column in the title. A text with no column in it is the same in every alert
//! and is not here.
//!
//! Verus: out of scope (rule 1): it names the columns of a block's settings, one to one

use std::collections::BTreeMap;
use std::sync::LazyLock;

use opentide_lower::alert::{Shown, Unit};
use opentide_schema::objects::platform::microsoft_defender::placeholder_columns;
use opentide_schema::platforms::PlatformId;
use regex::Regex;

use crate::Json;
use vstd::prelude::*;

/// What the alerts of `block` show, each of a `unit`.
// proved next, #5252
#[verus_verify(external_body)]
pub(super) fn payload(platform: PlatformId, block: &Json, unit: &Unit) -> Vec<(String, Shown)> {
    let mut all = All(Vec::new());
    match platform {
        PlatformId::Sentinel => sentinel(block, &mut all),
        PlatformId::MicrosoftDefender => microsoft_defender(block, &mut all),
        PlatformId::Elastic => elastic(block, &mut all),
        PlatformId::Splunk => splunk(block, &mut all),
        PlatformId::Graylog => graylog(block, unit, &mut all),
        PlatformId::Datadog => {
            if let Some(message) = text(block, "message") {
                all.named("message", message, &DATADOG);
            }
        }
        PlatformId::Sysdig => {
            if let Some(output) = text(block, "output") {
                all.named("output", output, &FALCO);
            }
        }
        // Their blocks map no field: the alert is the event, or its texts are fixed.
        PlatformId::Bitdefender
        | PlatformId::CarbonBlackCloud
        | PlatformId::Crowdstrike
        | PlatformId::Exabeam
        | PlatformId::GoogleSecops
        | PlatformId::Harfanglab
        | PlatformId::SentinelOne => {}
    }
    all.0
}

/// `{{@usr.name}}` in a Datadog message.
static DATADOG: LazyLock<Regex> = LazyLock::new(|| pattern(r"\{\{\s*(@[A-Za-z0-9_.@-]+)\s*\}\}"));
/// `%proc.name` or `%proc.aname[2]` in a Falco output.
static FALCO: LazyLock<Regex> =
    LazyLock::new(|| pattern(r"%([a-z][a-z0-9_]*(?:\.[a-z0-9_]+)+(?:\[[^\]\s]*\])?)"));
/// `$user$` in a Splunk title.
static SPLUNK: LazyLock<Regex> = LazyLock::new(|| pattern(r"\$([A-Za-z_][A-Za-z0-9_.:{}-]*)\$"));
/// `${source.user}` in a Graylog template: a field of the message.
static GRAYLOG: LazyLock<Regex> = LazyLock::new(|| pattern(r"\$\{source\.([A-Za-z0-9_.@-]+)\}"));

#[expect(clippy::expect_used, reason = "a literal pattern")]
fn pattern(of: &str) -> Regex {
    Regex::new(of).expect("a valid pattern")
}

/// What has been found, in the order of the block.
struct All(Vec<(String, Shown)>);

impl All {
    /// A column under a name. The first of two with one name is the one shown.
    fn column(&mut self, name: String, column: &str) {
        if !self.0.iter().any(|(known, _)| *known == name) {
            self.0.push((name, Shown::Column(column.to_owned())));
        }
    }

    /// The columns that `written` names.
    fn named(&mut self, place: &str, written: &str, of: &Regex) {
        for found in of.captures_iter(written) {
            if let Some(column) = found.get(1) {
                self.column(format!("{place}.{}", column.as_str()), column.as_str());
            }
        }
    }
}

fn text<'a>(object: &'a Json, key: &str) -> Option<&'a str> {
    object
        .get(key)
        .and_then(Json::as_str)
        .filter(|text| !text.is_empty())
}

fn items<'a>(object: Option<&'a Json>, key: &str) -> &'a [Json] {
    object
        .and_then(|object| object.get(key))
        .and_then(Json::as_array)
        .map_or(&[], Vec::as_slice)
}

/// The members of an object, in the order written.
fn members(object: Option<&Json>) -> impl Iterator<Item = (&str, &Json)> {
    object
        .and_then(Json::as_object)
        .into_iter()
        .flat_map(|object| object.iter().map(|(key, value)| (key.as_str(), value)))
}

fn sentinel(block: &Json, all: &mut All) {
    let alert = block.get("alert");
    for place in ["title", "description"] {
        let written = alert.and_then(|alert| text(alert, place));
        for column in written.map(placeholder_columns).unwrap_or_default() {
            all.column(format!("{place}.{column}"), column);
        }
    }
    for detail in items(alert, "custom_details") {
        if let (Some(key), Some(column)) = (text(detail, "key"), text(detail, "column")) {
            all.column(format!("custom_details.{key}"), column);
        }
    }
    for property in items(alert, "dynamic_properties") {
        if let (Some(name), Some(column)) = (text(property, "property"), text(property, "column")) {
            all.column(name.to_owned(), column);
        }
    }
    let mut seen: BTreeMap<&str, usize> = BTreeMap::new();
    for entity in items(Some(block), "entities") {
        let Some(kind) = text(entity, "entity") else {
            continue;
        };
        let number = seen.entry(kind).or_default();
        *number += 1;
        for mapping in items(Some(entity), "mappings") {
            if let (Some(identifier), Some(column)) =
                (text(mapping, "identifier"), text(mapping, "column"))
            {
                all.column(format!("{kind}.{number}.{identifier}"), column);
            }
        }
    }
}

fn microsoft_defender(block: &Json, all: &mut All) {
    let alert = block.get("alert");
    for place in ["title", "description"] {
        let written = alert.and_then(|alert| text(alert, place));
        for column in written.map(placeholder_columns).unwrap_or_default() {
            all.column(format!("{place}.{column}"), column);
        }
    }
    for (name, column) in members(alert.and_then(|alert| alert.get("custom_details"))) {
        if let Some(column) = column.as_str() {
            all.column(format!("custom_details.{name}"), column);
        }
    }
    for (kind, mappings) in members(block.get("entities")) {
        for (number, mapping) in (1..).zip(mappings.as_array().into_iter().flatten()) {
            for (field, column) in members(Some(mapping)) {
                if let Some(column) = column.as_str() {
                    all.column(format!("{kind}.{number}.{field}"), column);
                }
            }
        }
    }
}

fn elastic(block: &Json, all: &mut All) {
    if let Some(field) = block
        .get("overrides")
        .and_then(|overrides| text(overrides, "name"))
    {
        all.column("name".to_owned(), field);
    }
    for place in ["severity", "risk"] {
        for (number, mapping) in (1..).zip(items(block.get(place), "mapping")) {
            if let Some(field) = text(mapping, "field") {
                all.column(format!("{place}.{number}"), field);
            }
        }
    }
    for field in items(Some(block), "highlighted_fields") {
        if let Some(field) = field.as_str() {
            all.column(format!("highlighted_fields.{field}"), field);
        }
    }
}

fn splunk(block: &Json, all: &mut All) {
    let actions = block.get("actions");
    let event = actions
        .and_then(|actions| actions.get("notable"))
        .and_then(|notable| notable.get("event"));
    for place in ["title", "description"] {
        if let Some(written) = event.and_then(|event| text(event, place)) {
            all.named(place, written, &SPLUNK);
        }
    }
    let risk = actions.and_then(|actions| actions.get("risk"));
    if let Some(written) = risk.and_then(|risk| text(risk, "message")) {
        all.named("risk.message", written, &SPLUNK);
    }
    for place in ["risk_objects", "threat_objects"] {
        for (number, object) in (1..).zip(items(risk, place)) {
            if let Some(field) = text(object, "field") {
                all.column(format!("{place}.{number}"), field);
            }
        }
    }
}

/// `event_fields`: a field's name, or a template over the message that fired the
/// event. An aggregation's event has no message, and knows the fields it groups by.
fn graylog(block: &Json, unit: &Unit, all: &mut All) {
    for (name, value) in members(block.get("event_fields")) {
        let written = value.as_str().or_else(|| text(value, "template"));
        let Some(written) = written else {
            continue;
        };
        if written.contains("${") {
            all.named(name, written, &GRAYLOG);
        } else {
            all.column(name.to_owned(), written);
        }
    }
    let known = match unit {
        Unit::Group(by) => by.as_slice(),
        Unit::Run => &[],
        Unit::Row | Unit::Event => return,
    };
    for (_, shown) in &mut all.0 {
        if matches!(shown, Shown::Column(name) if !known.contains(name)) {
            *shown = Shown::Unreachable;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn of(platform: PlatformId, block: &str, unit: &Unit) -> Vec<(String, Shown)> {
        let loaded = opentide_schema::node::load_bytes(block.as_bytes())
            .unwrap_or_else(|_| panic!("not YAML: {block}"));
        payload(
            platform,
            &Json::from_node(loaded.root_node().expect("a document")),
            unit,
        )
    }

    /// Each as `name=column`, and `name=` for one that cannot be reached.
    fn said(platform: PlatformId, block: &str, unit: &Unit) -> String {
        of(platform, block, unit)
            .into_iter()
            .map(|(name, shown)| match shown {
                Shown::Column(column) => format!("{name}={column}"),
                Shown::Text(words) => format!("{name}={words:?}"),
                Shown::Unreachable => format!("{name}="),
            })
            .collect::<Vec<_>>()
            .join(" ")
    }

    #[test]
    fn entities_of_one_kind_are_numbered_in_the_order_of_the_rule() {
        let block = "
alert:
  title: 'Sign-in of {{User}} from {{ Place }}'
  custom_details: [{key: Where, column: Location}]
  dynamic_properties: [{property: Severity, column: Level}]
entities:
  - {entity: Account, mappings: [{identifier: Name, column: User}, {identifier: UPNSuffix, column: Domain}]}
  - {entity: IP, mappings: [{identifier: Address, column: Ip}]}
  - {entity: Account, mappings: [{identifier: Name, column: Target}]}
";
        assert_eq!(
            said(PlatformId::Sentinel, block, &Unit::Run),
            "title.User=User custom_details.Where=Location Severity=Level Account.1.Name=User \
             Account.1.UPNSuffix=Domain IP.1.Address=Ip Account.2.Name=Target"
        );
    }

    #[test]
    fn a_defender_rule_shows_its_mappings_and_details() {
        let block = "
alert: {title: 'On {{DeviceName}}', custom_details: {Cmd: ProcessCommandLine}}
entities: {hosts: [{device_id: DeviceId}, {name: Other}]}
";
        assert_eq!(
            said(PlatformId::MicrosoftDefender, block, &Unit::Row),
            "title.DeviceName=DeviceName custom_details.Cmd=ProcessCommandLine \
             hosts.1.device_id=DeviceId hosts.2.name=Other"
        );
    }

    #[test]
    fn an_elastic_rule_shows_its_overrides() {
        let block = "
overrides: {name: rule.name}
severity: {default: Low, mapping: [{field: event.severity, value: '1', severity: High}]}
risk: 47
highlighted_fields: [user.name]
";
        assert_eq!(
            said(PlatformId::Elastic, block, &Unit::Row),
            "name=rule.name severity.1=event.severity highlighted_fields.user.name=user.name"
        );
    }

    #[test]
    fn texts_name_columns_in_each_vendors_way() {
        let block = "
actions:
  notable: {event: {title: '$user$ on $dest$ for $5', description: Fixed}}
  risk: {message: '$user$', risk_objects: [{field: user, type: user, score: 1}], threat_objects: [{field: hash, type: file}]}
";
        assert_eq!(
            said(PlatformId::Splunk, block, &Unit::Run),
            "title.user=user title.dest=dest risk.message.user=user risk_objects.1=user \
             threat_objects.1=hash"
        );
        assert_eq!(
            said(
                PlatformId::Datadog,
                "message: 'By {{@usr.name}} ({{events_matched}}) and {{@usr.name}}'",
                &Unit::Run
            ),
            "message.@usr.name=@usr.name"
        );
        assert_eq!(
            said(
                PlatformId::Sysdig,
                "output: '%proc.name ran %proc.aname[2] at 100% cpu'",
                &Unit::Event
            ),
            "output.proc.name=proc.name output.proc.aname[2]=proc.aname[2]"
        );
    }

    #[test]
    fn an_aggregation_reaches_only_what_it_groups_by() {
        let block = "event_fields: {who: user, text: 'by ${source.user} on ${source.host}'}";
        assert_eq!(
            said(PlatformId::Graylog, block, &Unit::Row),
            "who=user text.user=user text.host=host"
        );
        assert_eq!(
            said(
                PlatformId::Graylog,
                block,
                &Unit::Group(vec!["user".to_owned()])
            ),
            "who=user text.user=user text.host="
        );
    }
}
