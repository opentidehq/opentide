//! Exabeam New-Scale SIEM (exabeam-1.0): an opentide rule's `exabeam` block
//! as a correlation rule body.
//!
//! The author writes the sequences and the response settings; the rest is
//! derived from the rule: the Exabeam rule name, the description (with the
//! ATT&CK line and the `opentide:` marker) and the severity. The body of
//! `POST /correlation-rules/v2/rules` (create) and `PUT
//! /correlation-rules/v2/rules/{id}` (update) is the same, and every update
//! sends all of it: `PUT` replaces the rule. Keys are built in the order of
//! the specification's Compiled body table; `tests/fixtures/exabeam/` holds
//! the bodies.
//!
//! What the body carries of the block is proved with Verus (`requests`): each
//! value the block sets is under the key the API reads, and no other key is
//! sent. A normal build erases the specs and proofs.

use opentide_schema::objects::platform::ExabeamConfig;
use opentide_schema::objects::platform::exabeam::{
    ExabeamCorrelation, ExabeamDays, ExabeamEmail, ExabeamEvery, ExabeamFunction, ExabeamOperator,
    ExabeamOutcome, ExabeamRecurrence, ExabeamSequence, ExabeamSeverity, ExabeamSuppression,
    ExabeamThreshold, ExabeamValue, ExabeamValueItem, delay_minutes, duration,
};
#[cfg(verus_keep_ghost)]
use opentide_schema::objects::platform::exabeam::{delay_of, duration_of};
use opentide_schema::platforms::PlatformId;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::encode_utf8;

use crate::config::Tenant;
use crate::deploy;
use crate::elastic::rule_techniques;
use crate::json::{Json, Object};
#[cfg(verus_keep_ghost)]
use crate::request::{as_set, filled_or, members_at, only, text_at, text_set, value_of, whole_at};
use crate::request::{filled, put, put_members, put_text, put_whole};
use crate::rule::{CompileError, Rule};
use crate::strategy::StatusStrategy;
use crate::typed::set;
use crate::{Context, typed};

/// The platform's identifier.
pub const PLATFORM: &str = PlatformId::Exabeam.as_str();
/// The platform's name in messages.
pub const DISPLAY: &str = "Exabeam New-Scale SIEM";
/// The correlation rules endpoint.
#[verus_verify]
pub const RULES_PATH: &str = "/correlation-rules/v2/rules";
/// The Search endpoint.
#[verus_verify]
pub const SEARCH_PATH: &str = "/search/v2/events";
/// The severity when neither the block nor `response.alert_severity` names one.
pub const DEFAULT_SEVERITY: &str = "medium";
/// The window `validate query --live` searches: the console's "Test Last 15 mins".
pub const LIVE_WINDOW_MINUTES: i64 = 15;

/// `response.alert_severity` → Exabeam `severity` (exabeam-1.0, Severity).
#[verus_spec(r =>
    ensures
        match severity_of(name@) {
            Some(severity) => r matches Some(is) && is@ == severity,
            None => r is None,
        },
)]
fn alert_severity(name: &str) -> Option<&'static str> {
    if name == "critical" {
        Some("critical")
    } else if name == "high" {
        Some("high")
    } else if name == "medium" {
        Some("medium")
    } else if name == "low" {
        Some("low")
    } else if name == "informational" {
        Some("none")
    } else {
        None
    }
}

/// What a block deploys on one tenant, after derivation (`ExabeamRule`).
#[derive(Debug, Clone, PartialEq)]
pub struct ExabeamRule {
    /// The opentide rule's UUID.
    pub uuid: String,
    /// The Exabeam rule name.
    pub name: String,
    /// The create and update body.
    pub body: Json,
}

impl ExabeamRule {
    /// Whether the body sets a schedule.
    pub fn has_schedule(&self) -> bool {
        self.body.get("scheduleConfig").is_some()
    }
}

/// The rule's Exabeam block, or the error naming the rule (`block_of`).
fn block_of(rule: &Rule) -> Result<&Json, CompileError> {
    rule.block(PLATFORM).ok_or_else(|| {
        CompileError::failed(
            DISPLAY,
            &format!("Rule {} ({}) has no exabeam block", rule.uuid, rule.name),
        )
    })
}

/// The rule's Exabeam block read by the model `validate` checks it with
/// (`ExabeamConfig`, #1951; [`typed::read_block`]), or the error naming the
/// rule or the fields whose shape the model refuses.
fn config_of(rule: &Rule) -> Result<ExabeamConfig, CompileError> {
    typed::read_block(block_of(rule)?, PLATFORM, DISPLAY)
}

/// The strategy `block`'s status maps to.
fn status_strategy(
    cx: &Context<'_>,
    block: &ExabeamConfig,
) -> Result<StatusStrategy, CompileError> {
    cx.statuses
        .strategy(&block.status)
        .map_err(|error| CompileError::failed(DISPLAY, &error.to_string()))
}

/// The strategy the block's status maps to.
pub fn strategy(cx: &Context<'_>, rule: &Rule) -> Result<StatusStrategy, CompileError> {
    status_strategy(cx, &config_of(rule)?)
}

/// The shared `name`, else the opentide rule `name` (`exabeam_name`).
#[verus_spec(r =>
    ensures
        r@ == match block_name {
            Some(name) if name@.len() > 0 => name@,
            _ => rule_name@,
        },
)]
pub fn exabeam_name<'a>(rule_name: &'a str, block_name: Option<&'a str>) -> &'a str {
    match block_name {
        Some(name) if !name.is_empty() => name,
        _ => rule_name,
    }
}

/// The description, whitespace collapsed; the ATT&CK line; the `opentide:`
/// marker (`derive_description`).
pub fn derive_description(cx: &Context<'_>, rule: &Rule) -> String {
    let text = rule
        .description()
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ");
    let techniques = rule_techniques(cx, rule);
    let mut lines = Vec::new();
    if !techniques.is_empty() {
        lines.push(format!("ATT&CK: {}", techniques.join(", ")));
    }
    lines.push(crate::marker::description_line(&rule.uuid));
    format!("{text}\n\n{}", lines.join("\n"))
}

/// The block `severity`, else `response.alert_severity`'s, else `medium`
/// (`derive_severity`).
pub fn derive_severity(rule: &Rule, block: &ExabeamConfig) -> String {
    if let Some(severity) = block.severity {
        return severity.as_str().to_owned();
    }
    let Some(severity) = rule
        .response()
        .and_then(|response| response.get("alert_severity"))
    else {
        return DEFAULT_SEVERITY.to_owned();
    };
    alert_severity(&Json::to_text(severity).trim().to_lowercase())
        .unwrap_or(DEFAULT_SEVERITY)
        .to_owned()
}

/// `block.severity` as written.
#[verus_spec(r => ensures r@ == severity_word(severity))]
fn severity_name(severity: ExabeamSeverity) -> &'static str {
    match severity {
        ExabeamSeverity::NoSeverity => "none",
        ExabeamSeverity::Low => "low",
        ExabeamSeverity::Medium => "medium",
        ExabeamSeverity::High => "high",
        ExabeamSeverity::Critical => "critical",
    }
}

/// `threshold.function` as written.
#[verus_spec(r => ensures r@ == function_word(function))]
fn function_name(function: ExabeamFunction) -> &'static str {
    match function {
        ExabeamFunction::Count => "count",
        ExabeamFunction::UniqueCount => "unique_count",
        ExabeamFunction::Value => "value",
        ExabeamFunction::Max => "max",
        ExabeamFunction::Min => "min",
        ExabeamFunction::Sum => "sum",
        ExabeamFunction::Average => "average",
    }
}

/// `threshold.operator` as written.
#[verus_spec(r => ensures r@ == operator_word(operator))]
fn operator_name(operator: ExabeamOperator) -> &'static str {
    match operator {
        ExabeamOperator::MoreThan => "more_than",
        ExabeamOperator::LessThan => "less_than",
        ExabeamOperator::In => "in",
        ExabeamOperator::NotIn => "not_in",
    }
}

/// How Exabeam spells a duration's unit (`UNITS`).
#[verus_spec(r =>
    requires
        unit == 'm' || unit == 'h' || unit == 'd' || unit == 'w',
    ensures
        r@ == unit_word(unit as u8),
)]
fn unit_spelled(unit: char) -> &'static str {
    if unit == 'm' {
        "minutes"
    } else if unit == 'h' {
        "hours"
    } else if unit == 'd' {
        "days"
    } else {
        "weeks"
    }
}

/// `(time, unit)` of a duration, the unit spelled as Exabeam takes it
/// (`time_unit`).
#[verus_spec(r =>
    ensures
        match *value {
            Json::Str(text) => match r {
                Ok((time, unit)) => duration_taken(text@, units.spec_bytes()) matches Some(read)
                    && time == Json::Int(read.0 as i64) && unit@ == unit_word(read.1),
                Err(_) => duration_taken(text@, units.spec_bytes()) is None,
            },
            _ => r is Err,
        },
)]
pub fn time_unit(value: &Json, units: &str) -> Result<(Json, &'static str), CompileError> {
    match value {
        Json::Str(text) => {
            let (time, unit) = window(text, units)?;
            Ok((Json::Int(time), unit))
        }
        other => Err(not_a_duration(other, units)),
    }
}

/// [`time_unit`] of a duration the block writes.
#[verus_spec(r =>
    ensures
        match r {
            Ok((time, unit)) => duration_taken(text@, units.spec_bytes()) matches Some(read)
                && time == read.0 && unit@ == unit_word(read.1),
            Err(_) => duration_taken(text@, units.spec_bytes()) is None,
        },
)]
fn window(text: &str, units: &str) -> Result<(i64, &'static str), CompileError> {
    match duration(text, units) {
        Some((number, unit)) => match i64::try_from(number) {
            Ok(time) => Ok((time, unit_spelled(unit))),
            Err(_) => Err(not_a_duration(&Json::Str(text.to_owned()), units)),
        },
        None => Err(not_a_duration(&Json::Str(text.to_owned()), units)),
    }
}

/// `compile_failed` for a value that is no duration in `units`.
#[verus_verify(external_body)]
fn not_a_duration(value: &Json, units: &str) -> CompileError {
    CompileError::failed(
        DISPLAY,
        &format!("{} is not a duration in {units}", value.to_compact()),
    )
}

/// A value that is no text, as it is written: serde_json's text.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == json_written(*value))]
fn json_text(value: &Json) -> String {
    Json::to_text(value)
}

/// A number in its shortest form: one with no fraction is written without one.
// unproved(library): `f64::fract`, `format!` and serde_json write the number
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == float_written(number))]
fn float_text(number: f64) -> String {
    if number.fract() == 0.0 && number.is_finite() {
        format!("{number:.0}")
    } else {
        Json::Float(number).to_text()
    }
}

/// One value, as text: a text as it is, a number in its shortest form.
#[verus_spec(r => ensures r@ == one_written(*item))]
fn one(item: &Json) -> String {
    match item {
        Json::Str(text) => {
            let mut out = String::new();
            out.push_str(text.as_str());
            proof! { assert(out@ =~= text@); }
            out
        }
        Json::Float(number) => float_text(*number),
        other => json_text(other),
    }
}

/// `value` as the API takes it: a number in its shortest form, a list joined
/// by `,` (`threshold_value`); `""` for none.
#[verus_spec(r => ensures r@ == threshold_written(value))]
pub fn threshold_value(value: Option<&Json>) -> String {
    match value {
        None | Some(Json::Null) => String::new(),
        Some(Json::Array(items)) => {
            let mut line = String::new();
            let mut at = 0;
            proof! {
                assert(line@ =~= joined(items@.take(0).map_values(|item: Json| one_written(item))));
            }
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    at <= items@.len(),
                    line@ == joined(
                        items@.take(at as int).map_values(|item: Json| one_written(item)),
                    ),
                decreases items@.len() - at,
            ))]
            while at < items.len() {
                proof_decl! {
                    let ghost before = items@.take(at as int).map_values(
                        |item: Json| one_written(item),
                    );
                    let ghost after = items@.take(at + 1).map_values(
                        |item: Json| one_written(item),
                    );
                }
                proof! {
                    assert(after.drop_last() =~= before);
                    assert(after.last() == one_written(items@[at as int]));
                    reveal_strlit(",");
                }
                if at > 0 {
                    line.push(',');
                }
                let item = one(&items[at]);
                line.push_str(item.as_str());
                proof! { assert(line@ =~= joined(after)); }
                at += 1;
            }
            proof! { assert(items@.take(at as int) =~= items@); }
            line
        }
        Some(other) => one(other),
    }
}

/// A threshold's `value` as the block writes it, as JSON.
#[verus_spec(r => ensures threshold_written(Some(&r)) == value_written(Some(*value)))]
fn value_json(value: &ExabeamValue) -> Json {
    match value {
        ExabeamValue::Int(integer) => Json::Int(*integer),
        ExabeamValue::Float(float) => Json::Float(*float),
        ExabeamValue::List(items) => {
            let mut list: Vec<Json> = Vec::new();
            let mut at = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    at <= items@.len(),
                    list@.len() == at,
                    forall|i: int| 0 <= i < at ==> one_written(#[trigger] list@[i])
                        == item_written(items@[i]),
                decreases items@.len() - at,
            ))]
            while at < items.len() {
                let item = match &items[at] {
                    ExabeamValueItem::Text(text) => {
                        let mut copy = String::new();
                        copy.push_str(text.as_str());
                        proof! { assert(copy@ =~= text@); }
                        Json::Str(copy)
                    }
                    ExabeamValueItem::Int(integer) => Json::Int(*integer),
                    ExabeamValueItem::Float(float) => Json::Float(*float),
                };
                list.push(item);
                at += 1;
            }
            proof! {
                assert(list@.map_values(|item: Json| one_written(item)) =~= items@.map_values(
                    |item: ExabeamValueItem| item_written(item),
                ));
            }
            Json::Array(list)
        }
    }
}

/// The list of the texts `values` holds; empty for none.
#[verus_spec(r => ensures text_list(r, listed_of(values)))]
fn strings(values: Option<&Vec<String>>) -> Json {
    let mut list: Vec<Json> = Vec::new();
    if let Some(values) = values {
        let mut at = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                at <= values@.len(),
                list@.len() == at,
                forall|i: int| 0 <= i < at ==> is_text(#[trigger] list@[i], values@[i]@),
            decreases values@.len() - at,
        ))]
        while at < values.len() {
            list.push(Json::Str(values[at].as_str().to_owned()));
            at += 1;
        }
    }
    Json::Array(list)
}

/// Whether a list the block may set has items.
#[verus_spec(r => ensures r == (listed_of(values).len() > 0))]
fn has_items(values: Option<&Vec<String>>) -> bool {
    match values {
        Some(values) => !values.is_empty(),
        None => false,
    }
}

/// A sequence's `condition`.
#[verus_spec(r =>
    ensures
        match r {
            Ok(condition) => conditions(condition@, *sequence),
            Err(_) => !sequence_taken(*sequence),
        },
)]
fn condition(sequence: &ExabeamSequence) -> Result<Object, CompileError> {
    let ExabeamSequence {
        // Put by `sequence`: the query with its exclusions, and the name.
        query: _,
        name: _,
        threshold,
        group_by,
    } = sequence;
    let group_by = group_by.as_ref();
    // Which keys differ.
    proof! {
        reveal_strlit("triggerOnAnyMatch");
        reveal_strlit("groupByOption");
        reveal_strlit("groupBy");
        reveal_strlit("functionType");
        reveal_strlit("subject");
        reveal_strlit("field");
        reveal_strlit("operator");
        reveal_strlit("value");
        reveal_strlit("time");
        reveal_strlit("unit");
    }
    let mut condition = Object::new();
    put(
        &mut condition,
        "triggerOnAnyMatch",
        Json::Bool(threshold.is_none()),
    );
    put(
        &mut condition,
        "groupByOption",
        Json::Bool(has_items(group_by)),
    );
    put(&mut condition, "groupBy", strings(group_by));
    let Some(threshold) = threshold else {
        return Ok(condition);
    };
    let ExabeamThreshold {
        function,
        field,
        operator,
        value,
        within,
    } = threshold;
    put_text(&mut condition, "functionType", function_name(*function));
    let column = set(field.as_ref());
    let subject = if column.is_some() { "field" } else { "event" };
    put_text(&mut condition, "subject", subject);
    if let Some(column) = column {
        put_text(&mut condition, "field", column);
    }
    put_text(&mut condition, "operator", operator_name(*operator));
    let value = value.as_ref().map(value_json);
    put_text(&mut condition, "value", &threshold_value(value.as_ref()));
    let (time, unit) = window(within, "mhd")?;
    put_whole(&mut condition, "time", time);
    put_text(&mut condition, "unit", unit);
    Ok(condition)
}

/// The query of `sequence` as `tenant` is sent it: with the exclusions that
/// apply there. A rule to delete is not sent, so no entry holds it back.
fn sent_query(
    cx: &Context<'_>,
    rule: &Rule,
    sequence: &ExabeamSequence,
    strategy: StatusStrategy,
    tenant: Option<&Tenant>,
) -> Result<String, CompileError> {
    let query = sequence.query.trim();
    if strategy == StatusStrategy::Deletion {
        return Ok(query.to_owned());
    }
    let tenant = tenant.map(deploy::tenant_name).unwrap_or_default();
    crate::exclusions::compile_block(cx, rule, query, PlatformId::Exabeam, tenant)
        .map_err(|findings| crate::exclusions::refused(DISPLAY, PLATFORM, &findings))
}

/// One of `sequencesConfig.sequences[]`, over `query`.
#[verus_spec(r =>
    ensures
        match r {
            Ok(entry) => entry matches Json::Object(members) && sequenced(
                members@,
                *written,
                query@,
            ),
            Err(_) => !sequence_taken(*written),
        },
)]
fn sequence(written: &ExabeamSequence, query: &str) -> Result<Json, CompileError> {
    // Which keys differ.
    proof! {
        reveal_strlit("name");
        reveal_strlit("query");
        reveal_strlit("condition");
    }
    let mut entry = Object::new();
    if let Some(name) = set(written.name.as_ref()) {
        put_text(&mut entry, "name", name);
    }
    put_text(&mut entry, "query", query);
    put_members(&mut entry, "condition", condition(written)?);
    Ok(Json::Object(entry))
}

/// `sequencesConfig.outcomes`.
#[verus_spec(r => ensures outcomes_of(r@, *block, name@))]
fn outcomes(block: &ExabeamConfig, name: &str) -> Object {
    let (alert, case) = match block.outcome {
        None | Some(ExabeamOutcome::Alert) => (true, false),
        Some(ExabeamOutcome::Case) => (false, true),
        Some(ExabeamOutcome::NoOutcome) => (false, false),
    };
    // Which keys differ.
    proof! {
        reveal_strlit("sendAlertTriage");
        reveal_strlit("createCase");
        reveal_strlit("sendEmail");
        reveal_strlit("alertTriage");
        reveal_strlit("case");
        reveal_strlit("email");
        reveal_strlit("name");
        reveal_strlit("description");
    }
    let mut outcomes = Object::new();
    put(&mut outcomes, "sendAlertTriage", Json::Bool(alert));
    put(&mut outcomes, "createCase", Json::Bool(case));
    put(
        &mut outcomes,
        "sendEmail",
        Json::Bool(block.email.is_some()),
    );
    if alert {
        let mut triage = Object::new();
        put_text(&mut triage, "name", name);
        put_members(&mut outcomes, "alertTriage", triage);
    }
    if case {
        let mut described = Object::new();
        put_text(&mut described, "description", name);
        put_members(&mut outcomes, "case", described);
    }
    if let Some(email) = &block.email {
        put_members(&mut outcomes, "email", email_of(email, name));
    }
    outcomes
}

/// `outcomes.email`: the subject is the rule's name when the block sets none.
#[verus_spec(r => ensures emails(r@, *email, name@))]
fn email_of(email: &ExabeamEmail, name: &str) -> Object {
    let ExabeamEmail {
        recipients,
        subject,
        attach_csv,
    } = email;
    // Which keys differ.
    proof! {
        reveal_strlit("recipients");
        reveal_strlit("subject");
        reveal_strlit("attachCsv");
    }
    let mut out = Object::new();
    put(&mut out, "recipients", strings(Some(recipients)));
    put_text(&mut out, "subject", filled(subject, name));
    let attach = match attach_csv {
        Some(attach) => *attach,
        None => false,
    };
    put(&mut out, "attachCsv", Json::Bool(attach));
    out
}

/// `recurrenceType`.
#[verus_spec(r => ensures r@ == recurrence_word(every))]
fn recurrence_type(every: ExabeamEvery) -> &'static str {
    match every {
        ExabeamEvery::Day => "DAILY",
        ExabeamEvery::Week => "WEEKLY",
        ExabeamEvery::Month => "MONTHLY",
        ExabeamEvery::Days => "CUSTOM",
    }
}

/// `text` in upper case.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == uppered(text@))]
fn upper(text: &str) -> String {
    text.to_uppercase()
}

/// The days as the block writes them: weekday names, or day numbers; `upper_case`
/// gives each as text in upper case, which a week takes.
#[verus_spec(r => ensures days_listed(r, owned(days), upper_case))]
fn days_list(days: Option<&ExabeamDays>, upper_case: bool) -> Json {
    let mut list: Vec<Json> = Vec::new();
    match days {
        None => {}
        Some(ExabeamDays::Names(names)) => {
            let mut at = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    at <= names@.len(),
                    list@.len() == at,
                    forall|i: int| 0 <= i < at ==> is_text(
                        #[trigger] list@[i],
                        if upper_case {
                            uppered(names@[i]@)
                        } else {
                            names@[i]@
                        },
                    ),
                decreases names@.len() - at,
            ))]
            while at < names.len() {
                let name = names[at].as_str();
                let item = if upper_case {
                    upper(name)
                } else {
                    name.to_owned()
                };
                list.push(Json::Str(item));
                at += 1;
            }
        }
        Some(ExabeamDays::Numbers(numbers)) => {
            let mut at = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    at <= numbers@.len(),
                    list@.len() == at,
                    forall|i: int| 0 <= i < at ==> is_day_number(
                        #[trigger] list@[i],
                        numbers@[i],
                        upper_case,
                    ),
                decreases numbers@.len() - at,
            ))]
            while at < numbers.len() {
                let item = if upper_case {
                    Json::Str(upper(json_text(&Json::Int(numbers[at])).as_str()))
                } else {
                    Json::Int(numbers[at])
                };
                list.push(item);
                at += 1;
            }
        }
    }
    Json::Array(list)
}

/// `dayFrom` or `dayTo`: the day in upper case, `NULL` when the block names
/// none (which `validate` refuses).
#[verus_spec(r => ensures r@ == day_of(owned(day)))]
fn day_name(day: Option<&String>) -> String {
    match day {
        Some(day) => upper(day.as_str()),
        None => upper("null"),
    }
}

/// One of `scheduleConfig.recurrences[]`.
#[verus_spec(r => ensures recurs(r, *written))]
fn recurrence(written: &ExabeamRecurrence) -> Json {
    let ExabeamRecurrence {
        every,
        from_,
        to,
        days,
        last_day,
        first,
        last,
    } = written;
    // Which keys differ.
    proof! {
        reveal_strlit("recurrenceType");
        reveal_strlit("startTime");
        reveal_strlit("endTime");
        reveal_strlit("daysOfWeek");
        reveal_strlit("daysInMonth");
        reveal_strlit("lastDayOfMonth");
        reveal_strlit("dayFrom");
        reveal_strlit("dayTo");
    }
    let mut out = Object::new();
    put_text(&mut out, "recurrenceType", recurrence_type(*every));
    put_text(&mut out, "startTime", from_);
    put_text(&mut out, "endTime", to);
    // The day keys the `every` takes; the others, which `validate` refuses,
    // are not sent.
    match every {
        ExabeamEvery::Week => {
            put(&mut out, "daysOfWeek", days_list(days.as_ref(), true));
        }
        ExabeamEvery::Month => {
            put(&mut out, "daysInMonth", days_list(days.as_ref(), false));
            let also = match last_day {
                Some(also) => *also,
                None => false,
            };
            put(&mut out, "lastDayOfMonth", Json::Bool(also));
        }
        ExabeamEvery::Days => {
            put_text(&mut out, "dayFrom", &day_name(first.as_ref()));
            put_text(&mut out, "dayTo", &day_name(last.as_ref()));
        }
        ExabeamEvery::Day => {}
    }
    Json::Object(out)
}

/// What the request says that the block does not: the rule's own values and
/// the tenant's.
#[verus_verify]
struct Facts<'a> {
    name: &'a str,
    /// [`derive_description`].
    description: String,
    /// [`derive_severity`], read when the block names none: what
    /// `response.alert_severity` gives.
    severity: String,
    strategy: StatusStrategy,
    /// The tenant's `test_mode`, for a block that sets none.
    test_mode: bool,
    /// Each sequence's query with the exclusions that apply on the tenant, or
    /// why it cannot be compiled.
    queries: Vec<Result<String, CompileError>>,
}

/// The create and update body of `rule`, its block read as `block`, under
/// `strategy` (`compile_body`, exabeam-1.0, Compiled body). `tenant` gives the
/// `test_mode` of a block that does not set one, and says which exclusions
/// apply.
// unproved(library): opentide-workspace compiles the exclusions and
// `str::split_whitespace` writes the description; the body is built by
// `correlation_rule`
fn body(
    cx: &Context<'_>,
    rule: &Rule,
    block: &ExabeamConfig,
    strategy: StatusStrategy,
    tenant: Option<&Tenant>,
) -> Result<Json, CompileError> {
    let facts = Facts {
        name: &rule.name,
        description: derive_description(cx, rule),
        severity: derive_severity(rule, block),
        strategy,
        test_mode: tenant_test_mode(tenant),
        queries: block
            .sequences
            .iter()
            .map(|written| sent_query(cx, rule, written, strategy, tenant))
            .collect(),
    };
    correlation_rule(block, &facts).map(Json::Object)
}

/// A second copy of `error`, to give it where the request needs what it
/// refused.
#[verus_verify(external_body)]
fn again(error: &CompileError) -> CompileError {
    error.clone()
}

/// The refusal of two or more sequences with no `correlation`. `name` is the
/// rule's.
#[verus_verify(external_body)]
fn uncorrelated(name: &str) -> CompileError {
    CompileError::failed(
        DISPLAY,
        &format!("Rule {name}: two or more sequences need correlation"),
    )
}

/// The request of `block`: each field the block sets is under the key the API
/// reads (`requests`), or the rule is refused.
///
/// The block is taken apart field by field, so a field the model gains does not
/// compile until this says what becomes of it.
#[verus_spec(r =>
    ensures
        match r {
            Ok(body) => requests(body@, *block, *facts),
            Err(_) => !takes(*block, *facts),
        },
)]
fn correlation_rule(block: &ExabeamConfig, facts: &Facts<'_>) -> Result<Object, CompileError> {
    let ExabeamConfig {
        // Which rules a run takes, and to which tenants.
        enabled: _,
        tenants: _,
        flags: _,
        platform_schema: _,
        // In `facts`: the strategy, and the queries with their exclusions.
        status: _,
        exclusions: _,
        // Not sent: the API has no key for who wrote a rule.
        contributors: _,
        name: own_name,
        sequences: _,
        correlation: _,
        severity,
        outcome: _,
        email: _,
        suppression,
        delay,
        schedule,
        test_mode,
    } = block;
    let name = if own_name.is_empty() {
        facts.name
    } else {
        own_name.as_str()
    };
    let sequences = sequences_config(block, facts, name)?;
    let severity = match severity {
        Some(severity) => severity_name(*severity),
        None => facts.severity.as_str(),
    };
    let test_mode = match test_mode {
        Some(test_mode) => *test_mode,
        None => facts.test_mode,
    };
    // Which keys differ.
    proof! {
        reveal_strlit("name");
        reveal_strlit("description");
        reveal_strlit("severity");
        reveal_strlit("enabled");
        reveal_strlit("testMode");
        reveal_strlit("sequencesConfig");
        reveal_strlit("suppressConfig");
        reveal_strlit("delayConfig");
        reveal_strlit("scheduleConfig");
    }
    let mut body = Object::new();
    put_text(&mut body, "name", name);
    put_text(&mut body, "description", &facts.description);
    put_text(&mut body, "severity", severity);
    let enabled = !matches!(facts.strategy, StatusStrategy::Disablement);
    put(&mut body, "enabled", Json::Bool(enabled));
    put(&mut body, "testMode", Json::Bool(test_mode));
    put_members(&mut body, "sequencesConfig", sequences);
    put_members(
        &mut body,
        "suppressConfig",
        suppress_config(suppression.as_ref())?,
    );
    put_members(&mut body, "delayConfig", delay_config(delay.as_ref()));
    if let Some(schedule) = schedule_config(schedule.as_ref()) {
        put_members(&mut body, "scheduleConfig", schedule);
    }
    Ok(body)
}

/// `sequencesConfig`: the sequences, what two or more share, and the outcomes.
#[verus_spec(r =>
    ensures
        match r {
            Ok(config) => configures(config@, *block, *facts, name@),
            Err(_) => !sequences_taken(*block, *facts),
        },
)]
fn sequences_config(
    block: &ExabeamConfig,
    facts: &Facts<'_>,
    name: &str,
) -> Result<Object, CompileError> {
    let written = &block.sequences;
    let mut sequences: Vec<Json> = Vec::new();
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            *written == block.sequences,
            at <= written@.len(),
            at <= facts.queries@.len(),
            sequences@.len() == at,
            forall|i: int| 0 <= i < at ==> sent_as(
                #[trigger] sequences@[i],
                written@[i],
                facts.queries@[i],
            ),
        decreases written@.len() - at,
    ))]
    while at < written.len() {
        if at >= facts.queries.len() {
            return Err(unread());
        }
        let query = match &facts.queries[at] {
            Ok(query) => query,
            Err(error) => {
                return Err(again(error));
            }
        };
        sequences.push(sequence(&written[at], query)?);
        at += 1;
    }
    proof! {
        assert forall|i: int| 0 <= i < written@.len() implies (#[trigger] facts.queries@[i]) is Ok
            && sequence_taken(written@[i]) by {
            assert(sent_as(sequences@[i], written@[i], facts.queries@[i]));
        }
    }
    // Which keys differ.
    proof! {
        reveal_strlit("sequences");
        reveal_strlit("commonProperties");
        reveal_strlit("outcomes");
        reveal_strlit("groupBy");
        reveal_strlit("time");
        reveal_strlit("unit");
    }
    let count = sequences.len();
    let mut config = Object::new();
    put(&mut config, "sequences", Json::Array(sequences));
    // One sequence has nothing to correlate: a `correlation` it sets, which
    // `validate` refuses, is not sent.
    if count >= 2 {
        let Some(correlation) = &block.correlation else {
            return Err(uncorrelated(facts.name));
        };
        let ExabeamCorrelation { within, group_by } = correlation;
        let (time, unit) = window(within, "mhd")?;
        let mut common = Object::new();
        put(&mut common, "groupBy", strings(group_by.as_ref()));
        put_whole(&mut common, "time", time);
        put_text(&mut common, "unit", unit);
        put_members(&mut config, "commonProperties", common);
    }
    put_members(&mut config, "outcomes", outcomes(block, name));
    Ok(config)
}

/// The refusal of a sequence with no query compiled for it, which `body` does
/// not give.
#[verus_verify(external_body)]
fn unread() -> CompileError {
    CompileError::failed(DISPLAY, "")
}

/// `suppressConfig`.
#[verus_spec(r =>
    ensures
        match r {
            Ok(config) => suppresses(config@, owned(suppression)),
            Err(_) => !suppression_taken(owned(suppression)),
        },
)]
fn suppress_config(suppression: Option<&ExabeamSuppression>) -> Result<Object, CompileError> {
    // Which keys differ.
    proof! {
        reveal_strlit("suppressOption");
        reveal_strlit("suppressTime");
        reveal_strlit("suppressUnit");
        reveal_strlit("granularSuppressOption");
        reveal_strlit("suppressGroupFields");
    }
    let mut suppress = Object::new();
    match suppression {
        Some(suppression) => {
            let ExabeamSuppression { for_, group_by } = suppression;
            let (time, unit) = window(for_, "mhdw")?;
            put(&mut suppress, "suppressOption", Json::Bool(true));
            put_whole(&mut suppress, "suppressTime", time);
            put_text(&mut suppress, "suppressUnit", unit);
            let group_by = group_by.as_ref();
            if has_items(group_by) {
                put(&mut suppress, "granularSuppressOption", Json::Bool(true));
                put(&mut suppress, "suppressGroupFields", strings(group_by));
            }
        }
        None => {
            put(&mut suppress, "suppressOption", Json::Bool(false));
        }
    }
    Ok(suppress)
}

/// `delayConfig`. A `delay` that is no positive duration in minutes or hours,
/// which `validate` refuses, is sent as no delay.
#[verus_spec(r => ensures delays(r@, owned(delay)))]
fn delay_config(delay: Option<&String>) -> Object {
    // Which keys differ.
    proof! {
        reveal_strlit("delay");
        reveal_strlit("delayTimeInMinutes");
    }
    let mut out = Object::new();
    let minutes = match set(delay) {
        Some(text) => match delay_minutes(text) {
            Some(read) if read > 0 => Some(read),
            _ => None,
        },
        None => None,
    };
    match minutes {
        Some(minutes) => {
            put(&mut out, "delay", Json::Bool(true));
            let sent = i64::try_from(minutes).unwrap_or(i64::MAX);
            put_whole(&mut out, "delayTimeInMinutes", sent);
        }
        None => {
            put(&mut out, "delay", Json::Bool(false));
        }
    }
    out
}

/// `scheduleConfig`, when the block lists a recurrence.
#[verus_spec(r =>
    ensures
        r is Some == (recurrences_of(owned(schedule)).len() > 0),
        r matches Some(config) ==> schedules(config@, recurrences_of(owned(schedule))),
)]
fn schedule_config(schedule: Option<&Vec<ExabeamRecurrence>>) -> Option<Object> {
    let schedule = schedule?;
    if schedule.is_empty() {
        return None;
    }
    let mut recurrences: Vec<Json> = Vec::new();
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= schedule@.len(),
            recurrences@.len() == at,
            forall|i: int| 0 <= i < at ==> recurs(#[trigger] recurrences@[i], schedule@[i]),
        decreases schedule@.len() - at,
    ))]
    while at < schedule.len() {
        recurrences.push(recurrence(&schedule[at]));
        at += 1;
    }
    // One key.
    let mut config = Object::new();
    put(&mut config, "recurrences", Json::Array(recurrences));
    Some(config)
}

/// Whether a tenant's `setup` turns `test_mode` on: the one read deploy
/// ([`tenant_test_mode`]) and the backtest's extraction share.
pub fn setup_test_mode(setup: &Json) -> bool {
    setup.get("test_mode").is_some_and(Json::is_true)
}

/// The tenant's `setup.test_mode` (a tenant table as the planner holds it).
pub fn tenant_test_mode(tenant: Option<&Tenant>) -> bool {
    tenant.is_some_and(|tenant| setup_test_mode(&tenant.setup))
}

/// What `rule` deploys under `strategy` on the tenant whose table is given
/// (`compile_rule`). Without a tenant (an offline preview), `testMode` is
/// `false` unless the block sets it.
pub fn compile_rule(
    cx: &Context<'_>,
    rule: &Rule,
    strategy: StatusStrategy,
    tenant: Option<&Tenant>,
) -> Result<ExabeamRule, CompileError> {
    exabeam_rule(cx, rule, &config_of(rule)?, strategy, tenant)
}

/// [`compile_rule`] of the rule's block, read.
fn exabeam_rule(
    cx: &Context<'_>,
    rule: &Rule,
    block: &ExabeamConfig,
    strategy: StatusStrategy,
    tenant: Option<&Tenant>,
) -> Result<ExabeamRule, CompileError> {
    let body = body(cx, rule, block, strategy, tenant)?;
    let name = body
        .get("name")
        .and_then(Json::as_str)
        .unwrap_or_default()
        .to_owned();
    Ok(ExabeamRule {
        uuid: rule.uuid.clone(),
        name,
        body,
    })
}

/// The body `rule` deploys on `tenant` (none for a dry run), under its
/// block's status.
pub fn compile_deployment(
    cx: &Context<'_>,
    rule: &Rule,
    tenant: Option<&Tenant>,
) -> Result<ExabeamRule, CompileError> {
    let block = config_of(rule)?;
    let strategy = status_strategy(cx, &block)?;
    exabeam_rule(cx, rule, &block, strategy, tenant)
}

#[verus_spec(r =>
    ensures
        r matches Json::Object(sent) && requested(sent@, method@, path@, body),
)]
fn request(method: &str, path: &str, body: Json) -> Json {
    // Which keys differ.
    proof! {
        reveal_strlit("method");
        reveal_strlit("path");
        reveal_strlit("body");
    }
    let mut out = Object::new();
    put_text(&mut out, "method", method);
    put_text(&mut out, "path", path);
    put(&mut out, "body", body);
    Json::Object(out)
}

/// The create call: method, path and body (`create_request`).
#[verus_spec(r =>
    ensures
        r matches Json::Object(sent) && requested(sent@, "POST"@, RULES_PATH@, compiled.body),
)]
pub fn create_request(compiled: &ExabeamRule) -> Json {
    request("POST", RULES_PATH, compiled.body.copied())
}

/// The update call: `PUT` with the whole body (`update_request`).
#[verus_spec(r =>
    ensures
        r matches Json::Object(sent) && requested(
            sent@,
            "PUT"@,
            RULES_PATH@ + "/"@ + rule_id@,
            compiled.body,
        ),
)]
pub fn update_request(compiled: &ExabeamRule, rule_id: &str) -> Json {
    let mut path = RULES_PATH.to_owned();
    path.push('/');
    path.push_str(rule_id);
    proof! {
        reveal_strlit("/");
        assert(path@ =~= RULES_PATH@ + "/"@ + rule_id@);
    }
    request("PUT", &path, compiled.body.copied())
}

/// `at` as `YYYY-MM-DDThh:mm:ssZ`, in UTC.
pub fn utc(at: jiff::Timestamp) -> String {
    at.strftime("%Y-%m-%dT%H:%M:%SZ").to_string()
}

/// A `POST /search/v2/events` body: the query as `filter`, every field
/// unless named (`search_body`).
pub fn search_body(
    query: &str,
    start: jiff::Timestamp,
    end: jiff::Timestamp,
    limit: usize,
    fields: &[String],
) -> Json {
    Json::Object(search_of(query, &utc(start), &utc(end), limit, fields))
}

/// The members of a search from `from` to `to`.
#[verus_spec(r => ensures searches(r@, query@, from@, to@, limit, fields@))]
fn search_of(query: &str, from: &str, to: &str, limit: usize, fields: &[String]) -> Object {
    let mut list: Vec<Json> = Vec::new();
    // Every field is `*`.
    if fields.is_empty() {
        list.push(Json::Str("*".to_owned()));
    } else {
        let mut at = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                at <= fields@.len(),
                list@.len() == at,
                forall|i: int| 0 <= i < at ==> is_text(#[trigger] list@[i], fields@[i]@),
            decreases fields@.len() - at,
        ))]
        while at < fields.len() {
            list.push(Json::Str(fields[at].as_str().to_owned()));
            at += 1;
        }
    }
    // Which keys differ.
    proof! {
        reveal_strlit("filter");
        reveal_strlit("fields");
        reveal_strlit("startTime");
        reveal_strlit("endTime");
        reveal_strlit("limit");
    }
    let mut body = Object::new();
    put_text(&mut body, "filter", query.trim());
    put(&mut body, "fields", Json::Array(list));
    put_text(&mut body, "startTime", from);
    put_text(&mut body, "endTime", to);
    let rows = i64::try_from(limit).unwrap_or(i64::MAX);
    put_whole(&mut body, "limit", rows);
    body
}

/// The `--live` filter check: one row over the 15 minutes before `now`
/// (`live_search_request`).
// unproved(library): jiff takes the 15 minutes from `now`; the call is
// `request` over `search_body`
pub fn live_search_request(query: &str, now: jiff::Timestamp) -> Json {
    let start = now
        .checked_sub(jiff::SignedDuration::from_mins(LIVE_WINDOW_MINUTES))
        .unwrap_or(now);
    request("POST", SEARCH_PATH, search_body(query, start, now, 1, &[]))
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExExabeamConfig(ExabeamConfig);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExExabeamSequence(ExabeamSequence);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExExabeamThreshold(ExabeamThreshold);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExExabeamFunction(ExabeamFunction);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExExabeamOperator(ExabeamOperator);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExExabeamSeverity(ExabeamSeverity);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExExabeamOutcome(ExabeamOutcome);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExExabeamEvery(ExabeamEvery);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExExabeamDays(ExabeamDays);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExExabeamValue(ExabeamValue);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExExabeamValueItem(ExabeamValueItem);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExExabeamCorrelation(ExabeamCorrelation);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExExabeamSuppression(ExabeamSuppression);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExExabeamEmail(ExabeamEmail);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExExabeamRecurrence(ExabeamRecurrence);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExExabeamRule(ExabeamRule);

/// What `str::to_uppercase` makes of `text`.
pub uninterp spec fn uppered(text: Seq<char>) -> Seq<char>;

/// A value that is no text, as serde_json writes it.
pub uninterp spec fn json_written(value: Json) -> Seq<char>;

/// A number with its fraction, or without one, as it is sent ([`float_text`]).
pub uninterp spec fn float_written(number: f64) -> Seq<char>;

/// One value, as text.
pub open spec fn one_written(item: Json) -> Seq<char> {
    match item {
        Json::Str(text) => text@,
        Json::Float(number) => float_written(number),
        _ => json_written(item),
    }
}

/// Exabeam's severity of an opentide `alert_severity`.
pub open spec fn severity_of(name: Seq<char>) -> Option<Seq<char>> {
    if name == "critical"@ {
        Some("critical"@)
    } else if name == "high"@ {
        Some("high"@)
    } else if name == "medium"@ {
        Some("medium"@)
    } else if name == "low"@ {
        Some("low"@)
    } else if name == "informational"@ {
        Some("none"@)
    } else {
        None
    }
}

/// `severity` as written.
pub open spec fn severity_word(severity: ExabeamSeverity) -> Seq<char> {
    match severity {
        ExabeamSeverity::NoSeverity => "none"@,
        ExabeamSeverity::Low => "low"@,
        ExabeamSeverity::Medium => "medium"@,
        ExabeamSeverity::High => "high"@,
        ExabeamSeverity::Critical => "critical"@,
    }
}

/// `threshold.function` as written.
pub open spec fn function_word(function: ExabeamFunction) -> Seq<char> {
    match function {
        ExabeamFunction::Count => "count"@,
        ExabeamFunction::UniqueCount => "unique_count"@,
        ExabeamFunction::Value => "value"@,
        ExabeamFunction::Max => "max"@,
        ExabeamFunction::Min => "min"@,
        ExabeamFunction::Sum => "sum"@,
        ExabeamFunction::Average => "average"@,
    }
}

/// `threshold.operator` as written.
pub open spec fn operator_word(operator: ExabeamOperator) -> Seq<char> {
    match operator {
        ExabeamOperator::MoreThan => "more_than"@,
        ExabeamOperator::LessThan => "less_than"@,
        ExabeamOperator::In => "in"@,
        ExabeamOperator::NotIn => "not_in"@,
    }
}

/// Exabeam's name of a unit letter.
pub open spec fn unit_word(unit: u8) -> Seq<char> {
    if unit == b'm' {
        "minutes"@
    } else if unit == b'h' {
        "hours"@
    } else if unit == b'd' {
        "days"@
    } else {
        "weeks"@
    }
}

/// `recurrenceType` of an `every`.
pub open spec fn recurrence_word(every: ExabeamEvery) -> Seq<char> {
    match every {
        ExabeamEvery::Day => "DAILY"@,
        ExabeamEvery::Week => "WEEKLY"@,
        ExabeamEvery::Month => "MONTHLY"@,
        ExabeamEvery::Days => "CUSTOM"@,
    }
}

/// The count and the unit of `text`, when it is a duration in `units` whose
/// count the API's number holds.
pub open spec fn duration_taken(text: Seq<char>, units: Seq<u8>) -> Option<(u64, u8)> {
    match duration_of(encode_utf8(text), units) {
        Some((count, unit)) if count <= i64::MAX => Some((count, unit)),
        _ => None,
    }
}

/// The time and unit under `time_key` and `unit_key` are those of `text`.
spec fn timed(
    members: Seq<(String, Json)>,
    time_key: Seq<char>,
    unit_key: Seq<char>,
    text: Seq<char>,
    units: Seq<u8>,
) -> bool {
    duration_taken(text, units) matches Some(read) && whole_at(members, time_key) == Some(
        read.0 as int,
    ) && text_at(members, unit_key) == Some(unit_word(read.1))
}

/// One item of a list value, as text.
pub open spec fn item_written(item: ExabeamValueItem) -> Seq<char> {
    match item {
        ExabeamValueItem::Text(text) => text@,
        ExabeamValueItem::Int(number) => json_written(Json::Int(number)),
        ExabeamValueItem::Float(number) => float_written(number),
    }
}

/// `parts` joined by `,`.
pub open spec fn joined(parts: Seq<Seq<char>>) -> Seq<char>
    decreases parts.len(),
{
    if parts.len() == 0 {
        Seq::empty()
    } else if parts.len() == 1 {
        parts.last()
    } else {
        joined(parts.drop_last()) + ","@ + parts.last()
    }
}

/// A JSON value of a threshold as sent.
pub open spec fn threshold_written(value: Option<&Json>) -> Seq<char> {
    match value {
        Some(Json::Array(items)) => joined(items@.map_values(|item: Json| one_written(item))),
        Some(other) => if *other is Null {
            Seq::empty()
        } else {
            one_written(*other)
        },
        None => Seq::empty(),
    }
}

/// A threshold's `value` as sent.
pub open spec fn value_written(value: Option<ExabeamValue>) -> Seq<char> {
    match value {
        None => Seq::empty(),
        Some(ExabeamValue::Int(number)) => json_written(Json::Int(number)),
        Some(ExabeamValue::Float(number)) => float_written(number),
        Some(ExabeamValue::List(items)) => joined(
            items@.map_values(|item: ExabeamValueItem| item_written(item)),
        ),
    }
}

/// `item` is the text.
spec fn is_text(item: Json, text: Seq<char>) -> bool {
    item matches Json::Str(held) && held@ == text
}

/// `list` is the list of the texts, in order.
spec fn text_list(list: Json, texts: Seq<String>) -> bool {
    list matches Json::Array(items) && items@.len() == texts.len() && forall|i: int|
        0 <= i < texts.len() ==> is_text(#[trigger] items@[i], texts[i]@)
}

/// The texts of a list the block may set.
pub open spec fn listed_of(values: Option<&Vec<String>>) -> Seq<String> {
    match values {
        Some(values) => values@,
        None => Seq::empty(),
    }
}

/// The key holds the list of the texts.
spec fn texts_at(members: Seq<(String, Json)>, key: Seq<char>, texts: Seq<String>) -> bool {
    value_of(members, key) matches Some(list) && text_list(list, texts)
}

/// Exabeam reads the threshold's window, when the sequence sets a threshold.
pub open spec fn sequence_taken(sequence: ExabeamSequence) -> bool {
    sequence.threshold matches Some(threshold) ==> duration_taken(
        threshold.within@,
        "mhd".spec_bytes(),
    ) is Some
}

/// `condition` is the sequence's.
spec fn conditions(condition: Seq<(String, Json)>, sequence: ExabeamSequence) -> bool {
    let group_by = match sequence.group_by {
        Some(fields) => fields@,
        None => Seq::empty(),
    };
    &&& sequence_taken(sequence)
    &&& value_of(condition, "triggerOnAnyMatch"@) == Some(Json::Bool(sequence.threshold is None))
    &&& value_of(condition, "groupByOption"@) == Some(Json::Bool(group_by.len() > 0))
    &&& texts_at(condition, "groupBy"@, group_by)
    &&& match sequence.threshold {
        Some(threshold) => {
            &&& text_at(condition, "functionType"@) == Some(function_word(threshold.function))
            &&& text_at(condition, "subject"@) == Some(
                if text_set(threshold.field) is Some {
                    "field"@
                } else {
                    "event"@
                },
            )
            &&& text_at(condition, "field"@) == text_set(threshold.field)
            &&& value_of(condition, "field"@) is Some == text_set(threshold.field) is Some
            &&& text_at(condition, "operator"@) == Some(operator_word(threshold.operator))
            &&& text_at(condition, "value"@) == Some(value_written(threshold.value))
            &&& timed(condition, "time"@, "unit"@, threshold.within@, "mhd".spec_bytes())
            &&& only(
                condition,
                set![
                    "triggerOnAnyMatch"@,
                    "groupByOption"@,
                    "groupBy"@,
                    "functionType"@,
                    "subject"@,
                    "field"@,
                    "operator"@,
                    "value"@,
                    "time"@,
                    "unit"@,
                ],
            )
        },
        None => only(condition, set!["triggerOnAnyMatch"@, "groupByOption"@, "groupBy"@]),
    }
}

/// `entry` is the sequence, over `query`.
spec fn sequenced(entry: Seq<(String, Json)>, sequence: ExabeamSequence, query: Seq<char>) -> bool {
    &&& text_at(entry, "name"@) == text_set(sequence.name)
    &&& value_of(entry, "name"@) is Some == text_set(sequence.name) is Some
    &&& text_at(entry, "query"@) == Some(query)
    &&& members_at(entry, "condition"@) matches Some(condition) && conditions(condition, sequence)
    &&& only(entry, set!["name"@, "query"@, "condition"@])
}

/// `entry` is the sequence over the query compiled for it.
spec fn sent_as(
    entry: Json,
    sequence: ExabeamSequence,
    query: Result<String, CompileError>,
) -> bool {
    query matches Ok(query) && entry matches Json::Object(members) && sequenced(
        members@,
        sequence,
        query@,
    )
}

/// Every sequence has its query and a window Exabeam reads, and two or more
/// have a correlation whose window it reads.
spec fn sequences_taken(block: ExabeamConfig, facts: Facts<'_>) -> bool {
    let sequences = block.sequences@;
    &&& sequences.len() <= facts.queries@.len()
    &&& forall|i: int|
        0 <= i < sequences.len() ==> (#[trigger] facts.queries@[i]) is Ok && sequence_taken(
            sequences[i],
        )
    &&& sequences.len() >= 2 ==> (block.correlation matches Some(correlation) && duration_taken(
        correlation.within@,
        "mhd".spec_bytes(),
    ) is Some)
}

/// The window of a suppression is one Exabeam reads.
pub open spec fn suppression_taken(suppression: Option<ExabeamSuppression>) -> bool {
    suppression matches Some(suppression) ==> duration_taken(
        suppression.for_@,
        "mhdw".spec_bytes(),
    ) is Some
}

/// What a borrowed option holds.
pub open spec fn owned<T>(value: Option<&T>) -> Option<T> {
    match value {
        Some(value) => Some(*value),
        None => None,
    }
}

/// The recurrences the block lists.
pub open spec fn recurrences_of(schedule: Option<Vec<ExabeamRecurrence>>) -> Seq<
    ExabeamRecurrence,
> {
    match schedule {
        Some(schedule) => schedule@,
        None => Seq::empty(),
    }
}

/// Exabeam takes the rule.
spec fn takes(block: ExabeamConfig, facts: Facts<'_>) -> bool {
    &&& sequences_taken(block, facts)
    &&& suppression_taken(block.suppression)
}

/// The rule's Exabeam name: the block's `name`, else the rule's.
pub open spec fn name_of(block: ExabeamConfig, rule_name: Seq<char>) -> Seq<char> {
    if block.name@.len() > 0 {
        block.name@
    } else {
        rule_name
    }
}

/// `body` is the request of `block`: each value under its key, and nothing
/// else.
spec fn requests(body: Seq<(String, Json)>, block: ExabeamConfig, facts: Facts<'_>) -> bool {
    let name = name_of(block, facts.name@);
    &&& takes(block, facts)
    &&& text_at(body, "name"@) == Some(name)
    &&& text_at(body, "description"@) == Some(facts.description@)
    &&& text_at(body, "severity"@) == Some(
        match block.severity {
            Some(severity) => severity_word(severity),
            None => facts.severity@,
        },
    )
    &&& value_of(body, "enabled"@) == Some(Json::Bool(!(facts.strategy is Disablement)))
    &&& value_of(body, "testMode"@) == Some(
        Json::Bool(
            match block.test_mode {
                Some(test_mode) => test_mode,
                None => facts.test_mode,
            },
        ),
    )
    &&& members_at(body, "sequencesConfig"@) matches Some(config) && configures(
        config,
        block,
        facts,
        name,
    )
    &&& members_at(body, "suppressConfig"@) matches Some(suppress) && suppresses(
        suppress,
        block.suppression,
    )
    &&& members_at(body, "delayConfig"@) matches Some(delay) && delays(delay, block.delay)
    &&& if recurrences_of(block.schedule).len() > 0 {
        members_at(body, "scheduleConfig"@) matches Some(schedule) && schedules(
            schedule,
            recurrences_of(block.schedule),
        )
    } else {
        value_of(body, "scheduleConfig"@) is None
    }
    &&& only(
        body,
        set![
            "name"@,
            "description"@,
            "severity"@,
            "enabled"@,
            "testMode"@,
            "sequencesConfig"@,
            "suppressConfig"@,
            "delayConfig"@,
            "scheduleConfig"@,
        ],
    )
}

/// `config` is `sequencesConfig` of the block, under the rule name `name`.
spec fn configures(
    config: Seq<(String, Json)>,
    block: ExabeamConfig,
    facts: Facts<'_>,
    name: Seq<char>,
) -> bool {
    let sequences = block.sequences@;
    &&& sequences_taken(block, facts)
    &&& value_of(config, "sequences"@) matches Some(Json::Array(entries)) && entries@.len()
        == sequences.len() && forall|i: int|
        0 <= i < sequences.len() ==> sent_as(
            #[trigger] entries@[i],
            sequences[i],
            facts.queries@[i],
        )
    &&& if sequences.len() >= 2 {
        members_at(config, "commonProperties"@) matches Some(common)
            && block.correlation matches Some(correlation) && correlates(common, correlation)
    } else {
        value_of(config, "commonProperties"@) is None
    }
    &&& members_at(config, "outcomes"@) matches Some(outcomes) && outcomes_of(outcomes, block, name)
    &&& only(config, set!["sequences"@, "commonProperties"@, "outcomes"@])
}

/// `common` is what the sequences share.
spec fn correlates(common: Seq<(String, Json)>, correlation: ExabeamCorrelation) -> bool {
    &&& texts_at(
        common,
        "groupBy"@,
        match correlation.group_by {
            Some(fields) => fields@,
            None => Seq::empty(),
        },
    )
    &&& timed(common, "time"@, "unit"@, correlation.within@, "mhd".spec_bytes())
    &&& only(common, set!["groupBy"@, "time"@, "unit"@])
}

/// `outcomes` is what the block asks to happen: an alert unless it says
/// otherwise, and the email it sets.
spec fn outcomes_of(outcomes: Seq<(String, Json)>, block: ExabeamConfig, name: Seq<char>) -> bool {
    let alert = block.outcome is None || block.outcome == Some(ExabeamOutcome::Alert);
    let case = block.outcome == Some(ExabeamOutcome::Case);
    &&& value_of(outcomes, "sendAlertTriage"@) == Some(Json::Bool(alert))
    &&& value_of(outcomes, "createCase"@) == Some(Json::Bool(case))
    &&& value_of(outcomes, "sendEmail"@) == Some(Json::Bool(block.email is Some))
    &&& if alert {
        members_at(outcomes, "alertTriage"@) matches Some(triage) && text_at(triage, "name"@)
            == Some(name) && only(triage, set!["name"@])
    } else {
        value_of(outcomes, "alertTriage"@) is None
    }
    &&& if case {
        members_at(outcomes, "case"@) matches Some(described) && text_at(described, "description"@)
            == Some(name) && only(described, set!["description"@])
    } else {
        value_of(outcomes, "case"@) is None
    }
    &&& match block.email {
        Some(email) => members_at(outcomes, "email"@) matches Some(sent) && emails(
            sent,
            email,
            name,
        ),
        None => value_of(outcomes, "email"@) is None,
    }
    &&& only(
        outcomes,
        set![
            "sendAlertTriage"@,
            "createCase"@,
            "sendEmail"@,
            "alertTriage"@,
            "case"@,
            "email"@,
        ],
    )
}

/// `sent` is the email of the block.
spec fn emails(sent: Seq<(String, Json)>, email: ExabeamEmail, name: Seq<char>) -> bool {
    &&& texts_at(sent, "recipients"@, email.recipients@)
    &&& text_at(sent, "subject"@) == Some(filled_or(email.subject, name))
    &&& value_of(sent, "attachCsv"@) == Some(Json::Bool(email.attach_csv == Some(true)))
    &&& only(sent, set!["recipients"@, "subject"@, "attachCsv"@])
}

/// `config` is `suppressConfig` of the suppression.
spec fn suppresses(config: Seq<(String, Json)>, suppression: Option<ExabeamSuppression>) -> bool {
    match suppression {
        Some(suppression) => {
            let group_by = match suppression.group_by {
                Some(fields) => fields@,
                None => Seq::empty(),
            };
            &&& value_of(config, "suppressOption"@) == Some(Json::Bool(true))
            &&& timed(
                config,
                "suppressTime"@,
                "suppressUnit"@,
                suppression.for_@,
                "mhdw".spec_bytes(),
            )
            &&& if group_by.len() > 0 {
                value_of(config, "granularSuppressOption"@) == Some(Json::Bool(true)) && texts_at(
                    config,
                    "suppressGroupFields"@,
                    group_by,
                )
            } else {
                value_of(config, "granularSuppressOption"@) is None && value_of(
                    config,
                    "suppressGroupFields"@,
                ) is None
            }
            &&& only(
                config,
                set![
                    "suppressOption"@,
                    "suppressTime"@,
                    "suppressUnit"@,
                    "granularSuppressOption"@,
                    "suppressGroupFields"@,
                ],
            )
        },
        None => value_of(config, "suppressOption"@) == Some(Json::Bool(false)) && only(
            config,
            set!["suppressOption"@],
        ),
    }
}

/// The minutes of the `delay` the block sets, when it is a positive duration
/// in minutes or hours.
pub open spec fn delayed_by(delay: Option<String>) -> Option<u64> {
    match text_set(delay) {
        Some(text) => match delay_of(encode_utf8(text)) {
            Some(minutes) if minutes > 0 => Some(minutes),
            _ => None,
        },
        None => None,
    }
}

/// `config` is `delayConfig`. A `delay` that does not read is sent as none.
spec fn delays(config: Seq<(String, Json)>, delay: Option<String>) -> bool {
    match delayed_by(delay) {
        Some(minutes) => {
            &&& value_of(config, "delay"@) == Some(Json::Bool(true))
            &&& whole_at(config, "delayTimeInMinutes"@) == Some(
                if minutes <= i64::MAX {
                    minutes as int
                } else {
                    i64::MAX as int
                },
            )
            &&& only(config, set!["delay"@, "delayTimeInMinutes"@])
        },
        None => value_of(config, "delay"@) == Some(Json::Bool(false)) && only(
            config,
            set!["delay"@],
        ),
    }
}

/// `config` lists each recurrence, in order.
spec fn schedules(config: Seq<(String, Json)>, recurrences: Seq<ExabeamRecurrence>) -> bool {
    &&& value_of(config, "recurrences"@) matches Some(Json::Array(sent)) && sent@.len()
        == recurrences.len() && forall|i: int|
        0 <= i < recurrences.len() ==> recurs(#[trigger] sent@[i], recurrences[i])
    &&& only(config, set!["recurrences"@])
}

/// A day number as sent: a number, or for a week its digits in upper case.
spec fn is_day_number(item: Json, number: i64, upper_case: bool) -> bool {
    if upper_case {
        is_text(item, uppered(json_written(Json::Int(number))))
    } else {
        item == Json::Int(number)
    }
}

/// `list` is the block's days, in order.
spec fn days_listed(list: Json, days: Option<ExabeamDays>, upper_case: bool) -> bool {
    list matches Json::Array(items) && match days {
        None => items@.len() == 0,
        Some(ExabeamDays::Names(names)) => items@.len() == names@.len() && forall|i: int|
            0 <= i < names@.len() ==> is_text(
                #[trigger] items@[i],
                if upper_case {
                    uppered(names@[i]@)
                } else {
                    names@[i]@
                },
            ),
        Some(ExabeamDays::Numbers(numbers)) => items@.len() == numbers@.len() && forall|i: int|
            0 <= i < numbers@.len() ==> is_day_number(
                #[trigger] items@[i],
                numbers@[i],
                upper_case,
            ),
    }
}

/// `dayFrom` or `dayTo`.
pub open spec fn day_of(day: Option<String>) -> Seq<char> {
    match day {
        Some(day) => uppered(day@),
        None => uppered("null"@),
    }
}

/// `sent` is the recurrence, with the day keys its `every` takes.
spec fn recurs(sent: Json, recurrence: ExabeamRecurrence) -> bool {
    sent matches Json::Object(members) && {
        let members = members@;
        &&& text_at(members, "recurrenceType"@) == Some(recurrence_word(recurrence.every))
        &&& text_at(members, "startTime"@) == Some(recurrence.from_@)
        &&& text_at(members, "endTime"@) == Some(recurrence.to@)
        &&& match recurrence.every {
            ExabeamEvery::Week => {
                &&& value_of(members, "daysOfWeek"@) matches Some(list) && days_listed(
                    list,
                    recurrence.days,
                    true,
                )
                &&& only(members, set!["recurrenceType"@, "startTime"@, "endTime"@, "daysOfWeek"@])
            },
            ExabeamEvery::Month => {
                &&& value_of(members, "daysInMonth"@) matches Some(list) && days_listed(
                    list,
                    recurrence.days,
                    false,
                )
                &&& value_of(members, "lastDayOfMonth"@) == Some(
                    Json::Bool(recurrence.last_day == Some(true)),
                )
                &&& only(
                    members,
                    set![
                        "recurrenceType"@,
                        "startTime"@,
                        "endTime"@,
                        "daysInMonth"@,
                        "lastDayOfMonth"@,
                    ],
                )
            },
            ExabeamEvery::Days => {
                &&& text_at(members, "dayFrom"@) == Some(day_of(recurrence.first))
                &&& text_at(members, "dayTo"@) == Some(day_of(recurrence.last))
                &&& only(
                    members,
                    set!["recurrenceType"@, "startTime"@, "endTime"@, "dayFrom"@, "dayTo"@],
                )
            },
            ExabeamEvery::Day => only(members, set!["recurrenceType"@, "startTime"@, "endTime"@]),
        }
    }
}

/// `sent` is the call: its method, path and body, and nothing else.
pub open spec fn requested(
    sent: Seq<(String, Json)>,
    method: Seq<char>,
    path: Seq<char>,
    body: Json,
) -> bool {
    &&& text_at(sent, "method"@) == Some(method)
    &&& text_at(sent, "path"@) == Some(path)
    &&& value_of(sent, "body"@) == Some(body)
    &&& only(sent, set!["method"@, "path"@, "body"@])
}

/// `body` is a search of `query` from `from` to `to`: every field when none is
/// named.
spec fn searches(
    body: Seq<(String, Json)>,
    query: Seq<char>,
    from: Seq<char>,
    to: Seq<char>,
    limit: usize,
    fields: Seq<String>,
) -> bool {
    &&& text_at(body, "filter"@) == Some(opentide_spec::std_specs::trimmed(query))
    &&& value_of(body, "fields"@) matches Some(Json::Array(sent)) && if fields.len() == 0 {
        sent@.len() == 1 && is_text(sent@[0], "*"@)
    } else {
        sent@.len() == fields.len() && forall|i: int|
            0 <= i < fields.len() ==> is_text(#[trigger] sent@[i], fields[i]@)
    }
    &&& text_at(body, "startTime"@) == Some(from)
    &&& text_at(body, "endTime"@) == Some(to)
    &&& whole_at(body, "limit"@) == Some(
        if limit <= i64::MAX {
            limit as int
        } else {
            i64::MAX as int
        },
    )
    &&& only(body, set!["filter"@, "fields"@, "startTime"@, "endTime"@, "limit"@])
}

} // verus!
