//! The Lucene query string of Graylog and Carbon Black Cloud:
//! `(<query>) AND NOT ((E1) OR (E2))`, a `raw` expression one more term of the
//! negated group (graylog-1.0 and carbon-black-cloud-1.0, "Exclusions").
//!
//! Graylog compares a string field with case and has no flag, so a string is
//! an anchored regular expression with both cases of each letter. Carbon Black
//! Cloud does not document which fields are tokenised, so a string could match
//! a part of a value: of the other values only numbers and booleans are
//! written. A network is written in the one form Carbon Black documents, on
//! the netconn address fields (`netconn_ipv4:192.168.0.0/24`,
//! `netconn_ipv6:"2001:db8::/127"`).
//!
//! Verus: out of scope (rule 5): writes each value as Graylog's and Carbon Black's undocumented search syntax is read today, held by the spec's goldens

use opentide_core::Severity;
use opentide_core::stitched::Stitched;
use opentide_lucene::Dialect;
use opentide_schema::objects::platform::exclusion::{Condition, Literal, Operator};
use opentide_schema::platforms::PlatformId;

use super::{Refusal, Term};

/// The longest regular expression OpenSearch runs by default
/// (`index.max_regex_length`).
const LONGEST_REGEX: usize = 1000;

/// The Carbon Black Cloud fields that take an IPv4 network.
const CB_IPV4_FIELDS: [&str; 4] = [
    "netconn_ipv4",
    "netconn_local_ipv4",
    "netconn_remote_ipv4",
    "netconn_proxy_ipv4",
];

/// The Carbon Black Cloud fields that take an IPv6 network.
const CB_IPV6_FIELDS: [&str; 4] = [
    "netconn_ipv6",
    "netconn_local_ipv6",
    "netconn_remote_ipv6",
    "netconn_proxy_ipv6",
];

pub(super) fn assemble<'q>(base: &'q str, terms: &[Term<'_>]) -> Stitched<'q> {
    super::expression(base, "AND NOT (", terms)
}

pub(super) fn predicate(platform: PlatformId, condition: &Condition) -> Result<String, Refusal> {
    match platform {
        PlatformId::Graylog => graylog(condition),
        _ => carbon_black(condition),
    }
}

fn graylog(condition: &Condition) -> Result<String, Refusal> {
    let field = &condition.field;
    if matches!(condition.operator, Operator::Cidr(_)) {
        return Err(Refusal::operator(
            "`cidr`: the search syntax documents no network form".to_owned(),
        ));
    }
    if matches!(field.as_str(), "message" | "full_message") {
        return Err(Refusal::operator(format!(
            "`{field}`, which is analysed text"
        )));
    }
    let pattern = |value: &str, before: &str, after: &str| {
        let body = format!("{before}{}{after}", regex(value)?);
        if body.chars().count() > LONGEST_REGEX {
            return Err(Refusal::operator(
                "a value whose regular expression is longer than 1,000 characters".to_owned(),
            ));
        }
        Ok(format!("{field}:/{body}/"))
    };
    match &condition.operator {
        Operator::Is(values) => {
            let parts = values
                .iter()
                .map(|value| match value {
                    Literal::Str(text) => pattern(text, "", ""),
                    other => Ok(format!("{field}:{}", number(other))),
                })
                .collect::<Result<Vec<_>, _>>()?;
            Ok(super::any_of(&parts, " OR "))
        }
        Operator::Contains(value) => pattern(value, ".*", ".*"),
        Operator::StartsWith(value) => pattern(value, "", ".*"),
        Operator::EndsWith(value) => pattern(value, ".*", ""),
        // Refused above.
        Operator::Cidr(_) => Ok(String::new()),
    }
}

/// A number or a boolean as a term. A negative number is quoted: a bare `-`
/// starts no Lucene term.
fn number(value: &Literal) -> String {
    let text = super::scalar(value);
    if text.starts_with('-') {
        format!("\"{text}\"")
    } else {
        text
    }
}

/// `value` as a literal of a Lucene regular expression that matches it in any
/// case.
fn regex(value: &str) -> Result<String, Refusal> {
    let mut out = String::with_capacity(value.len());
    for c in value.chars() {
        let (mut lower, mut upper) = (c.to_lowercase(), c.to_uppercase());
        if lower.clone().ne(upper.clone()) {
            let (Some(lower), None, Some(upper), None) =
                (lower.next(), lower.next(), upper.next(), upper.next())
            else {
                return Err(Refusal::operator(format!(
                    "{c:?}, which has no one-letter case pair"
                )));
            };
            out.extend(['[', lower, upper, ']']);
        } else {
            if !(c.is_alphanumeric() || " _,;:=%!'`".contains(c)) {
                out.push('\\');
            }
            out.push(c);
        }
    }
    Ok(out)
}

fn carbon_black(condition: &Condition) -> Result<String, Refusal> {
    let field = &condition.field;
    let unverified = || {
        Refusal::operator(
            "a string comparison: which fields are tokenised is not documented".to_owned(),
        )
    };
    let parts = match &condition.operator {
        Operator::Cidr(ranges) => networks(field, ranges)?,
        Operator::Is(values) => values
            .iter()
            .map(|value| match value {
                Literal::Str(_) => Err(unverified()),
                other => Ok(format!("{field}:{}", number(other))),
            })
            .collect::<Result<Vec<_>, _>>()?,
        Operator::Contains(_) | Operator::StartsWith(_) | Operator::EndsWith(_) => {
            return Err(unverified());
        }
    };
    Ok(super::any_of(&parts, " OR "))
}

/// Each of `ranges` as Carbon Black writes a network on `field`.
fn networks(field: &str, ranges: &[String]) -> Result<Vec<String>, Refusal> {
    let v6 = CB_IPV6_FIELDS.contains(&field);
    if !v6 && !CB_IPV4_FIELDS.contains(&field) {
        return Err(Refusal::operator(format!(
            "`cidr` on `{field}`: a network is searched only on the netconn address fields \
             ({}, {})",
            CB_IPV4_FIELDS.join(", "),
            CB_IPV6_FIELDS.join(", ")
        )));
    }
    ranges
        .iter()
        .map(|range| match (v6, range.contains(':')) {
            (false, false) => Ok(format!("{field}:{range}")),
            (true, true) => Ok(format!("{field}:\"{range}\"")),
            (false, true) => Err(Refusal::operator(format!(
                "an IPv6 range on `{field}`, which holds IPv4 addresses"
            ))),
            (true, false) => Err(Refusal::operator(format!(
                "an IPv4 range on `{field}`, which holds IPv6 addresses"
            ))),
        })
        .collect()
}

/// Why `raw` is no filter.
pub(super) fn raw_fault(platform: PlatformId, raw: &str) -> Option<(&'static str, String)> {
    let dialect = Dialect::for_platform(platform.as_str());
    super::expression_fault(raw, "Lucene", |raw| {
        opentide_lucene::parses_dialect(raw, dialect)
    })
}

/// The errors the language check finds in `query`, by code and message.
pub(super) fn errors(query: &str, platform: PlatformId) -> Vec<(String, String)> {
    opentide_lucene::analyze_with(query, Dialect::for_platform(platform.as_str()))
        .diagnostics
        .into_iter()
        .filter(|diagnostic| diagnostic.severity == Severity::Error)
        .map(|diagnostic| (diagnostic.code, diagnostic.message))
        .collect()
}
