//! YARA-L 2.0 (Google SecOps rules): the source filter of a rule, and the
//! window of its `match` section, read off the syntax tree
//! (`opentide_yaral::inspect`). The rest of the analysis (shape, time
//! functions) is not modelled: a SecOps backtest is native, so no rule is
//! classified or rebased.

use std::time::Duration;

use opentide_schema::objects::platform::google_secops::duration_seconds;
use opentide_yaral::inspect::{self, EventSource, MatchWindow};

use super::SourceFilter;

/// What the events of a source are, as a UDM search filter: the `event_type`
/// values are alternatives of one another, so are the `log_type` values, and
/// the two fields are both required.
fn condition(source: &EventSource) -> String {
    let one = |field: &str, values: &[String]| match values {
        [] => None,
        [value] => Some(format!("{field} = {value}")),
        values => Some(format!(
            "({})",
            values
                .iter()
                .map(|value| format!("{field} = {value}"))
                .collect::<Vec<_>>()
                .join(" or ")
        )),
    };
    [
        one("metadata.event_type", &source.event_types),
        one("metadata.log_type", &source.log_types),
    ]
    .into_iter()
    .flatten()
    .collect::<Vec<_>>()
    .join(" and ")
}

/// The sources of a rule: each event variable of its `events` section bound to
/// literal `metadata.event_type` or `metadata.log_type` values, as a UDM
/// search filter (`sources`: one per variable, to be counted each and summed;
/// `count_query`: the filter of the only source, or their union).
///
/// `None` when a source cannot be told: no event variable, a variable bound to
/// neither field (a name, a regular expression, a list, a negation, an `or`
/// across fields), a rule that does not parse. Two lines on one field are
/// read as alternatives, a superset of what the rule reads: never a
/// narrower source, so never a false zero.
pub(super) fn source_filter(text: &str) -> Option<SourceFilter> {
    let found = inspect::event_sources(text)?;
    if found.is_empty() || found.iter().any(EventSource::is_open) {
        return None;
    }
    let sources: Vec<String> = found.iter().map(condition).collect();
    let count_query = match sources.as_slice() {
        [only] => only.clone(),
        many => many
            .iter()
            .map(|source| format!("({source})"))
            .collect::<Vec<_>>()
            .join(" or "),
    };
    Some(SourceFilter::new(sources, count_query))
}

/// How far back from a detection's time a rule reads: its `match` window.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Lookback {
    /// The rule has no `match` section: an event is judged alone.
    None,
    /// The longest span between the events of one match.
    Window(Duration),
    /// The rule has a window that cannot be read, or the text is not a rule
    /// that parses: how far a match reaches back is not known.
    Unknown,
}

/// The lookback of the YARA-L rule `text`.
#[must_use]
pub fn lookback(text: &str) -> Lookback {
    match inspect::match_window(text) {
        Some(MatchWindow::Absent) => Lookback::None,
        Some(MatchWindow::Written(written)) => duration_seconds(&written)
            .map_or(Lookback::Unknown, |seconds| {
                Lookback::Window(Duration::from_secs(seconds))
            }),
        Some(MatchWindow::Unreadable) | None => Lookback::Unknown,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn filter_of(events: &str) -> Option<SourceFilter> {
        source_filter(&format!(
            "rule r {{\n  events:\n{events}\n  condition:\n    $e\n}}\n"
        ))
    }

    #[test]
    fn an_event_type_literal_is_the_source() {
        assert_eq!(
            filter_of(
                "    $e.metadata.event_type = \"USER_LOGIN\"\n    $e.principal.user.userid = $user"
            ),
            Some(SourceFilter::new(
                ["metadata.event_type = \"USER_LOGIN\""],
                "metadata.event_type = \"USER_LOGIN\""
            ))
        );
    }

    #[test]
    fn an_or_of_event_types_is_a_list_and_a_log_type_is_anded() {
        let source = "(metadata.event_type = \"A\" or metadata.event_type = \"B\") and metadata.log_type = \"OKTA\"";
        assert_eq!(
            filter_of(
                "    ($e.metadata.event_type = \"A\" or $e.metadata.event_type = \"B\")\n    $e.metadata.log_type = \"OKTA\""
            ),
            Some(SourceFilter::new([source], source))
        );
    }

    #[test]
    fn an_and_chain_and_nocase_are_read() {
        assert_eq!(
            filter_of("    $e.metadata.log_type = \"okta\" nocase and $e.target.ip != \"\""),
            Some(SourceFilter::new(
                ["metadata.log_type = \"okta\" nocase"],
                "metadata.log_type = \"okta\" nocase"
            ))
        );
    }

    #[test]
    fn two_event_variables_are_two_sources_to_sum_and_a_union_query() {
        assert_eq!(
            filter_of(
                "    $a.metadata.event_type = \"A\"\n    $b.metadata.log_type = \"B\"\n    $a.principal.hostname = $b.principal.hostname"
            ),
            Some(SourceFilter::new(
                ["metadata.event_type = \"A\"", "metadata.log_type = \"B\""],
                "(metadata.event_type = \"A\") or (metadata.log_type = \"B\")"
            ))
        );
    }

    #[test]
    fn two_lines_on_one_field_are_alternatives_a_superset() {
        assert_eq!(
            filter_of("    $e.metadata.event_type = \"A\"\n    $e.metadata.event_type = \"B\""),
            Some(SourceFilter::new(
                ["(metadata.event_type = \"A\" or metadata.event_type = \"B\")"],
                "(metadata.event_type = \"A\" or metadata.event_type = \"B\")"
            ))
        );
    }

    #[test]
    fn a_source_that_cannot_be_told_has_no_filter() {
        // No binding, a variable read and never bound, a name, a regular
        // expression, a not-equal, a negation, a list, an `or` across two
        // fields, a raw string, no events at all, text that is not a rule, a
        // rule with an error.
        for events in [
            "    $e.principal.user.userid = \"x\"",
            "    $e.metadata.event_type = \"A\"\n    $f.target.ip = $e.principal.ip",
            "    $e.metadata.event_type = $type",
            "    $e.metadata.event_type = /LOGIN/",
            "    $e.metadata.event_type != \"A\"",
            "    not $e.metadata.event_type = \"A\"",
            "    $e.metadata.event_type in %types",
            "    ($e.metadata.event_type = \"A\" or $e.metadata.log_type = \"B\")",
            "    $e.metadata.event_type = `A`",
            "",
        ] {
            assert_eq!(filter_of(events), None, "{events}");
        }
        assert_eq!(source_filter("not a rule"), None);
        assert_eq!(source_filter(""), None);
        assert_eq!(
            source_filter("rule r { events: $e.metadata.event_type = \"A\" condition: $e "),
            None
        );
    }

    fn lookback_of(tail: &str) -> Lookback {
        lookback(&format!(
            "rule r {{\n  events:\n    $e.metadata.event_type = \"A\"\n{tail}\n  condition:\n    $e\n}}\n"
        ))
    }

    #[test]
    fn a_rule_reaches_back_by_its_match_window() {
        assert_eq!(lookback_of(""), Lookback::None);
        assert_eq!(
            lookback_of("  match:\n    $e.principal.hostname over 5m"),
            Lookback::Window(Duration::from_mins(5))
        );
        assert_eq!(
            lookback_of("  match:\n    $e.principal.hostname over 48h"),
            Lookback::Window(Duration::from_hours(48))
        );
        assert_eq!(
            lookback_of("  match:\n    $e.principal.hostname by 2 days"),
            Lookback::Window(Duration::from_hours(48))
        );
    }

    #[test]
    fn a_window_that_cannot_be_read_is_unknown_never_none() {
        assert_eq!(
            lookback_of("  match:\n    $e.principal.hostname"),
            Lookback::Unknown
        );
        assert_eq!(lookback("not a rule"), Lookback::Unknown);
        // A zero or oversized count is not a duration.
        assert_eq!(
            lookback_of("  match:\n    $e.principal.hostname over 0m"),
            Lookback::Unknown
        );
    }
}
