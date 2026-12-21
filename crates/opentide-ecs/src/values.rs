//! The values ECS allows for a field (`event.category`, `event.type`,
//! `event.outcome`, ...) and the `event.type` values it expects with each
//! `event.category`.
//!
//! ECS does not close these lists (a custom value is legal), so a value is
//! reported only when it is a near miss of an allowed one
//! ([`allowed_value_near_miss`]); an `event.type` is hinted only when it is
//! an allowed type that ECS does not expect with the category the query
//! selects ([`unexpected_event_type_diagnostic`]).
//!
//! Verus: out of scope (rule 1): a near-miss heuristic over ECS's allowed values: no exact spec ("a good suggestion"), held by unit tests and the detection-rules sweep.

use crate::check::declared_type;
use crate::{field, version};
use opentide_core::{Diagnostic, Range, Severity, codes, suggest};

/// A value shorter than this is a near miss only by its case or its
/// separators: one edit in three letters is a different word.
const MIN_TYPO_LENGTH: usize = 4;

/// The most edits a value may be from an allowed one and still be reported.
const MAX_TYPO_EDITS: usize = 2;

/// The allowed value of the ECS field `name` that `value` is a near miss of,
/// when `value` is not itself allowed. `None` when the field has no allowed
/// values, the workspace declares the field in visibility.toml, `value` is
/// allowed, or `value` is not close to any allowed value.
///
/// A literal is allowed only when it matches exactly: Elasticsearch compares
/// keyword values case-sensitively, so `Process` is a near miss of `process`.
/// With `case_insensitive` (EQL's `:`, which ignores case), a difference of
/// case only is a match, not a near miss.
#[must_use]
pub fn allowed_value_near_miss(
    name: &str,
    value: &str,
    case_insensitive: bool,
) -> Option<&'static str> {
    if value.is_empty() || value.contains(['*', '?']) || declared_type(name).is_some() {
        return None;
    }
    let allowed = &field(name)?.allowed;
    if allowed.is_empty() {
        return None;
    }
    if allowed
        .iter()
        .any(|a| a.name == value || (case_insensitive && a.name.eq_ignore_ascii_case(value)))
    {
        return None;
    }
    let edits = if value.chars().count() < MIN_TYPO_LENGTH {
        0
    } else {
        suggest::max_edits(value.chars().count()).min(MAX_TYPO_EDITS)
    };
    suggest::closest_within(value, allowed.iter().map(|a| a.name.as_str()), edits)
}

/// `ecs_unknown_value` (warning, suggesting the allowed value) for `value`,
/// a literal compared with the ECS field `name`, when
/// [`allowed_value_near_miss`] finds the value it most likely meant. `range`
/// is computed only then.
pub fn unknown_value_diagnostic(
    name: &str,
    value: &str,
    case_insensitive: bool,
    range: impl FnOnce() -> Range,
) -> Option<Diagnostic> {
    let suggestion = allowed_value_near_miss(name, value, case_insensitive)?;
    Some(
        Diagnostic::warning(
            codes::ECS_UNKNOWN_VALUE,
            format!(
                "`{value}` is not a value ECS {} allows for `{name}`; did you mean `{suggestion}`? (the field is matched exactly, and ECS allows custom values, so this is a warning)",
                version()
            ),
            range(),
        )
        .with_suggestion(suggestion),
    )
}

/// The literals a query compares with ECS fields, and the near misses among
/// them ([`ValueChecks::check`]). A query that writes both spellings of a
/// value (`event.outcome:(success or Success)`, as rules for Azure logs, which
/// capitalise it, do) knows the difference: a difference of case alone is not
/// reported when the query also writes the allowed value, so the findings
/// ([`ValueChecks::finish`]) are those of the whole query.
#[derive(Debug, Default)]
pub struct ValueChecks {
    /// Every literal checked: field, as written.
    seen: Vec<(String, String)>,
    /// Near misses: field, as written, and the finding.
    found: Vec<(String, String, Diagnostic)>,
}

impl ValueChecks {
    /// Check `value`, a literal compared with the ECS field `name`
    /// ([`unknown_value_diagnostic`]). `true` when it is a near miss of an
    /// allowed value, so that it is not one for [`unexpected_event_type_diagnostic`].
    pub fn check(
        &mut self,
        name: &str,
        value: &str,
        case_insensitive: bool,
        range: impl FnOnce() -> Range,
    ) -> bool {
        self.seen.push((name.to_string(), value.to_string()));
        let Some(d) = unknown_value_diagnostic(name, value, case_insensitive, range) else {
            return false;
        };
        self.found.push((name.to_string(), value.to_string(), d));
        true
    }

    /// The findings, in the order they were found, without a difference of
    /// case that the query also writes the allowed spelling of.
    #[must_use]
    pub fn finish(self) -> Vec<Diagnostic> {
        let seen = self.seen;
        self.found
            .into_iter()
            .filter(|(name, value, d)| {
                let case_only = d
                    .suggestion
                    .as_deref()
                    .is_some_and(|s| s != value && s.eq_ignore_ascii_case(value));
                !(case_only
                    && seen
                        .iter()
                        .any(|(n, v)| n == name && Some(v.as_str()) == d.suggestion.as_deref()))
            })
            .map(|(_, _, d)| d)
            .collect()
    }
}

/// The `event.type` values ECS expects with the `event.category` value
/// `category`, in ECS's order. `None` when `category` is not an allowed
/// `event.category` value (compared exactly, or ignoring case when
/// `case_insensitive`), or when the workspace declares `event.category`.
#[must_use]
pub fn expected_event_types(category: &str, case_insensitive: bool) -> Option<&'static [String]> {
    if declared_type("event.category").is_some() {
        return None;
    }
    field("event.category")?
        .allowed
        .iter()
        .find(|a| a.name == category || (case_insensitive && a.name.eq_ignore_ascii_case(category)))
        .map(|a| a.expected_event_types.as_slice())
        .filter(|types| !types.is_empty())
}

/// `ecs_unexpected_event_type` (hint) for the `event.type` value `event_type`
/// at `range`, when the query selects `categories` (the `event.category`
/// values it pins with a positive equality, any of which may be the event's)
/// and `event_type` is an allowed `event.type` that ECS expects with none of
/// them. `None` when there are no categories, when any category is not an
/// allowed one (a custom category sets its own types), when `event_type` is
/// not an allowed `event.type` (that is [`unknown_value_diagnostic`]'s), or
/// when the workspace declares `event.type`.
pub fn unexpected_event_type_diagnostic<S: AsRef<str>>(
    categories: &[S],
    event_type: &str,
    case_insensitive: bool,
    range: impl FnOnce() -> Range,
) -> Option<Diagnostic> {
    if categories.is_empty() || declared_type("event.type").is_some() {
        return None;
    }
    let is_allowed_type = field("event.type")?.allowed.iter().any(|a| {
        a.name == event_type || (case_insensitive && a.name.eq_ignore_ascii_case(event_type))
    });
    if !is_allowed_type {
        return None;
    }
    let mut expected: Vec<&'static String> = Vec::new();
    for category in categories {
        let types = expected_event_types(category.as_ref(), case_insensitive)?;
        if types
            .iter()
            .any(|t| t == event_type || (case_insensitive && t.eq_ignore_ascii_case(event_type)))
        {
            return None;
        }
        for t in types {
            if !expected.contains(&t) {
                expected.push(t);
            }
        }
    }
    let names: Vec<String> = categories
        .iter()
        .map(|c| format!("`{}`", c.as_ref()))
        .collect();
    let list: Vec<&str> = expected.iter().map(|t| t.as_str()).collect();
    Some(
        Diagnostic::warning(
            codes::ECS_UNEXPECTED_EVENT_TYPE,
            format!(
                "`{event_type}` is not an `event.type` ECS {} expects with `event.category` {}; it expects {}",
                version(),
                names.join(" or "),
                list.join(", ")
            ),
            range(),
        )
        .with_severity(Severity::Hint),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use opentide_core::Position;

    fn at() -> Range {
        Range::new(Position::new(0, 0), Position::new(0, 1))
    }

    #[test]
    fn a_near_miss_names_the_allowed_value() {
        assert_eq!(
            allowed_value_near_miss("event.category", "proces", false),
            Some("process")
        );
        assert_eq!(
            allowed_value_near_miss("event.category", "netwrok", false),
            Some("network")
        );
        assert_eq!(
            allowed_value_near_miss("event.outcome", "sucess", false),
            Some("success")
        );
        assert_eq!(
            allowed_value_near_miss("event.kind", "alerts", false),
            Some("alert")
        );
        // The separator is the only difference.
        assert_eq!(
            allowed_value_near_miss("event.category", "intrusion-detection", false),
            Some("intrusion_detection")
        );
    }

    #[test]
    fn an_allowed_value_is_exact_and_case_counts() {
        for value in ["process", "network", "intrusion_detection"] {
            assert_eq!(
                allowed_value_near_miss("event.category", value, false),
                None
            );
        }
        // Elasticsearch matches a keyword exactly: only the case differs.
        assert_eq!(
            allowed_value_near_miss("event.category", "Process", false),
            Some("process")
        );
        assert_eq!(
            allowed_value_near_miss("event.outcome", "SUCCESS", false),
            Some("success")
        );
        // A comparison that ignores case matches it.
        assert_eq!(
            allowed_value_near_miss("event.category", "Process", true),
            None
        );
        assert_eq!(
            allowed_value_near_miss("event.category", "Proces", true),
            Some("process")
        );
    }

    #[test]
    fn only_a_close_value_of_a_field_with_allowed_values_is_reported() {
        // ECS allows custom values: far from every allowed value is fine.
        assert_eq!(
            allowed_value_near_miss("event.category", "dns", false),
            None
        );
        assert_eq!(
            allowed_value_near_miss("event.category", "image_load", false),
            None
        );
        // A short value is a near miss only by its case or separators.
        assert_eq!(allowed_value_near_miss("event.type", "err", false), None);
        assert_eq!(
            allowed_value_near_miss("event.type", "END", false),
            Some("end")
        );
        // Three letters of four is more than two edits away from `start`.
        assert_eq!(allowed_value_near_miss("event.type", "stop", false), None);
        // Patterns, empty values, fields without allowed values, unknown fields.
        assert_eq!(
            allowed_value_near_miss("event.category", "proc*", false),
            None
        );
        assert_eq!(
            allowed_value_near_miss("event.category", "proce?s", false),
            None
        );
        assert_eq!(allowed_value_near_miss("event.category", "", false), None);
        assert_eq!(
            allowed_value_near_miss("process.name", "cmd.exe", false),
            None
        );
        assert_eq!(
            allowed_value_near_miss("process.nmae", "proces", false),
            None
        );
        assert_eq!(
            allowed_value_near_miss("event.action", "proces", false),
            None
        );
    }

    #[test]
    fn the_edit_bound_is_two() {
        // `authentication`: two edits are a near miss, three are not.
        assert_eq!(
            allowed_value_near_miss("event.category", "authentcatin", false),
            Some("authentication")
        );
        assert_eq!(
            allowed_value_near_miss("event.category", "authntcatin", false),
            None
        );
        // Four letters: one edit (a third of the length, at least one).
        assert_eq!(
            allowed_value_near_miss("event.type", "inf0", false),
            Some("info")
        );
        assert_eq!(
            allowed_value_near_miss("event.type", "in0o", false),
            Some("info")
        );
        assert_eq!(allowed_value_near_miss("event.type", "i0fx", false), None);
    }

    #[test]
    fn a_declared_field_is_exempt() {
        let _scope = opentide_core::datasets::scope_thread(Some(
            opentide_core::datasets::DeclaredDatasets::from_visibility(
                r#"
[[logsources]]
name = "logs-custom.*"
description = "Custom."
system = "elastic"

[logsources.columns]
"event.category" = { type = "keyword" }
"event.type" = { type = "keyword" }
"#,
            )
            .unwrap(),
        ));
        let near = || allowed_value_near_miss("event.category", "proces", false);
        // Not declared for these indices: checked.
        crate::with_declared_fields(&["logs-other-*"], || {
            assert_eq!(near(), Some("process"));
            assert!(expected_event_types("process", false).is_some());
        });
        for indices in [&["logs-custom.app"][..], &["logs-custom.*"]] {
            crate::with_declared_fields(indices, || {
                assert_eq!(near(), None);
                assert_eq!(allowed_value_near_miss("event.type", "strat", false), None);
                assert!(expected_event_types("process", false).is_none());
                assert!(
                    unexpected_event_type_diagnostic(&["process"], "connection", false, at)
                        .is_none()
                );
            });
        }
    }

    #[test]
    fn both_spellings_of_a_value_are_a_known_difference() {
        let found = |literals: &[(&str, &str)]| -> Vec<String> {
            let mut checks = ValueChecks::default();
            for (name, value) in literals {
                checks.check(name, value, false, at);
            }
            checks.finish().into_iter().map(|d| d.message).collect()
        };
        // The allowed value is written too: not reported, either order.
        assert!(found(&[("event.outcome", "Success"), ("event.outcome", "success")]).is_empty());
        assert!(found(&[("event.outcome", "success"), ("event.outcome", "Success")]).is_empty());
        // Alone, or with another value or field: reported.
        assert_eq!(found(&[("event.outcome", "Success")]).len(), 1);
        assert_eq!(
            found(&[("event.outcome", "Success"), ("event.outcome", "failure")]).len(),
            1
        );
        assert_eq!(
            found(&[("event.outcome", "Success"), ("event.kind", "success")]).len(),
            1
        );
        // A typo is not a spelling of the allowed value, whatever else is written.
        assert_eq!(
            found(&[("event.outcome", "sucess"), ("event.outcome", "success")]).len(),
            1
        );
        // Another case of the value is no allowed spelling.
        assert_eq!(
            found(&[("event.outcome", "Success"), ("event.outcome", "SUCCESS")]).len(),
            2
        );
        // The checked literals are told apart: a near miss is `true`.
        let mut checks = ValueChecks::default();
        assert!(checks.check("event.outcome", "sucess", false, at));
        assert!(!checks.check("event.outcome", "success", false, at));
        assert!(!checks.check("process.name", "sucess", false, at));
    }

    #[test]
    fn the_diagnostic_is_a_warning_with_a_replacement() {
        let d = unknown_value_diagnostic("event.category", "proces", false, at).unwrap();
        assert_eq!(d.code, codes::ECS_UNKNOWN_VALUE);
        assert_eq!(d.severity, Severity::Warning);
        assert_eq!(d.suggestion.as_deref(), Some("process"));
        assert!(d.message.contains("`proces`") && d.message.contains("`process`"));
        assert_eq!(d.range, at());
        assert!(unknown_value_diagnostic("event.category", "process", false, at).is_none());
        // The range is computed only for a finding.
        assert!(
            unknown_value_diagnostic("event.category", "process", false, || unreachable!())
                .is_none()
        );
    }

    #[test]
    fn expected_event_types_follow_ecs() {
        let types = expected_event_types("process", false).unwrap();
        assert_eq!(types, ["access", "change", "end", "info", "start"]);
        assert!(expected_event_types("Process", false).is_none());
        assert_eq!(expected_event_types("Process", true).unwrap(), types);
        // Custom categories, and categories without a list.
        assert!(expected_event_types("dns", false).is_none());
    }

    #[test]
    fn an_unexpected_event_type_is_a_hint() {
        let d = unexpected_event_type_diagnostic(&["process"], "connection", false, at).unwrap();
        assert_eq!(d.code, codes::ECS_UNEXPECTED_EVENT_TYPE);
        assert_eq!(d.severity, Severity::Hint);
        assert!(d.suggestion.is_none());
        assert!(d.message.contains("`connection`") && d.message.contains("`process`"));
        assert!(
            d.message.contains("access, change, end, info, start"),
            "{}",
            d.message
        );
        // Expected, or not an event.type at all.
        for event_type in ["start", "end", "info", "access", "change"] {
            assert!(
                unexpected_event_type_diagnostic(&["process"], event_type, false, at).is_none()
            );
        }
        assert!(
            unexpected_event_type_diagnostic(&["process"], "process_started", false, at).is_none()
        );
        // `Start` is a near miss of a value (`ecs_unknown_value`), not an unexpected one.
        assert!(unexpected_event_type_diagnostic(&["process"], "Start", false, at).is_none());
        assert!(unexpected_event_type_diagnostic(&["process"], "Start", true, at).is_none());
        assert!(unexpected_event_type_diagnostic(&["network"], "Connection", true, at).is_none());
        assert!(unexpected_event_type_diagnostic(&["Process"], "connection", true, at).is_some());
    }

    #[test]
    fn several_categories_expect_the_union() {
        // `connection` is expected with network, not with process.
        assert!(
            unexpected_event_type_diagnostic(&["process", "network"], "connection", false, at)
                .is_none()
        );
        let d = unexpected_event_type_diagnostic(&["process", "file"], "connection", false, at)
            .unwrap();
        assert!(d.message.contains("`process` or `file`"), "{}", d.message);
        // A category that is not an ECS one, or none, expects nothing in particular.
        assert!(
            unexpected_event_type_diagnostic(&["process", "dns"], "connection", false, at)
                .is_none()
        );
        assert!(unexpected_event_type_diagnostic::<&str>(&[], "connection", false, at).is_none());
        // `process` has no `protocol`, `network` does.
        assert!(unexpected_event_type_diagnostic(&["network"], "protocol", false, at).is_none());
        assert!(unexpected_event_type_diagnostic(&["process"], "protocol", false, at).is_some());
    }
}
