//! YARA-L 2.0. Keywords and section names are case-insensitive and comments are
//! `//` to the end of the line or `/* */`, as opentide's spec records
//! (<https://github.com/opentidehq/specifications/blob/main/specs/languages/yara-l-1.0.md>,
//! after <https://cloud.google.com/chronicle/docs/yara-l/getting-started>).

use super::{Form, Language, LanguageId, Row, at_spaces, row, words};

fn rows() -> Vec<Row> {
    vec![
        row("yaral_parse_error", "!", ""),
        row("yaral_section_missing", "0", "")
            .on("google_secops")
            .as_rule(),
        row("yaral_unknown_udm_field", "metadata.event_tipe = \"A\"", ""),
        row("yaral_unfiltered_event", "$e.a", "")
            .on("google_secops")
            .as_rule(),
        row("yaral_unknown_function", "f(1)", ""),
        row("yaral_regex", "/a**/", ""),
        row(
            "yaral_string_escape",
            "metadata.description = \"\\x63\"",
            "",
        ),
        row("yaral_section_unavailable", "dedup:", "")
            .on("google_secops")
            .as_rule(),
        row("yaral_reference_list_deprecated", "$a in %l", ""),
        row("yaral_type", "#repo=\"*\"", ""),
        row("yaral_window_bound", "window_end", ""),
        row("yaral_undefined_variable", "  condition:\n    $d\n", ""),
        row("yaral_condition_shape", "  condition:\n    $e, $e\n", ""),
        row("yaral_match_variable", "  match:\n    $u over 10m\n", ""),
        row("yaral_enum_value", "metadata.event_type = \"A\"", ""),
        row("yaral_option", "rule r { options: k = a }", ""),
        row("yaral_match_window", "rule r { match: $a by day }", ""),
        row("yaral_function_unavailable", "math.round(10.7)", "")
            .on("google_secops")
            .as_rule(),
        row(
            "yaral_section_order",
            "  condition:\n    $e\n  condition:\n    $e\n",
            "",
        ),
        row(
            "yaral_multi_event_match",
            "    $login.principal.ip = $profile.principal.ip",
            "",
        )
        .on("google_secops")
        .as_rule(),
        row(
            "yaral_nocase_on_enum",
            "    $e.metadata.event_type = \"USER_LOGIN\" nocase",
            "",
        ),
        row(
            "yaral_meta_duplicate",
            "rule r { meta: a = 1 a = 2 events: $e condition: $e }",
            "",
        ),
        row(
            "yaral_reserved_identifier",
            "rule r { meta: and = 1 events: $e condition: $e }",
            "",
        ),
        row(
            "yaral_export_value",
            "metadata.event_type = \"USER_LOGIN\"\n$h = principal.hostname\nmatch:\n  $h\nexport:\n  %t.write_row(col: $h)\n",
            "",
        ),
        row(
            "yaral_outcome_limit",
            &format!(
                "rule r {{ events: $e.metadata.event_type = \"USER_LOGIN\" outcome: {} condition: $e }}",
                (0..21)
                    .map(|i| format!("$o{i} = {i}"))
                    .collect::<Vec<_>>()
                    .join(" ")
            ),
            "",
        ),
        row(
            "yaral_outcome_aggregation",
            "rule r { events: $e.metadata.event_type = \"USER_LOGIN\" $u = $e.target.user.userid match: $u over 10m outcome: $h = $e.principal.hostname condition: $e }",
            "",
        ),
        row(
            "yaral_deprecated_field",
            "principal.resource.type = \"x\"",
            "",
        ),
        row(
            "yaral_leading_wildcard_regex",
            "principal.hostname = /.*web/",
            "",
        ),
        row(
            "yaral_reference_list_limit",
            "metadata.event_type = \"USER_LOGIN\"\nprincipal.ip in cidr %a\nprincipal.ip in cidr %b\nprincipal.ip in cidr %c\n",
            "",
        ),
    ]
}

/// The checks of the block's sections, which the engine never reports
/// (`tide/google_secops.rs`, `BLOCK_CODES`).
const BLOCK: &str = "reads a rule's block, not a rule's text";

/// A single predicate, or the events of a rule on one line, in parentheses.
fn grouped(q: &str) -> Option<String> {
    if let Some((head, rest)) = q.split_once("events: ") {
        let (events, tail) = rest.split_once(" condition: ")?;
        return (!events.contains(':') && events.contains('='))
            .then(|| format!("{head}events: (({events})) condition: {tail}"));
    }
    (q.contains(" = ") && !q.contains([':', '\n']))
        .then(|| format!("(metadata.vendor_name = \"v\" or (({})))", q.trim_start()))
}

fn upper_keywords(q: &str) -> String {
    words(q, |before, word, _| match word {
        "rule" | "meta" | "events" | "match" | "outcome" | "condition" | "options" | "export"
        | "and" | "or" | "not" | "nocase" | "in" | "cidr" | "over" | "by"
            if !before.ends_with(['$', '.', '#', '%']) =>
        {
            word.to_ascii_uppercase()
        }
        _ => word.to_owned(),
    })
}

pub fn language() -> Language {
    Language {
        id: LanguageId::Yaral,
        also: &[],
        rows: rows(),
        forms: vec![
            // Assumed: the spec gives parentheses to a predicate of any section.
            Form {
                name: "group",
                write: |q, _| grouped(q),
            },
            Form {
                name: "upper keywords",
                write: |q, _| Some(upper_keywords(q)),
            },
            Form {
                name: "CRLF",
                write: |q, _| Some(q.replace('\n', "\r\n")),
            },
            Form {
                name: "line comments",
                write: |q, _| {
                    Some(format!(
                        "// {{\r\n{} // }}\r\n",
                        q.replace('\n', " // ) \"\r\n")
                    ))
                },
            },
            Form {
                name: "block comments",
                write: |q, _| Some(at_spaces(q, " /* ) : */ ")),
            },
        ],
        clean: (
            "rule r { meta: author = \"a\" events: $e.metadata.event_type = \"PROCESS_LAUNCH\" condition: $e }",
            "",
        ),
        unrowed: &[
            ("yaral_section_header", BLOCK),
            ("yaral_section_empty", BLOCK),
            ("yaral_section_alias", BLOCK),
            ("yaral_match_shape", BLOCK),
        ],
        exceptions: &[],
    }
}
