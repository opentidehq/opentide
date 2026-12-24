//! Kibana KQL. `and`, `or` and `not` are read in any letter case, and
//! parentheses and `field:{ }` nest:
//! <https://www.elastic.co/docs/reference/query-languages/kql>.
//! Assumed (that page does not say): a query may span lines, and the language
//! has no comments.

use super::{Form, Language, LanguageId, Row, at_spaces, row, words};

fn rows() -> Vec<Row> {
    let q = |code, query| row(code, query, "");
    vec![
        q("kuery_parse_error", "a:(b"),
        q("kuery_lucene_syntax", "a:[1 TO 2]"),
        q("kuery_lucene_syntax", "a:{1 TO 2}"),
        q("kuery_escape", r#"a:"C:\temp""#),
        q("kuery_quoted_wildcard", "a:\"cmd*\""),
        q("kuery_question_mark", "a:cm?"),
        q("kuery_free_text", "mimikatz"),
        q("kuery_looks_like_lucene", "a:[1 TO 2] AND b:x^2"),
        q("kuery_range_type", "message > 5"),
    ]
}

const INDICES: &str = "needs the index patterns that only a rule's block names";

pub fn language() -> Language {
    Language {
        id: LanguageId::Kuery,
        also: &["ecs_"],
        rows: rows(),
        forms: vec![
            Form {
                name: "group",
                write: |q, _| Some(format!("({q}) and z:1")),
            },
            Form {
                name: "nested groups",
                write: |q, _| Some(format!("z:1 or (y:2 and ({q}))")),
            },
            Form {
                name: "negated group",
                write: |q, _| Some(format!("z:1 and not ({q})")),
            },
            Form {
                name: "nested field",
                write: |q, _| Some(format!("n:{{ {q} }}")),
            },
            Form {
                name: "upper-case operators",
                write: |q, _| {
                    Some(
                        words(q, |_, word, _| {
                            if matches!(word, "and" | "or" | "not") {
                                word.to_uppercase()
                            } else {
                                word.to_owned()
                            }
                        }) + " AND z:1",
                    )
                },
            },
            Form {
                name: "CRLF",
                write: |q, _| Some(at_spaces(q, "\r\n")),
            },
        ],
        clean: ("a:x and b:y", ""),
        unrowed: &[
            ("ecs_type_mismatch", INDICES),
            ("ecs_unknown_field", INDICES),
            ("ecs_unknown_value", INDICES),
            ("ecs_unexpected_event_type", INDICES),
            (
                "kuery_mixed_operators",
                "only a KQL( ) string of an ES|QL query draws it",
            ),
        ],
        exceptions: &[(
            "kuery_free_text",
            "nested field",
            "not there: inside `n:{ }` a value searches under `n`, not every field (assumed)",
        )],
    }
}
