//! YARA. `//` and `/* */` are comments and parentheses group a condition
//! (<https://yara.readthedocs.io/en/stable/writingrules.html>). Identifiers are
//! case-sensitive (same page), and it documents no other case for keywords, so
//! no letter-case form.

use super::{Form, Language, LanguageId, Row, at_spaces, row};

fn rows() -> Vec<Row> {
    vec![
        row("yara_empty_signature", " ", ""),
        row("yara_parse_error", "rule a { condition: ( }", ""),
        row("yara_unknown_module", "import \"bar\"", ""),
        row("yara_include", "include \"bar\"", ""),
        row("yara_module_unconfirmed", "import \"dotnet\"", "").on("bitdefender"),
        row("yara_engine_version", "import \"string\"", "").on("harfanglab"),
        row("yara_meta_missing", "rule a { condition: true }", "").on("harfanglab"),
        row(
            "harfanglab_yara_context",
            "rule a { meta: context = \"nope\" condition: true }",
            "",
        )
        .on("harfanglab"),
        row(
            "bitdefender_yara_ascii",
            "rule a { meta: m = \"é\" condition: true }",
            "",
        )
        .on("bitdefender"),
        row("yara_undefined_identifier", "rule a { condition: b }", ""),
        row(
            "yara_suspicious_expression",
            "rule a { condition: 1 == 1 }",
            "",
        ),
        row(
            "yara_rule_identifier_conflict",
            "rule int64 { condition: true }",
            "",
        ),
        row("yara_undefined_string", "rule a { condition: $a }", ""),
        row("yara_duplicate_tag", "rule a : t t { condition: true }", ""),
        row("yara_type", "rule a { condition: \"a\" + 1 > 2 }", ""),
        row(
            "yara_x_only_syntax",
            "rule a { condition: 1_0.5 > 1.0 }",
            "",
        )
        .on("harfanglab"),
        row(
            "yara_entrypoint_deprecated",
            "rule a { condition: entrypoint == 0 }",
            "",
        ),
        row(
            "yara_regexp",
            "rule a { condition: \"x\" matches /a{3,1}/ }",
            "",
        ),
        row(
            "yara_slow_pattern",
            "rule a { strings: $a = \"a\" condition: $a }",
            "",
        ),
        row(
            "yara_number_out_of_range",
            "rule a { condition: 99999999999999999999 > 0 }",
            "",
        ),
        row(
            "yara_unreferenced_string",
            "rule r { strings: $a = \"x\" condition: true }",
            "",
        ),
        row(
            "yara_module_not_imported",
            "rule a { condition: pe.is_dll() }",
            "",
        ),
        row(
            "yara_hex_string",
            "rule a { strings: $h = { 01 0 } condition: $h }",
            "",
        ),
        row(
            "yara_unknown_module_member",
            "import \"pe\" rule a { condition: pe.exports(1, 2) }",
            "",
        ),
        row(
            "yara_string_modifier",
            "rule a { strings: $a = \"ab\" base64 condition: $a }",
            "",
        ),
        row(
            "yara_duplicate_rule",
            "rule a { condition: true } rule a { condition: false }",
            "",
        ),
        row(
            "yara_duplicate_string",
            "rule a { strings: $a = \"abcd\" $a = \"efgh\" condition: $a }",
            "",
        ),
    ]
}

/// The query with its condition in parentheses, where it ends a single rule.
fn grouped(q: &str) -> Option<String> {
    let (head, rest) = q.split_once("condition: ")?;
    let condition = rest.strip_suffix(" }")?;
    (!condition.contains('}')).then(|| format!("{head}condition: (({condition})) }}"))
}

const BLOCK: &str = "reads a rule's block, not a signature on its own";

pub fn language() -> Language {
    Language {
        id: LanguageId::Yara,
        also: &["harfanglab_yara_", "bitdefender_yara_"],
        rows: rows(),
        forms: vec![
            Form {
                name: "parenthesized condition",
                write: |q, _| grouped(q),
            },
            Form {
                name: "after another rule",
                write: |q, _| {
                    (!q.trim().is_empty()).then(|| format!("rule z {{ condition: true }} {q}"))
                },
            },
            Form {
                name: "CRLF",
                write: |q, _| Some(at_spaces(q, "\r\n")),
            },
            Form {
                name: "line comments",
                write: |q, _| {
                    Some(format!(
                        "// {{\r\n{} // }}\r\n",
                        at_spaces(q, " // ) \"\r\n")
                    ))
                },
            },
            Form {
                name: "block comments",
                write: |q, _| Some(at_spaces(q, " /* } \" */ ")),
            },
        ],
        clean: ("rule demo { strings: $a = \"cmd.exe\" condition: $a }", ""),
        unrowed: &[
            (
                "bitdefender_yara_size",
                "a length of the whole text: every form keeps it",
            ),
            ("harfanglab_yara_unreadable", BLOCK),
            ("harfanglab_yara_form", BLOCK),
            ("harfanglab_yara_section_header", BLOCK),
            ("harfanglab_yara_import", BLOCK),
            ("harfanglab_yara_os", BLOCK),
            ("harfanglab_yara_score", BLOCK),
            ("harfanglab_yara_rule_name", BLOCK),
            ("yara_signature_alias", BLOCK),
        ],
        exceptions: &[],
    }
}
