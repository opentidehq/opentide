//! What the SPL engine says of the `[[macros]]` entries of
//! `platforms/splunk.toml` (splunk-macros-1.0, "Definition check", #3554):
//! each definition parsed standalone, as a search fragment or, with
//! `iseval`, an eval expression, and each `validation` as an eval
//! expression, `$arg$` replaced by a neutral token first
//! (`splunk_macro_definition`). The file's shape, tenants, names, arguments,
//! duplicates and cycles are `opentide_workspace::splunk_macros::read`'s
//! issues; [`diagnostics`] composes both, for `opentide validate` and the
//! editor.

use std::ops::Range;

use opentide_core::splunk_macros::{Macro, NEUTRAL_ARGUMENT, substitute};
use opentide_core::{LineIndex, Severity, codes};

/// Which value of an entry a finding is on.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Field {
    /// `definition`.
    Definition,
    /// `validation`.
    Validation,
}

/// A finding of the SPL engine on an entry's value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DefinitionFinding {
    /// The value it is on.
    pub field: Field,
    /// The bytes of the value it names, when the text the engine read is
    /// the value as written (no argument was substituted).
    pub span: Option<Range<usize>>,
    /// What is wrong.
    pub message: String,
}

/// The prefix that makes an eval expression a search the engine reads.
const EVAL_PREFIX: &str = "| makeresults | eval opentide_macro = ";

/// The prefix that makes a search fragment a search: the arguments of a
/// `search` command.
const SEARCH_PREFIX: &str = "search ";

/// What is not asked of a macro alone: the types of its values. An argument may stand for a
/// condition, or for several values, and a `validation` is a condition, which `eval` cannot assign.
/// And every argument is read as one name here, which `dedup $a$ $b$` would then have twice.
const TYPES: [&str; 3] = [
    codes::SPL_TYPE_MISMATCH,
    codes::SPL_FUNCTION_ARGUMENTS,
    codes::SPL_COMMAND_ARGUMENTS,
];

/// The engine's errors over `value`, read after `prefix`, with `args`
/// replaced by [`NEUTRAL_ARGUMENT`].
fn check(
    field: Field,
    value: &str,
    args: &[String],
    prefix: &str,
    what: &str,
    stanza: &str,
) -> Vec<DefinitionFinding> {
    let neutral = vec![NEUTRAL_ARGUMENT.to_owned(); args.len()];
    let text = substitute(value, args, &neutral);
    let same = text == value;
    let search = format!("{prefix}{text}");
    let lines = LineIndex::new(&search);
    opentide_spl::analyze(&search)
        .diagnostics
        .into_iter()
        .filter(|d| d.severity == Severity::Error && !TYPES.contains(&d.code.as_str()))
        .map(|d| {
            let start = lines.offset(d.range.start).saturating_sub(prefix.len());
            let end = lines
                .offset(d.range.end)
                .saturating_sub(prefix.len())
                .clamp(start, text.len());
            let start = start.min(text.len());
            DefinitionFinding {
                field,
                span: same.then_some(start..end),
                message: format!(
                    "the {} of `{stanza}` does not parse as {what}: {}: {}",
                    match field {
                        Field::Definition => "definition",
                        Field::Validation => "validation",
                    },
                    d.code,
                    d.message
                ),
            }
        })
        .collect()
}

/// The engine's findings on `m`'s definition and validation, standalone.
#[must_use]
pub fn definition_findings(m: &Macro) -> Vec<DefinitionFinding> {
    let stanza = m.stanza();
    let mut out = if m.iseval {
        check(
            Field::Definition,
            &m.definition,
            &m.args,
            EVAL_PREFIX,
            "an eval expression",
            &stanza,
        )
    } else {
        check(
            Field::Definition,
            &m.definition,
            &m.args,
            SEARCH_PREFIX,
            "a search fragment",
            &stanza,
        )
    };
    if !m.validation.trim().is_empty() {
        out.extend(check(
            Field::Validation,
            &m.validation,
            &m.args,
            EVAL_PREFIX,
            "an eval expression",
            &stanza,
        ));
    }
    out
}

/// One diagnostic of `platforms/splunk.toml`, at a byte span of its text.
#[cfg(feature = "splunk-macros")]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FileDiagnostic {
    /// The code.
    pub code: &'static str,
    /// Error or warning.
    pub severity: Severity,
    /// What is wrong.
    pub message: String,
    /// Where, in bytes of the file's text.
    pub span: Range<usize>,
}

/// Where in the file the engine's finding on `value` is: the bytes it
/// names, when the engine read the value as written and its string decodes;
/// else the whole value.
#[cfg(feature = "splunk-macros")]
fn place(
    text: &str,
    value: &opentide_workspace::splunk_macros::Text,
    found: Option<&Range<usize>>,
) -> Range<usize> {
    found
        .and_then(|span| {
            let decoded =
                crate::toml_string::decode(text.get(value.span.clone())?, value.span.start)?;
            if decoded.text != value.value {
                return None;
            }
            decoded.source_span(span.start, span.end.min(decoded.text.len()))
        })
        .unwrap_or_else(|| value.span.clone())
}

/// Every diagnostic of the `[[macros]]` of `splunk.toml`'s `text`, one
/// composition for `opentide validate` and the editor: what its reader
/// finds wrong (`opentide_workspace::splunk_macros::parse`), then what the
/// SPL engine finds in each enabled entry's definition and validation
/// (`splunk_macro_definition`), against the Splunk `tenants`.
#[cfg(feature = "splunk-macros")]
#[must_use]
pub fn diagnostics(
    text: &str,
    tenants: &[opentide_core::splunk_macros::Tenant],
) -> Vec<FileDiagnostic> {
    let read = opentide_workspace::splunk_macros::parse(text, tenants);
    let mut out: Vec<FileDiagnostic> = read
        .issues
        .iter()
        .map(|issue| FileDiagnostic {
            code: issue.code,
            severity: Severity::Error,
            message: issue.message.clone(),
            span: issue.span.clone(),
        })
        .collect();
    for (index, entry) in read.entries.iter().enumerate().filter(|(_, e)| e.enabled) {
        for found in definition_findings(&entry.as_macro(index)) {
            let value = match found.field {
                Field::Definition => Some(&entry.definition),
                Field::Validation => entry.validation.as_ref(),
            };
            let Some(value) = value else { continue };
            out.push(FileDiagnostic {
                code: opentide_core::codes::SPLUNK_MACRO_DEFINITION,
                severity: Severity::Error,
                message: found.message,
                span: place(text, value, found.span.as_ref()),
            });
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use opentide_core::splunk_macros::{Origin, Sharing};

    fn mac(args: &[&str], definition: &str, iseval: bool, validation: &str) -> Macro {
        Macro {
            name: "m".into(),
            args: args.iter().map(|a| (*a).to_owned()).collect(),
            definition: definition.into(),
            iseval,
            validation: validation.into(),
            description: String::new(),
            app: None,
            sharing: Sharing::App,
            tenants: vec!["t".into()],
            origin: Origin::File(0),
        }
    }

    #[test]
    fn the_types_of_a_macro_alone_are_not_asked() {
        let of = |definition| definition_findings(&mac(&["c"], definition, true, "len($c$)"));
        assert!(of("if($c$, 1, 2)").is_empty());
        assert!(of("round($c$, 1, 2)").is_empty());
        assert_eq!(of("lenn($c$)").len(), 1);
    }

    #[test]
    fn a_definition_parses_as_a_fragment_or_an_eval_expression() {
        assert!(
            definition_findings(&mac(&[], "index=a EventCode IN (1, 2)", false, "")).is_empty()
        );
        assert!(definition_findings(&mac(&["o"], "rename $o$.* AS *", false, "")).is_empty());
        assert!(
            definition_findings(&mac(
                &[],
                "| tstats count from datamodel=Endpoint",
                false,
                ""
            ))
            .is_empty()
        );
        assert!(
            definition_findings(&mac(
                &["d"],
                "\"earliest=-\" . \"$d$\" . \"d\"",
                true,
                "isint($d$) AND $d$ > 0"
            ))
            .is_empty()
        );
        let broken = definition_findings(&mac(&[], "index=a (x", false, ""));
        assert_eq!(broken.len(), 1, "{broken:?}");
        assert_eq!(broken[0].field, Field::Definition);
        assert_eq!(broken[0].span, Some(8..9), "the `(`, in the value's bytes");
        assert!(broken[0].message.starts_with(
            "the definition of `m` does not parse as a search fragment: spl_parse_error"
        ));
        let eval = definition_findings(&mac(&["a"], "(1 + $a$", true, ""));
        assert_eq!(eval.len(), 1);
        assert_eq!(eval[0].span, None, "an argument was substituted");
        assert!(eval[0].message.contains("an eval expression"));
        let validation = definition_findings(&mac(&[], "x", false, "(1 +"));
        assert_eq!(validation.len(), 1);
        assert_eq!(validation[0].field, Field::Validation);
        assert_eq!(validation[0].span, Some(0..1));
        assert!(validation[0].message.starts_with("the validation of `m`"));
        // A trailing pipe is a warning alone: no finding.
        assert!(definition_findings(&mac(&[], "index=a |", false, "")).is_empty());
    }

    #[cfg(feature = "splunk-macros")]
    #[test]
    fn the_files_diagnostics_are_the_readers_then_the_engines_at_their_place() {
        let tenants = vec![opentide_core::splunk_macros::Tenant {
            name: "prod".into(),
            app: "search".into(),
        }];
        let text = "[[macros]]\nname = \"m\"\ndefinition = \"index=a (x\"\ntenants = [\"prod\", \"dr\"]\n\n[[macros]]\nname = \"v\"\nargs = [\"a\"]\ndefinition = \"$a$\"\nvalidation = '(len(\"$a$\")'\ntenants = [\"prod\"]\n\n[[macros]]\nname = \"off\"\ndefinition = \"(\"\ntenants = [\"prod\"]\nenabled = false\n";
        let found = diagnostics(text, &tenants);
        let at: Vec<(&str, &str)> = found
            .iter()
            .map(|f| (f.code, text.get(f.span.clone()).unwrap_or("?")))
            .collect();
        assert_eq!(
            at,
            [
                ("splunk_macro_tenant", "\"dr\""),
                ("splunk_macro_definition", "("),
                ("splunk_macro_definition", "'(len(\"$a$\")'"),
            ]
        );
        assert!(diagnostics("", &tenants).is_empty());
    }
}
