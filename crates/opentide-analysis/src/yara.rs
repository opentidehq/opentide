//! YARA editor features in document coordinates: a `.yar` file as it is,
//! and a YARA injection of a Tide object (`yara.signature`, HarfangLab's
//! decomposed fragments) through its map back to the YAML. A rename in a
//! decomposed block edits `strings` and `condition` together.

use crate::tide::{DocumentSymbol, InjectedQuery, injection_at_offset, remap_span};
use opentide_core::{ByteSpan, LanguageId};
use opentide_yara::editor;

/// Rules and strings of a `.yar` file, for the document outline: the
/// engine's `symbols`, in `text`'s document coordinates.
pub(crate) fn outline(text: &str, symbols: Vec<editor::Symbol>) -> Vec<DocumentSymbol> {
    let lines = opentide_core::LineIndex::new(text);
    symbols
        .into_iter()
        .map(|s| DocumentSymbol {
            name: s.name,
            kind: match s.kind {
                editor::SymbolKind::Rule => "rule".into(),
                editor::SymbolKind::String => "string".into(),
            },
            range: lines.range(ByteSpan::new(s.selection.0, s.selection.1)),
            detail: s.detail,
        })
        .collect()
}

/// The YARA text at `offset`: the document itself, or the injection the
/// offset is in, with that offset inside it.
enum At {
    Raw,
    Injected {
        inj: Box<InjectedQuery>,
        inner: usize,
        bom: usize,
    },
}

fn at(language: LanguageId, text: &str, offset: usize) -> Option<At> {
    match language {
        LanguageId::Yara => Some(At::Raw),
        LanguageId::TideYaml => {
            let (stripped, offset) = opentide_core::strip_bom_at(text, offset);
            let bom = text.len() - stripped.len();
            let (inj, inner) = injection_at_offset(stripped, offset)?;
            (inj.language == LanguageId::Yara).then(|| At::Injected {
                inj: Box::new(inj),
                inner,
                bom,
            })
        }
        _ => None,
    }
}

/// An inner span in document coordinates; `None` in generated text.
fn host(inj: &InjectedQuery, bom: usize, span: (usize, usize)) -> Option<ByteSpan> {
    if inj.is_synthetic(span.0) {
        return None;
    }
    let s = remap_span(inj, ByteSpan::new(span.0, span.1));
    Some(ByteSpan::new(s.start + bom, s.end + bom))
}

/// The definition of the YARA string or rule at `offset`.
pub fn definition(language: LanguageId, text: &str, offset: usize) -> Option<ByteSpan> {
    match at(language, text, offset)? {
        At::Raw => editor::definition(text, offset).map(|(s, e)| ByteSpan::new(s, e)),
        At::Injected { inj, inner, bom } => host(&inj, bom, editor::definition(&inj.inner, inner)?),
    }
}

/// Where the YARA string or rule at `offset` is written.
pub fn references(
    language: LanguageId,
    text: &str,
    offset: usize,
    with_definition: bool,
) -> Vec<ByteSpan> {
    match at(language, text, offset) {
        Some(At::Raw) => editor::references(text, offset, with_definition)
            .into_iter()
            .map(|(s, e)| ByteSpan::new(s, e))
            .collect(),
        Some(At::Injected { inj, inner, bom }) => {
            editor::references(&inj.inner, inner, with_definition)
                .into_iter()
                .filter_map(|span| host(&inj, bom, span))
                .collect()
        }
        None => Vec::new(),
    }
}

/// Why [`rename`] has no edits. The `Display` text is the message an editor
/// shows.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum RenameRefused {
    /// The offset is in no YARA text.
    #[error("nothing to rename here")]
    NothingHere,
    /// The string is in text deploy generates, which no edit reaches.
    #[error("the string is in text deploy generates")]
    Generated,
    /// The engine refuses the rename.
    #[error(transparent)]
    Refused(#[from] editor::RenameError),
}

/// The edits that rename the YARA string at `offset`. A [`RenameRefused`] says
/// why there is nothing to rename, or why it is refused.
pub fn rename(
    language: LanguageId,
    text: &str,
    offset: usize,
    new_name: &str,
) -> Result<Vec<(ByteSpan, String)>, RenameRefused> {
    match at(language, text, offset) {
        Some(At::Raw) => Ok(editor::rename(text, offset, new_name)?
            .into_iter()
            .map(|((s, e), t)| (ByteSpan::new(s, e), t))
            .collect()),
        Some(At::Injected { inj, inner, bom }) => editor::rename(&inj.inner, inner, new_name)?
            .into_iter()
            .map(|(span, t)| {
                host(&inj, bom, span)
                    .map(|s| (s, t))
                    .ok_or(RenameRefused::Generated)
            })
            .collect(),
        None => Err(RenameRefused::NothingHere),
    }
}

/// A `.yar` file formatted with `yara-x-fmt`; `None` for any other
/// document, or one that does not parse.
pub fn format(language: LanguageId, text: &str) -> Option<String> {
    (language == LanguageId::Yara)
        .then(|| opentide_yara::format(text))
        .flatten()
}

/// Fold spans of a `.yar` file (rules, sections, multi-line hex strings and
/// comments); `None` for other documents, whose host folds by indentation.
pub fn folding(language: LanguageId, text: &str) -> Option<Vec<ByteSpan>> {
    (language == LanguageId::Yara).then(|| {
        editor::folding(text)
            .into_iter()
            .map(|(s, e)| ByteSpan::new(s, e))
            .collect()
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    const RULE: &str = "name: Cmd String\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000001\n  schema: rule::1.0\nconfigurations:\n  harfanglab:\n    yara:\n      meta:\n        context:\n          - file\n        os: Windows\n      strings: |\n        $cmd = \"cmd.exe\" ascii\n      condition: |\n        $cmd and #cmd > 1\n";

    #[test]
    fn rename_spans_both_decomposed_fragments() {
        let at = RULE.find("#cmd").unwrap() + 1;
        let edits = rename(LanguageId::TideYaml, RULE, at, "shell").unwrap();
        let mut out = RULE.to_string();
        for (span, t) in edits.iter().rev() {
            out.replace_range(span.start..span.end, t);
        }
        assert!(out.contains("$shell = \"cmd.exe\""), "{out}");
        assert!(out.contains("$shell and #shell > 1"), "{out}");
    }

    #[test]
    fn definition_and_references_in_a_decomposed_block() {
        let at = RULE.rfind("$cmd").unwrap() + 1;
        let def = definition(LanguageId::TideYaml, RULE, at).unwrap();
        assert_eq!(RULE.get(def.start..def.end), Some("$cmd"));
        assert_eq!(def.start, RULE.find("$cmd").unwrap());
        assert_eq!(references(LanguageId::TideYaml, RULE, at, true).len(), 3);
    }

    #[test]
    fn rename_follows_a_string_in_a_yar_file() {
        let text = "rule a {\n  strings:\n    $cmd = \"cmd.exe\" ascii\n  condition:\n    $cmd and #cmd > 1\n}\n";
        let at = text.find("#cmd").unwrap() + 1;
        let edits = rename(LanguageId::Yara, text, at, "shell").unwrap();
        let mut out = text.to_string();
        for (span, t) in edits.iter().rev() {
            out.replace_range(span.start..span.end, t);
        }
        assert!(out.contains("$shell = \"cmd.exe\""), "{out}");
        assert!(out.contains("$shell and #shell > 1"), "{out}");
        let def = definition(LanguageId::Yara, text, text.rfind("$cmd").unwrap() + 1).unwrap();
        assert_eq!(def.start, text.find("$cmd").unwrap());
        assert_eq!(references(LanguageId::Yara, text, at, true).len(), 3);
        let nothing = rename(LanguageId::TideYaml, text, at, "shell").unwrap_err();
        assert_eq!(nothing, RenameRefused::NothingHere);
        assert_eq!(nothing.to_string(), "nothing to rename here");
        let refused = rename(LanguageId::Yara, text, at, "a b").unwrap_err();
        assert!(matches!(
            refused,
            RenameRefused::Refused(opentide_yara::editor::RenameError::NotAnIdentifier { .. })
        ));
    }

    /// Completion in a decomposed `condition` while it is typed, as in the
    /// same rule in a `.yar` file (#1685): at the end of a line, after a
    /// blank the block drops (`$cmd ` lists operators, not `$cmd` again), and
    /// on a new line of the block.
    #[test]
    fn completion_in_a_decomposed_condition_matches_a_yar_file() {
        let host = crate::MemoryWorkspace::default();
        let labels = |items: Vec<crate::CompletionItem>| -> Vec<String> {
            items.into_iter().map(|item| item.label).collect()
        };
        let head = RULE.replace("        $cmd and #cmd > 1\n", "");
        let raw_head = "rule a {\n  strings:\n    $cmd = \"cmd.exe\" ascii\n  condition:\n";
        for typed in ["$cmd and #cmd > 1 and ", "$cmd ", "$cmd", "$cmd and\n"] {
            let tide = format!("{head}        {}", typed.replace('\n', "\n        "));
            let raw = format!("{raw_head}    {}", typed.replace('\n', "\n    "));
            let got = labels(crate::completions(
                &host,
                LanguageId::TideYaml,
                &tide,
                tide.len(),
            ));
            let want = labels(crate::completions(&host, LanguageId::Yara, &raw, raw.len()));
            assert!(!want.is_empty(), "{typed:?}");
            assert_eq!(got, want, "{typed:?}");
        }
    }

    /// The end of a value deploy quotes into the rule's `meta` (`os:
    /// Windows`, a tag, the UUID) is not a line of YARA (#1702 review):
    /// completion and hover there are the Tide object's, also after a blank
    /// typed into a value of several words.
    #[test]
    fn a_meta_value_end_is_tide_not_yara() {
        let host = crate::MemoryWorkspace::default();
        let labels = |items: Vec<crate::CompletionItem>| -> Vec<String> {
            items.into_iter().map(|item| item.label).collect()
        };
        let typed = RULE.replace("os: Windows\n", "os: Windows \n");
        for (text, value) in [
            (RULE, "os: Windows"),
            (typed.as_str(), "os: Windows "),
            (RULE, "uuid: 00000000-0000-4000-8003-000000000001"),
        ] {
            let at = text.find(value).unwrap() + value.len();
            assert!(
                crate::tide::injection_typed_at(text, at).is_none(),
                "{value:?}"
            );
            assert!(
                crate::tide::injection_at_offset(text, at).is_none(),
                "{value:?}"
            );
            let workspace = crate::workspace_index(&host);
            assert_eq!(
                labels(crate::completions(&host, LanguageId::TideYaml, text, at)),
                labels(crate::tide::completions_tide(text, at, &workspace)),
                "{value:?}"
            );
            assert_eq!(
                crate::hover(&host, LanguageId::TideYaml, text, at),
                crate::tide::hover_tide(text, at, &workspace),
                "{value:?}"
            );
        }
        // The YARA lines still are.
        let at = RULE.find("#cmd > 1").unwrap() + "#cmd > 1".len();
        assert!(crate::tide::injection_typed_at(RULE, at).is_some());
    }

    #[test]
    fn raw_files_format_and_fold() {
        assert_eq!(
            format(LanguageId::Yara, "rule a{condition:true}").as_deref(),
            Some("rule a {\n  condition:\n    true\n}\n")
        );
        assert_eq!(format(LanguageId::Kql, "x"), None);
        assert!(
            folding(LanguageId::Yara, "rule a {\n  condition:\n    true\n}\n")
                .is_some_and(|f| !f.is_empty())
        );
    }
}
