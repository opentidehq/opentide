//! Hover, completion and signature help for S1QL: the fields, the functions, the operators and
//! the `event.type` and `event.category` values of the catalogues, and the keywords.
//!
//! Every function reads the lexer's tokens, not the tree: the text being typed is rarely a
//! query that parses, and a scan of the tokens does not recurse.
//!
//! Verus: out of scope (rule 2): hover, completion and signature help are read by a person

use crate::catalog::Catalog;
use crate::lexer::lex;
use crate::syntax::SyntaxKind as K;
use opentide_core::{CompletionItem, ParameterInformation, SignatureHelp, SignatureInformation};

/// What the keywords that are no catalogue operator do.
pub const KEYWORDS: [(&str, &str); 6] = [
    (
        "and",
        "Both sides match. Juxtaposition is `and` too (`a = 1 b = 2`); `&&` is the same.",
    ),
    ("or", "Either side matches; `||` is the same."),
    (
        "not",
        "Negation, which binds to the field next to it, not to a comparison: write \
         `!(a contains 'x')`.",
    ),
    ("true", "The boolean true."),
    ("false", "The boolean false."),
    (
        "null",
        "No value: `field = null` is refused in a rule body, `field != null` is the same as \
         `field = *`.",
    ),
];

/// A token of the lexer: its kind, its text and where it starts.
type Tok<'a> = (K, &'a str, usize);

/// The tokens of `text` as the lexer reads them.
fn tokens(text: &str) -> Vec<Tok<'_>> {
    lex(text)
        .iter()
        .map(|l| {
            let kind = <crate::syntax::Lang as rowan::Language>::kind_from_raw(l.kind);
            let range = std::ops::Range::<usize>::from(l.range);
            let start = range.start;
            (kind, text.get(range).unwrap_or_default(), start)
        })
        .collect()
}

/// The token that holds byte `offset`, preferring the one that starts there.
fn token_at(tokens: &[Tok<'_>], offset: usize) -> Option<usize> {
    let k = tokens.partition_point(|&(_, text, start)| start + text.len() <= offset);
    tokens.get(k).map(|_| k)
}

/// The nearest token that is not trivia, before `k`.
fn previous_significant(tokens: &[Tok<'_>], k: usize) -> Option<usize> {
    (0..k).rev().find(|&i| !tokens[i].0.is_trivia())
}

/// The hover of the token at byte `offset` of `source`: a field, a function, an operator or a
/// shortcut of the catalogues, or a keyword.
#[must_use]
pub fn hover(source: &str, offset: usize) -> Option<String> {
    let tokens = tokens(source);
    let k = token_at(&tokens, offset.min(source.len()))?;
    let (kind, text, _) = tokens[k];
    let catalog = Catalog::cached();
    match kind {
        K::IDENT => {
            let call = tokens.get(k + 1).is_some_and(|&(kind, _, start)| {
                kind == K::L_PAREN && start == tokens[k].2 + text.len()
            });
            if call {
                let name = text.rsplit('.').next().unwrap_or(text);
                let function = catalog.function(name)?;
                return Some(format!(
                    "**{}**({}): {}",
                    function.name,
                    arguments(function.min_args, function.max_args),
                    function.summary
                ));
            }
            let field = catalog.field(text)?;
            Some(format!(
                "**{}** ({})\n\n{}",
                field.name, field.ty, field.summary
            ))
        }
        K::SHORTCUT => {
            let shortcut = catalog.shortcut(text.trim_start_matches('#'))?;
            Some(format!(
                "**#{}**: {}\n\nA shortcut field is refused in a rule body (`s1ql_shortcut_field`): \
                 name the fields.",
                shortcut.name, shortcut.summary
            ))
        }
        K::IN_KW | K::CONTAINS_KW | K::MATCHES_KW | K::STARTS_WITH_KW | K::ENDS_WITH_KW => {
            let name = text.split(':').next().unwrap_or(text).to_ascii_lowercase();
            let operator = catalog.operator(&name)?;
            let modifiers = if operator.modifiers.is_empty() {
                String::new()
            } else {
                let list: Vec<String> = operator
                    .modifiers
                    .iter()
                    .map(|m| format!("`:{m}`"))
                    .collect();
                format!("\n\nModifiers: {}.", list.join(", "))
            };
            Some(format!(
                "**{}**: {}{modifiers}",
                operator.name, operator.summary
            ))
        }
        K::AND_KW | K::OR_KW | K::NOT_KW | K::TRUE_KW | K::FALSE_KW | K::NULL_KW => {
            let word = text.to_ascii_lowercase();
            let (name, doc) = KEYWORDS.iter().find(|(name, _)| *name == word)?;
            Some(format!("**{name}**: {doc}"))
        }
        K::STRING => {
            let value = value_hover(&tokens, k)?;
            Some(value)
        }
        _ => None,
    }
}

/// The hover of a string that is a value of `event.type` or `event.category`.
fn value_hover(tokens: &[Tok<'_>], k: usize) -> Option<String> {
    let field = compared_field(tokens, k)?;
    let text = tokens[k].1;
    let inner = text.get(1..text.len().checked_sub(1)?)?;
    let catalog = Catalog::cached();
    catalog
        .values_of(field)
        .find(|v| v.value == inner)
        .map(|v| format!("**{}** (`{field}`): {}", v.value, v.summary))
}

/// The `event.type` or `event.category` that the string at token `k` is compared to: the tokens
/// before it, over strings, commas, an opening parenthesis and white space, are an operator that
/// takes values and then the field.
fn compared_field(tokens: &[Tok<'_>], k: usize) -> Option<&'static str> {
    let mut i = previous_significant(tokens, k)?;
    while matches!(tokens[i].0, K::STRING | K::COMMA | K::L_PAREN) {
        i = previous_significant(tokens, i)?;
    }
    if !matches!(
        tokens[i].0,
        K::EQ | K::EQ_EQ | K::BANG_EQ | K::IN_KW | K::EQ_ANYCASE
    ) {
        return None;
    }
    let field = previous_significant(tokens, i)?;
    match (tokens[field].0, tokens[field].1) {
        (K::IDENT, "event.type") => Some("event.type"),
        (K::IDENT, "event.category") => Some("event.category"),
        _ => None,
    }
}

/// A function's arguments, as a signature shows them.
fn arguments(min: i32, max: i32) -> String {
    parameters(min, max).join(", ")
}

/// The parameter labels of a function with `min` to `max` arguments (`-1` is variadic).
fn parameters(min: i32, max: i32) -> Vec<String> {
    let min = usize::try_from(min).unwrap_or(0);
    let shown = usize::try_from(max).unwrap_or(min.max(1));
    let mut out: Vec<String> = (1..=shown).map(|i| format!("arg{i}")).collect();
    if max < 0 {
        out.push("…".to_owned());
    }
    out
}

/// The token of the string the cursor at `offset` is inside, if it is: a closed string it is in
/// before its closing quote, or the quote of one that never closes (the lexer reads its quote as
/// an error token and what is typed after it as other tokens).
fn string_at(source: &str, toks: &[Tok<'_>], offset: usize) -> Option<usize> {
    let k = token_at(toks, offset.saturating_sub(1))?;
    let (kind, text, start) = toks[k];
    if kind == K::STRING && start < offset && offset < start + text.len() {
        return Some(k);
    }
    // The line's start, found once: a token starts on the cursor's line if it starts after it.
    let line = source.get(..offset)?.rfind('\n').map_or(0, |at| at + 1);
    (0..=k)
        .rev()
        .take_while(|&i| toks[i].2 >= line)
        .find(|&i| toks[i].0 == K::ERROR_TOKEN && matches!(toks[i].1, "'" | "\""))
}

/// The completions at byte `offset` of `source`: inside the string of a comparison with
/// `event.type` or `event.category`, the documented values; elsewhere, at the start of a word,
/// the fields, the functions, the operators and the keywords.
#[must_use]
pub fn completions(source: &str, offset: usize) -> Vec<CompletionItem> {
    let offset = offset.min(source.len());
    if !source.is_char_boundary(offset) {
        return Vec::new();
    }
    let catalog = Catalog::cached();
    let toks = tokens(source);
    // Inside a string: its values, or nothing (a string is text).
    if let Some(k) = string_at(source, &toks, offset) {
        return compared_field(&toks, k)
            .map(|field| {
                catalog
                    .values_of(field)
                    .map(|v| {
                        CompletionItem::new(v.value.clone(), "enum").with_detail(v.summary.clone())
                    })
                    .collect()
            })
            .unwrap_or_default();
    }
    // Inside a comment: nothing.
    if token_at(&toks, offset.saturating_sub(1))
        .is_some_and(|k| toks[k].0 == K::COMMENT && toks[k].2 < offset)
    {
        return Vec::new();
    }
    let mut items: Vec<CompletionItem> = catalog
        .fields
        .iter()
        .map(|f| CompletionItem::new(f.name.clone(), "property").with_detail(f.ty.clone()))
        .collect();
    items.extend(catalog.functions.iter().map(|f| {
        CompletionItem::new(f.name.clone(), "function").with_detail(format!(
            "{}({})",
            f.name,
            arguments(f.min_args, f.max_args)
        ))
    }));
    items
        .extend(["any", "all"].map(|name| {
            CompletionItem::new(name, "function").with_detail("any(field, …) = value")
        }));
    items.extend(catalog.operators.iter().map(|o| {
        let mut item =
            CompletionItem::new(o.name.clone(), "keyword").with_detail(o.summary.clone());
        if !o.modifiers.is_empty() {
            let list: Vec<String> = o.modifiers.iter().map(|m| format!(":{m}")).collect();
            item = item.with_label_detail(list.join(" "));
        }
        item
    }));
    items.extend(
        KEYWORDS
            .iter()
            .map(|(name, text)| CompletionItem::new(*name, "keyword").with_detail(*text)),
    );
    items
}

/// The signature help at byte `offset` of `source`: the function whose argument list the cursor
/// is in, with the argument it is at.
#[must_use]
pub fn signature_help(source: &str, offset: usize) -> Option<SignatureHelp> {
    let offset = offset.min(source.len());
    let toks = tokens(source);
    // Open parentheses: the call they open, if any, and the commas since.
    let mut open: Vec<(Option<&str>, u32)> = Vec::new();
    for (i, &(kind, _, start)) in toks.iter().enumerate() {
        if start >= offset {
            break;
        }
        match kind {
            K::L_PAREN => {
                let name = i.checked_sub(1).and_then(|p| {
                    let (k, name, at) = toks[p];
                    (k == K::IDENT && at + name.len() == start).then_some(name)
                });
                open.push((name, 0));
            }
            K::R_PAREN => {
                open.pop();
            }
            K::COMMA => {
                if let Some(top) = open.last_mut() {
                    top.1 += 1;
                }
            }
            _ => {}
        }
    }
    let (name, commas) = open.iter().rev().find_map(|&(n, c)| n.map(|n| (n, c)))?;
    let name = name.rsplit('.').next().unwrap_or(name);
    let function = Catalog::cached().function(name)?;
    let params = parameters(function.min_args, function.max_args);
    let label = format!("{}({})", function.name, params.join(", "));
    let last = u32::try_from(params.len().saturating_sub(1)).unwrap_or(0);
    Some(SignatureHelp {
        signatures: vec![SignatureInformation {
            label,
            documentation: Some(function.summary.clone()),
            parameters: params
                .into_iter()
                .map(|label| ParameterInformation {
                    label,
                    documentation: None,
                })
                .collect(),
        }],
        active_signature: 0,
        active_parameter: commas.min(last),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hover_names_a_field_a_function_an_operator_and_a_shortcut() {
        let text = hover("src.process.name = 'x'", 3).expect("hover");
        assert!(text.starts_with("**src.process.name** (string)"), "{text}");
        assert!(hover("a.b.c.unknown = 1", 2).is_none());
        let text = hover("lower(a) = 'x'", 2).expect("hover");
        assert!(text.starts_with("**lower**(arg1)"), "{text}");
        let text = hover("a contains:matchcase 'x'", 5).expect("hover");
        assert!(text.starts_with("**contains**:"), "{text}");
        assert!(
            text.contains("`:matchcase`") && text.contains("`:anycase`"),
            "{text}"
        );
        let text = hover("#hash = 'x'", 1).expect("hover");
        assert!(
            text.starts_with("**#hash**:") && text.contains("s1ql_shortcut_field"),
            "{text}"
        );
        assert!(hover("#nothing = 'x'", 1).is_none());
    }

    #[test]
    fn hover_reads_a_method_by_its_last_segment() {
        let text = hover("a.substr(1) = 'x'", 3).expect("hover");
        assert!(text.starts_with("**substr**"), "{text}");
        // A name followed by a space is a field, not a call.
        assert!(hover("lower (a) = 'x'", 2).is_none());
    }

    #[test]
    fn hover_names_the_keywords_and_the_values() {
        assert!(hover("a = 1 AND b = 2", 6).is_some_and(|t| t.starts_with("**and**")));
        assert!(hover("a = 1 or b = 2", 6).is_some_and(|t| t.starts_with("**or**")));
        assert!(hover("NOT (a = 1)", 1).is_some_and(|t| t.starts_with("**not**")));
        assert!(hover("a = null", 6).is_some_and(|t| t.starts_with("**null**")));
        let text = hover("event.type = 'Process Creation'", 16).expect("hover");
        assert!(
            text.starts_with("**Process Creation** (`event.type`)"),
            "{text}"
        );
        assert!(hover("event.type in ('x', 'Process Creation')", 25).is_some());
        assert!(hover("other = 'Process Creation'", 12).is_none());
        assert!(hover("event.type = 'Nothing'", 15).is_none());
        assert!(hover("a = 1", 99).is_none());
        assert!(hover("", 0).is_none());
    }

    #[test]
    fn completion_lists_fields_functions_operators_and_keywords() {
        let items = completions("src.pro", 7);
        let has =
            |label: &str, kind: &str| items.iter().any(|i| i.label == label && i.kind == kind);
        assert!(has("src.process.name", "property"));
        assert!(has("lower", "function"));
        assert!(has("any", "function"));
        assert!(has("contains", "keyword"));
        assert!(has("and", "keyword"));
        let contains = items
            .iter()
            .find(|i| i.label == "contains")
            .expect("contains");
        assert_eq!(
            contains.label_detail.as_deref(),
            Some(":matchcase :anycase")
        );
        let and = items.iter().find(|i| i.label == "and").expect("and");
        assert!(and.label_detail.is_none());
    }

    #[test]
    fn completion_inside_a_comment_is_empty() {
        assert!(completions("a = 1 // src.pro", 16).is_empty());
        assert!(!completions("a = 1 // c\nsrc.pro", 18).is_empty());
    }

    #[test]
    fn completion_in_the_string_of_an_enum_field_lists_its_values() {
        let items = completions("event.type = 'Pro", 17);
        assert!(
            items
                .iter()
                .any(|i| i.label == "Process Creation" && i.kind == "enum")
        );
        assert!(items.iter().all(|i| i.kind == "enum"));
        let items = completions("event.category in ('file', 'pr", 30);
        assert!(items.iter().any(|i| i.label == "process"));
        assert!(items.iter().all(|i| i.kind == "enum"));
        // Another field's string is text; a closed string is not being typed in.
        assert!(completions("a = 'x", 6).is_empty());
        assert!(
            !completions("event.type = 'Process Creation' ", 32)
                .iter()
                .all(|i| i.kind == "enum")
        );
        // The values of `event.category` are not those of `event.type`.
        let types = completions("event.type = '", 14);
        let categories = completions("event.category = '", 18);
        assert!(types.iter().any(|i| i.label == "Process Creation"));
        assert!(!categories.iter().any(|i| i.label == "Process Creation"));
    }

    #[test]
    fn completion_inside_a_closed_string_lists_its_values() {
        // The cursor after `'Pro` of a closed string: its field's values.
        let items = completions("event.type = 'Process Creation'", 17);
        assert!(
            items
                .iter()
                .any(|i| i.label == "Process Creation" && i.kind == "enum")
        );
        // A character the lexer refuses is no open quote: no values.
        let items = completions("event.type = @ ", 15);
        assert!(!items.iter().any(|i| i.kind == "enum"));
        // Inside a word that is not a string, and right after a closed string: no values.
        let items = completions("event.type = abc", 15);
        assert!(!items.iter().any(|i| i.kind == "enum"));
        let items = completions("event.type = 'Process Creation'", 31);
        assert!(!items.iter().any(|i| i.kind == "enum"));
        // At the very start of a string, before its quote: not inside it.
        let items = completions("'Process Creation' = event.type", 0);
        assert!(
            items
                .iter()
                .any(|i| i.label == "src.process.name" && i.kind == "property")
        );
        assert!(!items.iter().any(|i| i.kind == "enum"));
        // A quote left open at the end of the line before is not this line's.
        let source = "a = '\nevent.type = ";
        assert!(
            completions(source, source.len())
                .iter()
                .any(|i| i.label == "src.process.name" && i.kind == "property")
        );
    }

    #[test]
    fn signature_help_names_the_call_and_the_argument() {
        let help = signature_help("net_ipsubnet(a, ", 16).expect("help");
        assert_eq!(help.active_parameter, 1);
        let signature = &help.signatures[0];
        assert!(
            signature.label.starts_with("net_ipsubnet(arg1, arg2"),
            "{}",
            signature.label
        );
        assert_eq!(signature.parameters[0].label, "arg1");
        assert_eq!(
            signature_help("lower(", 6).expect("help").active_parameter,
            0
        );
        // The cursor past the last parameter stays on it.
        assert_eq!(
            signature_help("lower(a, b, c, ", 15)
                .expect("help")
                .active_parameter,
            0
        );
    }

    #[test]
    fn signature_help_skips_groups_and_closed_calls() {
        assert_eq!(
            signature_help("net_ipsubnet((a), ", 18)
                .expect("help")
                .active_parameter,
            1
        );
        assert_eq!(
            signature_help("net_ipsubnet(lower(a), ", 23)
                .expect("help")
                .active_parameter,
            1
        );
        let inner = signature_help("net_ipsubnet(lower(", 19).expect("help");
        assert!(inner.signatures[0].label.starts_with("lower("));
        assert!(signature_help("lower(a) = ", 11).is_none());
        assert!(signature_help("(a, ", 4).is_none());
        assert!(signature_help("unknown(", 8).is_none());
        assert!(signature_help("a = 1", 3).is_none());
    }

    #[test]
    fn variadic_functions_show_an_ellipsis() {
        assert_eq!(parameters(1, -1), ["arg1", "…"]);
        assert_eq!(parameters(2, 2), ["arg1", "arg2"]);
        assert_eq!(parameters(0, 0), Vec::<String>::new());
        assert_eq!(arguments(1, 1), "arg1");
    }
}
