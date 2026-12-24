//! Hover and completion for the Datadog search syntax: the reserved and standard attributes of
//! the catalogue, the operators and `CIDR`.

use crate::ast;
use crate::catalog::{self, Catalog, Source, Sources};
use crate::syntax::{SyntaxKind as K, SyntaxNode, SyntaxToken};
use opentide_core::{CompletionItem, CompletionKind};
use opentide_parse::ast::AstNode;
use rowan::TextSize;

const SEARCH_SYNTAX: &str = "https://docs.datadoghq.com/logs/explorer/search_syntax/";

/// The operators and `CIDR`, with what each does (RFC §6.3 to §6.5).
pub const KEYWORDS: [(&str, &str); 5] = [
    (
        "AND",
        "Both sides match. Juxtaposition is AND too (`a b`). AND binds tighter than OR, in \
         detection rules and in Logs Search.",
    ),
    ("OR", "Either side matches."),
    (
        "NOT",
        "The clause after it does not match; `-` or `!` against a clause is the same exclusion.",
    ),
    (
        "TO",
        "Separates a range's bounds: `[400 TO 499]` (inclusive), `{200 TO 299}` (exclusive). A \
         detection rule takes `*` for an open end; Logs Search refuses it.",
    ),
    (
        "CIDR",
        "`CIDR(@attribute, block, …)` matches an IP attribute inside any of the IPv4 or IPv6 CIDR \
         blocks.",
    ),
];

/// The hover of the token at byte `offset` of `source`: an attribute the catalogue lists, or an
/// operator.
#[must_use]
pub fn hover(source: &str, offset: usize) -> Option<String> {
    let (root, _) = crate::parser::parse(source);
    let at = TextSize::from(u32::try_from(offset.min(source.len())).ok()?);
    let token: SyntaxToken = root.token_at_offset(at).right_biased()?;
    let parent = token.parent()?;
    // The field's text, in place: an attribute or a tag key is its pieces.
    let name = |field: &SyntaxNode| {
        let text = field.text_range();
        source.get(usize::from(text.start())..usize::from(text.end()))
    };
    if let Some(attribute) = ast::Attribute::cast(parent.clone()) {
        let name = name(attribute.syntax())?;
        if name.starts_with("@ocsf.") {
            return crate::ocsf::hover_attribute(name);
        }
        let attribute = Catalog::cached().attribute(name.strip_prefix('@')?)?;
        return Some(catalog::markdown(attribute, false));
    }
    if let Some(text) = ocsf_value_hover(&token, source) {
        return Some(text);
    }
    if let Some(key) = ast::TagKey::cast(parent) {
        return Catalog::cached()
            .reserved(name(key.syntax())?)
            .map(|a| catalog::markdown(a, true));
    }
    match token.kind() {
        K::AND_KW | K::OR_KW | K::NOT_KW | K::TO_KW | K::CIDR_KW => {
            let word = token.text().to_ascii_uppercase();
            let (name, text) = KEYWORDS.iter().find(|(name, _)| *name == word)?;
            Some(format!(
                "**{name}**: {text}\n\n[Search syntax]({SEARCH_SYNTAX})"
            ))
        }
        _ => None,
    }
}

/// The hover of a number written as the value of an `@ocsf.*` enum attribute: its caption.
fn ocsf_value_hover(token: &SyntaxToken, source: &str) -> Option<String> {
    let clause = token.parent_ancestors().find_map(ast::FieldClause::cast)?;
    let field = clause.field()?;
    let range = field.syntax().text_range();
    let field = source.get(usize::from(range.start())..usize::from(range.end()))?;
    if !field.starts_with("@ocsf.") {
        return None;
    }
    crate::ocsf::hover_value(field, token.text())
}

/// The `@attribute` before the `:` that ends `head`, when `head` ends in `@attr:` or `@attr:<partial>`:
/// the field whose value is being typed.
fn field_before_value(head: &str) -> Option<&str> {
    let (before, tail) = head.rsplit_once(':')?;
    // The value typed so far holds no space: a phrase being typed is not completed.
    if tail.contains(char::is_whitespace) {
        return None;
    }
    let start = before
        .char_indices()
        .rev()
        .find(|&(_, c)| !path_char(c))
        .map_or(0, |(i, c)| i + c.len_utf8());
    let field = before.get(start..)?;
    field.starts_with("@ocsf.").then_some(field)
}

/// Whether `c` can be part of an attribute path as completion reads it.
fn path_char(c: char) -> bool {
    c.is_alphanumeric() || matches!(c, '@' | '.' | '_' | '-')
}

/// Whether `c` can be part of a `source:` value.
fn source_char(c: char) -> bool {
    c.is_alphanumeric() || matches!(c, '.' | '_' | '-')
}

/// The `source:` value `rest` starts with (a test's reading of one value).
#[cfg(test)]
fn source_values(rest: &str) -> Vec<&str> {
    let tokens = tokens(rest);
    values_at(&tokens, 0)
}

/// A token of the lexer: its kind, its text and where it starts.
type Tok<'a> = (K, &'a str, usize);

/// The tokens of `text` as the lexer reads them, with their text and start.
fn tokens(text: &str) -> Vec<Tok<'_>> {
    crate::lexer::lex(text)
        .iter()
        .map(|l| {
            let kind = <crate::syntax::Lang as rowan::Language>::kind_from_raw(l.kind);
            let range = std::ops::Range::<usize>::from(l.range);
            let start = range.start;
            (kind, text.get(range).unwrap_or_default(), start)
        })
        .collect()
}

/// Whether the token `k` of `text` is a `source:` key: the word `source`, then a `:`, and no
/// path character right before it (`-source:`, `@source:` are not one, as before).
fn source_key(text: &str, tokens: &[Tok<'_>], k: usize) -> bool {
    matches!(tokens.get(k), Some((K::WORD, "source", _)))
        && matches!(tokens.get(k + 1), Some((K::COLON, _, _)))
        && !text
            .get(..tokens[k].2)
            .unwrap_or_default()
            .chars()
            .next_back()
            .is_some_and(path_char)
}

/// Whether the token `k` ends a `source:` group's walk: its `)`, or the next term's key
/// (`source:(a b:c`).
fn ends_group(tokens: &[Tok<'_>], k: usize) -> bool {
    match tokens.get(k) {
        Some((K::R_PAREN | K::COLON, _, _)) => true,
        Some((K::WORD, _, _)) => matches!(tokens.get(k + 1), Some((K::COLON, _, _))),
        _ => false,
    }
}

/// The `source:` value whose tokens start at `at`: one name, a phrase or a
/// parenthesised group of them, read from the lexer's tokens (#3152), so a
/// phrase ends where the lexer ends it. A phrase's value is its source text
/// between the quotes (an unclosed one, the rest), not the decoded value:
/// the catalogue's names hold no `\` or `"`. A name that ends in a wildcard
/// (`ngi*`) is a pattern, not a source, and is left out.
fn values_at<'a>(tokens: &[Tok<'a>], at: usize) -> Vec<&'a str> {
    let wildcard = |k: usize| matches!(tokens.get(k), Some((K::STAR | K::QUESTION, _, _)));
    let one = |k: usize| -> Option<&'a str> {
        let value = match tokens.get(k)? {
            // The quotes are ASCII: char boundaries.
            (K::PHRASE_TOKEN, t, _) => t.get(1..t.len() - 1).unwrap_or_default(),
            (K::UNCLOSED_PHRASE, t, _) => t.get(1..).unwrap_or_default(),
            (K::WORD, t, _) if !wildcard(k + 1) => {
                let end = t.find(|c: char| !source_char(c)).unwrap_or(t.len());
                t.get(..end).unwrap_or_default()
            }
            _ => return None,
        };
        (!value.is_empty()).then_some(value)
    };
    if !matches!(tokens.get(at), Some((K::L_PAREN, _, _))) {
        return one(at).into_iter().collect();
    }
    let mut out = Vec::new();
    // How deep in nested parentheses the walk is: a nested group's values are the key's too, as
    // `in_source_value` reads them, and only the group's own `)` ends it.
    let mut depth = 0usize;
    for k in at + 1..tokens.len() {
        match tokens[k] {
            (K::L_PAREN, _, _) => depth += 1,
            (K::R_PAREN, _, _) if depth > 0 => depth -= 1,
            // A group's walk stops before the next key, so the walks of all the keys read each
            // token at most twice.
            _ if ends_group(tokens, k) => break,
            (K::WORD, "OR" | "AND", _) => {}
            _ => out.extend(one(k)),
        }
    }
    out
}

/// The pipelines of the catalogue that the `source:` terms of `text` name: `source:nginx`,
/// `source:"nginx"`, `source:(nginx OR apache)`. The keys are the lexer's tokens, so a
/// `source:` inside a phrase is text (#3198). A query with no `source:` does not read the
/// catalogue.
fn named_sources(text: &str) -> Vec<&'static Source> {
    if !text.contains("source:") {
        return Vec::new();
    }
    let sources = Sources::cached();
    let tokens = tokens(text);
    (0..tokens.len())
        .filter(|&k| source_key(text, &tokens, k))
        .flat_map(|k| values_at(&tokens, k + 2))
        .filter_map(|n| sources.source(n))
        .collect()
}

/// Whether the word that starts at the end of `head` is a `source:` value, read from the lexer's
/// tokens of `head` (#3198): right after the key (`source:`, or `source:"`, a phrase opened at the
/// cursor), or in the key's group that its walk has not ended, right after its `(` (or a nested
/// one) or after an `OR`/`AND` and white space (`source:(nginx OR `). A `source:` inside a phrase
/// is text, and a `)` inside a phrase does not end a group (#3152).
fn in_source_value(head: &str) -> bool {
    if !head.contains("source:") {
        return false;
    }
    let tokens = tokens(head);
    let Some(last) = tokens.len().checked_sub(1) else {
        return false;
    };
    let keyed = |colon: usize| colon >= 1 && source_key(head, &tokens, colon - 1);
    match tokens[last] {
        (K::COLON, _, _) if keyed(last) => return true,
        (K::UNCLOSED_PHRASE, "\"", _) if last >= 1 && keyed(last - 1) => return true,
        _ => {}
    }
    // How deep the walk is in the group a key opened that no token after it ends: a nested `(`
    // is the group's too, as `values_at` reads it, and only the group's own `)` ends it.
    let mut group: Option<usize> = None;
    for k in 0..tokens.len() {
        group = match (tokens[k], group) {
            ((K::L_PAREN, _, _), Some(depth)) => Some(depth + 1),
            ((K::L_PAREN, _, _), None) => (k >= 2 && keyed(k - 1)).then_some(0),
            ((K::R_PAREN, _, _), Some(depth)) if depth > 0 => Some(depth - 1),
            _ if ends_group(&tokens, k) => None,
            _ => group,
        };
    }
    if group.is_none() {
        return false;
    }
    let Some(word) = (0..=last)
        .rev()
        .find(|&k| !matches!(tokens[k], (K::WHITESPACE, _, _)))
    else {
        return false;
    };
    // Right after a `(` of the open group (its own or a nested one), or after an operator and
    // white space.
    matches!(tokens[word], (K::L_PAREN, _, _))
        || (word < last && matches!(tokens[word], (K::WORD, "OR" | "AND", _)))
}

/// The completions at byte `offset` of `source`: after `@`, the standard attributes and those
/// of the integration pipelines the query's `source:` terms name; after `source:`, the sources
/// of the pipeline catalogue; at the start of a word, the reserved attributes and the
/// operators.
#[must_use]
pub fn completions(source: &str, offset: usize) -> Vec<CompletionItem> {
    let offset = offset.min(source.len());
    let Some(before) = source.get(..offset) else {
        return Vec::new();
    };
    let start = opentide_core::word_start(before, path_char);
    // `word_start` starts on a char.
    let word = before.split_at_checked(start).map_or("", |(_, word)| word);
    let catalog = Catalog::cached();
    if before.get(..start).is_some_and(in_source_value) {
        let sources = Sources::cached();
        return sources
            .names()
            .into_iter()
            .map(|name| {
                let mut item = CompletionItem::new(name, CompletionKind::Enum);
                if let Some(source) = sources.source(name) {
                    item = item.with_detail(format!("{} pipeline", source.integration));
                }
                item
            })
            .collect();
    }
    if let Some(field) = field_before_value(before) {
        return crate::ocsf::complete_values(field);
    }
    if word.starts_with("@ocsf") {
        return crate::ocsf::complete_path(word);
    }
    if word.starts_with('@') {
        let mut items: Vec<CompletionItem> = catalog
            .attributes
            .iter()
            .map(|a| {
                CompletionItem::new(format!("@{}", a.name), CompletionKind::Property)
                    .with_detail(format!("{} ({})", a.domain, a.ty))
            })
            .collect();
        // The pipelines the query names set more; a path the standard table has stays one item.
        let mut seen = std::collections::HashSet::new();
        for source in named_sources(source) {
            items.extend(
                source
                    .attributes
                    .iter()
                    .filter(|path| catalog.attribute(path).is_none() && seen.insert(path.as_str()))
                    .map(|path| {
                        CompletionItem::new(format!("@{path}"), CompletionKind::Property)
                            .with_detail(format!("{} pipeline", source.integration))
                    }),
            );
        }
        return items;
    }
    let mut items: Vec<CompletionItem> = catalog
        .reserved
        .iter()
        .map(|a| {
            CompletionItem::new(a.name.clone(), CompletionKind::Property)
                .with_detail(format!("reserved attribute ({})", a.ty))
        })
        .collect();
    items.extend(KEYWORDS.iter().map(|(name, text)| {
        CompletionItem::new(*name, CompletionKind::Keyword).with_detail(*text)
    }));
    items
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The field starts after the character that ends the word before it, whatever its place.
    #[test]
    fn the_field_before_a_value_starts_after_the_word_before_it() {
        assert_eq!(field_before_value("x @ocsf.a:"), Some("@ocsf.a"));
        assert_eq!(field_before_value("ab (@ocsf.a:1"), Some("@ocsf.a"));
        assert_eq!(field_before_value("@ocsf.a:"), Some("@ocsf.a"));
        assert_eq!(field_before_value("x @a.b:"), None);
    }

    #[test]
    fn hover_names_a_standard_attribute() {
        let text = hover("@network.client.ip:10.0.0.1", 3).expect("hover");
        assert!(
            text.starts_with("**@network.client.ip** (string)"),
            "{text}"
        );
        assert_eq!(hover("@not.in.the.catalogue:x", 3), None);
    }

    #[test]
    fn hover_names_a_reserved_attribute_and_an_operator() {
        assert!(hover("host:web-1", 1).is_some_and(|t| t.starts_with("**host**")));
        assert!(hover("a OR b", 2).is_some_and(|t| t.starts_with("**OR**")));
        assert!(hover("CIDR(@ip, 10.0.0.0/8)", 1).is_some_and(|t| t.starts_with("**CIDR**")));
    }

    #[test]
    fn completion_after_at_lists_the_standard_attributes() {
        let items = completions("source:okta @net", 16);
        assert!(items.iter().any(|i| i.label == "@network.client.ip"));
        assert!(items.iter().all(|i| i.label.starts_with('@')));
        let items = completions("ser", 3);
        assert!(items.iter().any(|i| i.label == "service"));
        assert!(items.iter().any(|i| i.label == "AND"));
    }

    #[test]
    fn completion_after_source_lists_the_pipeline_sources() {
        let items = completions("source:ng", 9);
        let nginx = items.iter().find(|i| i.label == "nginx").expect("nginx");
        assert_eq!(nginx.detail.as_deref(), Some("nginx pipeline"));
        assert!(items.iter().all(|i| i.kind == CompletionKind::Enum));
        assert!(items.iter().any(|i| i.label == "datadog-agent"));
        // After a space and in a group too; a key that merely ends in `source` is no source.
        assert!(!completions("a source:", 9).is_empty());
        assert!(
            completions("a source:", 9)
                .iter()
                .any(|i| i.label == "nginx")
        );
        assert!(
            completions("(source:", 8)
                .iter()
                .any(|i| i.label == "nginx")
        );
        assert!(
            !completions("resource:", 9)
                .iter()
                .any(|i| i.label == "nginx")
        );
    }

    #[test]
    fn completion_after_at_adds_the_attributes_of_the_named_sources() {
        let with = |query: &str| completions(query, query.len());
        // `http.ident` is set by the nginx pipeline and is not in the standard table.
        let nginx = with("source:nginx @");
        assert!(nginx.iter().any(|i| i.label == "@network.client.ip"));
        let browser = nginx
            .iter()
            .find(|i| i.label == "@http.ident")
            .expect("a pipeline attribute");
        assert_eq!(browser.detail.as_deref(), Some("nginx pipeline"));
        assert!(
            !with("source:postmark @")
                .iter()
                .any(|i| i.label == "@http.ident")
        );
        assert!(!with("@").iter().any(|i| i.label == "@http.ident"));
        // Several sources in a group, and each label once.
        let both = with("source:(nginx OR okta) @");
        let labels: Vec<_> = both.iter().map(|i| i.label.as_str()).collect();
        let unique: std::collections::HashSet<_> = labels.iter().collect();
        assert_eq!(labels.len(), unique.len());
        assert!(labels.contains(&"@http.ident"));
    }

    /// A quoted `source:` value ends where the lexer's phrase ends it: a
    /// backslash takes the byte after it (#3152).
    #[test]
    fn a_quoted_source_value_ends_where_the_lexer_ends_the_phrase() {
        assert_eq!(source_values(r#""a\"b" x"#), vec![r#"a\"b"#]);
        assert_eq!(source_values(r#""a\\" x"#), vec![r"a\\"]);
        assert_eq!(source_values(r#""nginx""#), vec!["nginx"]);
        // A value that ends in an escaped quote keeps it: the source text,
        // not the decoded value.
        assert_eq!(source_values(r#""a\"" x"#), vec![r#"a\""#]);
        assert_eq!(source_values(r#""a\"\"" x"#), vec![r#"a\"\""#]);
        // A group reads its phrases as the lexer does.
        assert_eq!(
            source_values(r#"("a\")" OR nginx)"#),
            vec![r#"a\")"#, "nginx"]
        );
        assert_eq!(source_values(r#"("a)b" OR nginx)"#), vec!["a)b", "nginx"]);
        assert_eq!(
            source_values(r#"("my app" OR nginx)"#),
            vec!["my app", "nginx"]
        );
        // Unclosed: the rest of the text, as before.
        assert_eq!(source_values(r#""nginx"#), vec!["nginx"]);
    }

    /// A nested group's `)` lowers the depth by one, so the key's own `)` ends the walk: the
    /// value after the group is not the key's.
    #[test]
    fn a_nested_source_group_closes_before_the_next_value() {
        assert_eq!(source_values("((nginx)) apache"), vec!["nginx"]);
        assert_eq!(source_values("(a (b (c)) d) e"), vec!["a", "b", "c", "d"]);
    }

    #[test]
    fn completion_in_a_source_group_and_the_nits_of_named_sources() {
        let names = |q: &str| completions(q, q.len()).iter().any(|i| i.label == "nginx");
        assert!(names("source:(apache OR ng"));
        assert!(names("source:(ng"));
        assert!(names("source:(apache AND "));
        assert!(names("source:\"ng"));
        assert!(!names("source:(apache ng"), "no operator before it");
        assert!(!names("source:(apache) ng"), "the group is closed");
        assert!(!names("resource:(ng"));
        // Quoting is read, a wildcard is a pattern, a query with no source reads no catalogue.
        let nginx = |q: &str| named_sources(q).iter().any(|s| s.integration == "nginx");
        assert!(nginx("source:\"nginx\" @x"));
        assert!(nginx("source:(\"nginx\" OR apache) @x"));
        assert!(!nginx("source:ngin* @x"));
        assert!(!nginx("source:(ngin* OR apache) @x"));
        assert!(named_sources("service:web @x").is_empty());
        // Unclosed groups, each up to the next key: one pass, not one per key.
        let many = "source:(nginx ".repeat(50_000);
        assert_eq!(named_sources(&many).len(), 50_000);
        // A `source:` inside a phrase is text, not a key (#3198).
        assert!(!nginx("@msg:\"x source:nginx\" @x"));
        // An escaped quote before it keeps the phrase open, and so does an unclosed phrase at the
        // cursor (#3198).
        assert!(!nginx(r#"@msg:"a\" source:nginx" @"#));
        assert!(!nginx("@msg:\"x source:nginx @"));
        // Datadog has no single-quoted phrase: the lexer reads `'` as a word's text, so this
        // `source:` is a key.
        assert!(nginx("@msg:'x source:nginx' @"));
        // A key after a `:` is a key (`:` is no path character), as before.
        assert!(nginx("x:source:nginx @"));
    }

    /// Completion offers the sources only where the lexer reads a `source:` key and its value
    /// or an open group of them: never inside a phrase (#3198), and a group's `)` inside a phrase
    /// does not close it (#3152).
    #[test]
    fn completion_offers_sources_where_the_lexer_reads_a_source_key() {
        let names = |q: &str| completions(q, q.len()).iter().any(|i| i.label == "nginx");
        assert!(!names("@msg:\"x source:"));
        assert!(!names("@msg:\"x source:(nginx OR "));
        assert!(!names(r#"source:"a\" source:"#));
        assert!(names(r#"source:("a)b" OR "#));
        assert!(names("source:( "));
        assert!(names("x:source:"));
        assert!(!names("-source:"));
        assert!(!names("@source:"));
        assert!(!names("source:(a b:"), "the group stops at the next key");
        assert!(
            !names("source:(nginx OR x:y OR "),
            "a key inside the group ends it"
        );
        // A nested group is the key's too, for completion and for the named sources alike
        // (review of #3182).
        assert!(names("source:(a (b OR "));
        assert!(names("source:(a ("));
        assert!(names("source:(a (b) OR "));
        assert!(!names("source:(a (b)) OR "), "the group is closed");
        let integrations = |q: &str| -> Vec<&str> {
            named_sources(q)
                .iter()
                .map(|s| s.integration.as_str())
                .collect()
        };
        let nested = integrations("source:(nginx (apache OR datadog-agent)) @");
        assert_eq!(nested.len(), 3, "{nested:?}");
        let nested = integrations("source:(nginx (apache) OR datadog-agent) @");
        assert_eq!(
            nested.len(),
            3,
            "the inner `)` does not end the group: {nested:?}"
        );
        assert_eq!(
            integrations("source:(nginx (apache OR x:y) OR datadog-agent) @").len(),
            2,
            "the walk stops at the key `x:`"
        );
        assert!(!names("source:(\"a b "), "inside a phrase of the group");
    }

    /// A name that ends in a wildcard is a pattern, not a source: it is left out of a
    /// single value and of a group, whatever stands before it.
    #[test]
    fn a_source_name_followed_by_a_wildcard_is_left_out() {
        assert_eq!(source_values("ngi*"), Vec::<&str>::new());
        assert_eq!(source_values("ngi?"), Vec::<&str>::new());
        assert_eq!(source_values("nginx"), vec!["nginx"]);
        assert_eq!(source_values("(ngi* OR nginx)"), vec!["nginx"]);
        assert_eq!(source_values("(nginx OR ngi?)"), vec!["nginx"]);
        // A wildcard before the name does not take the name with it.
        assert_eq!(source_values("(?nginx)"), vec!["nginx"]);
        assert_eq!(source_values("(*nginx)"), vec!["nginx"]);
    }

    /// A group's walk ends at its `)`, at a lone `:` and before the next term's key.
    #[test]
    fn a_source_group_ends_at_its_paren_a_colon_or_the_next_key() {
        assert_eq!(source_values("(a) b"), vec!["a"]);
        assert_eq!(source_values("(a OR b) c"), vec!["a", "b"]);
        assert_eq!(source_values("(a : b)"), vec!["a"]);
        assert_eq!(source_values("(a b:c)"), vec!["a"]);
        assert_eq!(source_values("(a b OR c:d)"), vec!["a", "b"]);
        // A word that no colon follows is a value of the group.
        assert_eq!(source_values("(a b c)"), vec!["a", "b", "c"]);
    }

    /// A `"` that the lexer leaves open is a source value only right after the key.
    #[test]
    fn an_open_quote_is_a_source_value_only_right_after_the_key() {
        assert!(in_source_value("source:\""));
        assert!(in_source_value("a source:\""));
        assert!(!in_source_value("source:nginx \""));
        assert!(!in_source_value("source:nginx @msg:\""));
        assert!(!in_source_value("source:(a) \""));
        assert!(in_source_value("source:"));
        assert!(!in_source_value("source:nginx "));
    }

    /// After an `OR`/`AND` a value is offered once white space follows it, not right on it.
    #[test]
    fn a_source_group_offers_a_value_after_an_operator_and_white_space_only() {
        assert!(in_source_value("source:(a OR "));
        assert!(in_source_value("source:(a AND "));
        assert!(!in_source_value("source:(a OR"));
        assert!(!in_source_value("source:(a AND"));
        assert!(in_source_value("source:("));
    }
}
