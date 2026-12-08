//! Hover and completion for the Datadog search syntax: the reserved and standard attributes of
//! the catalogue, the operators and `CIDR`.

use crate::ast;
use crate::catalog::{self, Catalog, Source, Sources};
use crate::syntax::{SyntaxKind as K, SyntaxNode, SyntaxToken};
use opentide_core::CompletionItem;
use opentide_parse::ast::AstNode;
use rowan::TextSize;

const SEARCH_SYNTAX: &str = "https://docs.datadoghq.com/logs/explorer/search_syntax/";

/// The operators and `CIDR`, with what each does (RFC §6.3 to §6.5).
pub const KEYWORDS: [(&str, &str); 5] = [
    (
        "AND",
        "Both sides match. Juxtaposition is AND too (`a b`). AND binds tighter than OR, as VRL \
         reads it (unverified on Cloud SIEM).",
    ),
    ("OR", "Either side matches."),
    (
        "NOT",
        "The clause after it does not match; `-` before a clause is the same exclusion.",
    ),
    (
        "TO",
        "Separates a range's bounds: `[400 TO 499]` (inclusive), `{200 TO 299}` (exclusive).",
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
        let text = crate::check::trimmed(field);
        source.get(usize::from(text.start())..usize::from(text.end()))
    };
    if let Some(attribute) = ast::Attribute::cast(parent.clone()) {
        let name = name(attribute.syntax())?;
        let attribute = Catalog::cached().attribute(name.strip_prefix('@')?)?;
        return Some(catalog::markdown(attribute, false));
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

/// The tokens of `text` as the lexer reads them, with their text.
fn tokens(text: &str) -> Vec<(K, &str)> {
    crate::lexer::lex(text)
        .iter()
        .map(|l| {
            let kind = <crate::syntax::Lang as rowan::Language>::kind_from_raw(l.kind);
            let range = std::ops::Range::<usize>::from(l.range);
            (kind, text.get(range).unwrap_or_default())
        })
        .collect()
}

/// The `source:` value whose tokens start at `at`: one name, a phrase or a
/// parenthesised group of them, read from the lexer's tokens (#3152), so a
/// phrase ends where the lexer ends it. A phrase's value is its source text
/// between the quotes (an unclosed one, the rest), not the decoded value:
/// the catalogue's names hold no `\` or `"`. A name that ends in a wildcard
/// (`ngi*`) is a pattern, not a source, and is left out.
fn values_at<'a>(tokens: &[(K, &'a str)], at: usize) -> Vec<&'a str> {
    let wildcard = |k: usize| matches!(tokens.get(k), Some((K::STAR | K::QUESTION, _)));
    let one = |k: usize| -> Option<&'a str> {
        let value = match tokens.get(k)? {
            // The quotes are ASCII: char boundaries.
            (K::PHRASE_TOKEN, t) => t.get(1..t.len() - 1).unwrap_or_default(),
            (K::UNCLOSED_PHRASE, t) => t.get(1..).unwrap_or_default(),
            (K::WORD, t) if !wildcard(k + 1) => {
                let end = t.find(|c: char| !source_char(c)).unwrap_or(t.len());
                t.get(..end).unwrap_or_default()
            }
            _ => return None,
        };
        (!value.is_empty()).then_some(value)
    };
    if !matches!(tokens.get(at), Some((K::L_PAREN, _))) {
        return one(at).into_iter().collect();
    }
    let mut out = Vec::new();
    for k in at + 1..tokens.len() {
        match tokens[k] {
            // The group's end, or the next term's key (`source:(a b:c`): a
            // group's walk stops before the next key, so the walks of all
            // the keys read each token at most twice.
            (K::R_PAREN | K::COLON, _) => break,
            (K::WORD, _) if matches!(tokens.get(k + 1), Some((K::COLON, _))) => break,
            (K::WORD, "OR" | "AND") => {}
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
    let mut found = Vec::new();
    let mut start = 0;
    for (k, &(kind, token)) in tokens.iter().enumerate() {
        // A key right after a path character (`-source:`) is not one, as before.
        let keyed = !text
            .get(..start)
            .unwrap_or_default()
            .chars()
            .next_back()
            .is_some_and(path_char);
        if keyed
            && kind == K::WORD
            && token == "source"
            && matches!(tokens.get(k + 1), Some((K::COLON, _)))
        {
            found.extend(
                values_at(&tokens, k + 2)
                    .into_iter()
                    .filter_map(|n| sources.source(n)),
            );
        }
        start += token.len();
    }
    found
}

/// Whether the word that starts at the end of `head` is a `source:` value: right after the key,
/// or in a group, after `(` or an `OR`/`AND` (`source:(nginx OR `).
fn in_source_value(head: &str) -> bool {
    if let Some(key) = head
        .strip_suffix("source:")
        .or_else(|| head.strip_suffix("source:\""))
    {
        return !key.chars().next_back().is_some_and(path_char);
    }
    let Some((before, group)) = head.rsplit_once("source:(") else {
        return false;
    };
    let keyed = !before.chars().next_back().is_some_and(path_char);
    keyed
        && !group.contains(')')
        && group
            .split_whitespace()
            .next_back()
            .is_none_or(|last| group.ends_with(char::is_whitespace) && matches!(last, "OR" | "AND"))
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
                let mut item = CompletionItem::new(name, "enum");
                if let Some(source) = sources.source(name) {
                    item = item.with_detail(format!("{} pipeline", source.integration));
                }
                item
            })
            .collect();
    }
    if word.starts_with('@') {
        let mut items: Vec<CompletionItem> = catalog
            .attributes
            .iter()
            .map(|a| {
                CompletionItem::new(format!("@{}", a.name), "property")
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
                        CompletionItem::new(format!("@{path}"), "property")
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
            CompletionItem::new(a.name.clone(), "property")
                .with_detail(format!("reserved attribute ({})", a.ty))
        })
        .collect();
    items.extend(
        KEYWORDS
            .iter()
            .map(|(name, text)| CompletionItem::new(*name, "keyword").with_detail(*text)),
    );
    items
}

#[cfg(test)]
mod tests {
    use super::*;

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
        assert!(items.iter().all(|i| i.kind == "enum"));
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
    }
}
