//! The tokens of a rule's `message` (#1919): Markdown text with Datadog's template variables
//! (`{{severity}}`, `{{@usr.id}}`, `{{service.name}}`), conditionals (`{{#is_match "x" "y"}}` ...
//! `{{/is_match}}`) and helpers (`{{eval "..."}}`). A message is not a query language, so it has
//! no parser, only this lexer, whose vocabulary is the template-variable catalogue
//! (`data/catalogs/datadog/template_variables.toml`, [`crate::catalog::template_variables`]).
//!
//! The lexer reads what is between the braces of each tag and nothing else: the text around the
//! tags is the host's. It never fails: an unterminated tag is read to the end of its line, and a
//! sigiled word the catalogue does not list (`{{#is_mtach}}`) gets no token, so a typo shows as
//! the one tag that stays uncoloured. Inside a raw block (`{{{{raw}}}}` ... `{{{{/raw}}}}`) the
//! braces are text, as Datadog renders them.

use crate::catalog::template_variables;

/// What a token of a message is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TemplateClass {
    /// `{{`, `}}`, `{{{{`, `}}}}`.
    Brace,
    /// A variable: `severity`, the tag key of `{{service.name}}`.
    Variable,
    /// An attribute path (`@usr.id`), or what follows a variable's dot (`.name`).
    Property,
    /// A conditional, with its sigil: `#is_match`, `^if`, `/is_match`.
    Keyword,
    /// A helper: `eval`, `local_time`, `urlencode`.
    Function,
    /// A quoted argument.
    String,
    /// A word that is a conditional or a helper by its form, which the catalogue does not list:
    /// a sigiled word (`#is_mtach`), or a first word with quoted arguments (`evl "x"`). It
    /// gets no colour, and `opentide lint` hints at it.
    Unknown,
    /// A number argument.
    Number,
}

/// A token's byte range in the message, and what it is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TemplateToken {
    /// The first byte.
    pub start: usize,
    /// The byte after the last one.
    pub end: usize,
    /// What it is.
    pub class: TemplateClass,
}

/// Whether the catalogue lists the conditional `sigil` + `word` (`#is_match`; `/is_match` closes
/// what `#` or `^` opened).
fn is_conditional(sigil: char, word: &str) -> bool {
    template_variables().iter().any(|row| {
        row.kind == "conditional"
            && row
                .name
                .strip_prefix(['#', '^'])
                .is_some_and(|name| name == word)
            && (sigil == '/' || row.name.starts_with(sigil))
    })
}

fn is_helper(word: &str) -> bool {
    template_variables()
        .iter()
        .any(|row| row.kind == "helper" && row.name == word)
}

/// The tokens of `text`, in order.
#[must_use]
pub fn tokens(text: &str) -> Vec<TemplateToken> {
    let mut out = Vec::new();
    let mut at = 0;
    while let Some(found) = text.get(at..).and_then(|rest| rest.find("{{")) {
        let open = at + found;
        let braces = text
            .get(open..)
            .map_or(0, |rest| rest.bytes().take_while(|b| *b == b'{').count());
        // `{{{{` opens a raw tag; any other run is a tag whose first two braces are the open.
        let raw = braces >= 4;
        let width = if raw { 4 } else { 2 };
        let close = if raw { "}}}}" } else { "}}" };
        let body_start = open + width;
        let line_end = text
            .get(body_start..)
            .and_then(|rest| rest.find('\n'))
            .map_or(text.len(), |n| body_start + n);
        let (body_end, closed) = match text
            .get(body_start..line_end)
            .and_then(|line| line.find(close))
        {
            Some(n) => (body_start + n, true),
            None => (line_end, false),
        };
        out.push(TemplateToken {
            start: open,
            end: body_start,
            class: TemplateClass::Brace,
        });
        tag_body(text, body_start, body_end, raw, &mut out);
        at = body_end;
        if closed {
            out.push(TemplateToken {
                start: body_end,
                end: body_end + width,
                class: TemplateClass::Brace,
            });
            at = body_end + width;
        }
        if raw && closed {
            // The text up to the matching `{{{{/` is not a template.
            let is_closing = text
                .get(body_start..body_end)
                .is_some_and(|b| b.trim_start().starts_with('/'));
            if !is_closing && let Some(n) = text.get(at..).and_then(|rest| rest.find("{{{{/")) {
                at += n;
            }
        }
    }
    out
}

/// The tokens of the tag body `text[start..end]`.
fn tag_body(text: &str, start: usize, end: usize, raw: bool, out: &mut Vec<TemplateToken>) {
    let Some(body) = text.get(start..end) else {
        return;
    };
    let mut push = |from: usize, to: usize, class| {
        if from < to {
            out.push(TemplateToken {
                start: start + from,
                end: start + to,
                class,
            });
        }
    };
    let mut at = 0;
    let mut first = true;
    while let Some(rest) = body.get(at..) {
        let Some(ch) = rest.chars().next() else {
            break;
        };
        if ch.is_whitespace() {
            at += ch.len_utf8();
            continue;
        }
        let len = match ch {
            '"' => string_len(rest),
            '[' => {
                let close = rest.find(']').map_or(rest.len(), |n| n + 1);
                close + rest.get(close..).map_or(0, word_len)
            }
            _ => word_len(rest).max(ch.len_utf8()),
        };
        let word = rest.get(..len).unwrap_or("");
        match ch {
            '"' => push(at, at + len, TemplateClass::String),
            '@' => push(at, at + len, TemplateClass::Property),
            '#' | '^' | '/' if first => {
                let name = word.get(1..).unwrap_or("");
                if is_conditional(ch, name) {
                    push(at, at + len, TemplateClass::Keyword);
                } else if ch == '/' && is_helper(name) {
                    // `{{{{/raw}}}}`.
                    push(at, at + len, TemplateClass::Function);
                } else {
                    push(at, at + len, TemplateClass::Unknown);
                }
            }
            c if c.is_ascii_digit() && word.bytes().all(|b| b.is_ascii_digit() || b == b'.') => {
                push(at, at + len, TemplateClass::Number);
            }
            _ if first && is_helper(word) => push(at, at + len, TemplateClass::Function),
            // A raw tag names its conditional without the sigil: `{{{{is_match "a" "b"}}}}`.
            _ if first && raw && is_conditional('#', word) => {
                push(at, at + len, TemplateClass::Keyword);
            }
            // A word with quoted arguments is a helper or a conditional, never a variable.
            _ if first
                && body
                    .get(at + len..)
                    .is_some_and(|r| r.trim_start().starts_with('"')) =>
            {
                push(at, at + len, TemplateClass::Unknown);
            }
            _ => {
                // `service.name`, `[dot.key].name`: the key is the variable, the rest its property.
                let split = if ch == '[' {
                    word.find(']').map_or(len, |n| n + 1)
                } else {
                    word.find('.').unwrap_or(len)
                };
                push(at, at + split, TemplateClass::Variable);
                push(at + split, at + len, TemplateClass::Property);
            }
        }
        first = false;
        at += len;
    }
}

/// The length of the word at the start of `text`: variable and attribute characters.
fn word_len(text: &str) -> usize {
    text.find(|c: char| {
        !(c.is_alphanumeric() || matches!(c, '_' | '.' | '-' | '@' | '#' | '^' | '/'))
    })
    .unwrap_or(text.len())
}

/// The length of the quoted string at the start of `text`, quotes included; an unclosed one is
/// the rest of the text. `\"` does not close it.
fn string_len(text: &str) -> usize {
    let mut chars = text.char_indices().skip(1);
    while let Some((i, c)) = chars.next() {
        match c {
            '\\' => {
                chars.next();
            }
            '"' => return i + 1,
            _ => {}
        }
    }
    text.len()
}

#[cfg(test)]
mod tests {
    use super::*;
    use TemplateClass::*;

    fn lexed(text: &str) -> Vec<(&str, TemplateClass)> {
        tokens(text)
            .into_iter()
            .map(|t| (text.get(t.start..t.end).unwrap_or(""), t.class))
            .collect()
    }

    #[test]
    fn variables_attributes_and_tags() {
        assert_eq!(
            lexed("{{severity}} {{@usr.id}} {{service.name}} {{[dot.key].name}}"),
            [
                ("{{", Brace),
                ("severity", Variable),
                ("}}", Brace),
                ("{{", Brace),
                ("@usr.id", Property),
                ("}}", Brace),
                ("{{", Brace),
                ("service", Variable),
                (".name", Property),
                ("}}", Brace),
                ("{{", Brace),
                ("[dot.key]", Variable),
                (".name", Property),
                ("}}", Brace),
            ]
        );
        // A variable with a query name under it.
        assert_eq!(
            lexed("{{events_matched_per_query.failed}}")[1..3],
            [
                ("events_matched_per_query", Variable),
                (".failed", Property)
            ]
        );
    }

    #[test]
    fn conditionals_and_helpers() {
        assert_eq!(
            lexed(
                r#"{{#is_match "@a" "x\"y"}}hi{{/is_match}}{{#if @b}}{{eval "first_seen_epoch-1"}}{{urlencode "service.name"}}{{local_time "last_seen" "Asia/Tokyo"}}"#
            ),
            [
                ("{{", Brace),
                ("#is_match", Keyword),
                ("\"@a\"", String),
                (r#""x\"y""#, String),
                ("}}", Brace),
                ("{{", Brace),
                ("/is_match", Keyword),
                ("}}", Brace),
                ("{{", Brace),
                ("#if", Keyword),
                ("@b", Property),
                ("}}", Brace),
                ("{{", Brace),
                ("eval", Function),
                ("\"first_seen_epoch-1\"", String),
                ("}}", Brace),
                ("{{", Brace),
                ("urlencode", Function),
                ("\"service.name\"", String),
                ("}}", Brace),
                ("{{", Brace),
                ("local_time", Function),
                ("\"last_seen\"", String),
                ("\"Asia/Tokyo\"", String),
                ("}}", Brace),
            ]
        );
    }

    #[test]
    fn a_conditional_or_helper_the_catalogue_does_not_list_is_unknown() {
        assert_eq!(
            lexed("{{#is_mtach \"a\" \"b\"}}"),
            [
                ("{{", Brace),
                ("#is_mtach", Unknown),
                ("\"a\"", String),
                ("\"b\"", String),
                ("}}", Brace)
            ]
        );
        // `/` closes what `#` or `^` opened; `{{/nonsense}}` and a helper's typo are unknown.
        assert!(
            lexed("{{/is_exact_match}}")
                .iter()
                .any(|(t, c)| *t == "/is_exact_match" && *c == Keyword)
        );
        assert!(lexed("{{/nonsense}}").contains(&("/nonsense", Unknown)));
        assert!(lexed("{{evl \"1+1\"}}").contains(&("evl", Unknown)));
        assert!(lexed("{{^is_match \"a\" \"b\"}}").contains(&("^is_match", Keyword)));
        // A tag variable is never unknown: a bare word, a dotted key, a bracketed key.
        for tag in [
            "{{env}}",
            "{{TeamName}}",
            "{{service.name}}",
            "{{[a.b].name}}",
            "{{ item }}",
        ] {
            assert!(!lexed(tag).iter().any(|(_, c)| *c == Unknown), "{tag}");
        }
        // A raw tag names its conditional bare, as the docs write it.
        let raw = lexed("{{{{is_match \"host.name\" \"<HOST>\"}}}}x{{{{/is_match}}}}");
        assert!(raw.contains(&("is_match", Keyword)), "{raw:?}");
        assert!(!raw.iter().any(|(_, c)| *c == Unknown), "{raw:?}");
    }

    #[test]
    fn raw_blocks_and_unterminated_tags() {
        // The text of a raw block is not read; its tags are.
        assert_eq!(
            lexed("{{{{raw}}}}{{ .x }}{{{{/raw}}}}"),
            [
                ("{{{{", Brace),
                ("raw", Function),
                ("}}}}", Brace),
                ("{{{{", Brace),
                ("/raw", Function),
                ("}}}}", Brace),
            ]
        );
        // An unterminated tag runs to the end of its line; the next line is text.
        assert_eq!(
            lexed("a {{severity\n{{rule_name}}"),
            [
                ("{{", Brace),
                ("severity", Variable),
                ("{{", Brace),
                ("rule_name", Variable),
                ("}}", Brace),
            ]
        );
        assert!(tokens("plain text, no tags").is_empty());
        assert!(tokens("").is_empty());
    }

    #[test]
    fn numbers_and_non_ascii_text_are_safe() {
        assert!(
            lexed("{{#is_match \"é\" 3}}é{{/is_match}} ünï {{x}}")
                .iter()
                .any(|(t, c)| *t == "3" && *c == Number)
        );
        let _ = tokens("{{{ {{[ {{\"unclosed");
        let _ = tokens("{{@}} {{#}} {{[}} {{é}}");
    }
}
