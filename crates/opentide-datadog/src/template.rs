//! The tokens of a rule's `message` (#1919): Markdown text with Datadog's template variables
//! (`{{severity}}`, `{{@usr.id}}`, `{{service.name}}`), conditionals (`{{#is_match "x" "y"}}` ...
//! `{{/is_match}}`) and helpers (`{{eval "..."}}`). A message is not a query language, so it has
//! no parser, only this lexer, whose vocabulary is the template-variable catalogue
//! (`data/catalogs/datadog/template_variables.toml`, [`crate::catalog::template_variables`]).
//!
//! The lexer reads what is between the braces of each tag and nothing else: the text around the
//! tags is the host's. It never fails: an unterminated tag is read to the end of its line, and a
//! conditional or helper by its form that the catalogue does not list (`{{#is_mtach}}`) is
//! [`TemplateClass::Unknown`], which the editor leaves uncoloured and `opentide lint` warns about.
//! The catalogue holds what the security and the monitors notification pages document (the
//! template language is one). Not tags: a backslash-escaped `\{{` (rendered as written), the
//! text of a raw block (`{{{{raw}}}}` ... `{{{{/raw}}}}`). A triple-brace `{{{x}}}` is a variable
//! rendered unescaped, and `{{!-- ... --}}` is a comment.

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
    /// gets no colour, and `opentide lint` warns about it (`datadog_message_template`).
    Unknown,
    /// A comment, `{{!-- ... --}}`.
    Comment,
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

/// Whether the catalogue lists the conditional `word` (`is_match`, or `else`). `#` opens it, `^`
/// negates it and `/` closes it, whichever the page writes: Datadog's engine negates any
/// conditional with `^`, though a page lists `#is_priority` alone.
fn is_conditional(word: &str) -> bool {
    template_variables().iter().any(|row| {
        row.kind == "conditional"
            && (row.name == word || row.name.strip_prefix(['#', '^']).is_some_and(|n| n == word))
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
        // `\{{x}}` renders as written: an odd run of backslashes escapes the braces.
        let slashes = text.get(..open).map_or(0, |head| {
            head.bytes().rev().take_while(|b| *b == b'\\').count()
        });
        if slashes % 2 == 1 {
            at = open + 2;
            continue;
        }
        let braces = text
            .get(open..)
            .map_or(0, |rest| rest.bytes().take_while(|b| *b == b'{').count());
        // `{{{{` opens a raw tag, `{{{` an unescaped variable; any other run is a tag whose first
        // two braces are the open.
        let raw = braces >= 4;
        let width = match braces {
            0..=2 => 2,
            3 => 3,
            _ => 4,
        };
        let close = if width == 2 {
            "}}"
        } else if width == 3 {
            "}}}"
        } else {
            "}}}}"
        };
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
        if text
            .get(body_start..body_end)
            .is_some_and(|b| b.starts_with('!'))
        {
            out.push(TemplateToken {
                start: body_start,
                end: body_end,
                class: TemplateClass::Comment,
            });
        } else {
            tag_body(text, body_start, body_end, raw, &mut out);
        }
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
            '"' | '\'' => string_len(rest, ch),
            '[' => {
                let close = rest.find(']').map_or(rest.len(), |n| n + 1);
                close + rest.get(close..).map_or(0, word_len)
            }
            _ => word_len(rest).max(ch.len_utf8()),
        };
        let word = rest.get(..len).unwrap_or("");
        match ch {
            '"' | '\'' => push(at, at + len, TemplateClass::String),
            '@' => push(at, at + len, TemplateClass::Property),
            '#' | '^' | '/' if first => {
                let name = word.get(1..).unwrap_or("");
                if is_conditional(name) {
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
            _ if first && (raw || word == "else") && is_conditional(word) => {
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

/// The length of the string quoted with `quote` (`"` or `'`) at the start of `text`, quotes
/// included; an unclosed one is the rest of the text. A backslash escapes the next character.
fn string_len(text: &str, quote: char) -> usize {
    let mut chars = text.char_indices().skip(1);
    while let Some((i, c)) = chars.next() {
        match c {
            '\\' => {
                chars.next();
            }
            c if c == quote => return i + 1,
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

    /// Every conditional the two notification pages list (the security rule page's table and the
    /// monitors page's), with the helpers and `else`: none is unknown, whichever sigil opens it.
    #[test]
    fn every_documented_conditional_is_known() {
        let documented = [
            "is_match",
            "is_exact_match",
            "if",
            "is_alert",
            "is_warning",
            "is_recovery",
            "is_warning_recovery",
            "is_alert_recovery",
            "is_alert_to_warning",
            "is_no_data",
            "is_no_data_recovery",
            "is_priority",
            "is_unknown",
            "is_renotify",
        ];
        for name in documented {
            for sigil in ['#', '^'] {
                let text = format!("{{{{{sigil}{name} 'P1' \"x\"}}}}t{{{{/{name}}}}}");
                let found = lexed(&text);
                assert!(
                    found
                        .iter()
                        .any(|(t, c)| t.get(1..) == Some(name) && *c == Keyword),
                    "{text}: {found:?}"
                );
                assert!(
                    !found.iter().any(|(_, c)| *c == Unknown),
                    "{text}: {found:?}"
                );
            }
        }
        let found = lexed("{{#is_alert}}a{{else}}b{{/is_alert}}");
        assert!(found.contains(&("else", Keyword)), "{found:?}");
        // Single-quoted arguments, as `{{#is_priority 'P1'}}` writes them.
        assert!(lexed("{{#is_priority 'P1'}}").contains(&("'P1'", String)));
        // The catalogue names each of them, from the page that documents it.
        for name in documented {
            assert!(
                template_variables()
                    .iter()
                    .any(|row| row.kind == "conditional"
                        && row.name.trim_start_matches(['#', '^']) == name
                        && !row.pages.is_empty()),
                "{name}"
            );
        }
        for helper in ["eval", "local_time", "urlencode", "raw"] {
            assert!(
                !lexed(&format!("{{{{{helper} \"x\"}}}}"))
                    .iter()
                    .any(|(_, c)| *c == Unknown)
            );
        }
    }

    #[test]
    fn escaped_braces_triple_braces_and_comments() {
        // A backslash escapes the braces: written as is, no tag, no unknown word.
        assert!(tokens("\\{{#is_mtach \"a\"}} and \\{{severity}}").is_empty());
        // Two backslashes are a backslash and a tag.
        assert!(lexed("\\\\{{severity}}").contains(&("severity", Variable)));
        // An escaped tag does not hide the next one.
        assert!(lexed("\\{{x}} {{severity}}").contains(&("severity", Variable)));
        // `{{{x}}}` is a variable; `{{!-- c --}}` a comment, whatever it holds.
        assert_eq!(
            lexed("{{{check_message}}}"),
            [("{{{", Brace), ("check_message", Variable), ("}}}", Brace)]
        );
        assert_eq!(
            lexed("{{!-- {{#is_mtach \"a\"}} --}}"),
            [
                ("{{", Brace),
                ("!-- {{#is_mtach \"a\"", Comment),
                ("}}", Brace)
            ]
        );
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
