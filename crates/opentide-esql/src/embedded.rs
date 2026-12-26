//! The query inside `KQL("…")` and `QSTR("…")` (#4475): read by its own engine, its findings
//! and its highlight put back at their place in the string.
//!
//! Verus: out of scope (rule 4): glue between two verified edges, the place of each byte of the
//! string's value (`check::body_places`) and the line table (`opentide_core::LineIndex`)
//!
//! Only a string literal is read: the value of `KQL(?query)` or `KQL(CONCAT(…))` is not in the
//! text.

use crate::SyntaxNode;
use crate::catalog::unquoted;
use crate::check::gates::{Gate, span_of, text_of};
use crate::check::{body_places, body_value, range, string_value};
use crate::syntax::SyntaxKind as K;
use crate::version::{Availability, StackTarget};
use opentide_core::{ByteSpan, Diagnostic, LanguageId, LineIndex, Position, Severity, codes};
use opentide_kuery::elasticsearch::{self, NewerForm};
use opentide_lucene::Dialect;
use std::collections::HashMap;

/// The highlight of the strings that hold a query, by where each string starts: its quotes and
/// the tokens of the query.
pub(crate) type InnerTokens = HashMap<usize, Vec<(ByteSpan, String)>>;

/// Whether `text` starts with the letters of `KQL` or `QSTR`, a backquote before them or none: a
/// call of either may.
// unproved(library): vstd has no contract for `str::strip_prefix` or `eq_ignore_ascii_case`
fn starts_a_call(text: &str) -> bool {
    let text = text.strip_prefix('`').unwrap_or(text);
    ["kql", "qstr"].iter().any(|name| {
        text.get(..name.len())
            .is_some_and(|start| start.eq_ignore_ascii_case(name))
    })
}

/// Which of the two functions, and so how Elasticsearch reads the string.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Function {
    Kql,
    Qstr,
}

impl Function {
    // unproved(library): vstd has no contract for `str::eq_ignore_ascii_case`
    fn named(name: &str) -> Option<Self> {
        let name = &*unquoted(name);
        if name.eq_ignore_ascii_case("kql") {
            Some(Self::Kql)
        } else if name.eq_ignore_ascii_case("qstr") {
            Some(Self::Qstr)
        } else {
            None
        }
    }

    fn language(self) -> LanguageId {
        match self {
            Self::Kql => LanguageId::Kuery,
            Self::Qstr => LanguageId::Lucene,
        }
    }
}

/// The query in the string of one call.
pub(crate) struct Embedded {
    function: Function,
    /// The string's span in the ES|QL query, its quotes included.
    literal: ByteSpan,
    /// Where the string's body starts, past its quotes.
    body: usize,
    /// The string's value: the query.
    text: String,
    /// Where each byte of the value stands in the body: `None` in a `"""` string, whose value
    /// is its body.
    places: Option<Vec<usize>>,
    /// The options name a default field, so a value without a field is meant.
    default_field: bool,
    /// `QSTR(…, {"lenient": false})`: a value its field cannot hold fails the query.
    strict: bool,
}

/// The query of a call of `KQL` or `QSTR` whose first argument is a string literal. `None` for
/// any other node, and for a string with an invalid escape, which is reported as that.
#[inline]
pub(crate) fn query(node: &SyntaxNode, source: &str) -> Option<Embedded> {
    // Asked of every named node: the kind is read before the call.
    if node.kind() != K::FUNCTION_CALL {
        return None;
    }
    query_of_call(node, source)
}

/// [`query`] of a function call.
#[inline(never)]
fn query_of_call(node: &SyntaxNode, source: &str) -> Option<Embedded> {
    // The name is read from the text: most calls are neither, and reading a child allocates.
    if !starts_a_call(source.get(span_of(node).start..).unwrap_or("")) {
        return None;
    }
    let mut children = node.children();
    let function = Function::named(text_of(&children.next()?, source))?;
    let argument = children.next().filter(|n| n.kind() == K::STRING)?;
    let literal = span_of(&argument);
    // `KQL("a:"b"")`: a quote inside ended the string, so its text is not the query meant.
    let after = source.get(literal.end..)?.trim_start().chars().next();
    if !matches!(after, None | Some(',' | ')' | '/')) {
        return None;
    }
    let raw = text_of(&argument, source);
    let text = string_value(raw)?;
    let (body, places) = if raw.starts_with("\"\"\"") {
        (literal.start + 3, None)
    } else {
        let body = raw.strip_prefix('"')?.strip_suffix('"')?;
        (literal.start + 1, Some(body_places(body)?))
    };
    let option = |name: &str| {
        children
            .clone()
            .filter(|n| n.kind() == K::MAP_EXPRESSION)
            .flat_map(|map| map.children())
            .find_map(|entry| {
                let mut parts = entry.children();
                let key = string_value(text_of(&parts.next()?, source))?;
                (key == name).then(|| parts.next().map(|v| text_of(&v, source).to_owned()))?
            })
    };
    Some(Embedded {
        function,
        literal,
        body,
        text,
        places,
        default_field: option("default_field").is_some(),
        strict: option("lenient")
            .is_some_and(|v| v.trim_matches('"').eq_ignore_ascii_case("false")),
    })
}

impl Embedded {
    /// Where byte `at` of the query stands in the ES|QL query.
    fn place(&self, at: usize) -> usize {
        self.body
            + match &self.places {
                None => at.min(self.text.len()),
                Some(places) => places.get(at).or(places.last()).copied().unwrap_or(0),
            }
    }

    fn span(&self, inner: ByteSpan) -> ByteSpan {
        ByteSpan::new(self.place(inner.start), self.place(inner.end))
    }

    /// The findings of the query, at their place in the string, with their fixes as the string
    /// writes them.
    fn placed(&self, found: Vec<Diagnostic>, source: &str) -> Vec<Diagnostic> {
        if found.is_empty() {
            return found;
        }
        let lines = LineIndex::new(&self.text);
        found
            .into_iter()
            .map(|mut d| {
                let inner = ByteSpan::new(
                    offset_of(&lines, &self.text, d.range.start),
                    offset_of(&lines, &self.text, d.range.end),
                );
                d.range = range(source, self.span(inner));
                d.suggestion = d.suggestion.and_then(|fix| self.written(&fix));
                d
            })
            .collect()
    }

    /// `text` as the string writes it: escaped in a `"…"` string. `None` when a `"""` string
    /// cannot hold it.
    fn written(&self, text: &str) -> Option<String> {
        if self.places.is_none() {
            return (!text.contains("\"\"\"") && !text.contains(['\n', '\r']))
                .then(|| text.to_owned());
        }
        let mut out = String::with_capacity(text.len());
        for c in text.chars() {
            match c {
                '"' => out.push_str("\\\""),
                '\\' => out.push_str("\\\\"),
                '\n' => out.push_str("\\n"),
                '\r' => out.push_str("\\r"),
                '\t' => out.push_str("\\t"),
                c => out.push(c),
            }
        }
        Some(out)
    }

    /// Checks the query with its engine: its findings go to `out`, its highlight to `tokens`.
    pub(crate) fn check(
        &self,
        source: &str,
        target: Option<StackTarget>,
        out: &mut Vec<Diagnostic>,
        tokens: &mut InnerTokens,
    ) {
        let mut result = match self.function {
            Function::Kql => {
                out.extend(self.newer_grammar(source, target));
                elasticsearch::analyze(&self.text, opentide_lucene::parses)
            }
            Function::Qstr => opentide_lucene::analyze_with(
                &self.text,
                Dialect::Esql {
                    lenient: !self.strict,
                },
            ),
        };
        if self.default_field {
            result
                .diagnostics
                .retain(|d| d.code != codes::KUERY_FREE_TEXT && d.code != codes::LUCENE_BARE_TERM);
        }
        out.extend(self.placed(result.diagnostics, source));
        let quote = |start: usize, end: usize| (ByteSpan::new(start, end), "string".to_owned());
        let mut spans = vec![quote(self.literal.start, self.body)];
        spans.extend(
            result
                .tokens
                .into_iter()
                .map(|t| (self.span(t.span), t.capture)),
        );
        spans.push(quote(self.place(self.text.len()), self.literal.end));
        tokens.insert(self.literal.start, spans);
    }

    /// `esql_unavailable`: the first form of the query that Elasticsearch 8.19 reads otherwise.
    /// Its KQL grammar is older than 9.x's.
    fn newer_grammar(&self, source: &str, target: Option<StackTarget>) -> Option<Diagnostic> {
        let available = Availability::since_9(0);
        if !Gate::fires(available, target) {
            return None;
        }
        let forms = elasticsearch::newer_grammar(&self.text);
        let (form, inner) = forms.first().copied()?;
        let span = self.span(inner);
        let patches = "9.0 has it from 9.0.7 and 9.1 from 9.1.4";
        let subject = match form {
            NewerForm::NotValue => {
                // Not a rejection: the words of a gate do not fit.
                let mut d = Diagnostic::warning(
                    codes::ESQL_UNAVAILABLE,
                    format!(
                        "`not` before a value in `KQL()` needs Elasticsearch 9.0 or later; 8.19 searches for the text `not …`, or rejects the query; {patches}; `not field:value` works on every release"
                    ),
                    range(source, span),
                );
                if target.is_none() {
                    d.severity = Severity::Information;
                }
                return Some(d);
            }
            NewerForm::ValueList => "a list of values in `KQL()`",
            NewerForm::InnerNot => "`not` between the words of a value in `KQL()`",
        };
        let rewrite = match form {
            NewerForm::ValueList => "`(field:a or field:b)` works on every release",
            NewerForm::InnerNot | NewerForm::NotValue => "a quoted value works on every release",
        };
        Gate {
            subject: subject.to_owned(),
            available,
            note: Some(format!("{patches}; {rewrite}")),
            suggestion: None,
            floor_severity: None,
            span,
        }
        .diagnostic(target, |span| range(source, span))
    }

    /// The ECS checks of the query's fields and values. `QSTR` skips a value its field cannot
    /// hold unless told not to, so there a mismatch is a clause that never matches.
    pub(crate) fn ecs_diagnostics(&self, source: &str) -> Vec<Diagnostic> {
        let mut found = match self.function {
            Function::Kql => elasticsearch::ecs_diagnostics(&self.text),
            Function::Qstr => opentide_lucene::ecs_diagnostics(&self.text),
        };
        if self.function == Function::Qstr && !self.strict {
            for d in &mut found {
                if d.code == codes::ECS_TYPE_MISMATCH && d.severity == Severity::Error {
                    d.severity = Severity::Warning;
                    d.message.push_str(
                        "; `QSTR()` runs the query leniently, so this clause silently matches nothing",
                    );
                }
            }
        }
        self.placed(found, source)
    }
}

/// The byte offset of `position` in `text`, whose table `lines` is. `LineIndex::offset` scans a
/// line that is not ASCII from its start, which is quadratic over the findings of a long line;
/// the positions of the offsets are ordered, so a search finds it.
fn offset_of(lines: &LineIndex<'_>, text: &str, position: Position) -> usize {
    if text.is_ascii() {
        return lines.offset(position);
    }
    let wanted = (position.line, position.character);
    let (mut low, mut high) = (0, text.len());
    while low < high {
        let middle = low + (high - low) / 2;
        let at = lines.position(middle);
        if (at.line, at.character) < wanted {
            low = middle + 1;
        } else {
            high = middle;
        }
    }
    low
}

/// The query inside `KQL("…")` or `QSTR("…")` that holds a cursor: what hover and completion
/// read there instead of the ES|QL.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InnerQuery {
    /// [`LanguageId::Kuery`] or [`LanguageId::Lucene`].
    pub language: LanguageId,
    /// The string's value. In a string not closed yet, what is typed before the cursor.
    pub text: String,
    /// The cursor's byte offset in `text`.
    pub offset: usize,
}

/// The query inside `KQL("…")` or `QSTR("…")` at byte `offset` of `source`. It is read from the
/// tokens before the cursor, so a string still being typed has one.
#[must_use]
pub fn query_at(source: &str, offset: usize) -> Option<InnerQuery> {
    let before = source.get(..offset)?;
    // Most queries call neither.
    let lower = before.to_ascii_lowercase();
    if !lower.contains("kql") && !lower.contains("qstr") {
        return None;
    }
    let (function, start) = open_string(before)?;
    let quotes = if source.get(start..)?.starts_with("\"\"\"") {
        3
    } else {
        1
    };
    let typed = before.get(start + quotes..)?;
    // The rest of the string, when it is closed.
    let whole = crate::lexer::lex(source)
        .into_iter()
        .find(|l| usize::from(l.range.start()) == start)
        .filter(|l| kind(l.kind) == K::STRING_LIT)
        .map(|l| usize::from(l.range.end()))
        .filter(|&end| offset + quotes <= end);
    let rest = whole
        .and_then(|end| source.get(offset..end - quotes))
        .unwrap_or("");
    let (mut text, rest) = if quotes == 3 {
        (typed.to_owned(), rest.to_owned())
    } else {
        (body_value(typed)?, body_value(rest)?)
    };
    let offset = text.len();
    text.push_str(&rest);
    Some(InnerQuery {
        language: function.language(),
        text,
        offset,
    })
}

fn kind(raw: rowan::SyntaxKind) -> K {
    <crate::syntax::Lang as rowan::Language>::kind_from_raw(raw)
}

/// The call whose string, its first argument, is open where `before` ends, and the byte the
/// string starts at. A string that is not closed is no string token, so what follows its quote
/// is read by its bytes.
// unproved(library): the tokens' kinds are `rowan`'s and the name is matched by `str::eq_ignore_ascii_case`
fn open_string(before: &str) -> Option<(Function, usize)> {
    let tokens: Vec<(K, usize, usize)> = crate::lexer::lex(before)
        .iter()
        .map(|l| {
            (
                kind(l.kind),
                usize::from(l.range.start()),
                usize::from(l.range.end()),
            )
        })
        .filter(|(kind, ..)| !matches!(kind, K::WHITESPACE | K::COMMENT))
        .collect();
    tokens.windows(3).find_map(|window| {
        let [(name, from, to), (paren, ..), (_, start, end)] = *window else {
            return None;
        };
        if !matches!(name, K::WORD | K::IDENT | K::QUOTED_IDENT) || paren != K::L_PAREN {
            return None;
        }
        let function = Function::named(before.get(from..to)?)?;
        let string = before.get(start..)?;
        is_open(string, end - start).then_some((function, start))
    })
}

/// Whether `string`, which ends at the cursor and whose first token is `token` bytes long,
/// starts with a `"` or a `"""` nothing after it closes. The text is read to its end only for a
/// string that is open, so the calls before the cursor cost no more than their own strings.
fn is_open(string: &str, token: usize) -> bool {
    let open = match string.strip_prefix("\"\"\"") {
        Some(body) => !body.contains("\"\"\""),
        // One of two quotes just typed may be the start of `"""`, but reads as an empty string.
        None => string.starts_with('"') && token == 1,
    };
    open && !string.contains(['\n', '\r'])
}

#[cfg(test)]
#[path = "embedded_tests.rs"]
mod tests;
