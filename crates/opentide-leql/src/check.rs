//! The checks of the LEQL spec and each token's highlight, in one walk over the tree (ADR 0014
//! §5a): [`walk`] visits each element once, in preorder. A node's checks read its direct
//! children through the typed AST of `leql.ungram`.
//!
//! Verus: out of scope (rule 1): the diagnostics, one test each

use crate::ast;
use crate::catalog::{Catalog, EventType, Key, KeyType, Lookup};
use crate::highlight::capture;
use crate::parser::CLAUSES;
use crate::syntax::{SyntaxKind as K, SyntaxNode};
use crate::{Context, Finding, Profile};
use opentide_core::re2::{self, Dialect};
use opentide_core::{ByteSpan, Severity, codes, suggest};
use opentide_highlight::Capture;
use opentide_parse::ast::AstNode;
use opentide_parse::{Ancestors, walk_once};
use rowan::{NodeOrToken, TextRange};
use std::collections::BTreeSet;

/// `groupby` takes at most this many keys.
const MAX_GROUPBY_KEYS: usize = 5;
/// The largest number of intervals `timeslice` takes (Rapid7: 1 to 200).
const MAX_TIMESLICES: u32 = 200;
/// How many unknown keys get a suggestion: each costs a search of every key.
const MAX_SUGGESTIONS: usize = 16;
/// The clauses a search has, in Rapid7's order.
const ORDER: &str = "select, where, groupby, calculate, having, sort, limit, timeslice";

pub(crate) fn span(range: TextRange) -> ByteSpan {
    ByteSpan::new(range.start().into(), range.end().into())
}

/// The text a quoted string or an unquoted value stands for.
pub(crate) fn unquote(text: &str) -> String {
    for quote in ["'''", "\"\"\"", "'", "\""] {
        if let Some(body) = text.strip_prefix(quote).and_then(|t| t.strip_suffix(quote)) {
            return body.to_owned();
        }
    }
    // Unquoted: a backslash stands for the character after it.
    let mut out = String::with_capacity(text.len());
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        out.push(if c == '\\' {
            chars.next().unwrap_or('\\')
        } else {
            c
        });
    }
    out
}

/// A bounded prefix of `text`, for a message.
fn shorten(text: &str) -> String {
    match text.char_indices().nth(60) {
        Some((at, _)) => format!("{}…", text.get(..at).unwrap_or_default()),
        None => text.to_owned(),
    }
}

fn clause_rank(kind: K) -> Option<usize> {
    CLAUSES.iter().position(|(_, _, node)| *node == kind)
}

/// Where the keys of the query are looked up.
struct Scope<'c> {
    events: Vec<&'c EventType>,
    /// The severity of a key, value or type finding: a search has no event type of its own.
    severity: Severity,
}

/// A value written in the query.
struct Written {
    text: String,
    range: TextRange,
    /// Written in `NOCASE(…)`.
    nocase: bool,
    /// An unquoted or quoted literal, as against a regex, a variable or `IP()`.
    kind: WrittenKind,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum WrittenKind {
    Literal,
    Ip,
    Other,
}

struct Walker<'c> {
    profile: Profile,
    findings: Vec<Finding>,
    scope: Option<Scope<'c>>,
    catalog: Option<&'c Catalog>,
    /// Whether the query has something the catalogue would be asked, and where.
    asked: Option<TextRange>,
    /// Keys a regular expression's named groups extract.
    captures: BTreeSet<String>,
    unknown: Vec<(String, TextRange)>,
    last_rank: Option<usize>,
    seen: [bool; 9],
}

/// Walks `root` once: the findings of the checks under `ctx`, and each token's highlight
/// capture handed to `highlight` in document order.
pub(crate) fn walk(
    root: &SyntaxNode,
    ctx: &Context<'_>,
    mut highlight: impl FnMut(ByteSpan, Capture),
) -> Vec<Finding> {
    let mut w = Walker {
        profile: ctx.profile,
        findings: Vec::new(),
        scope: None,
        catalog: ctx.catalog,
        asked: None,
        captures: BTreeSet::new(),
        unknown: Vec::new(),
        last_rank: None,
        seen: [false; 9],
    };
    w.scope(root, ctx);
    let mut ancestors: Ancestors<K> = Ancestors::default();
    walk_once(root, |element, depth| {
        #[cfg(test)]
        VISITS.with(|v| v.set(v.get() + 1));
        let above = ancestors.at(depth);
        match element {
            NodeOrToken::Node(node) => {
                w.node(&node, above.last().copied());
                ancestors.push(node.kind());
            }
            NodeOrToken::Token(token) => {
                let parent = above.last().copied().unwrap_or(K::QUERY);
                if token.kind() == K::REGEX_TOKEN {
                    w.regex(token.text(), token.text_range());
                }
                if let Some(capture) = capture(&token, parent) {
                    let range = token.text_range();
                    if !range.is_empty() {
                        highlight(span(range), capture);
                    }
                }
            }
        }
    });
    w.finish()
}

#[cfg(test)]
thread_local! {
    pub(crate) static VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

impl<'c> Walker<'c> {
    fn push(&mut self, code: &'static str, severity: Severity, message: String, range: TextRange) {
        self.findings.push(Finding {
            code,
            severity,
            message,
            span: span(range),
            suggestion: None,
        });
    }

    fn error(&mut self, code: &'static str, message: impl Into<String>, range: TextRange) {
        self.push(code, Severity::Error, message.into(), range);
    }

    /// The event types the query's keys are read against, from its `from` clause or the
    /// caller's log sets; an unknown event type is reported here.
    fn scope(&mut self, root: &SyntaxNode, ctx: &Context<'c>) {
        let from = root.children().find_map(ast::FromClause::cast);
        let written = from
            .as_ref()
            .and_then(ast::FromClause::event_type)
            .and_then(|l| l.text());
        if let Some(token) = &written {
            self.asked = Some(token.text_range());
        }
        let Some(catalog) = ctx.catalog else {
            return;
        };
        if let Some(token) = written.filter(|_| ctx.profile != Profile::Search) {
            let name = unquote(token.text());
            match catalog.event_type(&name) {
                Some(event) => {
                    self.scope = Some(Scope {
                        events: vec![event],
                        severity: Severity::Error,
                    });
                }
                None => {
                    let near = suggest::closest(&name, catalog.event_type_names());
                    let hint = near.map_or_else(String::new, |n| format!(": did you mean `{n}`?"));
                    self.push(
                        codes::LEQL_UNKNOWN_EVENT_TYPE,
                        Severity::Error,
                        format!("Rapid7 has no event type `{}`{hint}", shorten(&name)),
                        token.text_range(),
                    );
                    if let Some(finding) = self.findings.last_mut() {
                        finding.suggestion = near.map(str::to_owned);
                    }
                }
            }
            return;
        }
        let events: Vec<&EventType> = if ctx.event_types.is_empty() {
            if ctx.profile != Profile::Search {
                return;
            }
            catalog.data().event_types.iter().collect()
        } else {
            ctx.event_types
                .iter()
                .filter_map(|name| catalog.event_type(name))
                .collect()
        };
        if !events.is_empty() {
            self.scope = Some(Scope {
                events,
                severity: if ctx.profile == Profile::Search {
                    Severity::Warning
                } else {
                    Severity::Error
                },
            });
        }
    }

    fn finish(mut self) -> Vec<Finding> {
        let start = TextRange::empty(0.into());
        match self.profile {
            Profile::Rule => {
                if !self.seen[0] {
                    self.error(
                        codes::LEQL_RULE_NEEDS_FROM,
                        "a detection rule starts with `from(event_type = …)`",
                        start,
                    );
                }
                if !self.seen[2] {
                    self.error(
                        codes::LEQL_RULE_NEEDS_WHERE,
                        "a detection rule needs one `where(…)`",
                        start,
                    );
                }
            }
            Profile::Exception => {
                if !self.seen[2] {
                    self.error(
                        codes::LEQL_RULE_NEEDS_WHERE,
                        "an exception is one `where(…)`",
                        start,
                    );
                }
            }
            Profile::Search => {
                if self.seen == [false; 9] {
                    self.error(codes::LEQL_PARSE_ERROR, "the query is empty", start);
                }
            }
        }
        self.unknown_keys();
        if let Some(range) = self.asked {
            let why = if self.catalog.is_none() {
                Some("no Rapid7 catalogue is synced")
            } else if self.profile == Profile::Exception && self.scope.is_none() {
                Some("the exception's event type is not known here")
            } else {
                None
            };
            if let Some(why) = why {
                self.push(
                    codes::LEQL_CATALOGUE_NOT_SYNCED,
                    Severity::Information,
                    format!("the event type, key and value checks did not run: {why}"),
                    range,
                );
            }
        }
        self.findings
            .sort_by_key(|f| (f.span.start, f.span.end, f.code));
        self.findings
    }

    fn unknown_keys(&mut self) {
        let unknown = std::mem::take(&mut self.unknown);
        let Some((severity, names, events)) = self.scope.as_ref().map(|scope| {
            let names: Vec<&'c str> = scope
                .events
                .iter()
                .flat_map(|e| &e.keys)
                .flat_map(|k| {
                    std::iter::once(k.path.as_str()).chain(k.aliases.iter().map(String::as_str))
                })
                .collect();
            (scope.severity, names, scope.events.clone())
        }) else {
            return;
        };
        let target = match events.as_slice() {
            [event] => format!("the event type `{}`", event.name),
            _ => "any event type of the search".to_owned(),
        };
        let mut suggested = 0;
        for (name, range) in unknown {
            if self.captures.contains(&name) {
                continue;
            }
            let near = (suggested < MAX_SUGGESTIONS)
                .then(|| suggest::closest(&name, names.iter().copied()))
                .flatten();
            suggested += 1;
            let hint = near.map_or_else(String::new, |n| format!(": did you mean `{n}`?"));
            self.findings.push(Finding {
                code: codes::LEQL_UNKNOWN_KEY,
                severity,
                message: format!("`{}` is not a key of {target}{hint}", shorten(&name)),
                span: span(range),
                suggestion: near.map(str::to_owned),
            });
        }
    }

    /// The catalogue's keys that `key` names. An unknown key is kept to be reported; an empty
    /// answer means there is nothing to check.
    fn key(&mut self, key: &ast::Key) -> Vec<&'c Key> {
        let Some(token) = key.name() else {
            return Vec::new();
        };
        let name = unquote(token.text());
        // `#log` is Log Search's own.
        if name.starts_with('#') {
            return Vec::new();
        }
        self.asked.get_or_insert(token.text_range());
        let Some(scope) = &self.scope else {
            return Vec::new();
        };
        let mut known = Vec::new();
        let mut open = false;
        for &event in &scope.events {
            match event.lookup(&name) {
                Lookup::Known(keys) => known.extend(keys),
                Lookup::Open => open = true,
                Lookup::Unknown => {}
            }
        }
        if open {
            return Vec::new();
        }
        if known.is_empty() {
            self.unknown.push((name, token.text_range()));
        }
        known
    }

    fn node(&mut self, node: &SyntaxNode, parent: Option<K>) {
        let kind = node.kind();
        if parent == Some(K::QUERY)
            && let Some(rank) = clause_rank(kind)
        {
            self.clause(node, rank);
        }
        match kind {
            K::AND_EXPR if self.profile == Profile::Rule => self.implicit_and(node),
            K::OPERATOR => {
                if let Some(op) = ast::Operator::cast(node.clone()) {
                    self.negation(&op);
                }
            }
            K::CONDITION => {
                if let Some(condition) = ast::Condition::cast(node.clone()) {
                    self.condition(&condition);
                }
            }
            K::PRESENCE => {
                if let Some(key) = ast::Presence::cast(node.clone()).and_then(|p| p.key()) {
                    self.key(&key);
                }
            }
            K::KEY_COMPARISON => {
                if let Some(c) = ast::KeyComparison::cast(node.clone()) {
                    for key in [c.left(), c.right()].into_iter().flatten() {
                        self.key(&key);
                    }
                }
            }
            K::GROUPBY_CLAUSE => {
                if let Some(groupby) = ast::GroupbyClause::cast(node.clone()) {
                    let mut count = 0;
                    for key in groupby.keys() {
                        count += 1;
                        self.key(&key);
                    }
                    if count > MAX_GROUPBY_KEYS {
                        self.error(
                            codes::LEQL_GROUPBY_KEYS,
                            format!("`groupby` takes at most {MAX_GROUPBY_KEYS} keys, not {count}"),
                            node.text_range(),
                        );
                    }
                }
            }
            K::SELECT_ITEM => {
                if let Some(key) = ast::SelectItem::cast(node.clone()).and_then(|i| i.key()) {
                    self.key(&key);
                }
            }
            K::FUNCTION_CALL => {
                if let Some(call) = ast::FunctionCall::cast(node.clone()) {
                    self.function(&call);
                }
            }
            K::LIMIT_CLAUSE | K::TIMESLICE_CLAUSE | K::IP_CALL => self.literal_checks(node),
            _ => {}
        }
    }

    /// The literals that must be a number of intervals, of results, or a CIDR block.
    fn literal_checks(&mut self, node: &SyntaxNode) {
        match node.kind() {
            K::LIMIT_CLAUSE => {
                if let Some(limit) = ast::LimitClause::cast(node.clone()) {
                    for token in limit.literals().filter_map(|l| l.text()) {
                        if !token.text().parse::<u64>().is_ok_and(|n| n > 0) {
                            self.error(
                                codes::LEQL_PARSE_ERROR,
                                "`limit` takes whole numbers above 0",
                                token.text_range(),
                            );
                        }
                    }
                }
            }
            K::TIMESLICE_CLAUSE => {
                if let Some(token) = ast::TimesliceClause::cast(node.clone())
                    .and_then(|c| c.literal())
                    .and_then(|l| l.text())
                    && !is_timeslice(token.text())
                {
                    self.error(
                        codes::LEQL_PARSE_ERROR,
                        format!(
                            "`timeslice` takes 1 to {MAX_TIMESLICES} intervals, or a \
                                 duration such as `30m` (s, m, h, d)"
                        ),
                        token.text_range(),
                    );
                }
            }
            K::IP_CALL => {
                if let Some(token) = ast::IpCall::cast(node.clone())
                    .and_then(|c| c.block())
                    .and_then(|l| l.text())
                    && !is_cidr(&unquote(token.text()))
                {
                    self.error(
                        codes::LEQL_BAD_CIDR,
                        "`IP()` takes an IPv4 block with a prefix from /1 to /32, such as \
                             `IP(10.0.0.0/8)`",
                        token.text_range(),
                    );
                }
            }
            _ => {}
        }
    }

    fn clause(&mut self, node: &SyntaxNode, rank: usize) {
        let Some((name, _, kind)) = CLAUSES.get(rank).copied() else {
            return;
        };
        let range = node
            .first_token()
            .map_or_else(|| node.text_range(), |t| t.text_range());
        let repeated = self.seen.get(rank).copied().unwrap_or(false);
        if let Some(seen) = self.seen.get_mut(rank) {
            *seen = true;
        }
        let allowed = match self.profile {
            Profile::Rule => matches!(kind, K::FROM_CLAUSE | K::WHERE_CLAUSE),
            Profile::Exception => kind == K::WHERE_CLAUSE,
            Profile::Search => true,
        };
        if !allowed {
            let message = if self.profile == Profile::Rule {
                format!("`{name}` is not part of a detection rule, which is `from` and `where`")
            } else {
                format!("`{name}` is not part of an exception, which is one `where`")
            };
            self.error(codes::LEQL_CLAUSE_IN_RULE, message, range);
            return;
        }
        if self.profile == Profile::Search && kind == K::FROM_CLAUSE {
            self.error(
                codes::LEQL_PARSE_ERROR,
                "a search has no `from`: Log Search searches the log sets you select",
                range,
            );
            return;
        }
        if repeated {
            self.error(
                codes::LEQL_CLAUSE_ORDER,
                format!("`{name}` is written twice"),
                range,
            );
        } else if self.last_rank.is_some_and(|last| rank < last) {
            let message = if kind == K::FROM_CLAUSE {
                "`from` comes first".to_owned()
            } else {
                format!("`{name}` is out of order: Rapid7 reads {ORDER}")
            };
            self.error(codes::LEQL_CLAUSE_ORDER, message, range);
        }
        self.last_rank = self.last_rank.max(Some(rank));
    }

    /// Two operands of one AND with no `AND` between them. `a NOT b` is Rapid7's "NOT" operator.
    fn implicit_and(&mut self, node: &SyntaxNode) {
        let mut operand_before = false;
        for element in node.children_with_tokens() {
            match element {
                NodeOrToken::Node(operand) => {
                    if operand_before && operand.kind() != K::NOT_EXPR {
                        self.error(
                            codes::LEQL_IMPLICIT_AND,
                            "two conditions with no `AND` or `OR` between them: a detection \
                             rule writes it",
                            operand.text_range(),
                        );
                    }
                    operand_before = true;
                }
                NodeOrToken::Token(token) if token.kind() == K::AND_KW => operand_before = false,
                NodeOrToken::Token(_) => {}
            }
        }
    }

    fn negation(&mut self, op: &ast::Operator) {
        let (Some(negation), Some(symbol)) = (op.negation(), op.symbol()) else {
            return;
        };
        let family = symbol.kind() >= K::IN_KW && symbol.kind() <= K::ISTARTS_WITH_ANY_KW;
        let bang = negation.kind() == K::BANG;
        if bang == family {
            let message = if bang {
                format!(
                    "write `NOT {}`: `!` goes before `=`, `>` and `<`",
                    symbol.text()
                )
            } else {
                format!(
                    "`NOT` goes before the text and list operators: write `!{}`",
                    symbol.text().trim_start_matches('!')
                )
            };
            self.error(codes::LEQL_BAD_NEGATION, message, op.syntax().text_range());
        }
    }

    fn function(&mut self, call: &ast::FunctionCall) {
        if let Some(token) = call.percentile().and_then(|l| l.text())
            && !token
                .text()
                .parse::<f64>()
                .is_ok_and(|n| n > 0.0 && n <= 100.0)
        {
            self.error(
                codes::LEQL_PARSE_ERROR,
                "a percentile is a number above 0 and at most 100",
                token.text_range(),
            );
        }
        if let Some(key) = call.key() {
            self.key(&key);
        }
    }

    /// A regular expression: its flags, its syntax, and the keys its named groups extract.
    fn regex(&mut self, text: &str, range: TextRange) {
        let Some((pattern, flags)) = text.strip_prefix('/').and_then(|t| t.rsplit_once('/')) else {
            return;
        };
        for part in pattern.split("(?").skip(1) {
            let name = part
                .strip_prefix("P<")
                .or_else(|| part.strip_prefix('<'))
                .and_then(|n| n.split_once('>'));
            if let Some((name, _)) = name {
                self.captures.insert(name.to_owned());
            }
        }
        if let Some(flag) = flags.chars().find(|&c| c != 'i') {
            self.error(
                codes::LEQL_BAD_REGEX,
                format!("a regular expression takes the flag `i` only, not `{flag}`"),
                range,
            );
        } else if let Some(why) = re2_refusal(pattern) {
            self.error(
                codes::LEQL_BAD_REGEX,
                format!("RE2 refuses this regular expression: {why}"),
                range,
            );
        }
    }

    fn condition(&mut self, condition: &ast::Condition) {
        let Some(list) = condition.keys() else {
            return;
        };
        let keys: Vec<Vec<&Key>> = list.keys().map(|k| self.key(&k)).collect();
        let Some(op) = condition
            .operator()
            .and_then(|o| o.symbol())
            .map(|t| t.kind())
        else {
            return;
        };
        let loose = condition.loose_modifier().is_some();
        let mut values = Vec::new();
        if let Some(value) = condition.value() {
            written(value, false, &mut values);
        }
        for known in keys.iter().filter(|k| !k.is_empty()) {
            if !self.types(known, op, &values) {
                self.values(known, op, &values, loose);
            }
        }
    }

    /// `leql_type_mismatch`: whether one was found. A key two event types type differently
    /// passes when any of them takes the condition.
    fn types(&mut self, keys: &[&Key], op: K, values: &[Written]) -> bool {
        let Some(severity) = self.scope.as_ref().map(|s| s.severity) else {
            return false;
        };
        let Some(first) = keys.first() else {
            return false;
        };
        let ordering = matches!(
            op,
            K::LT
                | K::LT_EQ
                | K::GT
                | K::GT_EQ
                | K::NOT_LT
                | K::NOT_LT_EQ
                | K::NOT_GT
                | K::NOT_GT_EQ
        );
        let equality = matches!(op, K::EQ | K::NEQ | K::IN_KW | K::IIN_KW);
        let name = shorten(&first.path);
        let mut found = false;
        if ordering
            && keys
                .iter()
                .all(|k| matches!(k.kind, KeyType::Text | KeyType::Address | KeyType::Boolean))
            && let Some(value) = values.first()
        {
            self.push(
                codes::LEQL_TYPE_MISMATCH,
                severity,
                format!("`{name}` holds text: `>` and `<` compare numbers"),
                value.range,
            );
            return true;
        }
        let number = keys.iter().all(|k| k.kind == KeyType::Number);
        for value in values {
            let message = if value.kind == WrittenKind::Ip
                && keys.iter().all(|k| {
                    matches!(
                        k.kind,
                        KeyType::Text | KeyType::Number | KeyType::Boolean | KeyType::Datetime
                    )
                }) {
                format!("`{name}` is not an address: `IP()` matches addresses")
            } else if number
                && (equality || ordering)
                && value.kind == WrittenKind::Literal
                && value.text != "null"
                && value.text.parse::<f64>().is_err()
            {
                format!("`{name}` holds a number, not `{}`", shorten(&value.text))
            } else {
                continue;
            };
            found = true;
            self.push(codes::LEQL_TYPE_MISMATCH, severity, message, value.range);
        }
        found
    }

    /// `leql_unknown_value`: a value outside a closed list.
    fn values(&mut self, keys: &[&'c Key], op: K, values: &[Written], loose: bool) {
        let Some(severity) = self.scope.as_ref().map(|s| s.severity) else {
            return;
        };
        if keys.iter().any(|k| k.values.is_empty()) {
            return;
        }
        let listed: BTreeSet<&str> = keys
            .iter()
            .flat_map(|k| k.values.iter().map(String::as_str))
            .collect();
        let (test, sensitive): (Test, bool) = match op {
            K::EQ | K::NEQ | K::IN_KW => (Test::Equals, true),
            K::IIN_KW => (Test::Equals, false),
            K::CONTAINS_KW | K::CONTAINS_ANY_KW | K::CONTAINS_ALL_KW => (Test::Contains, true),
            K::ICONTAINS_KW | K::ICONTAINS_ANY_KW | K::ICONTAINS_ALL_KW => (Test::Contains, false),
            K::STARTS_WITH_KW | K::STARTS_WITH_ANY_KW => (Test::Starts, true),
            K::ISTARTS_WITH_KW | K::ISTARTS_WITH_ANY_KW => (Test::Starts, false),
            _ => return,
        };
        // `loose` is a partial match in any case.
        let (test, sensitive) = if loose {
            (Test::Contains, false)
        } else {
            (test, sensitive)
        };
        let fold = |s: &str, sensitive: bool| {
            if sensitive {
                s.to_owned()
            } else {
                s.to_lowercase()
            }
        };
        let passes = |value: &Written, listed: &str| {
            let sensitive = sensitive && !value.nocase;
            let (have, want) = (fold(listed, sensitive), fold(&value.text, sensitive));
            match test {
                Test::Equals => have == want,
                Test::Contains => have.contains(&want),
                Test::Starts => have.starts_with(&want),
            }
        };
        let literals: Vec<&Written> = values
            .iter()
            .filter(|v| v.kind == WrittenKind::Literal && v.text != "null")
            .collect();
        let name = keys.first().map_or("", |k| k.path.as_str()).to_owned();
        let all = matches!(op, K::CONTAINS_ALL_KW | K::ICONTAINS_ALL_KW);
        for value in &literals {
            if listed.iter().any(|l| passes(value, l)) {
                continue;
            }
            let near = suggest::closest(&value.text, listed.iter().copied());
            let hint = near.map_or_else(
                || {
                    let some: Vec<&str> = listed.iter().copied().take(8).collect();
                    format!(": it takes {}", some.join(", "))
                },
                |n| format!(": did you mean `{n}`?"),
            );
            self.findings.push(Finding {
                code: codes::LEQL_UNKNOWN_VALUE,
                severity,
                message: format!(
                    "`{}` is not a value of `{}`{hint}",
                    shorten(&value.text),
                    shorten(&name)
                ),
                span: span(value.range),
                suggestion: near.map(str::to_owned),
            });
        }
        if all
            && literals.len() > 1
            && literals.iter().all(|v| listed.iter().any(|l| passes(v, l)))
            && !listed.iter().any(|l| literals.iter().all(|v| passes(v, l)))
            && let Some(first) = literals.first()
        {
            self.push(
                codes::LEQL_UNKNOWN_VALUE,
                severity,
                format!("no value of `{}` contains all of these", shorten(&name)),
                first.range,
            );
        }
    }
}

#[derive(Clone, Copy)]
enum Test {
    Equals,
    Contains,
    Starts,
}

/// The values written in `value`. A list holds no list, so this recurses once at most.
fn written(value: ast::Value, nocase: bool, out: &mut Vec<Written>) {
    let mut push = |text: String, range: TextRange, kind| {
        out.push(Written {
            text,
            range,
            nocase,
            kind,
        });
    };
    match value {
        ast::Value::Literal(literal) => {
            if let Some(token) = literal.text() {
                push(
                    unquote(token.text()),
                    token.text_range(),
                    WrittenKind::Literal,
                );
            }
        }
        ast::Value::Regex(n) => push(String::new(), n.syntax().text_range(), WrittenKind::Other),
        ast::Value::Variable(n) => push(String::new(), n.syntax().text_range(), WrittenKind::Other),
        ast::Value::IpCall(n) => push(String::new(), n.syntax().text_range(), WrittenKind::Ip),
        ast::Value::NocaseCall(n) => {
            if let Some(inner) = n.value()
                && matches!(inner, ast::Value::Literal(_))
            {
                written(inner, true, out);
            }
        }
        ast::Value::List(list) => {
            for item in list.values() {
                if !matches!(item, ast::Value::List(_)) {
                    written(item, nocase, out);
                }
            }
        }
    }
}

/// Why RE2 does not take `pattern`.
fn re2_refusal(pattern: &str) -> Option<String> {
    let chars: Vec<char> = pattern.chars().collect();
    let mut rewritten = String::new();
    if re2::check(&chars, Dialect::YARAL, &mut rewritten).is_err() {
        return Some("it is not RE2 syntax".to_owned());
    }
    match regex_syntax::Parser::new().parse(&rewritten) {
        Ok(_) => None,
        Err(regex_syntax::Error::Parse(e)) => Some(e.kind().to_string()),
        Err(regex_syntax::Error::Translate(e)) => Some(e.kind().to_string()),
        Err(_) => Some("it does not parse".to_owned()),
    }
}

/// `60`, or `30m`.
fn is_timeslice(text: &str) -> bool {
    match text.strip_suffix(['s', 'm', 'h', 'd']) {
        Some(n) => n.parse::<u64>().is_ok_and(|n| n > 0),
        None => text
            .parse::<u32>()
            .is_ok_and(|n| (1..=MAX_TIMESLICES).contains(&n)),
    }
}

/// An IPv4 block `a.b.c.d/n`, `n` from 1 to 32.
fn is_cidr(text: &str) -> bool {
    text.split_once('/').is_some_and(|(address, prefix)| {
        address.parse::<std::net::Ipv4Addr>().is_ok()
            && prefix.bytes().all(|b| b.is_ascii_digit())
            && prefix.parse::<u8>().is_ok_and(|n| (1..=32).contains(&n))
    })
}
