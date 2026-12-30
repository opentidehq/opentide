//! The checks of the LEQL spec and each token's highlight, in one walk over the tree (ADR 0014
//! §5a): [`walk`] visits each element once, in preorder. A node's checks read its direct
//! children through the typed AST of `leql.ungram`.
//!
//! Verus: out of scope (rule 1): the diagnostics, one test each

use crate::ast;
use crate::catalog::{Catalog, EventType, Key, KeyType, Lookup};
use crate::closed::{self, Listed, Sought, Test, Verdict};
use crate::highlight::capture;
use crate::parser::CLAUSES;
use crate::syntax::{SyntaxKind as K, SyntaxNode, SyntaxToken};
use crate::{Context, Finding, Profile};
use crate::{number, quoted};
use opentide_core::re2::{self, Dialect};
use opentide_core::{ByteSpan, Severity, codes, suggest};
use opentide_highlight::Capture;
use opentide_parse::ast::AstNode;
use opentide_parse::{Ancestors, walk_once};
use rowan::{NodeOrToken, TextRange};
use std::collections::BTreeSet;

/// `groupby` takes at most this many keys.
const MAX_GROUPBY_KEYS: usize = 5;
/// How many unknown keys get a suggestion: each costs a search of every key.
const MAX_SUGGESTIONS: usize = 16;
/// The order of the clauses in Rapid7's reference.
const ORDER: &str = "where, groupby, calculate, having, sort, limit, timeslice";

/// The ranks of the clauses in [`CLAUSES`].
const FROM: usize = 0;
const SELECT: usize = 1;
const WHERE: usize = 2;
const GROUPBY: usize = 3;
const CALCULATE: usize = 4;

pub(crate) fn span(range: TextRange) -> ByteSpan {
    ByteSpan::new(range.start().into(), range.end().into())
}

/// The text a quoted string or an unquoted value stands for.
pub(crate) fn unquote(text: &str) -> String {
    if let Some(body) = quoted::body(text) {
        return body.to_owned();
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

/// A function a `calculate` or a `having` names: its name (one per synonym), its percentile
/// and its key.
#[derive(Debug, PartialEq)]
struct Function {
    name: String,
    percentile: Option<f64>,
    key: Option<String>,
}

impl Function {
    fn of(call: &ast::FunctionCall) -> Option<Self> {
        let name = call
            .syntax()
            .children_with_tokens()
            .filter_map(NodeOrToken::into_token)
            .find(|t| t.kind() == K::FUNCTION_NAME)?
            .text()
            .to_ascii_lowercase();
        let name = match name.as_str() {
            "pctl" => "percentile".to_owned(),
            "standarddeviation" => "sd".to_owned(),
            _ => name,
        };
        Some(Self {
            percentile: call
                .percentile()
                .and_then(|l| l.text())
                .and_then(|t| t.text().parse().ok()),
            key: call.key().and_then(|k| k.name()).map(|t| unquote(t.text())),
            name,
        })
    }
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
    /// The event types the query's keys are read against; empty when none is known.
    events: Vec<&'c EventType>,
    catalog: Option<&'c Catalog>,
    /// Whether the query has something the catalogue would be asked, and where.
    asked: Option<TextRange>,
    /// `from` names no event type of the catalogue: said, and its keys are not checked.
    unknown_event: bool,
    /// Keys a regular expression's named groups extract.
    captures: BTreeSet<String>,
    unknown: Vec<(String, TextRange)>,
    last_rank: Option<usize>,
    seen: [bool; 9],
    /// Whether a `where` tests a key.
    tests_key: bool,
    /// The `IP(…)` written on its own: what stands inside says nothing more.
    bare_ip: Vec<TextRange>,
    calculated: Vec<Function>,
    having: Vec<(Function, TextRange)>,
}

/// Walks `root` once: the findings of the checks under `ctx`, and each token's highlight
/// capture handed to `highlight` in document order.
pub(crate) fn walk(
    root: &SyntaxNode,
    ctx: &Context<'_>,
    highlight: impl FnMut(ByteSpan, Capture),
) -> Vec<Finding> {
    pass(root, ctx, highlight).finish()
}

/// The pass of [`walk`] over the tree, before what only its end can say.
// unproved(no-promise): what each node adds is the checks' own, held by their tests
fn pass<'c>(
    root: &SyntaxNode,
    ctx: &Context<'c>,
    mut highlight: impl FnMut(ByteSpan, Capture),
) -> Walker<'c> {
    let mut w = Walker {
        profile: ctx.profile,
        findings: Vec::new(),
        events: Vec::new(),
        catalog: ctx.catalog,
        asked: None,
        unknown_event: false,
        captures: BTreeSet::new(),
        unknown: Vec::new(),
        last_rank: None,
        seen: [false; 9],
        tests_key: false,
        bare_ip: Vec::new(),
        calculated: Vec::new(),
        having: Vec::new(),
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
    w
}

/// [`crate::unknown_keys`] over a tree that parses.
// unproved(vendor): whether a key is one of an event type's is Rapid7's schema's to say
pub(crate) fn other_keys(
    root: &SyntaxNode,
    ctx: &Context<'_>,
    keys: &[&str],
) -> Vec<(usize, Finding)> {
    let mut w = pass(root, ctx, |_, _| {});
    w.findings.clear();
    w.unknown.clear();
    let mut places = Vec::new();
    for (place, written) in keys.iter().enumerate() {
        let name = unquote(written);
        if name.starts_with('#') || w.captures.contains(&name) || w.events.is_empty() {
            continue;
        }
        let (known, open) = w.lookup(&name);
        if known.is_empty() && !open {
            places.push(place);
            w.unknown.push((name, TextRange::empty(0.into())));
        }
    }
    w.unknown_keys();
    places.into_iter().zip(w.findings).collect()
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

    fn warning(&mut self, code: &'static str, message: impl Into<String>, range: TextRange) {
        self.push(code, Severity::Warning, message.into(), range);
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
            if let Some(event) = catalog.event_type(&name) {
                self.events = vec![event];
                return;
            }
            self.unknown_event = true;
            let near = suggest::closest(&name, catalog.event_type_names());
            let hint = near.map_or_else(String::new, |n| format!(": did you mean `{n}`?"));
            self.findings.push(Finding {
                code: codes::LEQL_UNKNOWN_EVENT_TYPE,
                severity: Severity::Warning,
                message: format!(
                    "the catalogue has no event type `{}`, so its keys are not checked{hint}",
                    shorten(&name)
                ),
                span: span(token.text_range()),
                suggestion: near.map(str::to_owned),
            });
            return;
        }
        self.events = if ctx.event_types.is_empty() {
            if ctx.profile == Profile::Search {
                catalog.data().event_types.iter().collect()
            } else {
                Vec::new()
            }
        } else {
            ctx.event_types
                .iter()
                .filter_map(|name| catalog.event_type(name))
                .collect()
        };
    }

    fn finish(mut self) -> Vec<Finding> {
        let start = TextRange::empty(0.into());
        match self.profile {
            Profile::Rule => {
                if !self.seen[FROM] {
                    self.error(
                        codes::LEQL_RULE_NEEDS_FROM,
                        "a detection rule starts with `from(event_type = …)`",
                        start,
                    );
                }
                if !self.tests_key {
                    self.error(
                        codes::LEQL_RULE_NEEDS_WHERE,
                        "a detection rule needs a `where(…)` that tests a key",
                        start,
                    );
                }
            }
            Profile::Exception => {
                if !self.tests_key {
                    self.error(
                        codes::LEQL_RULE_NEEDS_WHERE,
                        "an exception is one `where(…)` that tests a key",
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
        self.havings();
        self.unknown_keys();
        if let Some(range) = self.asked {
            let why = if self.catalog.is_none() {
                Some("no Rapid7 catalogue is synced")
            } else if self.events.is_empty()
                && !self.unknown_event
                // A rule with no `from` has its error.
                && (self.profile != Profile::Rule || self.seen[FROM])
            {
                Some("the event type is not known here")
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
        // What stands inside an `IP(…)` written on its own is that one mistake.
        let bare = std::mem::take(&mut self.bare_ip);
        self.findings.retain(|f| {
            !matches!(
                f.code,
                codes::LEQL_KEYWORD_IN_RULE | codes::LEQL_IMPLICIT_AND
            ) || !bare.iter().any(|r| {
                f.span.start >= usize::from(r.start()) && f.span.start < usize::from(r.end())
            })
        });
        self.findings
            .sort_by_key(|f| (f.span.start, f.span.end, f.code));
        self.findings
    }

    /// `leql_having`: each function with a key that a `having` names is one the query
    /// calculates. `count` and `bytes` need no `calculate`, as Rapid7's own
    /// `groupby(user) having(count>15)` shows.
    fn havings(&mut self) {
        if self.profile != Profile::Search {
            return;
        }
        for (function, range) in std::mem::take(&mut self.having) {
            if function.key.is_some() && !self.calculated.contains(&function) {
                self.error(
                    codes::LEQL_HAVING,
                    format!(
                        "`having` tests `{}`, which the query does not calculate: add the \
                         same function in `calculate(…)`",
                        function.name
                    ),
                    range,
                );
            }
        }
    }

    fn unknown_keys(&mut self) {
        let unknown = std::mem::take(&mut self.unknown);
        if unknown.is_empty() {
            return;
        }
        let events = self.events.clone();
        let names: Vec<&'c str> = events
            .iter()
            .flat_map(|e| &e.keys)
            .flat_map(|k| {
                std::iter::once(k.path.as_str()).chain(k.aliases.iter().map(String::as_str))
            })
            .collect();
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
                severity: Severity::Warning,
                message: format!("`{}` is not a key of {target}{hint}", shorten(&name)),
                span: span(range),
                suggestion: near.map(str::to_owned),
            });
        }
    }

    /// What the event types say of the key `name`: the catalogue's keys it names, and whether
    /// it stands below an open subtree of one.
    fn lookup(&self, name: &str) -> (Vec<&'c Key>, bool) {
        let mut known = Vec::new();
        let mut open = false;
        for &event in &self.events {
            match event.lookup(name) {
                Lookup::Known(keys) => known.extend(keys),
                Lookup::Open => open = true,
                Lookup::Unknown => {}
            }
        }
        (known, open)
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
        if self.events.is_empty() {
            return Vec::new();
        }
        let (known, open) = self.lookup(&name);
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
            K::AND_EXPR if self.profile != Profile::Search => self.implicit_and(node),
            K::OR_EXPR => self.not_precedence(node),
            K::KEYWORD_SEARCH => self.keyword(node),
            K::LOOSE_MODIFIER if self.profile == Profile::Rule => self.warning(
                codes::LEQL_LOOSE_IN_RULE,
                "Rapid7 documents `loose` for searches, not for detection rules",
                node.text_range(),
            ),
            K::OPERATOR => {
                if let Some(op) = ast::Operator::cast(node.clone()) {
                    self.negation(&op);
                }
            }
            K::CONDITION => {
                self.tests_key = true;
                if let Some(condition) = ast::Condition::cast(node.clone()) {
                    self.condition(&condition);
                }
            }
            K::PRESENCE => {
                self.tests_key = true;
                if let Some(key) = ast::Presence::cast(node.clone()).and_then(|p| p.key()) {
                    self.key(&key);
                }
            }
            K::KEY_COMPARISON => {
                self.tests_key = true;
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
                    self.function(&call, parent);
                }
            }
            K::HAVING_CLAUSE => self.having_value(node),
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
                        if number::integer(token.text()).is_none_or(|n| n <= 0) {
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
                    && number::timeslice(token.text()).is_none()
                {
                    self.error(
                        codes::LEQL_TIMESLICE,
                        format!(
                            "`timeslice` takes 1 to {} intervals, or a duration such as `30m` \
                             (s, m, h, d)",
                            number::MAX_INTERVALS
                        ),
                        token.text_range(),
                    );
                }
            }
            K::IP_CALL => {
                if let Some(token) = ast::IpCall::cast(node.clone())
                    .and_then(|c| c.block())
                    .and_then(|l| l.text())
                    && number::cidr(&unquote(token.text())).is_none()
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

    /// A term with no key. `IP(…)` on its own is its own mistake.
    fn keyword(&mut self, node: &SyntaxNode) {
        let Some(token) = node.first_token() else {
            return;
        };
        if token.kind() == K::WORD && token.text().eq_ignore_ascii_case("ip") {
            let mut after = std::iter::successors(token.next_token(), SyntaxToken::next_token)
                .skip_while(|t| t.kind() == K::WHITESPACE);
            if after.next().is_some_and(|t| t.kind() == K::L_PAREN) {
                let mut open = 1_usize;
                let close = after.find(|t| {
                    match t.kind() {
                        K::L_PAREN => open += 1,
                        K::R_PAREN => open -= 1,
                        _ => {}
                    }
                    open == 0
                });
                let end = close.map_or_else(|| token.text_range(), |t| t.text_range());
                let range = token.text_range().cover(end);
                self.error(
                    codes::LEQL_BAD_CIDR,
                    "`IP()` stands only as the value of a key, such as `source_ip = IP(10.0.0.0/8)`",
                    range,
                );
                self.bare_ip.push(range);
                return;
            }
        }
        if self.profile != Profile::Search {
            self.error(
                codes::LEQL_KEYWORD_IN_RULE,
                "a detection rule cannot search by keyword: test a key, such as `key = value`",
                node.text_range(),
            );
        }
    }

    /// `NOT` in an operand of an `OR` that another operand follows: no parentheses say which
    /// binds first.
    fn not_precedence(&mut self, node: &SyntaxNode) {
        let mut operands = node.children().peekable();
        while let Some(operand) = operands.next() {
            if operands.peek().is_none() {
                return;
            }
            let negated = match operand.kind() {
                K::NOT_EXPR => Some(operand),
                K::AND_EXPR => operand.children().find(|c| c.kind() == K::NOT_EXPR),
                _ => None,
            };
            if let Some(negated) = negated {
                self.warning(
                    codes::LEQL_NOT_PRECEDENCE,
                    "Rapid7 does not say whether `NOT` binds before `OR`: add parentheses",
                    negated.text_range(),
                );
            }
        }
    }

    /// `having` compares with a number.
    fn having_value(&mut self, node: &SyntaxNode) {
        let Some(value) = ast::HavingClause::cast(node.clone()).and_then(|h| h.value()) else {
            return;
        };
        let number = match &value {
            ast::Value::Literal(literal) => literal
                .text()
                .is_some_and(|t| t.text().parse::<f64>().is_ok_and(f64::is_finite)),
            _ => false,
        };
        if !number {
            self.error(
                codes::LEQL_PARSE_ERROR,
                "`having` compares with a number",
                value.syntax().text_range(),
            );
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
        let first = self.seen == [false; 9];
        if let Some(seen) = self.seen.get_mut(rank) {
            *seen = true;
        }
        let allowed = match self.profile {
            Profile::Rule => matches!(rank, FROM | WHERE),
            Profile::Exception => rank == WHERE,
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
        if repeated && matches!(rank, FROM | SELECT | WHERE) {
            self.error(
                codes::LEQL_PARSE_ERROR,
                format!("a query has one `{name}`"),
                range,
            );
            return;
        }
        if rank == SELECT {
            if !first {
                self.error(codes::LEQL_SELECT, "`select` is the first clause", range);
            }
        } else if matches!(rank, GROUPBY | CALCULATE) && self.seen[SELECT] {
            self.error(
                codes::LEQL_SELECT,
                format!("`select` cannot be used with `{name}`"),
                range,
            );
        }
        if rank == FROM {
            if self.seen[WHERE] {
                self.error(
                    codes::LEQL_PARSE_ERROR,
                    "`from` comes before `where`",
                    range,
                );
            }
            return;
        }
        if rank == SELECT {
            return;
        }
        if repeated {
            self.warning(
                codes::LEQL_CLAUSE_ORDER,
                format!("`{name}` is written twice"),
                range,
            );
        } else if self.last_rank.is_some_and(|last| rank < last) {
            self.warning(
                codes::LEQL_CLAUSE_ORDER,
                format!("`{name}` is out of the reference's order: {ORDER}"),
                range,
            );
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

    fn function(&mut self, call: &ast::FunctionCall, parent: Option<K>) {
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
        if let Some(function) = Function::of(call) {
            if parent == Some(K::HAVING_CLAUSE) {
                self.having.push((function, call.syntax().text_range()));
            } else {
                self.calculated.push(function);
            }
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
        let name = shorten(&first.path);
        if ordering
            && keys
                .iter()
                .all(|k| matches!(k.kind, KeyType::Text | KeyType::Address | KeyType::Boolean))
            && let Some(value) = values.first()
        {
            self.warning(
                codes::LEQL_TYPE_MISMATCH,
                format!("`{name}` holds text: `>` and `<` compare numbers"),
                value.range,
            );
            return true;
        }
        let not_address = keys.iter().all(|k| {
            matches!(
                k.kind,
                KeyType::Text | KeyType::Number | KeyType::Boolean | KeyType::Datetime
            )
        });
        let mut found = false;
        for value in values {
            if value.kind == WrittenKind::Ip && not_address {
                found = true;
                self.warning(
                    codes::LEQL_TYPE_MISMATCH,
                    format!("`{name}` is not an address: `IP()` matches addresses"),
                    value.range,
                );
            }
        }
        found
    }

    /// `leql_unknown_value` and `leql_value_case`: a value against a closed list
    /// ([`closed::verdict`]).
    fn values(&mut self, keys: &[&'c Key], op: K, values: &[Written], loose: bool) {
        if keys.is_empty() || keys.iter().any(|k| k.values.is_empty()) {
            return;
        }
        let (test, ignore_case) = match op {
            K::EQ | K::NEQ | K::IN_KW => (Test::Equals, false),
            K::IIN_KW => (Test::Equals, true),
            K::CONTAINS_KW | K::CONTAINS_ANY_KW | K::CONTAINS_ALL_KW => (Test::Contains, false),
            K::ICONTAINS_KW | K::ICONTAINS_ANY_KW | K::ICONTAINS_ALL_KW => (Test::Contains, true),
            K::STARTS_WITH_KW | K::STARTS_WITH_ANY_KW => (Test::Starts, false),
            K::ISTARTS_WITH_KW | K::ISTARTS_WITH_ANY_KW => (Test::Starts, true),
            _ => return,
        };
        // `loose` is a partial match in any case.
        let (test, ignore_case) = if loose {
            (Test::Contains, true)
        } else {
            (test, ignore_case)
        };
        let names: BTreeSet<&str> = keys
            .iter()
            .flat_map(|k| k.values.iter().map(String::as_str))
            .collect();
        let listed: Vec<Listed> = names
            .iter()
            .map(|&v| Listed {
                written: v.to_owned(),
                lower: v.to_lowercase(),
            })
            .collect();
        let name = keys.first().map_or("", |k| k.path.as_str()).to_owned();
        // Rapid7 documents the case rule of `=` and `IN` nowhere.
        let warns = matches!(op, K::EQ | K::IN_KW);
        for value in values {
            if value.kind != WrittenKind::Literal || value.text == "null" {
                continue;
            }
            let sought = Sought {
                written: value.text.clone(),
                lower: value.text.to_lowercase(),
            };
            match closed::verdict(&listed, &sought, test, ignore_case || value.nocase, warns) {
                Verdict::Listed => continue,
                Verdict::OtherCase => {
                    let held = listed.iter().find(|l| l.lower == sought.lower);
                    let held = held.map(|l| l.written.clone());
                    self.findings.push(Finding {
                        code: codes::LEQL_VALUE_CASE,
                        severity: Severity::Warning,
                        message: format!(
                            "`{}` is listed for `{}` only in another letter case, and Rapid7 \
                             does not say whether `{}` folds case",
                            shorten(&value.text),
                            shorten(&name),
                            if op == K::EQ { "=" } else { "IN" }
                        ),
                        span: span(value.range),
                        suggestion: held,
                    });
                    continue;
                }
                Verdict::Unlisted => {}
            }
            let near = suggest::closest(&value.text, names.iter().copied());
            let hint = near.map_or_else(
                || {
                    let some: Vec<&str> = names.iter().copied().take(8).collect();
                    format!(": it takes {}", some.join(", "))
                },
                |n| format!(": did you mean `{n}`?"),
            );
            self.findings.push(Finding {
                code: codes::LEQL_UNKNOWN_VALUE,
                severity: Severity::Error,
                message: format!(
                    "`{}` is not a value of `{}`{hint}",
                    shorten(&value.text),
                    shorten(&name)
                ),
                span: span(value.range),
                suggestion: near.map(str::to_owned),
            });
        }
    }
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
    if re2::check(&chars, Dialect::LEQL, &mut rewritten).is_err() {
        return Some("it is not RE2 syntax".to_owned());
    }
    match regex_syntax::Parser::new().parse(&rewritten) {
        Ok(_) => None,
        Err(regex_syntax::Error::Parse(e)) => Some(e.kind().to_string()),
        Err(regex_syntax::Error::Translate(e)) => Some(e.kind().to_string()),
        Err(_) => Some("it does not parse".to_owned()),
    }
}
