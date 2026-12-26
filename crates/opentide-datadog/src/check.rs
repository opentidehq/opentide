//! The checks of RFC §6.7 and the highlight of §6.8, in one walk over the tree (ADR 0014 §5a):
//! [`walk`] visits each element once, in preorder, runs the checks of a node when it enters it
//! and those of a token when it meets it, and hands each token's capture to the highlight.
//!
//! Every check reads the element it is at, its direct children (through the typed AST of
//! `datadog.ungram`, [`crate::ast`]) or its ancestors' kinds (kept on one stack), never the
//! whole tree again, so the walk is linear in the tree.

use crate::ast;
use crate::highlight::capture;
use crate::lexer::is_number;
use crate::ocsf;
use crate::syntax::{Lang, SyntaxKind as K, SyntaxNode, SyntaxToken};
use opentide_core::{ByteSpan, Severity, codes};
use opentide_highlight::Capture;
use opentide_parse::ast::AstNode;
use opentide_parse::{Ancestors, walk_once};
use rowan::{NodeOrToken, TextRange};
use vstd::prelude::*;

/// Where a query runs (RFC §6.1). Cloud SIEM rules and Logs Search do not take the same syntax
/// (the probes of #1918): each profile follows its API.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum Profile {
    /// A detection rule's `queries[].query`: `*:term` is an error (Datadog refuses it in a
    /// rule), and the forms a rule takes but never matches are warnings (`#name`, a duration
    /// unit in a comparison, a CIDR block written as a value).
    Rule,
    /// A `.datadog` file, a hunt search, `opentide query`: Logs Search, which takes `*:term` and
    /// refuses an open range bound (`[443 TO *]`).
    #[default]
    Search,
}

/// One finding of a check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Finding {
    /// Its `datadog_*` code.
    pub code: &'static str,
    /// Its severity (RFC §6.7).
    pub severity: Severity,
    /// What it says.
    pub message: String,
    /// Where it is, in bytes.
    pub span: ByteSpan,
    /// The text that replaces the span to fix it, when the check knows it (an OCSF near miss).
    pub suggestion: Option<String>,
}

/// The precedence every finding that depends on it states (RFC §6.5): settled on rules and
/// Logs Search alike by the probes of #1918.
const PRECEDENCE_NOTE: &str = "AND, written or implied, binds tighter than OR";

/// The comparison operators.
const COMPARE: [K; 4] = [K::GT, K::GT_EQ, K::LT, K::LT_EQ];

/// Walks `root` once: the findings of the checks for `profile`, and each token's highlight
/// capture handed to `highlight` in document order.
pub(crate) fn walk(
    root: &SyntaxNode,
    source: &str,
    profile: Profile,
    mut highlight: impl FnMut(ByteSpan, Capture),
) -> Vec<Finding> {
    let mut w = Walker {
        source,
        profile,
        findings: Vec::new(),
        term: TermFlags::default(),
        tags_field: false,
        curly_open: false,
    };
    let mut ancestors: Ancestors<K> = Ancestors::default();
    walk_once(root, |element, depth| {
        count_visit();
        let above = ancestors.at(depth);
        match element {
            NodeOrToken::Node(node) => {
                w.node(&node, above.last().copied());
                ancestors.push(node.kind());
            }
            NodeOrToken::Token(token) => {
                let parent = above.last().copied().unwrap_or(K::QUERY);
                w.token(&token, parent);
                if let Some(capture) = capture(&token, parent) {
                    let range = token.text_range();
                    if !range.is_empty() {
                        highlight(span(range), capture);
                    }
                }
            }
        }
    });
    w.findings
}

/// The checks that fire once per term, whatever the number of pieces that set them off, and
/// what the term holds that changes how its pieces read.
#[derive(Debug, Default, Clone, Copy)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "independent once-per-term flags, reset together when a term starts"
)]
struct TermFlags {
    special: bool,
    regex: bool,
    colon: bool,
    /// `&&` or `||` touching a word was reported in this term.
    glued_reported: bool,
    /// The term holds a `*` or `?`.
    wildcard: bool,
    /// The term is a value of a value group (`env:(a OR b)`).
    group: bool,
    /// The term starts with `!` (`@a:!x`): only a value can, a clause's `!` being NOT.
    bang_first: bool,
    /// The term holds `&&` or `||` touching a word (`y&&@pb:y`): the colon it leaves in the
    /// value is what Datadog refuses, and that error says to put spaces around it.
    glued: bool,
}

struct Walker<'s> {
    source: &'s str,
    profile: Profile,
    findings: Vec<Finding>,
    term: TermFlags,
    /// Whether the last field clause entered is `tags`: its value group may name a tag
    /// (`tags:(env:prod)`), which Datadog refuses for any other field. A value group holds no
    /// field clause, so the flag holds for every term of the group.
    tags_field: bool,
    /// Whether a left curly quote is open: its closing quote is the same mistake, reported once.
    curly_open: bool,
}

impl Walker<'_> {
    fn push(&mut self, code: &'static str, severity: Severity, message: String, span: ByteSpan) {
        self.findings.push(Finding {
            code,
            severity,
            message,
            span,
            suggestion: None,
        });
    }

    fn text(&self, range: TextRange) -> &str {
        self.source
            .get(usize::from(range.start())..usize::from(range.end()))
            .unwrap_or("")
    }

    /// The checks of a node, as the walk enters it. `parent` is the kind of the node above.
    fn node(&mut self, node: &SyntaxNode, parent: Option<K>) {
        match node.kind() {
            K::OR_EXPR => {
                self.mixed_boolean(node, K::AND_EXPR);
                self.or_free_text(node);
            }
            K::VALUE_OR_EXPR => self.mixed_boolean(node, K::VALUE_AND_EXPR),
            K::AND_EXPR => self.lowercase_operators(node, ast::Expr::can_cast, false),
            K::VALUE_AND_EXPR => self.lowercase_operators(node, ast::ValueExpr::can_cast, true),
            K::TERM => {
                self.term = TermFlags::default();
                // A term under a field clause is its value (`FieldClause = Field ':' value`).
                if parent == Some(K::FIELD_CLAUSE) {
                    self.leading_minus(node);
                }
                self.term_node(node, parent);
            }
            K::COMPARISON if self.profile == Profile::Rule => self.duration_in_rule(node),
            K::FIELD_CLAUSE => {
                // The field is the clause's first child: read off the green tree, no cursor.
                let start = usize::from(node.text_range().start());
                let source = self.source;
                let field = node.green().children().next().and_then(|child| {
                    let len = usize::from(child.text_len());
                    child.as_node().and_then(|_| source.get(start..start + len))
                });
                self.tags_field = field == Some("tags");
                // Only an `@ocsf.*` field is checked: the prefix first, before any typed node.
                if field.is_some_and(|f| f.starts_with(ocsf::PREFIX)) {
                    with_ast(node, |n: ast::FieldClause| self.ocsf_clause(&n, field));
                }
            }
            K::TAG_KEY => with_ast(node, |n: ast::TagKey| self.tag_key(&n, parent)),
            K::ATTRIBUTE => self.ocsf_attribute(node),
            K::QUOTED_FIELD => self.push(
                codes::DATADOG_PIPELINES_ONLY,
                Severity::Warning,
                "a quoted field name is Observability Pipelines syntax; in log search write the \
                 field bare, escaping what needs it (`service\\.status:disabled`)"
                    .into(),
                span(node.text_range()),
            ),
            K::ALL_ATTRIBUTES if self.profile == Profile::Rule => self.push(
                codes::DATADOG_FULL_TEXT_IN_RULE,
                Severity::Error,
                "`*:term` searches every attribute, which Datadog refuses in a detection rule \
                 (`The syntax *: is not supported here`; Logs Search takes it): name the attribute"
                    .into(),
                span(node.text_range()),
            ),
            K::CALCULATED_FIELD if self.profile == Profile::Rule => self.push(
                codes::DATADOG_CALCULATED_FIELD_IN_RULE,
                Severity::Warning,
                "a calculated field (`#name`) exists in the Log Explorer only: in a real-time \
                 detection rule the clause never matches (for a tag, write it without `#`: \
                 `env:prod`)"
                    .into(),
                span(node.text_range()),
            ),
            K::CIDR_CALL => with_ast(node, |n: ast::CidrCall| self.cidr_call(&n)),
            K::CIDR_BLOCK => with_ast(node, |n: ast::CidrBlock| self.cidr_block(&n)),
            K::RANGE => {
                with_ast(node, |n: ast::Range| self.range(&n));
                if self.profile == Profile::Rule {
                    self.duration_in_rule(node);
                }
            }
            _ => {}
        }
    }

    /// `datadog_ocsf_attribute` (warning): an `@ocsf.*` attribute that is not in the OCSF schema.
    fn ocsf_attribute(&mut self, node: &SyntaxNode) {
        let range = node.text_range();
        let source = self.source;
        let text = source
            .get(usize::from(range.start())..usize::from(range.end()))
            .unwrap_or("");
        if let Some(issue) = ocsf::attribute_issue(text, range) {
            self.push_issue(issue);
        }
    }

    /// `datadog_ocsf_value` (warning): a literal that an OCSF enum attribute cannot take.
    fn ocsf_clause(&mut self, clause: &ast::FieldClause, field: Option<&str>) {
        let (Some(field), Some(value)) = (field, clause.value()) else {
            return;
        };
        if !field.starts_with(ocsf::PREFIX) {
            return;
        }
        for issue in ocsf::value_issues(field, &value, self.source) {
            self.push_issue(issue);
        }
    }

    fn push_issue(&mut self, issue: ocsf::Issue) {
        self.findings.push(Finding {
            code: issue.code,
            severity: Severity::Warning,
            message: issue.message,
            span: span(issue.range),
            suggestion: issue.suggestion,
        });
    }

    /// A field's value that starts with an unescaped `-`.
    fn leading_minus(&mut self, node: &SyntaxNode) {
        let green = node.green();
        let first = green.children().next();
        if first.is_some_and(|piece| K::from_raw(piece.kind()) == K::MINUS) {
            self.term.special = true;
            self.push(
                codes::DATADOG_UNESCAPED_SPECIAL,
                Severity::Error,
                "a value cannot start with an unescaped `-`, which Datadog reads as an \
                 exclusion: escape it (`\\-`), or put the `-` before the field"
                    .into(),
                span(node.text_range()),
            );
        }
    }

    /// A block of `CIDR(…)` that is not an IPv4 or IPv6 CIDR block.
    fn cidr_block(&mut self, block: &ast::CidrBlock) {
        let range = block.syntax().text_range();
        let text = self.text(range);
        if !is_cidr_block(text) {
            let text = shorten(text);
            self.push(
                codes::DATADOG_CIDR,
                Severity::Error,
                format!("`{text}` is not an IPv4 or IPv6 CIDR block (`10.0.0.0/8`, `fc00::/7`)"),
                span(range),
            );
        }
    }

    /// The checks of a token. `parent` is the kind of the node that holds it.
    fn token(&mut self, token: &SyntaxToken, parent: K) {
        match token.kind() {
            // `<` and `>` inside a term are literal characters (`@q:*<script*` matches
            // `a=<script>x`, `@a:a<b` matches `a<b`): only at the start of a value are they a
            // comparison (#3411).
            K::BANG if parent == K::TERM => {
                if !std::mem::replace(&mut self.term.special, true) {
                    let message = if self.term.bang_first {
                        // `@a:!x`: refused by both APIs (`no viable alternative`).
                        "a value cannot start with an unescaped `!`, which Datadog refuses: put \
                         it before the field to negate the clause (`!@a:x`), or escape it \
                         (`\\!`) to search for it"
                    } else {
                        "an unescaped `!` inside a term: Datadog reads it as NOT of what \
                         follows (`@a:foo!bar` is `@a:foo` without `bar`), so the term never \
                         matches its own text; escape it with `\\`, or quote the value"
                    };
                    self.push(
                        codes::DATADOG_UNESCAPED_SPECIAL,
                        Severity::Error,
                        message.into(),
                        span(token.text_range()),
                    );
                }
            }
            K::TILDE | K::CARET if parent == K::TERM => {
                if !std::mem::replace(&mut self.term.regex, true) {
                    self.push(
                        codes::DATADOG_REGEX,
                        Severity::Error,
                        format!(
                            "`{}` in a term: the search syntax has no regular expression, fuzzy \
                             or boost operator; escape it with `\\` to search for it",
                            token.text()
                        ),
                        span(token.text_range()),
                    );
                }
            }
            K::COLON if parent == K::TERM => self.colon_in_term(token),
            K::AMP_AMP | K::PIPE_PIPE | K::BANG => {
                let word = match token.kind() {
                    K::AMP_AMP => "`AND`",
                    K::PIPE_PIPE => "`OR`",
                    _ => "`NOT` or `-`",
                };
                self.push(
                    codes::DATADOG_SYMBOL_OPERATOR,
                    Severity::Warning,
                    format!(
                        "`{}` is read as an operator, but Datadog's docs list it among the \
                         characters to escape, not the operators: write {word}",
                        token.text()
                    ),
                    span(token.text_range()),
                );
            }
            K::MINUS
                if matches!(parent, K::NOT_EXPR | K::VALUE_NOT_EXPR)
                    && token
                        .next_token()
                        .is_some_and(|next| next.kind() == K::WHITESPACE) =>
            {
                self.push(
                    codes::DATADOG_DETACHED_OPERATOR,
                    Severity::Warning,
                    "a space after the exclusion `-`: write it against what it excludes (`-@a:b`)"
                        .into(),
                    span(token.text_range()),
                );
            }
            K::PHRASE_TOKEN if parent != K::QUOTED_FIELD => {
                if wildcard_in_phrase(token.text()) {
                    self.push(
                        codes::DATADOG_WILDCARD_IN_PHRASE,
                        Severity::Warning,
                        "a `*` or `?` inside quotes is a literal character, not a wildcard: \
                         `\"*test*\"` matches only text holding the `*` itself, so it never \
                         matches what it seems to; take the wildcard out of the quotes, escaping \
                         spaces (`*my\\ test*`)"
                            .into(),
                        span(token.text_range()),
                    );
                }
            }
            K::WORD => {
                self.curly_quotes(token);
                self.glued_operator(token, parent);
            }
            _ => {}
        }
    }

    /// Curly quotes: a pair `“…”` is one mistake, reported on its opening quote; a closing
    /// quote with none open is reported on its own.
    fn curly_quotes(&mut self, token: &SyntaxToken) {
        // Most words are plain ASCII, which holds no curly quote.
        if token.text().is_ascii() {
            return;
        }
        let mut report = false;
        for c in token.text().chars() {
            match c {
                '\u{201c}' => {
                    report = true;
                    self.curly_open = true;
                }
                '\u{201d}' if self.curly_open => self.curly_open = false,
                '\u{201d}' => report = true,
                _ => {}
            }
        }
        if report {
            self.push(
                codes::DATADOG_CURLY_QUOTE,
                Severity::Warning,
                "a curly quote is not a quote: Datadog searches the words around it as \
                 separate terms; use straight double quotes (`\"…\"`)"
                    .into(),
                span(token.text_range()),
            );
        }
    }

    /// An OR beside an AND, written or implied, with no parentheses between them: `node` is
    /// the OR, `and` the kind of an AND in it. Read off the green children, as
    /// [`Walker::range`] says why.
    fn mixed_boolean(&mut self, node: &SyntaxNode, and: K) {
        let green = node.green();
        let first = operands(green, node.text_range().start()).find(|(kind, ..)| *kind == and);
        let Some((_, first, _)) = first else {
            return;
        };
        // `shorten` reads a bounded prefix: nested ORs do not re-read their whole text.
        let group = shorten(self.text(first));
        self.push(
            codes::DATADOG_MIXED_BOOLEAN,
            Severity::Warning,
            format!(
                "OR beside AND without parentheses: `{group}` is read as one AND group \
                 ({PRECEDENCE_NOTE}); add parentheses to say which you mean"
            ),
            span(node.text_range()),
        );
    }

    /// `and`, `or`, `not` in a lower-case spelling where an operator was meant: between two
    /// clauses that are not free text, a `not` that starts the clauses before one (`not
    /// status:error`), or anywhere in a value group (`value`). `node` is the AND,
    /// whose operands are the children of a kind `is_operand` takes: read off the green tree, as
    /// [`Walker::range`] says why, and nothing is kept of the ones before.
    // unproved(pending #5283)
    fn lowercase_operators(&mut self, node: &SyntaxNode, is_operand: fn(K) -> bool, value: bool) {
        let green = node.green();
        // Whether the operand before is one that is not free text.
        let mut after_field = false;
        // A word after such an operand: a finding if the next operand is not free text either.
        let mut waiting: Option<(TextRange, &str)> = None;
        let mut first = true;
        for (kind, range, operand) in operands(green, node.text_range().start()) {
            if !is_operand(kind) {
                continue;
            }
            let free_text = matches!(kind, K::TERM | K::PHRASE);
            if let Some((range, word)) = waiting.take().filter(|_| !free_text) {
                self.lowercase_operator(range, word);
            }
            if kind == K::TERM
                && let Some(word) = lowercase_operator(operand)
            {
                if value {
                    self.lowercase_operator(range, word);
                } else if after_field || (first && word.eq_ignore_ascii_case("not")) {
                    waiting = Some((range, word));
                }
            }
            first = false;
            after_field = !free_text;
        }
    }

    fn lowercase_operator(&mut self, range: TextRange, word: &str) {
        let upper = word.to_ascii_uppercase();
        self.push(
            codes::DATADOG_LOWERCASE_OPERATOR,
            Severity::Warning,
            format!(
                "`{word}` is searched as a word, not as an operator: operators are upper case \
                 (`{upper}`)"
            ),
            span(range),
        );
    }

    /// A bare key: a dotted one is searched as a tag; `_exists_` and `_missing_` are the
    /// pipelines'. The first argument of `CIDR` must be an `@attribute`.
    fn tag_key(&mut self, key: &ast::TagKey, parent: Option<K>) {
        let range = key.syntax().text_range();
        // The key is read in place; a message's copy is made only when there is a finding.
        let source = self.source;
        let key = source
            .get(usize::from(range.start())..usize::from(range.end()))
            .unwrap_or("");
        if parent == Some(K::CIDR_CALL) {
            let text = shorten(key);
            self.push(
                codes::DATADOG_CIDR,
                Severity::Error,
                format!("`CIDR` takes an attribute first: `@{text}`"),
                span(range),
            );
            return;
        }
        if matches!(key, "_exists_" | "_missing_") {
            let text = key;
            let hint = if text == "_exists_" {
                "`@attribute:*`"
            } else {
                "`-@attribute:*`"
            };
            self.push(
                codes::DATADOG_PIPELINES_ONLY,
                Severity::Warning,
                format!("`{text}:` is Observability Pipelines syntax; in log search write {hint}"),
                span(range),
            );
            return;
        }
        if has_unescaped_dot(key) {
            let text = shorten(key);
            self.push(
                codes::DATADOG_UNKNOWN_ATTRIBUTE,
                Severity::Hint,
                format!(
                    "`{text}` is searched as a tag, not as an attribute: did you mean `@{text}`?"
                ),
                span(range),
            );
        }
    }

    /// `CIDR(…)` with no block.
    fn cidr_call(&mut self, call: &ast::CidrCall) {
        let has_field = matches!(
            call.field(),
            Some(ast::Field::Attribute(_) | ast::Field::TagKey(_))
        );
        if has_field && call.cidr_blocks().next().is_none() {
            self.push(
                codes::DATADOG_CIDR,
                Severity::Error,
                "`CIDR` takes at least one block after the attribute: `CIDR(@ip, 10.0.0.0/8)`"
                    .into(),
                span(call.syntax().text_range()),
            );
        }
    }

    /// A lower-case `to`, an inclusive bound with an exclusive one, and, in a Logs Search, an
    /// open bound.
    ///
    /// The brackets, the bounds and the `TO` are read in one pass over the range's children
    /// rather than through `Range`'s seven accessors: each accessor is a pass of its own, and
    /// rowan makes a cursor for each element a pass meets (2,696 more allocator calls on
    /// Datadog's published queries, over the throughput budget, ADR 0014).
    fn range(&mut self, range: &ast::Range) {
        let mut open = None;
        let mut close = None;
        let mut bounds: [Option<TextRange>; 2] = [None, None];
        for element in range.syntax().children_with_tokens() {
            let token = match element {
                NodeOrToken::Node(bound) => {
                    if let Some(slot) = bounds.iter_mut().find(|b| b.is_none()) {
                        *slot = Some(bound.text_range());
                    }
                    continue;
                }
                NodeOrToken::Token(token) => token,
            };
            match token.kind() {
                K::L_BRACK | K::L_BRACE => open = Some(token.kind()),
                K::R_BRACK | K::R_BRACE => close = Some(token.kind()),
                K::TO_KW if token.text() != "TO" => {
                    self.push(
                        codes::DATADOG_RANGE,
                        Severity::Error,
                        format!(
                            "`{}` in a range: `TO` is an operator in upper case only",
                            token.text()
                        ),
                        span(token.text_range()),
                    );
                }
                _ => {}
            }
        }
        let mixed = matches!(
            (open, close),
            (Some(K::L_BRACK), Some(K::R_BRACE)) | (Some(K::L_BRACE), Some(K::R_BRACK))
        );
        if mixed {
            self.push(
                codes::DATADOG_RANGE,
                Severity::Warning,
                "the range mixes an inclusive and an exclusive bound (`[ … }`), which Datadog does \
                 not document: use `[ ]` or `{ }` on both ends"
                    .into(),
                span(range.syntax().text_range()),
            );
        }
        if self.profile == Profile::Search {
            let [lower, upper] = bounds.map(|b| b.map(|r| self.text(r)));
            if let Some(message) = open_range(lower, upper, open, close) {
                self.push(
                    codes::DATADOG_RANGE,
                    Severity::Error,
                    message,
                    span(range.syntax().text_range()),
                );
            }
        }
    }

    /// The checks of a term as a whole, read off its green children: no cursor per piece, as
    /// [`Walker::range`] says why.
    fn term_node(&mut self, node: &SyntaxNode, parent: Option<K>) {
        let mut pieces = 0_usize;
        let mut first = None;
        let mut second = None;
        let mut third = None;
        let mut first_len = 0;
        let mut comparisons = 0;
        let mut colon = false;
        for child in node.green().children() {
            let NodeOrToken::Token(token) = child else {
                continue;
            };
            let kind = K::from_raw(token.kind());
            match pieces {
                0 => {
                    first = Some(kind);
                    first_len = token.text().len();
                }
                1 => second = Some(kind),
                2 => third = Some((kind, token.text())),
                _ => {}
            }
            pieces += 1;
            self.term.wildcard |= matches!(kind, K::STAR | K::QUESTION);
            self.term.glued |= kind == K::WORD && has_glued_operator(token.text());
            colon |= kind == K::COLON;
            comparisons += usize::from(COMPARE.contains(&kind));
        }
        self.term.bang_first = first == Some(K::BANG);
        self.term.group = matches!(
            parent,
            Some(K::VALUE_GROUP | K::VALUE_AND_EXPR | K::VALUE_OR_EXPR | K::VALUE_NOT_EXPR)
        );
        // The colon error stands for the operator that left the colon in the value.
        self.term.glued_reported |= self.term.glued && colon;
        let range = node.text_range();
        // Read in place, off the source the walker borrows (not off `self`).
        let source = self.source;
        let text = source
            .get(usize::from(range.start())..usize::from(range.end()))
            .unwrap_or("");
        match parent {
            Some(
                K::FIELD_CLAUSE
                | K::VALUE_GROUP
                | K::VALUE_AND_EXPR
                | K::VALUE_OR_EXPR
                | K::VALUE_NOT_EXPR,
            ) => self.value_term(node, parent, text, !self.term.wildcard && !colon),
            Some(K::COMPARISON) => {}
            _ => {
                // `@port>400`: a field, a comparison, a value, with no colon.
                let compared = second.is_some_and(|k| COMPARE.contains(&k))
                    && first == Some(K::WORD)
                    && comparisons == 1
                    && !self.term.wildcard
                    && (text.starts_with('@')
                        || pieces == 3 && third.is_some_and(|(k, t)| k == K::WORD && is_number(t)));
                if compared && pieces >= 3 {
                    let (name, rest) = text.split_at_checked(first_len).unwrap_or((text, ""));
                    let message = format!(
                        "`{}` has no `:` before its comparison: Datadog accepts it but never \
                         matches it; write `{}:{}`",
                        shorten(text),
                        shorten(name),
                        shorten(rest)
                    );
                    self.term.special = true;
                    self.push(
                        codes::DATADOG_COMPARISON_WITHOUT_COLON,
                        Severity::Error,
                        message,
                        span(range),
                    );
                }
            }
        }
    }

    /// The checks of a term that is a field's value: a CIDR block written as one (profile
    /// `rule`), and a regular expression written between slashes. `plain` says the term holds
    /// no wildcard and no unescaped `:` (an error of its own), so its text without escapes is
    /// what Datadog compares (`fc00\:\:/7` is `fc00::/7`).
    fn value_term(&mut self, node: &SyntaxNode, parent: Option<K>, text: &str, plain: bool) {
        let block = (self.profile == Profile::Rule && plain && text.contains('/'))
            .then(|| text.replace('\\', ""))
            .filter(|block| is_cidr_block(block));
        if let Some(block) = block {
            // The field, when the term is its whole value: the text before the clause's colon.
            let field = (parent == Some(K::FIELD_CLAUSE))
                .then(|| node.parent())
                .flatten()
                .and_then(ast::FieldClause::cast)
                .and_then(|clause| clause.field())
                .map(|field| shorten(self.text(field.syntax().text_range())))
                .unwrap_or_else(|| "@attribute".to_owned());
            let block = shorten(&block);
            self.push(
                codes::DATADOG_CIDR_AS_VALUE,
                Severity::Warning,
                format!(
                    "`{block}` as a value is compared as text: in a detection rule it never \
                     matches an address; write `CIDR({field}, {block})`"
                ),
                span(node.text_range()),
            );
        }
        if slash_regex(text) {
            self.push(
                codes::DATADOG_SLASH_REGEX,
                Severity::Warning,
                format!(
                    "`{}` is not a regular expression: the search syntax has none, so it is \
                     searched as this literal text, slashes included; use wildcards (`*`, `?`) \
                     or list the values",
                    shorten(text)
                ),
                span(node.text_range()),
            );
        }
    }

    /// An unescaped `:` in a term: Datadog refuses it in a value (`@m:a:b`), and in a value
    /// group, where it names another field, for any field but `tags` (`tags:(env:prod)`). Once
    /// per term.
    fn colon_in_term(&mut self, token: &SyntaxToken) {
        if self.term.group && self.tags_field || std::mem::replace(&mut self.term.colon, true) {
            return;
        }
        let message = if self.term.glued {
            "an unescaped `:` in a value, which Datadog refuses: the `&&` or `||` before it touches \
             the terms, so the field clause after it is read as part of the value; put spaces \
             around the operator (`@a:x && @b:y`)"
        } else if self.term.group {
            "a `:` in a value group names another field, which Datadog refuses (`illegal field \
             re-specification`; only `tags:(key:value)` may): escape it (`\\:`) to search for \
             the colon"
        } else {
            "an unescaped `:` in a value, which Datadog refuses (only a field's `:` stands \
             unescaped): escape it (`\\:`)"
        };
        self.push(
            codes::DATADOG_UNESCAPED_COLON,
            Severity::Error,
            message.into(),
            span(token.text_range()),
        );
    }

    /// `&&` or `||` touching a word (`a&&b`, `@pa:y&&x`): Datadog takes it, but reads `&&` as
    /// AND only between free-text words and `||` never as OR. Once per term; a term whose
    /// colon this leaves in a value gets that error instead.
    fn glued_operator(&mut self, token: &SyntaxToken, parent: K) {
        let text = token.text();
        // `term_node` read every word of a term already.
        let glued = if parent == K::TERM {
            self.term.glued && has_glued_operator(text)
        } else {
            has_glued_operator(text)
        };
        if !glued || parent == K::TERM && std::mem::replace(&mut self.term.glued_reported, true) {
            return;
        }
        let word = shorten(text);
        let message = if text.contains("&&") {
            format!(
                "`&&` touches a term (`{word}`): Datadog reads it as AND between free-text words \
                 (`a&&b`) but as part of a field's value (`@pa:y&&x` matches only `y&&x`); put \
                 spaces around it (`a AND b`), or escape it (`\\&\\&`) to search for it"
            )
        } else {
            format!(
                "`||` touches a term (`{word}`), where Datadog does not read it as OR (`a||b` \
                 does not match `a`): put spaces around it (`a OR b`), or escape it (`\\|\\|`) \
                 to search for it"
            )
        };
        self.push(
            codes::DATADOG_SYMBOL_OPERATOR,
            Severity::Warning,
            message,
            span(token.text_range()),
        );
    }

    /// A comparison (`@duration:>1s`) or a range (`@duration:[1s TO 5s]`) with a duration
    /// unit, in profile `rule`: a rule never matches it, where Log Explorer converts the unit.
    /// `node` is the comparison or the range.
    fn duration_in_rule(&mut self, node: &SyntaxNode) {
        let unit = node
            .green()
            .children()
            .any(|child| child.into_node().is_some_and(has_duration_unit));
        if unit {
            let range = node.text_range();
            self.push(
                codes::DATADOG_DURATION_IN_RULE,
                Severity::Warning,
                format!(
                    "`{}`: a detection rule never matches a comparison or a range with a \
                     duration unit (Log Explorer converts the unit, a rule does not); write the \
                     number in the attribute's own unit (`@duration` is in nanoseconds: \
                     `>1000000000` for one second)",
                    shorten(self.text(range))
                ),
                span(range),
            );
        }
    }

    /// `@a:x OR y`: a bare word right after a field clause is free text, not a value of the
    /// field. Once per OR, on the first such word. Read off the green children, as
    /// [`Walker::term_node`] is.
    fn or_free_text(&mut self, node: &SyntaxNode) {
        let mut at = usize::from(node.text_range().start());
        // The previous operand, when it is a field clause with a term or phrase as its value:
        // the field's and the value's ranges.
        let mut clause: Option<(TextRange, TextRange)> = None;
        for child in node.green().children() {
            let len = usize::from(child.text_len());
            let here = TextRange::new(text_size(at), text_size(at + len));
            at += len;
            let NodeOrToken::Node(operand) = child else {
                continue;
            };
            let kind = K::from_raw(operand.kind());
            if kind == K::TERM
                && is_bare_word(operand)
                && let Some((field, value)) = clause
            {
                let (field, value, word) = (
                    shorten(self.text(field)),
                    shorten(self.text(value)),
                    shorten(self.text(here)),
                );
                self.push(
                    codes::DATADOG_OR_FREE_TEXT,
                    Severity::Warning,
                    format!(
                        "`{word}` after `OR` is free text, not a value of `{field}`: OR does \
                         not carry the field over; write `{field}:({value} OR {word})`"
                    ),
                    span(here),
                );
                return;
            }
            clause = (kind == K::FIELD_CLAUSE)
                .then(|| clause_parts(operand, here.start()))
                .flatten();
        }
    }
}

/// Runs `check` on `node` as the typed node `N`.
fn with_ast<N: AstNode<Language = Lang>>(node: &SyntaxNode, check: impl FnOnce(N)) {
    if let Some(n) = N::cast(node.clone()) {
        check(n);
    }
}

/// The nodes directly in `green`, which starts at `start`: the kind, the range and the green node
/// of each.
fn operands(
    green: &rowan::GreenNodeData,
    start: rowan::TextSize,
) -> impl Iterator<Item = (K, TextRange, &rowan::GreenNodeData)> {
    let mut at = start;
    green.children().filter_map(move |child| {
        let range = TextRange::at(at, child.text_len());
        at = range.end();
        let node = child.into_node()?;
        Some((K::from_raw(node.kind()), range, node))
    })
}

/// The word of a one-word term that spells an operator in a case Datadog does not read as one.
fn lowercase_operator(term: &rowan::GreenNodeData) -> Option<&str> {
    let mut pieces = term.children();
    let (Some(NodeOrToken::Token(token)), None) = (pieces.next(), pieces.next()) else {
        return None;
    };
    if K::from_raw(token.kind()) != K::WORD {
        return None;
    }
    let text = token.text();
    let is_operator = ["and", "or", "not"]
        .iter()
        .any(|op| text.eq_ignore_ascii_case(op));
    (is_operator && text.bytes().any(|b| b.is_ascii_lowercase())).then_some(text)
}

/// The field's and the value's ranges of a field clause starting at `start`, when its value
/// is a term or a phrase.
fn clause_parts(
    clause: &rowan::GreenNodeData,
    start: rowan::TextSize,
) -> Option<(TextRange, TextRange)> {
    let mut at = start;
    let mut field = None;
    let mut value = None;
    for child in clause.children() {
        let here = TextRange::at(at, child.text_len());
        at = here.end();
        if let NodeOrToken::Node(node) = child {
            let kind = K::from_raw(node.kind());
            if field.is_none() {
                field = Some(here);
            } else {
                value = matches!(kind, K::TERM | K::PHRASE).then_some(here);
            }
        }
    }
    Some((field?, value?))
}

/// Whether a term is one word or number: no wildcard, escape or other piece.
fn is_bare_word(term: &rowan::GreenNodeData) -> bool {
    let mut pieces = term.children();
    matches!(
        (pieces.next(), pieces.next()),
        (Some(NodeOrToken::Token(t)), None)
            if matches!(K::from_raw(t.kind()), K::WORD | K::NUMBER)
    )
}

/// A byte offset as a rowan offset (a query is far below 4 GiB; a longer one saturates).
fn text_size(offset: usize) -> rowan::TextSize {
    rowan::TextSize::from(u32::try_from(offset).unwrap_or(u32::MAX))
}

/// Whether a term or a range bound is a number with a duration unit (`1s`, `-100ms`): the
/// parser reads a number only where it is the whole value, so a unit ends the number's text.
fn has_duration_unit(node: &rowan::GreenNodeData) -> bool {
    node.children().any(|piece| {
        piece.into_token().is_some_and(|t| {
            K::from_raw(t.kind()) == K::NUMBER && t.text().ends_with(|c: char| c.is_alphabetic())
        })
    })
}

/// Whether a word holds `&&` or `||`: an operator that touches a term.
fn has_glued_operator(text: &str) -> bool {
    // Two bytes at a time: a search for a text sets up more than a word's length costs.
    let bytes = text.as_bytes();
    bytes
        .iter()
        .zip(bytes.iter().skip(1))
        .any(|(a, b)| a == b && matches!(a, b'&' | b'|'))
}

/// Whether a value is a regular expression between slashes (`/ab+c/`): it starts and ends with
/// `/` and holds a character a pattern uses that a path does not (`+ | $`, a `\d`-like class,
/// `.*`), so `/var/log/` is not one.
fn slash_regex(text: &str) -> bool {
    let Some(inner) = text
        .strip_prefix('/')
        .and_then(|t| t.strip_suffix('/'))
        .filter(|t| !t.is_empty())
    else {
        return false;
    };
    inner.contains(['+', '|', '$'])
        || [".*", ".+", ".?", "\\d", "\\w", "\\s", "\\b", "\\."]
            .iter()
            .any(|p| inner.contains(p))
}

/// The message for an open bound (`*`) of a range in a Logs Search, which refuses it
/// (`incomplete range query`), with the comparison to write instead.
fn open_range(
    lower: Option<&str>,
    upper: Option<&str>,
    open: Option<K>,
    close: Option<K>,
) -> Option<String> {
    const REFUSED: &str = "Logs Search refuses an open range bound (`incomplete range query`; a \
         detection rule takes it)";
    let (lower, upper) = (lower?, upper?);
    match (lower == "*", upper == "*") {
        (false, false) => None,
        (true, true) => Some(format!(
            "{REFUSED}: to match any value, write `@attribute:*`"
        )),
        (false, true) => {
            let op = if open == Some(K::L_BRACE) { ">" } else { ">=" };
            Some(format!("{REFUSED}: write `{op}{}` instead", shorten(lower)))
        }
        (true, false) => {
            let op = if close == Some(K::R_BRACE) { "<" } else { "<=" };
            Some(format!("{REFUSED}: write `{op}{}` instead", shorten(upper)))
        }
    }
}

/// Whether a key holds a `.` that no backslash escapes.
fn has_unescaped_dot(text: &str) -> bool {
    let mut escaped = false;
    for c in text.chars() {
        if escaped {
            escaped = false;
        } else if c == '\\' {
            escaped = true;
        } else if c == '.' {
            return true;
        }
    }
    false
}

/// Whether a phrase holds a `*` or `?` next to a letter or a digit: `"*test*"`, not `"*"` or
/// `"SELECT *"`.
fn wildcard_in_phrase(phrase: &str) -> bool {
    if !phrase.bytes().any(|b| matches!(b, b'*' | b'?')) {
        return false;
    }
    let chars: Vec<char> = phrase.chars().collect();
    chars.iter().enumerate().any(|(i, &c)| {
        matches!(c, '*' | '?')
            && (i > 0 && chars[i - 1].is_alphanumeric()
                || chars.get(i + 1).is_some_and(|n| n.is_alphanumeric()))
    })
}

/// Whether `text` is an IPv4 or IPv6 address, with an optional prefix length in range.
pub(crate) fn is_cidr_block(text: &str) -> bool {
    let (address, prefix) = match text.split_once('/') {
        Some((a, p)) => (a, Some(p)),
        None => (text, None),
    };
    let max = if address.parse::<std::net::Ipv4Addr>().is_ok() {
        32
    } else if address.parse::<std::net::Ipv6Addr>().is_ok() {
        128
    } else {
        return false;
    };
    prefix.is_none_or(|p| {
        !p.is_empty()
            && p.bytes().all(|b| b.is_ascii_digit())
            && p.parse::<u32>().is_ok_and(|n| n <= max)
    })
}

/// `text`, cut to about 40 characters for a message.
fn shorten(text: &str) -> String {
    // Read a bounded prefix only: a message never costs more than its own length.
    let prefix = text
        .get(..text.floor_char_boundary(text.len().min(160)))
        .unwrap_or("");
    let one_line: String = prefix.split_whitespace().collect::<Vec<_>>().join(" ");
    match one_line.char_indices().nth(40) {
        Some((at, _)) => format!(
            "{}…",
            one_line.split_at_checked(at).map_or("", |(head, _)| head)
        ),
        None => one_line,
    }
}

/// A rowan range as a byte span. A node's range needs no trimming: the toolkit puts the
/// whitespace before a node in its parent, so every node but the root (which no finding is
/// placed on) starts and ends at a significant token (`opentide_parse`'s tree builder).
pub(crate) fn span(range: TextRange) -> ByteSpan {
    ByteSpan::new(usize::from(range.start()), usize::from(range.end()))
}

#[cfg(test)]
thread_local! {
    /// The elements the walk visited on this thread: [`visits`].
    static VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Counts one element visit, in tests (ADR 0014 §7).
#[inline]
fn count_visit() {
    #[cfg(test)]
    VISITS.set(VISITS.get() + 1);
}

/// How many elements the walk visited on this thread.
#[cfg(test)]
pub(crate) fn visits() -> usize {
    VISITS.get()
}
