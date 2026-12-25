//! The pipeline of a hunt (profile `search`): `| command body` stages, subqueries, the branches of
//! `join` and `union`, lambdas, and the postfixes a rule body does not have.
//!
//! No word of a pipeline is a keyword of the lexer: `filter`, `by`, `from`, `where`, `limit`, `left`
//! are fields everywhere else, so a stage re-kinds the word it reads, where it reads it. A word that
//! ends an expression ([`Ctx::stops`]) does so only after an operand: where an operand is
//! expected it is a name (`group by = count() by by`).
//!
//! A subquery and a branch are one level of nesting each ([`super::MAX_DEPTH`]); a run of stages is
//! flat. What a stage parses before its first expression is out of line, so that the frames that
//! wait on the machine's stack stay small.
//!
//! Not proved: a rule body reaches none of its grammar. What `parser.rs` calls is trusted to end, to
//! keep a parser it can go on with, to consume tokens where an operand stood, and to leave the
//! calls that wait on the stack and the profile as they were (docs/internal/proofs.md).

use super::{
    ADD, Chain, Ctx, EXPECTED_ARGUMENT, EXPECTED_EXPRESSION, K, LITERALS, MISSING_PAREN, NO_PIPE,
    OR, PIPE_IN_GROUP, STRINGS, Stack, TERM_START, binary, call, close_paren, expr, fail, field,
    field_set, kind, on_any, paren_expr, query, starts_operand, word_name,
};
#[cfg(verus_keep_ghost)]
use super::{kept, ready, settled};
use opentide_parse::{CompletedMarker, Marker, Parser, TokenSet};
use vstd::prelude::*;

pub(crate) const EXPECTED_COMMAND: &str = "expected a command after `|`";
pub(crate) const EXPECTED_VALUE: &str = "expected a value or `name = value`";
pub(crate) const EXPECTED_FORMAT: &str =
    "`parse` takes a quoted format, then `from` and a value: `parse \"user=$name$\" from message`";
pub(crate) const EXPECTED_COLUMN: &str = "expected a column name";
pub(crate) const EXPECTED_FROM: &str = "expected `from` and the name of a table";
pub(crate) const EXPECTED_SOURCE: &str = "expected a name";
pub(crate) const EXPECTED_STRING: &str = "expected a quoted name";
pub(crate) const EXPECTED_BRANCH: &str = "expected a query in parentheses";
pub(crate) const EXPECTED_COUNT: &str = "expected the number of rows";
#[verus_verify]
pub(crate) const SUBQUERY_FIELD: &str =
    "a subquery stands after one field name: `field in (filter | group 1 by field)`";

/// The words that end an expression in a stage: which of them, by the stage.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) enum Words {
    /// No word ends one.
    #[default]
    Nothing,
    /// The `by` of `group` and `top`.
    By,
    /// The direction after a key of `sort`.
    Direction,
    /// The `where` of an aggregate.
    Where,
    /// What can follow the value of `transpose`.
    Transpose,
}

#[verus_verify]
impl Words {
    /// The words of the set, as written in the stage.
    #[verus_verify(external)]
    const fn spelled(self) -> &'static [&'static str] {
        match self {
            Self::Nothing => &[],
            Self::By => &["by"],
            Self::Direction => &["asc", "desc"],
            Self::Where => &["where"],
            Self::Transpose => &["on", "with_totals", "limit"],
        }
    }

    /// Whether the word the parser is at is one of the set.
    #[verus_verify(external_body)]
    #[verus_spec(r => requires ready(*p), ensures self is Nothing ==> !r)]
    pub(super) fn holds(self, p: &Parser<'_>) -> bool {
        kind(p, 0) == K::IDENT
            && self
                .spelled()
                .iter()
                .any(|word| p.current_text().eq_ignore_ascii_case(word))
    }
}

/// The tokens a column of a table is named by.
const COLUMN: TokenSet = STRINGS.union(K::set(&[K::IDENT, K::BACKTICK_NAME]));

/// The keywords that are a name on the left of a `name = value`.
const KEYWORDS: TokenSet = K::set(&[
    K::AND_KW,
    K::OR_KW,
    K::NOT_KW,
    K::IN_KW,
    K::CONTAINS_KW,
    K::MATCHES_KW,
    K::STARTS_WITH_KW,
    K::ENDS_WITH_KW,
    K::TRUE_KW,
    K::FALSE_KW,
    K::NULL_KW,
]);

/// The pieces of an unquoted table name (`2024-hosts.csv`), which touch each other.
const BARE: TokenSet = K::set(&[K::IDENT, K::NUMBER, K::BAD_NUMBER, K::MINUS]);

/// Whether the parser is at the name `word`, in any case.
fn at_word(p: &Parser<'_>, word: &str) -> bool {
    kind(p, 0) == K::IDENT && p.current_text().eq_ignore_ascii_case(word)
}

/// Consumes the word `word` as `node`, if the parser is at it.
fn eat_word(p: &mut Parser<'_>, word: &str, token: K) -> bool {
    let found = at_word(p, word);
    if found {
        p.bump_as(token.raw());
    }
    found
}

/// `{ stage }`, to the end of the query or to the `)` that closes it. Whether there was one.
///
/// Every expression of a stage is parsed from this frame: what stands around it is [`Body`]'s, which
/// has returned by then. So a level of nesting (a subquery in a `let`, in a `group`) waits in this
/// frame and the expression's, whatever the stage.
#[verus_verify(external_body)]
#[verus_spec(
    requires
        ready(*old(p)),
        old(stack).ctx.search,
    ensures
        ready(*final(p)),
        kept(*final(stack), *old(stack)),
        final(p)@.follows(old(p)@),
)]
pub(super) fn stages(p: &mut Parser<'_>, stack: &mut Stack) -> bool {
    let mut any = false;
    while kind(p, 0) == K::PIPE {
        any = true;
        let m = p.start();
        p.bump();
        let mut body = Body::new(head(p));
        if matches!(body.node, K::JOIN_STAGE | K::UNION_STAGE) {
            branches(p, stack);
        }
        while let Some(min) = body.step(p, stack) {
            if min == ADD {
                binary(p, stack, ADD);
            } else {
                expr(p, stack);
            }
        }
        close_stage(p, stack, m, body.node);
    }
    any
}

/// The end of a stage: what its body has not taken is one error, in the stage.
#[inline(never)]
fn close_stage(p: &mut Parser<'_>, stack: &mut Stack, m: Marker, node: K) {
    stack.ctx = Ctx::initial(true);
    if !matches!(kind(p, 0), K::PIPE | K::R_PAREN | K::EOF) {
        super::unexpected(p, stack.ctx);
    }
    m.complete(p, node.raw());
}

/// The command of a stage, after its `|`, and the node the stage is.
#[inline(never)]
fn head(p: &mut Parser<'_>) -> K {
    if kind(p, 0) != K::IDENT {
        // The token stays for the stage that is not one: its body is skipped.
        p.error(EXPECTED_COMMAND);
        return K::UNKNOWN_STAGE;
    }
    let kinds = (0..2).take_while(|&i| join_kind(p, i)).count();
    // They are the kinds of a `join` only: before anything else the first is the command.
    if is(p.nth_text(kinds), "join") {
        for _ in 0..kinds {
            p.bump_as(K::JOIN_KIND.raw());
        }
    }
    let command = p.current_text().to_ascii_lowercase();
    p.bump_as(K::COMMAND.raw());
    match command.as_str() {
        "filter" | "where" => K::FILTER_STAGE,
        "columns" => K::COLUMNS_STAGE,
        "let" => K::LET_STAGE,
        "group" => K::GROUP_STAGE,
        "sort" => K::SORT_STAGE,
        "limit" => K::LIMIT_STAGE,
        "nolimit" => K::NOLIMIT_STAGE,
        "parse" => K::PARSE_STAGE,
        "lookup" => K::LOOKUP_STAGE,
        "dataset" => K::DATASET_STAGE,
        "savelookup" => K::SAVELOOKUP_STAGE,
        "datasource" => K::DATASOURCE_STAGE,
        "join" => K::JOIN_STAGE,
        "union" => K::UNION_STAGE,
        "transpose" => K::TRANSPOSE_STAGE,
        "compare" => K::COMPARE_STAGE,
        "top" => K::TOP_STAGE,
        _ => K::UNKNOWN_STAGE,
    }
}

fn is(text: &str, word: &str) -> bool {
    text.eq_ignore_ascii_case(word)
}

/// Whether the `n`th token ahead is a word before `join`: `sql`, `inner`, `left`, `outer`.
fn join_kind(p: &Parser<'_>, n: usize) -> bool {
    kind(p, n) == K::IDENT
        && ["sql", "inner", "left", "outer"]
            .iter()
            .any(|word| is(p.nth_text(n), word))
}

/// The body of a stage, read up to each of its expressions: [`Body::step`] says that one stands
/// there, [`stages`] parses it, and the next step goes on after it.
struct Body {
    /// The node of the stage.
    node: K,
    next: Next,
    /// The assignment, the sort key or the lookup key that is open.
    item: Option<Marker>,
    /// The `by`, `from` or `on` clause that is open.
    clause: Option<Marker>,
}

/// What [`Body::step`] is at.
#[derive(Clone, Copy)]
enum Next {
    /// What follows the command, or the branches of a `join`.
    Start,
    /// An assignment, and what follows its value.
    Assignment,
    Assigned,
    /// The `by` of `group` or `top`, if it stands.
    By,
    /// A sort key, and what follows its value.
    SortKey,
    Sorted,
    /// What follows the value a `parse` reads from; whether a format came before it.
    Parsed(bool),
    /// A key of a `lookup`, and what follows its value.
    LookupKey,
    LookedUp,
    /// The `on` of `join` or `transpose`, if it stands, and what follows a key of it.
    On,
    OnKey,
    /// What `transpose` ends with.
    Totals,
    Done,
}

impl Body {
    fn new(node: K) -> Self {
        Self {
            node,
            next: Next::Start,
            item: None,
            clause: None,
        }
    }

    /// Reads on to the next expression: the level it is parsed at ([`OR`], or [`ADD`] for the value
    /// of `parse`). `None` at the end of the body.
    #[inline(never)]
    fn step(&mut self, p: &mut Parser<'_>, stack: &mut Stack) -> Option<u8> {
        loop {
            let (next, value) = match self.next {
                Next::Start => self.start(p, stack),
                Next::Assignment => {
                    self.item = Some(assignment_name(p));
                    (Next::Assigned, value(p, stack.ctx, EXPECTED_VALUE))
                }
                Next::Assigned => {
                    self.close_item(p, K::ASSIGNMENT);
                    let next = if p.eat(K::COMMA.raw()) {
                        Next::Assignment
                    } else if self.clause.is_some() {
                        self.close_clause(p, K::BY_CLAUSE);
                        Next::Done
                    } else if matches!(self.node, K::GROUP_STAGE | K::TOP_STAGE) {
                        Next::By
                    } else {
                        Next::Done
                    };
                    (next, None)
                }
                Next::By => {
                    if at_word(p, "by") {
                        self.clause = Some(clause(p, K::BY_KW));
                        stack.ctx.stops = Words::Nothing;
                        (Next::Assignment, None)
                    } else {
                        (Next::Done, None)
                    }
                }
                Next::SortKey => {
                    self.item = Some(p.start());
                    if matches!(kind(p, 0), K::PLUS | K::MINUS) {
                        p.bump();
                    }
                    (Next::Sorted, value(p, stack.ctx, EXPECTED_VALUE))
                }
                Next::Sorted => {
                    if Words::Direction.holds(p) {
                        p.bump_as(K::DIRECTION.raw());
                    }
                    self.close_item(p, K::SORT_KEY);
                    (self.after_comma(p, Next::SortKey), None)
                }
                Next::Parsed(format) => {
                    self.close_clause(p, K::FROM_CLAUSE);
                    if !format && !eat_format(p) {
                        fail(p, stack.ctx, EXPECTED_FORMAT);
                    }
                    (Next::Done, None)
                }
                Next::LookupKey => {
                    self.item = Some(p.start());
                    let value = if lookup_operator(p, stack.ctx) {
                        value(p, stack.ctx, EXPECTED_ARGUMENT)
                    } else {
                        None
                    };
                    (Next::LookedUp, value)
                }
                Next::LookedUp => {
                    self.close_item(p, K::LOOKUP_KEY);
                    let next = self.after_comma(p, Next::LookupKey);
                    if matches!(next, Next::Done) {
                        self.close_clause(p, K::LOOKUP_BY);
                    }
                    (next, None)
                }
                Next::On => {
                    if at_word(p, "on") {
                        self.clause = Some(clause(p, K::ON_KW));
                        (Next::OnKey, value(p, stack.ctx, EXPECTED_COLUMN))
                    } else {
                        (Next::Totals, None)
                    }
                }
                Next::OnKey => {
                    if p.eat(K::COMMA.raw()) {
                        (Next::OnKey, value(p, stack.ctx, EXPECTED_COLUMN))
                    } else {
                        self.close_clause(p, K::ON_CLAUSE);
                        (Next::Totals, None)
                    }
                }
                Next::Totals => {
                    if self.node == K::TRANSPOSE_STAGE {
                        eat_word(p, "with_totals", K::WITH_TOTALS_KW);
                        if eat_word(p, "limit", K::LIMIT_KW) && !p.eat(K::NUMBER.raw()) {
                            fail(p, stack.ctx, EXPECTED_COUNT);
                        }
                    }
                    (Next::Done, None)
                }
                Next::Done => return None,
            };
            self.next = next;
            if value.is_some() {
                return value;
            }
        }
    }

    /// What follows the command of the stage: what comes next, and the expression that stands here.
    fn start(&mut self, p: &mut Parser<'_>, stack: &mut Stack) -> (Next, Option<u8>) {
        let ctx = &mut stack.ctx;
        ctx.computes = !matches!(self.node, K::FILTER_STAGE | K::JOIN_STAGE);
        match self.node {
            K::FILTER_STAGE => (Next::Done, value(p, *ctx, EXPECTED_EXPRESSION)),
            K::COLUMNS_STAGE | K::LET_STAGE => {
                ctx.names = true;
                (Next::Assignment, None)
            }
            K::COMPARE_STAGE => (Next::Assignment, None),
            K::GROUP_STAGE => {
                ctx.stops = Words::By;
                if at_word(p, "by") && kind(p, 1) != K::EQ {
                    (Next::By, None)
                } else {
                    (Next::Assignment, None)
                }
            }
            K::TOP_STAGE => {
                ctx.stops = Words::By;
                if !p.eat(K::NUMBER.raw()) {
                    fail(p, *ctx, EXPECTED_COUNT);
                }
                (Next::Assignment, None)
            }
            K::SORT_STAGE => {
                ctx.stops = Words::Direction;
                (Next::SortKey, None)
            }
            K::PARSE_STAGE => self.parse(p, *ctx),
            K::LOOKUP_STAGE => {
                if lookup(p, *ctx) {
                    self.clause = Some(clause(p, K::BY_KW));
                    (Next::LookupKey, None)
                } else {
                    (Next::Done, None)
                }
            }
            K::TRANSPOSE_STAGE => {
                ctx.stops = Words::Transpose;
                (Next::On, value(p, *ctx, EXPECTED_VALUE))
            }
            K::JOIN_STAGE => (Next::On, None),
            node => {
                plain(p, *ctx, node);
                (Next::Done, None)
            }
        }
    }

    /// `"format" [ from value ]`, or `from value "format"`: up to the value.
    fn parse(&mut self, p: &mut Parser<'_>, ctx: Ctx) -> (Next, Option<u8>) {
        let format = eat_format(p);
        if at_word(p, "from") {
            self.clause = Some(clause(p, K::FROM_KW));
            // The value is one of arithmetic: a string after it is the format, not a second term.
            let value = value(p, ctx, EXPECTED_ARGUMENT).map(|_| ADD);
            return (Next::Parsed(format), value);
        }
        if !format {
            fail(p, ctx, EXPECTED_FORMAT);
        }
        (Next::Done, None)
    }

    /// `again` where a comma says so.
    fn after_comma(&self, p: &mut Parser<'_>, again: Next) -> Next {
        if p.eat(K::COMMA.raw()) {
            again
        } else {
            Next::Done
        }
    }

    fn close_item(&mut self, p: &mut Parser<'_>, node: K) {
        if let Some(item) = self.item.take() {
            item.complete(p, node.raw());
        }
    }

    fn close_clause(&mut self, p: &mut Parser<'_>, node: K) {
        if let Some(clause) = self.clause.take() {
            clause.complete(p, node.raw());
        }
    }
}

/// Opens the clause of the word the parser is at, which it takes as `word`.
fn clause(p: &mut Parser<'_>, word: K) -> Marker {
    let m = p.start();
    p.bump_as(word.raw());
    m
}

/// The level of the expression that starts here; `message`, and none, where none does.
fn value(p: &mut Parser<'_>, ctx: Ctx, message: &'static str) -> Option<u8> {
    if starts_operand(p, ctx) {
        return Some(OR);
    }
    fail(p, ctx, message);
    None
}

/// The body of a stage that holds no expression.
fn plain(p: &mut Parser<'_>, ctx: Ctx, node: K) {
    match node {
        K::LIMIT_STAGE => {
            p.eat(K::NUMBER.raw());
        }
        K::DATASET_STAGE => {
            quoted_source(p, ctx);
        }
        K::SAVELOOKUP_STAGE => {
            if quoted_source(p, ctx) && p.eat(K::COMMA.raw()) {
                quoted_source(p, ctx);
            }
        }
        K::DATASOURCE_STAGE => {
            if source(p, ctx) && eat_word(p, "from", K::FROM_KW) {
                source(p, ctx);
            }
        }
        K::NOLIMIT_STAGE | K::UNION_STAGE => {}
        _ => skipped(p),
    }
}

/// The body of a command the engine does not know, to the next `|` of its depth or the `)` that
/// closes the query it is in: whatever it says is not judged.
fn skipped(p: &mut Parser<'_>) {
    let mut depth = 0_usize;
    loop {
        match kind(p, 0) {
            K::EOF => return,
            K::PIPE | K::R_PAREN if depth == 0 => return,
            K::L_PAREN => depth += 1,
            K::R_PAREN => depth -= 1,
            _ => {}
        }
        p.bump_as(K::SKIPPED.raw());
    }
}

/// An expression, or `message` where none starts.
fn operand(p: &mut Parser<'_>, stack: &mut Stack, message: &'static str) -> bool {
    let found = starts_operand(p, stack.ctx);
    if found {
        expr(p, stack);
    } else {
        fail(p, stack.ctx, message);
    }
    found
}

/// `name =`, the start of an assignment that is left open for its value. A keyword before a `=` is
/// a name.
fn assignment_name(p: &mut Parser<'_>) -> Marker {
    let m = p.start();
    if kind(p, 1) == K::EQ {
        let named = if KEYWORDS.contains(p.nth(0)) {
            p.bump_as(K::IDENT.raw());
            true
        } else {
            let column = COLUMN.contains(p.nth(0));
            if column {
                p.bump();
            }
            column
        };
        if named {
            p.bump();
        }
    }
    m
}

fn eat_format(p: &mut Parser<'_>) -> bool {
    let found = STRINGS.contains(p.nth(0));
    if found {
        super::single(p, K::LITERAL);
    }
    found
}

/// `column { , column } from table`. Whether a `by` follows.
fn lookup(p: &mut Parser<'_>, ctx: Ctx) -> bool {
    loop {
        let m = p.start();
        if COLUMN.contains(p.nth(0)) {
            p.bump();
            if p.eat(K::EQ.raw()) {
                column(p, ctx);
            }
        } else {
            fail(p, ctx, EXPECTED_COLUMN);
        }
        m.complete(p, K::LOOKUP_COLUMN.raw());
        if !p.eat(K::COMMA.raw()) {
            break;
        }
    }
    if !eat_word(p, "from", K::FROM_KW) {
        fail(p, ctx, EXPECTED_FROM);
        return false;
    }
    source(p, ctx) && at_word(p, "by")
}

fn column(p: &mut Parser<'_>, ctx: Ctx) {
    if COLUMN.contains(p.nth(0)) {
        p.bump();
    } else {
        fail(p, ctx, EXPECTED_COLUMN);
    }
}

/// `column [ (= | == | =:modifier) ]` of a lookup's key. Whether a value follows.
fn lookup_operator(p: &mut Parser<'_>, ctx: Ctx) -> bool {
    column(p, ctx);
    if !matches!(kind(p, 0), K::EQ | K::EQ_EQ | K::EQ_ANYCASE) {
        return false;
    }
    let modified = p.touches(0) && p.nth_text(1).starts_with(':');
    p.bump();
    if modified && kind(p, 0) == K::IDENT {
        p.bump_as(K::LOOKUP_MODIFIER.raw());
    }
    true
}

/// A table, a dataset or a data source: a string, or a run of name characters.
fn source(p: &mut Parser<'_>, ctx: Ctx) -> bool {
    if !BARE.contains(p.nth(0)) {
        return quoted(p, ctx, EXPECTED_SOURCE);
    }
    let m = p.start();
    p.bump();
    while BARE.contains(p.nth(0)) && p.touches_previous() {
        p.bump();
    }
    m.complete(p, K::SOURCE_NAME.raw());
    true
}

/// A name that is quoted: a saved table's.
fn quoted_source(p: &mut Parser<'_>, ctx: Ctx) -> bool {
    quoted(p, ctx, EXPECTED_STRING)
}

fn quoted(p: &mut Parser<'_>, ctx: Ctx, message: &'static str) -> bool {
    let found = STRINGS.contains(p.nth(0));
    if found {
        super::single(p, K::SOURCE_NAME);
    } else {
        fail(p, ctx, message);
    }
    found
}

/// `branch { , branch }`.
fn branches(p: &mut Parser<'_>, stack: &mut Stack) {
    loop {
        let m = p.start();
        if COLUMN.contains(p.nth(0)) && kind(p, 1) == K::EQ {
            p.bump();
            p.bump();
        }
        if kind(p, 0) == K::L_PAREN {
            nested(p, stack, m, K::BRANCH);
        } else {
            fail(p, stack.ctx, EXPECTED_BRANCH);
            m.complete(p, K::BRANCH.raw());
        }
        if !p.eat(K::COMMA.raw()) {
            return;
        }
    }
}

/// `( query )` at its `(`, as the rest of the node `m`: one level of nesting.
fn nested(p: &mut Parser<'_>, stack: &mut Stack, m: Marker, node: K) -> Option<CompletedMarker> {
    if !p.enter() {
        m.complete(p, node.raw());
        return None;
    }
    let outer = stack.ctx;
    stack.ctx = Ctx::initial(true);
    p.bump();
    let piped = query(p, stack);
    if !piped && node == K::SUBQUERY {
        p.error(if p.at_eof() { MISSING_PAREN } else { NO_PIPE });
    }
    close_paren(p, stack.ctx);
    stack.ctx = outer;
    p.exit();
    Some(m.complete(p, node.raw()))
}

/// The subquery on the right of `in`, at its `(`.
#[verus_verify(external_body)]
#[verus_spec(
    requires
        ready(*old(p)),
        old(stack).ctx.search,
    ensures
        ready(*final(p)),
        kept(*final(stack), *old(stack)),
        final(p)@.follows(old(p)@),
)]
pub(super) fn subquery(p: &mut Parser<'_>, stack: &mut Stack) -> Option<CompletedMarker> {
    let m = p.start();
    nested(p, stack, m, K::SUBQUERY)
}

/// Whether the `(` after `in` opens a subquery and not a list of literals. Three tokens tell: a
/// list is a literal and then `,` or `)`, and a query is anything a filter can start with that is
/// not that.
#[verus_verify(external_body)]
#[verus_spec(requires ready(*p))]
pub(super) fn opens_subquery(p: &Parser<'_>) -> bool {
    const AFTER_LITERAL: TokenSet = K::set(&[
        K::PIPE,
        K::AND_KW,
        K::OR_KW,
        K::AMP_AMP,
        K::PIPE_PIPE,
        K::IDENT,
        K::SHORTCUT,
        K::STAR,
        K::L_PAREN,
        K::BANG,
        K::NOT_KW,
    ]);
    let signed = usize::from(kind(p, 1) == K::MINUS);
    let after = p.nth(2 + signed);
    if kind(p, 1) == K::PIPE {
        true
    } else if LITERALS.contains(p.nth(1 + signed)) {
        AFTER_LITERAL.contains(after)
    } else {
        super::OPERAND_START.contains(p.nth(1))
            && !K::set(&[K::COMMA, K::R_PAREN, K::EOF]).contains(p.nth(2))
    }
}

/// The stages of a pipeline in a group, which is no place for one: `let` and `columns` have a check
/// that says why ([`Ctx::names`]); anywhere else it is a syntax error. The node the group is.
#[inline(never)]
#[verus_verify(external_body)]
#[verus_spec(
    requires
        ready(*old(p)),
        old(stack).ctx.search,
    ensures
        ready(*final(p)),
        kept(*final(stack), *old(stack)),
        final(p)@.follows(old(p)@),
)]
pub(super) fn group_tail(p: &mut Parser<'_>, stack: &mut Stack) -> K {
    if kind(p, 0) != K::PIPE {
        return K::PAREN_EXPR;
    }
    let outer = stack.ctx;
    if !outer.names {
        p.error(PIPE_IN_GROUP);
    }
    // A level besides the group's: no form of it is accepted, and its frames are the most any has.
    if p.enter() {
        stack.ctx = Ctx::initial(true);
        stages(p, stack);
        stack.ctx = outer;
        p.exit();
    }
    K::SUBQUERY
}

/// An operand of a hunt with no prefix: a rule body's, a lambda, `$name`, and what a hunt can put
/// after one (`(a + b).len()`).
#[verus_verify(external_body)]
#[verus_spec(
    requires
        ready(*old(p)),
        old(stack).ctx.search,
        old(p)@.live(),
    ensures
        ready(*final(p)),
        kept(*final(stack), *old(stack)),
        final(p)@.follows(old(p)@),
        final(p)@.left() < old(p)@.left(),
)]
pub(super) fn primary(p: &mut Parser<'_>, stack: &mut Stack) -> Option<CompletedMarker> {
    let stops = stack.ctx.stops;
    let done = match shape(p, stack) {
        Shape::Group => paren_expr(p, stack),
        Shape::Lambda => lambda(p, stack),
        Shape::FieldSet => Some(field_set(p, stack.ctx)),
        Shape::Call => call(p, stack),
        Shape::Simple => simple(p, stack.ctx),
    };
    let done = if kind(p, 0) == K::IDENT {
        postfix(p, stack, done)
    } else {
        done
    };
    stack.ctx.stops = stops;
    done
}

/// What an operand is, by its first tokens.
enum Shape {
    Group,
    Lambda,
    FieldSet,
    Call,
    Simple,
}

/// The operand the parser is at. Out of line, so that `primary`, which waits at every level of
/// nesting, keeps a small frame.
#[inline(never)]
fn shape(p: &Parser<'_>, stack: &mut Stack) -> Shape {
    if kind(p, 0) == K::L_PAREN {
        // In a group the words of the stage are names again.
        stack.ctx.stops = Words::Nothing;
        return Shape::Group;
    }
    let computes = stack.ctx.computes;
    if kind(p, 0) != K::IDENT || kind(p, 1) != K::L_PAREN || !(p.touches(0) || computes) {
        Shape::Simple
    } else if opens_lambda(p) {
        Shape::Lambda
    } else if !computes && super::is_field_set_name(p.current_text()) {
        Shape::FieldSet
    } else {
        Shape::Call
    }
}

/// A field, a literal, `*`, a shortcut.
#[inline(never)]
fn simple(p: &mut Parser<'_>, ctx: Ctx) -> Option<CompletedMarker> {
    if kind(p, 0) == K::ERROR_TOKEN
        && p.current_text() == "$"
        && kind(p, 1) == K::IDENT
        && p.touches(0)
    {
        return Some(field(p, ctx));
    }
    if word_name(p) {
        let m = p.start();
        p.bump_as(K::IDENT.raw());
        return Some(m.complete(p, K::FIELD.raw()));
    }
    Some(super::simple(p, ctx))
}

/// The methods and paths after an operand that is no plain name: `(a + b).len()`,
/// `resources[*].name.len()`, `array_get(resources, 0).name`. Each touches what it follows.
#[inline(never)]
fn postfix(
    p: &mut Parser<'_>,
    stack: &mut Stack,
    done: Option<CompletedMarker>,
) -> Option<CompletedMarker> {
    Chain::postfix(stack, done?);
    while Chain::step(p, stack) {
        expr(p, stack);
    }
    Chain::finish(stack)
}

/// Whether the parser is at `func(a, b) ->`.
fn opens_lambda(p: &Parser<'_>) -> bool {
    if !is(p.current_text(), "func") {
        return false;
    }
    let mut n = 2;
    while matches!(kind(p, n), K::IDENT | K::COMMA) {
        n += 1;
    }
    kind(p, n) == K::R_PAREN && kind(p, n + 1) == K::ARROW
}

/// `func ( [ name { , name } ] ) -> expr`.
#[inline(never)]
fn lambda(p: &mut Parser<'_>, stack: &mut Stack) -> Option<CompletedMarker> {
    if !p.enter() {
        return None;
    }
    let m = p.start();
    p.bump_as(K::FUNC_KW.raw());
    p.bump();
    if kind(p, 0) != K::R_PAREN {
        loop {
            if kind(p, 0) == K::IDENT {
                p.bump();
            } else {
                p.error(EXPECTED_COLUMN);
            }
            if !p.eat(K::COMMA.raw()) {
                break;
            }
        }
    }
    close_paren(p, stack.ctx);
    p.eat(K::ARROW.raw());
    operand(p, stack, EXPECTED_EXPRESSION);
    p.exit();
    Some(m.complete(p, K::LAMBDA.raw()))
}

/// What ends the expression in a call's arguments: an aggregate's `where`.
#[verus_spec(r => ensures !ctx.computes ==> r is Nothing)]
pub(super) fn argument_stops(ctx: Ctx) -> Words {
    if ctx.computes {
        Words::Where
    } else {
        Words::Nothing
    }
}

/// The `where` after an argument of an aggregate, left open for its expression.
#[inline(never)]
#[verus_verify(external_body)]
#[verus_spec(r =>
    requires
        ready(*old(p)),
        ctx.search,
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        r is Some ==> final(p)@.live(),
)]
pub(super) fn where_clause(p: &mut Parser<'_>, ctx: Ctx) -> Option<Marker> {
    if !(ctx.computes && at_word(p, "where")) {
        return None;
    }
    let m = clause(p, K::WHERE_KW);
    if starts_operand(p, ctx) {
        return Some(m);
    }
    fail(p, ctx, EXPECTED_EXPRESSION);
    m.complete(p, K::WHERE_CLAUSE.raw());
    None
}

/// Whether the current token is a key in quotes after a path that ends in a dot: `field."key"`.
#[verus_verify(external_body)]
#[verus_spec(r => requires ready(*p), ensures r ==> p@.live())]
pub(super) fn at_quoted_key(p: &Parser<'_>) -> bool {
    on_any(p, 0, STRINGS) && p.touches_previous()
}

/// Whether the name the parser is at ends in a dot, which a quoted key can follow.
#[verus_verify(external_body)]
#[verus_spec(requires ready(*p))]
pub(super) fn ends_in_dot(p: &Parser<'_>) -> bool {
    p.current_text().ends_with('.')
}

/// Whether the operator word the parser is at is a name: it has no modifier, and what follows it is
/// no value.
#[verus_verify(external_body)]
#[verus_spec(requires ready(*p))]
pub(super) fn names(p: &Parser<'_>) -> bool {
    !p.current_text().contains(':') && !starts_value(p, 1)
}

/// Whether the current token can start a value: what tells a word operator from a name.
pub(super) fn starts_value(p: &Parser<'_>, n: usize) -> bool {
    TERM_START.contains(p.nth(n)) || kind(p, n) == K::MINUS
}
