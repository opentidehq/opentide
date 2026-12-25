//! The pipeline of a hunt (profile `search`): `| command body` stages, subqueries, the branches of
//! `join` and `union`, and lambdas.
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
//! Each function's contract names the rule of [`crate::grammar`] it reads, as in `parser.rs`.

use super::{
    ADD, Ctx, EXPECTED_ARGUMENT, EXPECTED_EXPRESSION, K, LITERALS, MISSING_PAREN, NO_COMMA,
    NO_PIPE, OR, PIPE_IN_GROUP, STRINGS, Stack, TERM_START, begins, binary, call, close_paren,
    ends, expr, fail, field, field_set, holds, is, links, on, on_any, paren_expr, postfix, query,
    starts_operand, word_name,
};
#[cfg(verus_keep_ghost)]
use super::{fine, kept, moved, ready, settled, sole, staged, stands, takes};
#[cfg(verus_keep_ghost)]
use crate::grammar as g;
use opentide_parse::{CompletedMarker, Marker, Parser, TokenSet};
use vstd::prelude::*;

#[verus_verify]
pub(crate) const EXPECTED_COMMAND: &str = "expected a command after `|`";
#[verus_verify]
pub(crate) const EXPECTED_VALUE: &str = "expected a value or `name = value`";
#[verus_verify]
pub(crate) const EXPECTED_FORMAT: &str =
    "`parse` takes a quoted format, then `from` and a value: `parse \"user=$name$\" from message`";
#[verus_verify]
pub(crate) const EXPECTED_COLUMN: &str = "expected a column name";
#[verus_verify]
pub(crate) const EXPECTED_FROM: &str = "expected `from` and the name of a table";
#[verus_verify]
pub(crate) const EXPECTED_SOURCE: &str = "expected a name";
#[verus_verify]
pub(crate) const EXPECTED_STRING: &str = "expected a quoted name";
#[verus_verify]
pub(crate) const EXPECTED_BRANCH: &str = "expected a query in parentheses";
#[verus_verify]
pub(crate) const EXPECTED_COUNT: &str = "expected the number of rows";
#[verus_verify]
pub(crate) const SUBQUERY_FIELD: &str = "a subquery stands after one field name, and a list is literals with commas between them: \
     `field in (filter | group 1 by field)`, `field in ('a', 'b')`";

/// The words that end an expression in a stage: which of them, by the stage.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Words {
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
    /// Whether the word the parser is at is one of the set.
    #[verus_spec(r =>
        requires
            ready(*p),
        ensures
            r ==> p@.live(),
            p@.cut() || r == g::stops(self, p@.toks, p@.pos),
    )]
    pub(super) fn holds(self, p: &Parser<'_>) -> bool {
        proof! { reveal(g::stops); }
        match self {
            Self::Nothing => false,
            Self::By => at_word(p, "by"),
            Self::Direction => at_word(p, "asc") || at_word(p, "desc"),
            Self::Where => at_word(p, "where"),
            Self::Transpose => at_word(p, "on") || at_word(p, "with_totals") || at_word(p, "limit"),
        }
    }
}

/// The tokens a column of a table is named by.
#[verus_spec(ensures COLUMN@ =~= g::columns())]
const COLUMN: TokenSet = STRINGS.union(K::set(&[K::IDENT, K::BACKTICK_NAME]));

/// The keywords that are a name on the left of a `name = value`.
#[verus_spec(ensures KEYWORDS@ =~= g::keywords())]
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
#[verus_spec(ensures BARE@ =~= g::bare())]
const BARE: TokenSet = K::set(&[K::IDENT, K::NUMBER, K::BAD_NUMBER, K::MINUS]);

/// Whether the parser is at the name `word`, in any case.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::word(p@.toks, p@.pos, word@),
)]
fn at_word(p: &Parser<'_>, word: &str) -> bool {
    on(p, 0, K::IDENT) && is(p.current_text(), word)
}

/// Consumes the word `word` as `node`, if the parser is at it.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        final(p)@.cut() || r == g::word(old(p)@.toks, old(p)@.pos, word@),
        final(p)@.reads(
            old(p)@,
            Some(old(p)@.pos + if g::word(old(p)@.toks, old(p)@.pos, word@) { 1int } else { 0 }),
        ),
)]
fn eat_word(p: &mut Parser<'_>, word: &str, token: K) -> bool {
    let found = at_word(p, word);
    if found {
        p.bump_as(token.raw());
    }
    found
}

/// Consumes a token of the kind `token`, if the parser is at one.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        token.code() < K::EOF.code(),
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        r ==> final(p)@.left() < old(p)@.left(),
        final(p)@.cut() || r == g::on(old(p)@.toks, old(p)@.pos, token),
        final(p)@.reads(
            old(p)@,
            Some(old(p)@.pos + if g::on(old(p)@.toks, old(p)@.pos, token) { 1int } else { 0 }),
        ),
)]
fn eat(p: &mut Parser<'_>, token: K) -> bool {
    p.eat(token.raw())
}

/// `{ stage }`, to the end of the query or to the `)` that closes it. Whether there was one.
///
/// Every expression of a stage is parsed from this frame: what stands around it is [`Body`]'s, which
/// has returned by then. So a level of nesting (a subquery in a `let`, in a `group`) waits in this
/// frame and the expression's, whatever the stage.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        old(stack).ctx == g::initial(true),
    ensures
        ready(*final(p)),
        kept(*final(stack), *old(stack)),
        final(p)@.reads(old(p)@, g::stages(old(p)@.toks, old(p)@.pos)),
        final(p)@.cut() || r == g::on(old(p)@.toks, old(p)@.pos, K::PIPE),
    decreases old(p)@.left(), 3nat,
)]
pub(super) fn stages(p: &mut Parser<'_>, stack: &mut Stack) -> bool {
    let mut any = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            kept(*stack, *old(stack)),
            ready(*old(p)),
            old(stack).ctx == g::initial(true),
            p@.level(old(p)@),
            stands(
                p@,
                old(p)@,
                g::stages(old(p)@.toks, old(p)@.pos),
                g::stages(p@.toks, p@.pos),
            ),
            any ==> p@.cut() || g::on(old(p)@.toks, old(p)@.pos, K::PIPE),
            !any ==> p@ == old(p)@,
        decreases p@.left(),
    ))]
    while on(p, 0, K::PIPE) {
        proof_decl! {
            let ghost at = p@;
        }
        any = true;
        let m = p.start();
        p.bump();
        let mut body = Body::new(head(p));
        proof_decl! {
            let ghost start = p@;
            let ghost start_wf = *p;
            let ghost end = g::body(body.node, p@.toks, p@.pos);
        }
        match body.node {
            K::JOIN_STAGE | K::UNION_STAGE => branches(p, stack),
            _ => {}
        }
        proof! {
            reveal(Body::rest);
            start_wf.lemma_length();
            g::lemma_parts(start.toks, start.pos);
            assert(stands(p@, start, end, body.rest(stack.ctx, p@.toks, p@.pos)));
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                ready(*p),
                ready(*old(p)),
                p@.follows(old(p)@),
                p@.left() < at.left() <= old(p)@.left(),
                moving(*stack, *old(stack)),
                body.placed(stack.ctx),
                p@.level(start),
            invariant_except_break
                stands(p@, start, end, body.rest(stack.ctx, p@.toks, p@.pos)),
            ensures
                stands(p@, start, end, Some(p@.pos)),
            decreases p@.left(),
        ))]
        while let Some(min) = body.step(p, stack) {
            proof! { reveal(Body::goes_on); }
            if min == ADD {
                binary(p, stack, ADD);
            } else {
                expr(p, stack);
            }
        }
        close_stage(p, stack, m, body.node);
        proof! {
            assert(stands(p@, at, g::stages(at.toks, at.pos), g::stages(p@.toks, p@.pos)));
        }
    }
    any
}

/// The end of a stage: what its body has not taken is one error, in the stage.
#[inline(never)]
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(stack).levels == old(stack).levels,
        final(stack).chains == old(stack).chains,
        final(stack).ctx == g::initial(true),
        final(p)@.reads(
            old(p)@,
            if g::ends_stage(old(p)@.toks, old(p)@.pos) {
                Some(old(p)@.pos)
            } else {
                None
            },
        ),
)]
fn close_stage(p: &mut Parser<'_>, stack: &mut Stack, m: Marker, node: K) {
    stack.ctx = Ctx::initial(true);
    if !(on(p, 0, K::PIPE) || on(p, 0, K::R_PAREN) || p.at_eof()) {
        super::unexpected(p, stack.ctx);
    }
    m.complete(p, node.raw());
}

/// The command of a stage, after its `|`, and the node the stage is.
#[inline(never)]
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(
            old(p)@,
            if g::on(old(p)@.toks, old(p)@.pos, K::IDENT) {
                Some(g::command_at(old(p)@.toks, old(p)@.pos) + 1)
            } else {
                None
            },
        ),
        fine(final(p)@, old(p)@) ==> r == g::command(
            old(p)@.toks,
            g::command_at(old(p)@.toks, old(p)@.pos),
        ),
)]
fn head(p: &mut Parser<'_>) -> K {
    if !on(p, 0, K::IDENT) {
        // The token stays for the stage that is not one: its body is skipped.
        p.error(EXPECTED_COMMAND);
        return K::UNKNOWN_STAGE;
    }
    let kinds = if !join_kind(p, 0) {
        0
    } else if !join_kind(p, 1) {
        1
    } else {
        2
    };
    // They are the kinds of a `join` only: before anything else the first is the command.
    proof! {
        reveal(g::is);
        reveal(g::join_kind);
        reveal_strlit("join");
        assert(g::is(Seq::empty(), "join"@) ==> Seq::<char>::empty().map_values(
            |c: char| g::lower(c),
        ).len() == 4);
    }
    if is(p.nth_text(kinds), "join") {
        if kinds > 0 {
            p.bump_as(K::JOIN_KIND.raw());
        }
        if kinds > 1 {
            p.bump_as(K::JOIN_KIND.raw());
        }
    }
    let node = command(p.current_text());
    p.bump_as(K::COMMAND.raw());
    node
}

/// The node of the stage of the command `text`.
#[verus_spec(r => ensures r == g::node(text@))]
fn command(text: &str) -> K {
    proof! { reveal(g::node); }
    if is(text, "filter") || is(text, "where") {
        K::FILTER_STAGE
    } else if is(text, "columns") {
        K::COLUMNS_STAGE
    } else if is(text, "let") {
        K::LET_STAGE
    } else if is(text, "group") {
        K::GROUP_STAGE
    } else if is(text, "sort") {
        K::SORT_STAGE
    } else if is(text, "limit") {
        K::LIMIT_STAGE
    } else if is(text, "nolimit") {
        K::NOLIMIT_STAGE
    } else if is(text, "parse") {
        K::PARSE_STAGE
    } else if is(text, "lookup") {
        K::LOOKUP_STAGE
    } else if is(text, "dataset") {
        K::DATASET_STAGE
    } else if is(text, "savelookup") {
        K::SAVELOOKUP_STAGE
    } else if is(text, "datasource") {
        K::DATASOURCE_STAGE
    } else if is(text, "join") {
        K::JOIN_STAGE
    } else if is(text, "union") {
        K::UNION_STAGE
    } else if is(text, "transpose") {
        K::TRANSPOSE_STAGE
    } else if is(text, "compare") {
        K::COMPARE_STAGE
    } else if is(text, "top") {
        K::TOP_STAGE
    } else {
        K::UNKNOWN_STAGE
    }
}

/// Whether the `n`th token ahead is a word before `join`: `sql`, `inner`, `left`, `outer`.
#[verus_spec(r =>
    requires
        ready(*p),
        n < 0xffff,
    ensures
        p@.cut() || r == g::join_kind(p@.toks, p@.pos + n),
)]
fn join_kind(p: &Parser<'_>, n: usize) -> bool {
    proof! { reveal(g::join_kind); }
    if !on(p, n, K::IDENT) {
        return false;
    }
    let text = p.nth_text(n);
    is(text, "sql") || is(text, "inner") || is(text, "left") || is(text, "outer")
}

/// The body of a stage, read up to each of its expressions: [`Body::step`] says that one stands
/// there, [`stages`] parses it, and the next step goes on after it.
#[verus_verify]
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
#[verus_verify]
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

#[verus_verify]
impl Body {
    #[verus_spec(r => ensures r.node == node, r.next is Start, r.clause is None)]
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
    #[verus_spec(r =>
        requires
            ready(*old(p)),
            old(stack).ctx.search,
            old(self).placed(old(stack).ctx),
        ensures
            ready(*final(p)),
            moving(*final(stack), *old(stack)),
            final(self).placed(final(stack).ctx),
            final(p)@.level(old(p)@),
            final(p)@.follows(old(p)@),
            r matches Some(min) ==> final(p)@.live() && (min == OR || min == ADD),
            stands(
                final(p)@,
                old(p)@,
                old(self).rest(old(stack).ctx, old(p)@.toks, old(p)@.pos),
                match r {
                    Some(min) => final(self).goes_on(min, final(stack).ctx, final(p)@),
                    None => Some(final(p)@.pos),
                },
            ),
    )]
    fn step(&mut self, p: &mut Parser<'_>, stack: &mut Stack) -> Option<u8> {
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                ready(*p),
                moving(*stack, *old(stack)),
                self.placed(stack.ctx),
                p@.level(old(p)@),
                stands(
                    p@,
                    old(p)@,
                    old(self).rest(old(stack).ctx, old(p)@.toks, old(p)@.pos),
                    self.rest(stack.ctx, p@.toks, p@.pos),
                ),
            decreases p@.left(), nearer(self.next),
        ))]
        loop {
            if matches!(self.next, Next::Done) {
                proof! { reveal(Body::rest); }
                return None;
            }
            let value = self.turn(p, stack);
            if value.is_some() {
                return value;
            }
        }
    }

    /// One turn of [`Body::step`]: reads what is next, and says what comes after it.
    #[inline]
    #[verus_spec(r =>
        requires
            ready(*old(p)),
            old(stack).ctx.search,
            old(self).placed(old(stack).ctx),
            !(old(self).next is Done),
        ensures
            ready(*final(p)),
            moving(*final(stack), *old(stack)),
            final(self).placed(final(stack).ctx),
            final(p)@.follows(old(p)@),
            final(p)@.level(old(p)@),
            final(p)@.left() < old(p)@.left() || nearer(final(self).next) < nearer(old(self).next),
            r matches Some(min) ==> final(p)@.live() && (min == OR || min == ADD),
            stands(
                final(p)@,
                old(p)@,
                old(self).rest(old(stack).ctx, old(p)@.toks, old(p)@.pos),
                final(self).left(r, final(stack).ctx, final(p)@),
            ),
    )]
    fn turn(&mut self, p: &mut Parser<'_>, stack: &mut Stack) -> Option<u8> {
        proof! { p.lemma_length(); }
        match self.next {
            Next::Start => self.start(p, stack),
            Next::Assignment => {
                proof! {
                    reveal(Body::rest);
                    reveal(Body::goes_on);
                    g::lemma_assignment(stack.ctx, p@.toks, p@.pos);
                }
                self.item = Some(assignment_name(p));
                self.next = Next::Assigned;
                value(p, stack.ctx, EXPECTED_VALUE)
            }
            Next::Assigned => {
                self.assigned(p);
                None
            }
            Next::By => {
                proof! { reveal(Body::rest); }
                if at_word(p, "by") {
                    self.clause = Some(clause(p, K::BY_KW));
                    stack.ctx.stops = Words::Nothing;
                    self.next = Next::Assignment;
                } else {
                    self.next = Next::Done;
                }
                None
            }
            Next::Parsed(format) => {
                proof! { reveal(Body::rest); }
                self.close_clause(p, K::FROM_CLAUSE);
                if !format && !eat_format(p) {
                    fail(p, stack.ctx, EXPECTED_FORMAT);
                }
                self.next = Next::Done;
                None
            }
            Next::SortKey | Next::Sorted => self.sort_key(p, stack.ctx),
            Next::LookupKey | Next::LookedUp => self.lookup_key(p, stack.ctx),
            Next::On | Next::OnKey | Next::Totals => self.on_key(p, stack.ctx),
            Next::Done => None,
        }
    }

    /// A key of `sort`, and what follows its value: a direction, another key.
    #[verus_spec(r =>
        requires
            ready(*old(p)),
            ctx.search,
            old(self).next is SortKey || old(self).next is Sorted,
        ensures
            ready(*final(p)),
            final(self).node == old(self).node,
            !(final(self).next is Start),
            final(p)@.follows(old(p)@),
            final(p)@.level(old(p)@),
            final(p)@.left() < old(p)@.left() || nearer(final(self).next) < nearer(old(self).next),
            r matches Some(min) ==> final(p)@.live() && min == OR,
            stands(
                final(p)@,
                old(p)@,
                old(self).rest(ctx, old(p)@.toks, old(p)@.pos),
                final(self).left(r, ctx, final(p)@),
            ),
    )]
    fn sort_key(&mut self, p: &mut Parser<'_>, ctx: Ctx) -> Option<u8> {
        proof! { p.lemma_length(); }
        match self.next {
            Next::SortKey => {
                proof! {
                    reveal(Body::rest);
                    reveal(Body::goes_on);
                    g::lemma_sort_key(ctx, p@.toks, p@.pos);
                }
                self.item = Some(p.start());
                sign(p);
                self.next = Next::Sorted;
                value(p, ctx, EXPECTED_VALUE)
            }
            Next::Sorted => {
                proof! { reveal(Body::rest); }
                direction(p);
                self.close_item(p, K::SORT_KEY);
                self.next = if eat(p, K::COMMA) {
                    Next::SortKey
                } else {
                    Next::Done
                };
                None
            }
            _ => None,
        }
    }

    /// A key of `lookup`, and what follows its value: another.
    #[verus_spec(r =>
        requires
            ready(*old(p)),
            ctx.search,
            old(self).next is LookupKey || old(self).next is LookedUp,
        ensures
            ready(*final(p)),
            final(self).node == old(self).node,
            !(final(self).next is Start),
            final(p)@.follows(old(p)@),
            final(p)@.level(old(p)@),
            final(p)@.left() < old(p)@.left() || nearer(final(self).next) < nearer(old(self).next),
            r matches Some(min) ==> final(p)@.live() && min == OR,
            stands(
                final(p)@,
                old(p)@,
                old(self).rest(ctx, old(p)@.toks, old(p)@.pos),
                final(self).left(r, ctx, final(p)@),
            ),
    )]
    fn lookup_key(&mut self, p: &mut Parser<'_>, ctx: Ctx) -> Option<u8> {
        proof! { p.lemma_length(); }
        match self.next {
            Next::LookupKey => {
                proof! {
                    reveal(Body::rest);
                    reveal(Body::goes_on);
                    if g::lookup_operator(p@.toks, p@.pos + 1) {
                        g::lemma_lookup_key(ctx, p@.toks, p@.pos);
                    }
                }
                self.item = Some(p.start());
                self.next = Next::LookedUp;
                if lookup_operator(p, ctx) {
                    value(p, ctx, EXPECTED_ARGUMENT)
                } else {
                    None
                }
            }
            Next::LookedUp => {
                proof! { reveal(Body::rest); }
                self.close_item(p, K::LOOKUP_KEY);
                self.next = if eat(p, K::COMMA) {
                    Next::LookupKey
                } else {
                    self.close_clause(p, K::LOOKUP_BY);
                    Next::Done
                };
                None
            }
            _ => None,
        }
    }

    /// The `on` of `join` and `transpose`, what follows a key of it, and what `transpose` ends with.
    #[verus_spec(r =>
        requires
            ready(*old(p)),
            ctx.search,
            old(self).next is On || old(self).next is OnKey || old(self).next is Totals,
        ensures
            ready(*final(p)),
            final(self).node == old(self).node,
            !(final(self).next is Start),
            final(p)@.follows(old(p)@),
            final(p)@.level(old(p)@),
            final(p)@.left() < old(p)@.left() || nearer(final(self).next) < nearer(old(self).next),
            r matches Some(min) ==> final(p)@.live() && min == OR,
            stands(
                final(p)@,
                old(p)@,
                old(self).rest(ctx, old(p)@.toks, old(p)@.pos),
                final(self).left(r, ctx, final(p)@),
            ),
    )]
    fn on_key(&mut self, p: &mut Parser<'_>, ctx: Ctx) -> Option<u8> {
        proof! { p.lemma_length(); }
        match self.next {
            Next::On => {
                proof! {
                    reveal(Body::rest);
                    reveal(Body::goes_on);
                    if p@.pos < p@.toks.len() {
                        g::lemma_on_key(ctx, p@.toks, p@.pos + 1);
                    }
                }
                if at_word(p, "on") {
                    self.clause = Some(clause(p, K::ON_KW));
                    self.next = Next::OnKey;
                    value(p, ctx, EXPECTED_COLUMN)
                } else {
                    self.next = Next::Totals;
                    None
                }
            }
            Next::OnKey => {
                proof! {
                    reveal(Body::rest);
                    reveal(Body::goes_on);
                    if p@.pos < p@.toks.len() {
                        g::lemma_on_key(ctx, p@.toks, p@.pos + 1);
                    }
                }
                if eat(p, K::COMMA) {
                    value(p, ctx, EXPECTED_COLUMN)
                } else {
                    self.close_clause(p, K::ON_CLAUSE);
                    self.next = Next::Totals;
                    None
                }
            }
            Next::Totals => {
                proof! { reveal(Body::rest); }
                if matches!(self.node, K::TRANSPOSE_STAGE) {
                    totals(p, ctx);
                }
                self.next = Next::Done;
                None
            }
            _ => None,
        }
    }

    /// What follows the value of an assignment: another, or what follows the last.
    #[verus_spec(
        requires
            ready(*old(p)),
            old(self).next is Assigned,
        ensures
            ready(*final(p)),
            final(self).node == old(self).node,
            final(p)@.follows(old(p)@),
            final(p)@.level(old(p)@),
            final(p)@.left() < old(p)@.left() || nearer(final(self).next) < nearer(
                old(self).next,
            ),
            final(self).next is Assignment || final(self).next is By || final(self).next is Done,
            forall|x: Ctx| x.search ==> #[trigger] stands(
                final(p)@,
                old(p)@,
                old(self).rest(x, old(p)@.toks, old(p)@.pos),
                final(self).rest(x, final(p)@.toks, final(p)@.pos),
            ),
    )]
    fn assigned(&mut self, p: &mut Parser<'_>) {
        proof! { reveal(Body::rest); }
        self.close_item(p, K::ASSIGNMENT);
        self.next = if eat(p, K::COMMA) {
            Next::Assignment
        } else if self.clause.is_some() {
            self.close_clause(p, K::BY_CLAUSE);
            Next::Done
        } else {
            match self.node {
                K::GROUP_STAGE | K::TOP_STAGE => Next::By,
                _ => Next::Done,
            }
        };
    }

    /// What follows the command of the stage: what comes next, and the expression that stands here.
    #[verus_spec(r =>
        requires
            ready(*old(p)),
            old(self).next is Start,
            old(stack).ctx == g::initial(true),
            old(self).clause is None,
        ensures
            ready(*final(p)),
            moving(*final(stack), *old(stack)),
            final(self).placed(final(stack).ctx),
            !(final(self).next is Start),
            final(p)@.follows(old(p)@),
            final(p)@.level(old(p)@),
            r matches Some(min) ==> final(p)@.live() && (min == OR || min == ADD),
            stands(
                final(p)@,
                old(p)@,
                old(self).rest(old(stack).ctx, old(p)@.toks, old(p)@.pos),
                final(self).left(r, final(stack).ctx, final(p)@),
            ),
    )]
    fn start(&mut self, p: &mut Parser<'_>, stack: &mut Stack) -> Option<u8> {
        stack.ctx = place(self.node);
        let ctx = stack.ctx;
        self.next = Next::Done;
        proof! { p.lemma_length(); }
        match self.node {
            K::FILTER_STAGE | K::PARSE_STAGE | K::TRANSPOSE_STAGE => {
                proof! { reveal(Body::rest); }
                self.start_value(p, ctx)
            }
            K::GROUP_STAGE | K::TOP_STAGE | K::LOOKUP_STAGE => {
                proof! { reveal(Body::rest); }
                self.start_list(p, ctx)
            }
            K::COLUMNS_STAGE | K::LET_STAGE | K::COMPARE_STAGE => {
                proof! { reveal(Body::rest); }
                self.next = Next::Assignment;
                None
            }
            K::SORT_STAGE => {
                proof! { reveal(Body::rest); }
                self.next = Next::SortKey;
                None
            }
            K::JOIN_STAGE => {
                proof! { reveal(Body::rest); }
                self.next = Next::On;
                None
            }
            K::UNION_STAGE => {
                proof! { reveal(Body::rest); }
                None
            }
            node => {
                proof! { reveal(Body::rest); }
                plain(p, ctx, node);
                None
            }
        }
    }

    /// The start of a stage whose first expression is a value: `filter`, `parse` and `transpose`.
    #[verus_spec(r =>
        requires
            ready(*old(p)),
            old(self).next is Done,
            old(self).clause is None,
            ctx == g::within(old(self).node),
            old(self).node == K::FILTER_STAGE || old(self).node == K::PARSE_STAGE || old(self).node == K::TRANSPOSE_STAGE,
        ensures
            ready(*final(p)),
            !(final(self).next is Start),
            final(p)@.follows(old(p)@),
            final(p)@.level(old(p)@),
            r matches Some(min) ==> final(p)@.live() && (min == OR || min == ADD),
            stands(
                final(p)@,
                old(p)@,
                g::body(old(self).node, old(p)@.toks, old(p)@.pos),
                final(self).left(r, ctx, final(p)@),
            ),
    )]
    fn start_value(&mut self, p: &mut Parser<'_>, ctx: Ctx) -> Option<u8> {
        proof! { p.lemma_length(); }
        match self.node {
            K::FILTER_STAGE => {
                proof! {
                    reveal(Body::rest);
                    reveal(Body::goes_on);
                }
                value(p, ctx, EXPECTED_EXPRESSION)
            }
            K::PARSE_STAGE => {
                proof! { reveal(Body::rest); }
                self.parse(p, ctx)
            }
            K::TRANSPOSE_STAGE => {
                proof! {
                    reveal(Body::rest);
                    reveal(Body::goes_on);
                    g::lemma_transposed(ctx, p@.toks, p@.pos);
                }
                self.next = Next::On;
                value(p, ctx, EXPECTED_VALUE)
            }
            _ => None,
        }
    }

    /// The start of `group`, `top` and `lookup`, up to their first assignment or key.
    #[verus_spec(r =>
        requires
            ready(*old(p)),
            old(self).next is Done,
            old(self).clause is None,
            ctx == g::within(old(self).node),
            old(self).node == K::GROUP_STAGE || old(self).node == K::TOP_STAGE || old(self).node == K::LOOKUP_STAGE,
        ensures
            ready(*final(p)),
            !(final(self).next is Start),
            final(p)@.follows(old(p)@),
            final(p)@.level(old(p)@),
            r matches Some(min) ==> final(p)@.live() && (min == OR || min == ADD),
            stands(
                final(p)@,
                old(p)@,
                g::body(old(self).node, old(p)@.toks, old(p)@.pos),
                final(self).left(r, ctx, final(p)@),
            ),
    )]
    fn start_list(&mut self, p: &mut Parser<'_>, ctx: Ctx) -> Option<u8> {
        proof! { p.lemma_length(); }
        match self.node {
            K::GROUP_STAGE => {
                proof! {
                    reveal(Body::rest);
                    g::lemma_assignments(ctx, p@.toks, p@.pos);
                }
                self.next = if at_word(p, "by") && !on(p, 1, K::EQ) {
                    Next::By
                } else {
                    Next::Assignment
                };
                proof! {
                    assert(stands(
                        p@,
                        old(p)@,
                        g::body(old(self).node, p@.toks, old(p)@.pos),
                        self.rest(ctx, p@.toks, p@.pos),
                    ));
                }
                None
            }
            K::TOP_STAGE => {
                proof! {
                    reveal(Body::rest);
                    if p@.pos < p@.toks.len() {
                        g::lemma_assignments(ctx, p@.toks, p@.pos + 1);
                    }
                }
                if !eat(p, K::NUMBER) {
                    fail(p, ctx, EXPECTED_COUNT);
                }
                self.next = Next::Assignment;
                proof! {
                    assert(stands(
                        p@,
                        old(p)@,
                        g::body(old(self).node, p@.toks, old(p)@.pos),
                        self.rest(ctx, p@.toks, p@.pos),
                    ));
                }
                None
            }
            K::LOOKUP_STAGE => {
                proof! {
                    reveal(Body::rest);
                    g::lemma_lookup(ctx, p@.toks, p@.pos);
                }
                if lookup(p, ctx) {
                    self.clause = Some(clause(p, K::BY_KW));
                    self.next = Next::LookupKey;
                }
                proof! {
                    assert(stands(
                        p@,
                        old(p)@,
                        g::body(old(self).node, p@.toks, old(p)@.pos),
                        self.rest(ctx, p@.toks, p@.pos),
                    ));
                }
                None
            }
            _ => None,
        }
    }

    /// `"format" [ from value ]`, or `from value "format"`: up to the value.
    #[verus_spec(r =>
        requires
            ready(*old(p)),
            old(self).next is Done,
            ctx.search,
        ensures
            ready(*final(p)),
            final(self).node == old(self).node,
            final(self).next is Done || final(self).next is Parsed,
            final(p)@.follows(old(p)@),
            final(p)@.level(old(p)@),
            r matches Some(min) ==> final(p)@.live() && min == ADD,
            stands(
                final(p)@,
                old(p)@,
                g::parse(ctx, old(p)@.toks, old(p)@.pos),
                final(self).left(r, ctx, final(p)@),
            ),
    )]
    fn parse(&mut self, p: &mut Parser<'_>, ctx: Ctx) -> Option<u8> {
        proof! {
            reveal(Body::rest);
            reveal(Body::goes_on);
        }
        let format = eat_format(p);
        if at_word(p, "from") {
            self.clause = Some(clause(p, K::FROM_KW));
            self.next = Next::Parsed(format);
            // The value is one of arithmetic: a string after it is the format, not a second term.
            return if value(p, ctx, EXPECTED_ARGUMENT).is_some() {
                Some(ADD)
            } else {
                None
            };
        }
        if !format {
            fail(p, ctx, EXPECTED_FORMAT);
        }
        None
    }

    #[verus_spec(
        requires
            ready(*old(p)),
        ensures
            ready(*final(p)),
            final(p)@ == old(p)@,
            final(self).node == old(self).node,
            final(self).next == old(self).next,
            final(self).clause == old(self).clause,
    )]
    fn close_item(&mut self, p: &mut Parser<'_>, node: K) {
        if let Some(item) = self.item.take() {
            item.complete(p, node.raw());
        }
    }

    #[verus_spec(
        requires
            ready(*old(p)),
        ensures
            ready(*final(p)),
            final(p)@ == old(p)@,
            final(self).node == old(self).node,
            final(self).next == old(self).next,
            final(self).clause is None,
    )]
    fn close_clause(&mut self, p: &mut Parser<'_>, node: K) {
        if let Some(clause) = self.clause.take() {
            clause.complete(p, node.raw());
        }
    }
}

/// Where the expressions of a stage stand.
#[verus_spec(r => ensures r == g::within(node))]
fn place(node: K) -> Ctx {
    let mut ctx = Ctx::initial(true);
    match node {
        K::FILTER_STAGE | K::JOIN_STAGE => return ctx,
        K::COLUMNS_STAGE | K::LET_STAGE => ctx.names = true,
        K::GROUP_STAGE => {
            ctx.stops = Words::By;
            ctx.names = true;
        }
        K::TOP_STAGE => ctx.stops = Words::By,
        K::SORT_STAGE => ctx.stops = Words::Direction,
        K::TRANSPOSE_STAGE => ctx.stops = Words::Transpose,
        _ => {}
    }
    ctx.computes = true;
    ctx
}

/// `[ with_totals ] [ limit number ]`, which `transpose` ends with.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::totals(old(p)@.toks, old(p)@.pos)),
)]
fn totals(p: &mut Parser<'_>, ctx: Ctx) {
    eat_word(p, "with_totals", K::WITH_TOTALS_KW);
    if eat_word(p, "limit", K::LIMIT_KW) && !eat(p, K::NUMBER) {
        fail(p, ctx, EXPECTED_COUNT);
    }
}

/// `[ (+ | -) ]` before a sort key's value.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, Some(g::past_sign(old(p)@.toks, old(p)@.pos))),
)]
fn sign(p: &mut Parser<'_>) {
    if on(p, 0, K::PLUS) || on(p, 0, K::MINUS) {
        p.bump();
    }
}

/// `[ (asc | desc) ]` after a sort key's value.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, Some(g::past_direction(old(p)@.toks, old(p)@.pos))),
)]
fn direction(p: &mut Parser<'_>) {
    proof! { p.lemma_length(); }
    if Words::Direction.holds(p) {
        p.bump_as(K::DIRECTION.raw());
    }
}

/// Opens the clause of the word the parser is at, which it takes as `word`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        final(p)@.steps(old(p)@),
)]
fn clause(p: &mut Parser<'_>, word: K) -> Marker {
    let m = p.start();
    p.bump_as(word.raw());
    m
}

/// The level of the expression that starts here; `message`, and none, where none does.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        r is Some ==> r == Some(OR) && final(p)@ == old(p)@ && final(p)@.live() && (final(p)@.cut()
            || g::starts(ctx, old(p)@.toks, old(p)@.pos)),
        r is None ==> final(p)@.fails(old(p)@) && (final(p)@.cut() || !g::starts(
            ctx,
            old(p)@.toks,
            old(p)@.pos,
        )),
)]
fn value(p: &mut Parser<'_>, ctx: Ctx, message: &'static str) -> Option<u8> {
    if starts_operand(p, ctx) {
        return Some(OR);
    }
    fail(p, ctx, message);
    None
}

/// The body of a stage that holds no expression.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::plain(node, old(p)@.toks, old(p)@.pos)),
)]
fn plain(p: &mut Parser<'_>, ctx: Ctx, node: K) {
    match node {
        K::LIMIT_STAGE => {
            eat(p, K::NUMBER);
        }
        K::DATASET_STAGE => {
            quoted(p, ctx, EXPECTED_STRING);
        }
        K::SAVELOOKUP_STAGE => {
            if quoted(p, ctx, EXPECTED_STRING) && eat(p, K::COMMA) {
                quoted(p, ctx, EXPECTED_STRING);
            }
        }
        K::DATASOURCE_STAGE => {
            if source(p, ctx) && eat_word(p, "from", K::FROM_KW) {
                source(p, ctx);
            }
        }
        K::NOLIMIT_STAGE => {}
        _ => skipped(p),
    }
}

/// The body of a command the engine does not know, to the next `|` of its depth or the `)` that
/// closes the query it is in: whatever it says is not judged.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, Some(g::skipped(old(p)@.toks, old(p)@.pos, 0))),
)]
fn skipped(p: &mut Parser<'_>) {
    let mut depth = 0_usize;
    proof! { p.lemma_length(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            0 <= old(p)@.pos,
            p@.halted || depth <= p@.pos - old(p)@.pos,
            p@.level(old(p)@),
            stands(
                p@,
                old(p)@,
                Some(g::skipped(old(p)@.toks, old(p)@.pos, 0)),
                Some(g::skipped(p@.toks, p@.pos, depth as int)),
            ),
            p@.cut() || p@.errors == old(p)@.errors,
        ensures
            stands(
                p@,
                old(p)@,
                Some(g::skipped(old(p)@.toks, old(p)@.pos, 0)),
                Some(p@.pos),
            ),
        decreases p@.left(),
    ))]
    loop {
        if p.at_eof() {
            break;
        }
        proof! { p.lemma_length(); }
        if on(p, 0, K::L_PAREN) {
            depth += 1;
        } else if depth == 0 {
            if on(p, 0, K::PIPE) || on(p, 0, K::R_PAREN) {
                break;
            }
        } else if on(p, 0, K::R_PAREN) {
            depth -= 1;
        }
        p.bump_as(K::SKIPPED.raw());
    }
}

/// `name =`, the start of an assignment that is left open for its value. A keyword before a `=` is
/// a name.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, Some(g::past_name(old(p)@.toks, old(p)@.pos))),
)]
fn assignment_name(p: &mut Parser<'_>) -> Marker {
    let m = p.start();
    if on(p, 1, K::EQ) {
        if on_any(p, 0, KEYWORDS) {
            p.bump_as(K::IDENT.raw());
            p.bump();
        } else if on_any(p, 0, COLUMN) {
            p.bump();
            p.bump();
        }
    }
    m
}

#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.cut() || r == g::on_any(old(p)@.toks, old(p)@.pos, g::strings()),
        final(p)@.reads(
            old(p)@,
            Some(
                old(p)@.pos + if g::on_any(old(p)@.toks, old(p)@.pos, g::strings()) {
                    1int
                } else {
                    0
                },
            ),
        ),
)]
fn eat_format(p: &mut Parser<'_>) -> bool {
    let found = on_any(p, 0, STRINGS);
    if found {
        super::single(p, K::LITERAL);
    }
    found
}

/// `column { , column } from table`. Whether a `by` follows.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::lookup_from(old(p)@.toks, old(p)@.pos)),
        r ==> final(p)@.live(),
        fine(final(p)@, old(p)@) ==> r == g::word(final(p)@.toks, final(p)@.pos, "by"@),
)]
fn lookup(p: &mut Parser<'_>, ctx: Ctx) -> bool {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            p@.level(old(p)@),
        invariant_except_break
            stands(
                p@,
                old(p)@,
                g::lookup_columns(old(p)@.toks, old(p)@.pos),
                g::lookup_columns(p@.toks, p@.pos),
            ),
        ensures
            stands(
                p@,
                old(p)@,
                g::lookup_columns(old(p)@.toks, old(p)@.pos),
                Some(p@.pos),
            ),
        decreases p@.left(),
    ))]
    loop {
        let m = p.start();
        if on_any(p, 0, COLUMN) {
            p.bump();
            if eat(p, K::EQ) {
                column(p, ctx);
            }
        } else {
            fail(p, ctx, EXPECTED_COLUMN);
        }
        m.complete(p, K::LOOKUP_COLUMN.raw());
        if !eat(p, K::COMMA) {
            break;
        }
    }
    if !eat_word(p, "from", K::FROM_KW) {
        fail(p, ctx, EXPECTED_FROM);
        return false;
    }
    source(p, ctx) && at_word(p, "by")
}

#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(
            old(p)@,
            if g::on_any(old(p)@.toks, old(p)@.pos, g::columns()) {
                Some(old(p)@.pos + 1)
            } else {
                None
            },
        ),
)]
fn column(p: &mut Parser<'_>, ctx: Ctx) {
    if on_any(p, 0, COLUMN) {
        p.bump();
    } else {
        fail(p, ctx, EXPECTED_COLUMN);
    }
}

/// `column [ (= | == | =:modifier) ]` of a lookup's key. Whether a value follows.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        final(p)@.reads(
            old(p)@,
            {
                let (t, i) = (old(p)@.toks, old(p)@.pos);
                if !g::on_any(t, i, g::columns()) {
                    None
                } else if g::lookup_operator(t, i + 1) {
                    Some(g::past_modifier(t, i + 1))
                } else {
                    Some(i + 1)
                }
            },
        ),
        fine(final(p)@, old(p)@) ==> r == g::lookup_operator(old(p)@.toks, old(p)@.pos + 1),
)]
fn lookup_operator(p: &mut Parser<'_>, ctx: Ctx) -> bool {
    column(p, ctx);
    if !(on(p, 0, K::EQ) || on(p, 0, K::EQ_EQ) || on(p, 0, K::EQ_ANYCASE)) {
        return false;
    }
    let modified = p.touches(0) && begins(p.nth_text(1), ':');
    p.bump();
    if modified && on(p, 0, K::IDENT) {
        p.bump_as(K::LOOKUP_MODIFIER.raw());
    }
    true
}

/// A table, a dataset or a data source: a string, or a run of name characters.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::source(old(p)@.toks, old(p)@.pos)),
        !r ==> final(p)@.fails(old(p)@),
)]
fn source(p: &mut Parser<'_>, ctx: Ctx) -> bool {
    if !on_any(p, 0, BARE) {
        return quoted(p, ctx, EXPECTED_SOURCE);
    }
    let m = p.start();
    p.bump();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            p@.level(old(p)@),
            p@.cut() || p@.errors == old(p)@.errors,
            stands(
                p@,
                old(p)@,
                g::source(old(p)@.toks, old(p)@.pos),
                Some(g::source_end(p@.toks, p@.pos)),
            ),
        decreases p@.left(),
    ))]
    while on_any(p, 0, BARE) && p.touches_previous() {
        p.bump();
    }
    m.complete(p, K::SOURCE_NAME.raw());
    true
}

/// A name in quotes.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::quoted(old(p)@.toks, old(p)@.pos)),
        !r ==> final(p)@.fails(old(p)@),
)]
fn quoted(p: &mut Parser<'_>, ctx: Ctx, message: &'static str) -> bool {
    let found = on_any(p, 0, STRINGS);
    if found {
        super::single(p, K::SOURCE_NAME);
    } else {
        fail(p, ctx, message);
    }
    found
}

/// `branch { , branch }`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(stack).ctx == g::initial(true),
    ensures
        ready(*final(p)),
        kept(*final(stack), *old(stack)),
        final(p)@.reads(old(p)@, g::parts(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 9nat,
)]
fn branches(p: &mut Parser<'_>, stack: &mut Stack) {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            old(stack).ctx == g::initial(true),
            kept(*stack, *old(stack)),
            p@.level(old(p)@),
            p@.follows(old(p)@),
            p@.left() <= old(p)@.left(),
        invariant_except_break
            stands(
                p@,
                old(p)@,
                g::parts(old(p)@.toks, old(p)@.pos),
                g::parts(p@.toks, p@.pos),
            ),
        ensures
            stands(p@, old(p)@, g::parts(old(p)@.toks, old(p)@.pos), Some(p@.pos)),
        decreases p@.left(),
    ))]
    loop {
        let m = p.start();
        if on_any(p, 0, COLUMN) && on(p, 1, K::EQ) {
            p.bump();
            p.bump();
        }
        if on(p, 0, K::L_PAREN) {
            nested(p, stack, m, K::BRANCH);
        } else {
            fail(p, stack.ctx, EXPECTED_BRANCH);
            m.complete(p, K::BRANCH.raw());
        }
        if !eat(p, K::COMMA) {
            break;
        }
    }
}

/// `( query )` at its `(`, as the rest of the node `m`: one level of nesting.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        old(p)@.cut() || g::on(old(p)@.toks, old(p)@.pos, K::L_PAREN),
        old(stack).ctx.search,
        node == K::SUBQUERY || node == K::BRANCH,
    ensures
        ready(*final(p)),
        kept(*final(stack), *old(stack)),
        r is None ==> final(p)@.cut(),
        r is Some ==> r->0.node().0 != K::FIELD.code(),
        final(p)@.follows(old(p)@),
        old(p)@.live() ==> final(p)@.left() < old(p)@.left(),
        final(p)@.reads(
            old(p)@,
            if node == K::SUBQUERY {
                g::subquery(old(p)@.toks, old(p)@.pos)
            } else {
                match g::query(g::initial(true), old(p)@.toks, old(p)@.pos + 1) {
                    Some(e) => g::closed(old(p)@.toks, e),
                    None => None,
                }
            },
        ),
    decreases old(p)@.left(), 8nat,
)]
fn nested(p: &mut Parser<'_>, stack: &mut Stack, m: Marker, node: K) -> Option<CompletedMarker> {
    if !p.enter() {
        m.complete(p, node.raw());
        return None;
    }
    let outer = stack.ctx;
    // What starts with a name was meant as a query; anything else can be a list gone wrong.
    let named = on(p, 1, K::IDENT);
    stack.ctx = Ctx::initial(true);
    p.bump();
    proof! {
        p.lemma_length();
        if !p@.cut() {
            super::lemma_subquery(p@.toks, p@);
        }
    }
    let piped = query(p, stack);
    if !piped && matches!(node, K::SUBQUERY) {
        let message = if p.at_eof() {
            MISSING_PAREN
        } else if named {
            NO_PIPE
        } else {
            NO_COMMA
        };
        p.error(message);
    }
    close_paren(p, stack.ctx);
    stack.ctx = outer;
    p.exit();
    Some(m.complete(p, node.raw()))
}

/// The subquery on the right of `in`, at its `(`.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        old(p)@.cut() || g::on(old(p)@.toks, old(p)@.pos, K::L_PAREN),
        old(stack).ctx.search,
    ensures
        ready(*final(p)),
        kept(*final(stack), *old(stack)),
        r is None ==> final(p)@.cut(),
        final(p)@.follows(old(p)@),
        final(p)@.reads(old(p)@, g::subquery(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 9nat,
)]
pub(super) fn subquery(p: &mut Parser<'_>, stack: &mut Stack) -> Option<CompletedMarker> {
    let m = p.start();
    nested(p, stack, m, K::SUBQUERY)
}

/// Whether the `(` after `in` opens a subquery and not a list of literals. Four tokens tell: a
/// list is a literal, with its sign, and then `,` or `)`, and a filter never goes on with either.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        p@.cut() || r == g::opens_subquery(p@.toks, p@.pos),
)]
pub(super) fn opens_subquery(p: &Parser<'_>) -> bool {
    proof! { reveal(g::opens_subquery); }
    if on(p, 1, K::PIPE) {
        return true;
    }
    let first = if on(p, 1, K::MINUS) && on_any(p, 2, LITERALS) {
        2
    } else {
        1
    };
    (on_any(p, 1, super::OPERAND_START) || on(p, 1, K::PLUS) || on_any(p, 1, super::WORD_OPERATORS))
        && !(on(p, first + 1, K::COMMA)
            || on(p, first + 1, K::R_PAREN)
            || p.nth(first + 1).0 == K::EOF.raw().0)
}

/// The stages of a pipeline in a group, which is no place for one: `let`, `columns` and `group`
/// have a check that says why ([`Ctx::names`]); anywhere else it is a syntax error. The node the group is.
#[inline(never)]
#[verus_spec(r =>
    requires
        ready(*old(p)),
        old(stack).ctx.search,
    ensures
        ready(*final(p)),
        kept(*final(stack), *old(stack)),
        r == K::PAREN_EXPR || r == K::SUBQUERY,
        final(p)@.reads(
            old(p)@,
            if !g::on(old(p)@.toks, old(p)@.pos, K::PIPE) {
                Some(old(p)@.pos)
            } else if old(stack).ctx.names {
                g::stages(old(p)@.toks, old(p)@.pos)
            } else {
                None
            },
        ),
    decreases old(p)@.left(), 4nat,
)]
pub(super) fn group_tail(p: &mut Parser<'_>, stack: &mut Stack) -> K {
    if !on(p, 0, K::PIPE) {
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
#[verus_spec(r =>
    requires
        ready(*old(p)),
        old(stack).ctx.search,
        old(p)@.live(),
        old(p)@.cut() || !g::on_any(old(p)@.toks, old(p)@.pos, g::prefixes()) && !g::on(
            old(p)@.toks,
            old(p)@.pos,
            K::PLUS,
        ),
    ensures
        ready(*final(p)),
        r is None ==> final(p)@.cut(),
        kept(*final(stack), *old(stack)),
        takes(final(p)@, old(p)@, g::prefix(old(stack).ctx, old(p)@.toks, old(p)@.pos)),
        fine(final(p)@, old(p)@) ==> sole(r->0, old(stack).ctx, old(p)@.pos, final(p)@),
    decreases old(p)@.left(), 3nat,
)]
pub(super) fn primary(p: &mut Parser<'_>, stack: &mut Stack) -> Option<CompletedMarker> {
    let stops = stack.ctx.stops;
    let shape = shape(p, stack);
    let done = match shape {
        Shape::Group => paren_expr(p, stack),
        Shape::Lambda => lambda(p, stack),
        Shape::FieldSet => Some(field_set(p, stack.ctx)),
        Shape::Call => call(p, stack),
        Shape::Simple => Some(simple(p, stack.ctx)),
    };
    proof! {
        let (x, t, i) = (old(stack).ctx, p@.toks, old(p)@.pos);
        super::lemma_reached(x, t);
        lemma_operand(x, t, i, p@.pos);
        assert(takes(p@, old(p)@, g::primary(x, t, i)));
        assert(fine(p@, old(p)@) ==> sole(done->0, x, i, p@));
        if !p@.cut() && !g::segment(p@.toks, p@.pos) {
            assert(g::links(g::args(x), t, p@.pos) == Some(p@.pos));
        }
    }
    let done = if links(p) {
        postfix(p, stack, done)
    } else {
        done
    };
    stack.ctx.stops = stops;
    done
}

/// What an operand is, by its first tokens.
#[verus_verify]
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
#[verus_spec(r =>
    requires
        ready(*p),
        old(stack).ctx.search,
    ensures
        final(stack).levels == old(stack).levels,
        final(stack).chains == old(stack).chains,
        final(stack).ctx == if r is Group {
            g::free(old(stack).ctx)
        } else {
            old(stack).ctx
        },
        p@.cut() || {
            let (x, t, i) = (old(stack).ctx, p@.toks, p@.pos);
            match r {
                Shape::Group => g::on(t, i, K::L_PAREN),
                Shape::Lambda => g::called(x, t, i) && g::opens_lambda(t, i),
                Shape::FieldSet => g::called(x, t, i) && !g::opens_lambda(t, i) && !x.computes
                    && g::field_set(t[i].text),
                Shape::Call => g::called(x, t, i) && !g::opens_lambda(t, i) && (x.computes
                    || !g::field_set(t[i].text)),
                Shape::Simple => !g::on(t, i, K::L_PAREN) && !g::called(x, t, i),
            }
        },
)]
fn shape(p: &Parser<'_>, stack: &mut Stack) -> Shape {
    if on(p, 0, K::L_PAREN) {
        // In a group the words of the stage are names again.
        stack.ctx.stops = Words::Nothing;
        return Shape::Group;
    }
    let computes = stack.ctx.computes;
    if !(on(p, 0, K::IDENT) && on(p, 1, K::L_PAREN) && (computes || p.touches(0))) {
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
#[verus_spec(r =>
    requires
        ready(*old(p)),
        old(p)@.live(),
        ctx.search,
    ensures
        ready(*final(p)),
        takes(
            final(p)@,
            old(p)@,
            {
                let (t, i) = (old(p)@.toks, old(p)@.pos);
                if g::on(t, i, K::IDENT) || g::on(t, i, K::BACKTICK_NAME) || g::dollar(t, i)
                    || g::word_name(t, i) {
                    g::field(ctx, t, i)
                } else if g::on_any(t, i, g::singles()) {
                    Some(i + 1)
                } else {
                    None
                }
            },
        ),
        fine(final(p)@, old(p)@) ==> (r.node().0 == K::FIELD.code()) == {
            let (t, i) = (old(p)@.toks, old(p)@.pos);
            g::on(t, i, K::IDENT) || g::on(t, i, K::BACKTICK_NAME) || g::dollar(t, i)
                || g::word_name(t, i)
        },
)]
fn simple(p: &mut Parser<'_>, ctx: Ctx) -> CompletedMarker {
    proof! {
        reveal(g::dollar);
        reveal(g::word_name);
    }
    if on(p, 0, K::ERROR_TOKEN) && is(p.current_text(), "$") && on(p, 1, K::IDENT) && p.touches(0) {
        return field(p, ctx);
    }
    if word_name(p) {
        let m = p.start();
        p.bump_as(K::IDENT.raw());
        return m.complete(p, K::FIELD.raw());
    }
    super::simple(p, ctx)
}

/// Whether the parser is at `func(a, b) ->`.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        p@.cut() || r == g::opens_lambda(p@.toks, p@.pos),
)]
fn opens_lambda(p: &Parser<'_>) -> bool {
    proof! { reveal(g::opens_lambda); }
    if !at_word(p, "func") {
        return false;
    }
    let mut n = 2;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            2 <= n,
            n == 2 || p@.pos + n <= p@.toks.len(),
            p@.cut() || g::parameters_end(p@.toks, p@.pos + 2) == g::parameters_end(
                p@.toks,
                p@.pos + n,
            ),
        decreases p@.toks.len() + 2 - n,
    ))]
    while on(p, n, K::IDENT) || on(p, n, K::COMMA) {
        proof! { p.lemma_length(); }
        n += 1;
    }
    proof! {
        p.lemma_length();
        lemma_parameters_end(p@.toks, p@.pos + n);
    }
    on(p, n, K::R_PAREN) && on(p, n + 1, K::ARROW)
}

/// `func ( [ name { , name } ] ) -> expr`.
#[inline(never)]
#[verus_spec(r =>
    requires
        ready(*old(p)),
        old(p)@.live(),
        old(stack).ctx.search,
        old(p)@.cut() || g::on(old(p)@.toks, old(p)@.pos + 1, K::L_PAREN),
    ensures
        ready(*final(p)),
        r is None ==> final(p)@.cut(),
        r is Some ==> r->0.node().0 != K::FIELD.code(),
        kept(*final(stack), *old(stack)),
        takes(final(p)@, old(p)@, g::lambda(old(stack).ctx, old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 1nat,
)]
fn lambda(p: &mut Parser<'_>, stack: &mut Stack) -> Option<CompletedMarker> {
    if !p.enter() {
        return None;
    }
    let m = p.start();
    p.bump_as(K::FUNC_KW.raw());
    p.bump();
    parameters(p);
    close_paren(p, stack.ctx);
    proof! {
        let (t, i) = (p@.toks, old(p)@.pos);
        assert(p@.cut() || p@.depth == old(p)@.depth + 1);
        assert(stands(
            p@,
            old(p)@,
            if g::on(t, i + 2, K::R_PAREN) {
                Some(i + 3)
            } else {
                g::parameters(t, i + 2)
            },
            Some(p@.pos),
        ));
    }
    if !eat(p, K::ARROW) {
        p.error(super::STRAY_ARROW);
    }
    if starts_operand(p, stack.ctx) {
        expr(p, stack);
    } else {
        fail(p, stack.ctx, EXPECTED_EXPRESSION);
    }
    p.exit();
    Some(m.complete(p, K::LAMBDA.raw()))
}

/// `[ name { , name } ]`, before the `)` of a lambda.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.level(old(p)@),
        stands(
            final(p)@,
            old(p)@,
            if g::on(old(p)@.toks, old(p)@.pos, K::R_PAREN) {
                Some(old(p)@.pos + 1)
            } else {
                g::parameters(old(p)@.toks, old(p)@.pos)
            },
            g::closed(final(p)@.toks, final(p)@.pos),
        ),
)]
fn parameters(p: &mut Parser<'_>) {
    if on(p, 0, K::R_PAREN) {
        return;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            p@.level(old(p)@),
        invariant_except_break
            stands(
                p@,
                old(p)@,
                g::parameters(old(p)@.toks, old(p)@.pos),
                g::parameters(p@.toks, p@.pos),
            ),
        ensures
            stands(
                p@,
                old(p)@,
                g::parameters(old(p)@.toks, old(p)@.pos),
                g::closed(p@.toks, p@.pos),
            ),
        decreases p@.left(),
    ))]
    loop {
        if on(p, 0, K::IDENT) {
            p.bump();
        } else {
            p.error(EXPECTED_COLUMN);
        }
        if !eat(p, K::COMMA) {
            break;
        }
    }
}

/// What ends the expression in a call's arguments: an aggregate's `where`.
#[verus_spec(r => ensures r == g::args(ctx).stops)]
pub(super) fn argument_stops(ctx: Ctx) -> Words {
    if ctx.computes {
        Words::Where
    } else {
        Words::Nothing
    }
}

/// The `where` after an argument of an aggregate, left open for its expression.
#[inline(never)]
#[verus_spec(r =>
    requires
        ready(*old(p)),
        ctx.search,
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        final(p)@.level(old(p)@),
        r is Some ==> final(p)@.live() && (final(p)@.cut() || {
            &&& ctx.computes && g::word(old(p)@.toks, old(p)@.pos, "where"@)
            &&& final(p)@.pos == old(p)@.pos + 1 && final(p)@.errors == old(p)@.errors
            &&& g::starts(ctx, final(p)@.toks, final(p)@.pos)
        }),
        r is None ==> final(p)@.cut() || if ctx.computes && g::word(
            old(p)@.toks,
            old(p)@.pos,
            "where"@,
        ) {
            &&& final(p)@.errors.len() > old(p)@.errors.len()
            &&& !g::starts(ctx, old(p)@.toks, old(p)@.pos + 1)
        } else {
            final(p)@.pos == old(p)@.pos && final(p)@.errors == old(p)@.errors
        },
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

/// Whether the current token is a string that touches what is before it: after a path that ends in a
/// dot it is a key (`field."key"`).
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == (g::on_any(p@.toks, p@.pos, g::strings()) && opentide_parse::touching(
            p@.toks,
            p@.pos - 1,
        )),
)]
pub(super) fn at_quoted_key(p: &Parser<'_>) -> bool {
    on_any(p, 0, STRINGS) && p.touches_previous()
}

/// Whether the name the parser is at ends in a dot, which a quoted key can follow.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        p@.cut() || r == {
            let (t, i) = (p@.toks, p@.pos);
            g::on(t, i, K::IDENT) && t[i].text.len() > 0 && t[i].text.last() == '.'
        },
)]
pub(super) fn ends_in_dot(p: &Parser<'_>) -> bool {
    on(p, 0, K::IDENT) && ends(p.current_text(), '.')
}

/// Whether the operator word the parser is at is a name: it has no modifier, and what follows it is
/// no value.
#[verus_spec(r =>
    requires
        ready(*p),
        p@.live(),
    ensures
        p@.cut() || r == (!p@.toks[p@.pos].text.contains(':') && !(g::on_any(
            p@.toks,
            p@.pos + 1,
            g::terms(),
        ) || g::on(p@.toks, p@.pos + 1, K::MINUS))),
)]
pub(super) fn names(p: &Parser<'_>) -> bool {
    !holds(p.current_text(), ':') && !starts_value(p)
}

/// Whether the token after the current one can start a value: what tells a word operator from a name.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        p@.cut() || r == (g::on_any(p@.toks, p@.pos + 1, g::terms()) || g::on(
            p@.toks,
            p@.pos + 1,
            K::MINUS,
        )),
)]
fn starts_value(p: &Parser<'_>) -> bool {
    on_any(p, 1, TERM_START) || on(p, 1, K::MINUS)
}

// The contract of a stage's body, with `crate::grammar`. Ghost only, erased from a normal build.
verus! {

broadcast use {super::group_follows, crate::grammar::lemma_errors};

/// Between the expressions of a stage: the calls that wait are as they were.
spec fn moving(new: Stack, old: Stack) -> bool {
    &&& new.levels@ == old.levels@
    &&& new.chains@ == old.chains@
    &&& new.ctx.search
}

/// What an operand of a hunt is, by its first tokens, and whether it is one field name, `end` being
/// where it was read to.
proof fn lemma_operand(x: Ctx, t: Seq<opentide_parse::Tok>, i: int, end: int)
    requires
        x.search,
    ensures
        ({
            let named = g::on(t, i, K::IDENT) || g::on(t, i, K::BACKTICK_NAME) || g::dollar(t, i)
                || g::word_name(t, i);
            if g::on(t, i, K::L_PAREN) {
                &&& g::primary(x, t, i) == g::group(g::free(x), t, i)
                &&& !g::lone_field(x, t, i, end)
                &&& super::reached(x, t, i, end)
            } else if g::called(x, t, i) {
                &&& g::primary(x, t, i) == if g::opens_lambda(t, i) {
                    g::lambda(x, t, i)
                } else if !x.computes && g::field_set(t[i].text) {
                    g::fields(x, t, i + 2)
                } else {
                    g::call(g::args(x), t, i)
                }
                &&& !g::lone_field(x, t, i, end)
                &&& super::reached(x, t, i, end)
            } else {
                &&& g::primary(x, t, i) == if named {
                    g::field(x, t, i)
                } else if g::on_any(t, i, g::singles()) {
                    Some(i + 1)
                } else {
                    None
                }
                &&& g::lone_field(x, t, i, end) == (named && g::field(x, t, i) == Some(end))
                &&& g::primary(x, t, i) == Some(end) ==> super::reached(x, t, i, end)
            }
        }),
{
    reveal(g::names_field);
    reveal(g::dollar);
    reveal(g::word_name);
    reveal(g::lone_field);
    reveal(super::reached);
}

/// The names and commas end no earlier than they start.
proof fn lemma_parameters_end(t: Seq<opentide_parse::Tok>, i: int)
    ensures
        g::parameters_end(t, i) >= i,
    decreases g::left(t, i),
{
    if g::on(t, i, K::IDENT) || g::on(t, i, K::COMMA) {
        lemma_parameters_end(t, i + 1);
    }
}

/// How far the body is from its end, where it reads no token.
spec fn nearer(next: Next) -> int {
    match next {
        Next::Start => 9,
        Next::Assignment | Next::SortKey | Next::LookupKey => 8,
        Next::Assigned | Next::Sorted | Next::LookedUp | Next::Parsed(_) => 7,
        Next::By => 6,
        Next::On => 5,
        Next::OnKey => 4,
        Next::Totals => 3,
        Next::Done => 0,
    }
}

impl Body {
    /// Where the body is read: at its start the place is the query's, after it the
    /// stage's own.
    spec fn placed(self, x: Ctx) -> bool {
        &&& x.search
        &&& self.next is Start ==> x == g::initial(true) && self.clause is None
    }

    /// What is left at `at`, after a step that says `value`: an expression of
    /// that level first, if one stands there.
    spec fn left(self, value: Option<u8>, x: Ctx, at: opentide_parse::Cursor) -> Option<int> {
        match value {
            Some(min) => self.goes_on(min, x, at),
            None => self.rest(x, at.toks, at.pos),
        }
    }

    /// The rule that reads what is left of the body.
    #[verifier::opaque]
    spec fn rest(self, x: Ctx, t: Seq<opentide_parse::Tok>, i: int) -> Option<int> {
        match self.next {
            Next::Start => match self.node {
                // Their branches are read before the body.
                K::JOIN_STAGE => g::on_clause(g::within(self.node), t, i),
                K::UNION_STAGE => Some(i),
                _ => g::body(self.node, t, i),
            },
            Next::Assignment => self.grouped(x, t, g::assignments(x, t, i)),
            Next::Assigned => self.grouped(x, t, g::assigned(x, t, i)),
            Next::By => g::by_clause(x, t, i),
            Next::SortKey => g::sort_keys(x, t, i),
            Next::Sorted => g::sorted(x, t, i),
            Next::Parsed(format) => g::parsed(format, t, i),
            Next::LookupKey => g::lookup_keys(x, t, i),
            Next::LookedUp => g::looked_up(x, t, i),
            Next::On => self.totalled(t, g::on_clause(x, t, i)),
            Next::OnKey => self.totalled(t, g::on_more(x, t, i)),
            Next::Totals => self.totalled(t, Some(i)),
            Next::Done => Some(i),
        }
    }

    /// After assignments that end at `end`: the `by` of `group` and `top`.
    spec fn grouped(self, x: Ctx, t: Seq<opentide_parse::Tok>, end: Option<int>) -> Option<int> {
        match end {
            Some(e) => if self.clause is None && (self.node == K::GROUP_STAGE || self.node
                == K::TOP_STAGE) {
                g::by_clause(x, t, e)
            } else {
                Some(e)
            },
            None => None,
        }
    }

    /// After an `on` clause that ends at `end`: what `transpose` ends with.
    spec fn totalled(self, t: Seq<opentide_parse::Tok>, end: Option<int>) -> Option<int> {
        match end {
            Some(e) => if self.node == K::TRANSPOSE_STAGE {
                g::totals(t, e)
            } else {
                Some(e)
            },
            None => None,
        }
    }

    /// What is left where an expression of the level `min` stands at `at`.
    #[verifier::opaque]
    spec fn goes_on(self, min: u8, x: Ctx, at: opentide_parse::Cursor) -> Option<int> {
        match if min == ADD {
            g::binary(x, at.toks, at.pos, g::ADD as int)
        } else {
            g::expr(x, at.toks, at.pos)
        } {
            Some(e) => self.rest(x, at.toks, e),
            None => None,
        }
    }
}

} // verus!
