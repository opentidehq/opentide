//! Queries and their commands: the source commands and the pipeline. The
//! processing commands are in `processing.rs`.

use super::expressions::{constant, map_expression, reserved_word};
use super::{
    Item, Reserved, at, at_kw, comma_list, eat, expect, expect_kw, keyword, nth_kw, on, on_any,
    processing, token_node,
};
#[cfg(verus_keep_ghost)]
use super::{eats, live, partly, ready};
#[cfg(verus_keep_ghost)]
use crate::grammar as g;
use crate::syntax::SyntaxKind as K;
#[cfg(verus_keep_ghost)]
use opentide_parse::group_follows;
use opentide_parse::{Parser, TokenSet};
use vstd::prelude::*;

/// Where a command that went wrong stops eating tokens.
#[verus_spec(ensures true)]
pub(super) const COMMAND_END: TokenSet = K::set(&[K::PIPE, K::R_PAREN, K::SEMI]);

/// Where a pipeline goes on, or gives way to what it is in.
#[verus_spec(ensures forall|k: u16| #[trigger] PIPE_OR_PAREN@.contains(k) <==> k == K::PIPE.code() || k == K::R_PAREN.code())]
const PIPE_OR_PAREN: TokenSet = K::set(&[K::PIPE, K::R_PAREN]);

/// What may start a query, and a subquery: for the error where none does.
#[verus_spec(ensures true)]
const SOURCES: TokenSet = K::set(&[K::FROM_KW, K::TS_KW, K::ROW_KW, K::SHOW_KW, K::EXPLAIN_KW]);
#[verus_spec(ensures true)]
const SUBQUERY_SOURCES: TokenSet = K::set(&[K::FROM_KW, K::TS_KW, K::ROW_KW]);

/// What a PromQL query is made of.
#[verus_spec(ensures forall|k: u16| #[trigger] PROMQL_START@.contains(k) <==> k == K::PROMQL_WORD.code() || k == K::STRING_LIT.code() || k == K::L_PAREN.code())]
const PROMQL_START: TokenSet = K::set(&[K::PROMQL_WORD, K::STRING_LIT, K::L_PAREN]);

/// Whether the query or the command ends here.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.quiet(old(p)@),
        final(p)@.cut() || r == g::ends(old(p)@.toks, old(p)@.pos),
)]
pub(super) fn at_end(p: &mut Parser<'_>) -> bool {
    p.at_set(PIPE_OR_PAREN) || p.at_eof()
}

/// `SetCommand = 'set' name:Identifier '=' value:(Constant | MapExpression) ';'`
#[verus_spec(
    requires
        ready(*old(p)),
        live(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::set(old(p)@.toks, old(p)@.pos)),
        final(p)@.left() < old(p)@.left(),
)]
pub(super) fn set_command(p: &mut Parser<'_>) {
    proof! { reveal(g::set); }
    let m = p.start();
    p.bump_as(K::SET_KW.raw());
    if Reserved::Set.at(p) {
        reserved_word(p);
    } else {
        identifier(p);
    }
    expect(p, K::EQ, "expected `=`");
    if at(p, K::L_BRACE) {
        map_expression(p);
    } else {
        constant(p);
    }
    expect(p, K::SEMI, "expected `;` after the setting");
    m.complete(p, K::SET_COMMAND.raw());
}

/// An identifier node.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, if g::text(old(p)@.toks, old(p)@.pos) { Some(old(p)@.pos + 1) } else { None }),
)]
pub(super) fn identifier(p: &mut Parser<'_>) {
    // The lexer reads no `IDENT`: this is for the error's expected set.
    p.at(K::IDENT.raw());
    if on(p, 0, K::WORD) {
        token_node(p, K::IDENT, K::IDENTIFIER);
    } else if on(p, 0, K::QUOTED_IDENT) {
        token_node(p, K::QUOTED_IDENT, K::QUOTED_IDENTIFIER);
    } else {
        p.err_recover("expected a name", COMMAND_END);
    }
}

/// `Query = source:SourceCommand ('|' command:ProcessingCommand)*`
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::query(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 90nat,
)]
pub(super) fn query(p: &mut Parser<'_>) {
    proof! { reveal(g::query); reveal(g::source); }
    let m = p.start();
    if p.enter() {
        source_command(p);
        pipeline(p);
        p.exit();
    }
    m.complete(p, K::QUERY.raw());
}

/// `('|' command)*`: tokens that are neither are one error, then it goes on.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::pipeline(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 80nat,
)]
pub(super) fn pipeline(p: &mut Parser<'_>) {
    proof! { reveal(g::pipeline); reveal(g::command); }
    proof_decl! { let ghost begun = p@; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            partly(
                p@,
                begun,
                g::pipeline(begun.toks, begun.pos),
                g::pipeline(begun.toks, p@.pos),
            ),
        ensures
            ready(*p),
            p@.reads(begun, g::pipeline(begun.toks, begun.pos)),
        decreases p@.left(),
    ))]
    loop {
        proof! { reveal(g::pipeline); reveal(g::command); }
        if eat(p, K::PIPE) {
            processing::command(p);
        } else if p.at_eof() || at(p, K::R_PAREN) {
            break;
        } else {
            p.err_until("expected `|` or the end of the query", PIPE_OR_PAREN);
        }
    }
}

#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::source(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 80nat,
)]
fn source_command(p: &mut Parser<'_>) {
    proof! { reveal(g::source); reveal(g::query); }
    if on(p, 0, K::COMMAND_WORD) {
        return unknown_command(p);
    }
    match keyword(p) {
        Some(K::FROM_KW) => from_command(p, K::FROM_KW),
        Some(K::TS_KW) => from_command(p, K::TS_KW),
        Some(K::ROW_KW) => row_command(p),
        Some(K::SHOW_KW) => {
            let m = p.start();
            p.bump_as(K::SHOW_KW.raw());
            expect_kw(p, K::INFO_KW);
            m.complete(p, K::SHOW_COMMAND.raw());
        }
        Some(K::PROMQL_KW) => promql_command(p),
        Some(K::EXPLAIN_KW) => {
            let m = p.start();
            p.bump_as(K::EXPLAIN_KW.raw());
            expect(p, K::L_PAREN, "expected `(` after `explain`");
            query(p);
            expect(p, K::R_PAREN, "expected `)`");
            m.complete(p, K::EXPLAIN_COMMAND.raw());
        }
        _ => {
            p.at_set(SOURCES);
            p.err_recover("expected a source command", COMMAND_END);
        }
    }
}

/// `ROW`: `name = value` or `value`, comma separated.
#[verus_spec(
    requires
        ready(*old(p)),
        live(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::list(old(p)@.toks, old(p)@.pos + 1, Item::Field)),
    decreases old(p)@.left(), 0nat,
)]
fn row_command(p: &mut Parser<'_>) {
    proof! { reveal(g::list); reveal(g::item); }
    let m = p.start();
    p.bump_as(K::ROW_KW.raw());
    comma_list(p, Item::Field);
    m.complete(p, K::ROW_COMMAND.raw());
}

/// `FromCommand`, `TsCommand`: a list of index patterns and subqueries.
#[verus_spec(
    requires
        ready(*old(p)),
        live(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::from(old(p)@.toks, old(p)@.pos + 1)),
    decreases old(p)@.left(), 0nat,
)]
fn from_command(p: &mut Parser<'_>, kw: K) {
    proof! { reveal(g::from); reveal(g::list); }
    let m = p.start();
    p.bump_as(kw.raw());
    comma_list(p, Item::Source);
    if at_kw(p, K::METADATA_KW) || (at(p, K::L_BRACK) && nth_kw(p, 1, K::METADATA_KW)) {
        metadata(p);
    }
    let kind = if matches!(kw, K::FROM_KW) {
        K::FROM_COMMAND
    } else {
        K::TS_COMMAND
    };
    m.complete(p, kind.raw());
}

/// A source of `FROM`: a subquery or an index pattern.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::item(old(p)@.toks, old(p)@.pos, Item::Source)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn source(p: &mut Parser<'_>) {
    proof! { reveal(g::item); reveal(g::aggregate); reveal(g::expr); reveal(g::field); reveal(g::order); reveal(g::subquery); reveal(g::from); reveal(g::list); reveal(g::pipeline); }
    if at(p, K::L_PAREN) {
        source_subquery(p);
    } else {
        index_pattern(p, Reserved::From);
    }
}

/// Whether the parser is at source text that is no `reserved` word.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.quiet(old(p)@),
        r ==> live(*old(p)),
        final(p)@.cut() || r == g::sourced(old(p)@.toks, old(p)@.pos, reserved),
)]
fn at_source(p: &mut Parser<'_>, reserved: Reserved) -> bool {
    at(p, K::SOURCE_TEXT) && !reserved.at(p)
}

/// `IndexPattern = (cluster:Cluster ':')? name:IndexName ('::' selector:Selector)?`, in a command
/// that reads the `reserved` words as its own.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::index(old(p)@.toks, old(p)@.pos, reserved)),
)]
pub(super) fn index_pattern(p: &mut Parser<'_>, reserved: Reserved) {
    proof! { reveal(g::index); }
    let m = p.start();
    if at(p, K::STRING_LIT) {
        let name = p.start();
        token_node(p, K::STRING_LIT, K::STRING);
        name.complete(p, K::INDEX_NAME.raw());
    } else if at_source(p, reserved) {
        if on(p, 1, K::COLON) {
            token_node(p, K::SOURCE_TEXT, K::CLUSTER);
            p.bump();
        }
        if at_source(p, reserved) {
            token_node(p, K::SOURCE_TEXT, K::INDEX_NAME);
        } else {
            p.error("expected an index pattern after the cluster");
        }
        // The words after `JOIN` have no `::`.
        if !matches!(reserved, Reserved::Join) && eat(p, K::COLON_COLON) {
            if at_source(p, reserved) {
                token_node(p, K::SOURCE_TEXT, K::SELECTOR);
            } else {
                p.error("expected a selector after `::`");
            }
        }
    } else if at(p, K::SOURCE_TEXT) || nth_kw(p, 0, K::ON_KW) {
        // `FROM a, METADATA _id`, `LOOKUP JOIN ON x`: the keyword starts what follows.
        p.error("expected an index pattern");
    } else {
        p.err_recover("expected an index pattern", COMMAND_END);
    }
    m.complete(p, K::INDEX_PATTERN.raw());
}

/// `( FROM ... | command ... )`.
#[verus_spec(
    requires
        ready(*old(p)),
        live(*old(p)),
        g::on(old(p)@.toks, old(p)@.pos, K::L_PAREN),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::subquery(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 0nat,
)]
pub(super) fn source_subquery(p: &mut Parser<'_>) {
    proof! { reveal(g::subquery); reveal(g::from); reveal(g::list); reveal(g::pipeline); }
    let m = p.start();
    if p.enter() {
        p.bump();
        match keyword(p) {
            Some(K::FROM_KW) => from_command(p, K::FROM_KW),
            Some(K::TS_KW) => from_command(p, K::TS_KW),
            Some(K::ROW_KW) => row_command(p),
            _ => {
                p.at_set(SUBQUERY_SOURCES);
                p.err_recover("expected `from`, `ts` or `row`", COMMAND_END);
            }
        }
        pipeline(p);
        expect(p, K::R_PAREN, "expected `)`");
        p.exit();
    }
    m.complete(p, K::SOURCE_SUBQUERY.raw());
}

/// `METADATA _id, ...`, or the 8.19 form `[METADATA _id]`.
#[verus_spec(
    requires
        ready(*old(p)),
        live(*old(p)),
        old(p)@.cut() || g::kw(old(p)@.toks, if g::on(old(p)@.toks, old(p)@.pos, K::L_BRACK) { old(p)@.pos + 1 } else { old(p)@.pos }, K::METADATA_KW),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, if g::on(old(p)@.toks, old(p)@.pos, K::L_BRACK) { g::then(old(p)@.toks, g::list(old(p)@.toks, old(p)@.pos + 2, Item::Metadata), K::R_BRACK) } else { g::list(old(p)@.toks, old(p)@.pos + 1, Item::Metadata) }),
    decreases old(p)@.left(), 40nat,
)]
fn metadata(p: &mut Parser<'_>) {
    let m = p.start();
    let bracket = eat(p, K::L_BRACK);
    expect_kw(p, K::METADATA_KW);
    comma_list(p, Item::Metadata);
    if bracket {
        expect(p, K::R_BRACK, "expected `]`");
    }
    m.complete(p, K::METADATA.raw());
}

/// A field of `METADATA`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::plain(old(p)@.toks, old(p)@.pos, Item::Metadata)),
)]
pub(super) fn metadata_field(p: &mut Parser<'_>) {
    proof! { reveal(g::plain); }
    if at_source(p, Reserved::From) {
        token_node(p, K::SOURCE_TEXT, K::METADATA_FIELD);
    } else {
        p.error("expected a metadata field");
    }
}

/// `PROMQL`: raw text, strings and balanced parentheses, up to the pipe.
#[verus_spec(
    requires
        ready(*old(p)),
        live(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::promql(old(p)@.toks, old(p)@.pos + 1)),
)]
fn promql_command(p: &mut Parser<'_>) {
    proof! { reveal(g::promql); }
    let m = p.start();
    p.bump_as(K::PROMQL_KW.raw());
    if !on_any(p, 0, &PROMQL_START) {
        p.error("expected a PromQL query");
    }
    balanced(p);
    m.complete(p, K::PROMQL_COMMAND.raw());
}

/// Text, strings and balanced parentheses.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::balanced(old(p)@.toks, old(p)@.pos, 0)),
)]
fn balanced(p: &mut Parser<'_>) {
    proof_decl! { let ghost begun = p@; }
    let mut open = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            open <= p@.pos || p@.halted,
            partly(
                p@,
                begun,
                g::balanced(begun.toks, begun.pos, 0),
                g::balanced(begun.toks, p@.pos, open as int),
            ),
            p@.cut() || p@.errors == begun.errors,
        ensures
            ready(*p),
            p@.follows(begun),
            p@.level(begun),
            p@.cut() || p@.errors == begun.errors && g::balanced(begun.toks, begun.pos, 0) == if open
                > 0 {
                None
            } else {
                Some(p@.pos)
            },
        decreases p@.left(),
    ))]
    loop {
        proof! { p.lemma_length(); }
        if on(p, 0, K::PROMQL_WORD) {
            token_node(p, K::PROMQL_WORD, K::PROMQL_TEXT);
        } else if on(p, 0, K::STRING_LIT) {
            token_node(p, K::STRING_LIT, K::STRING);
        } else if on(p, 0, K::L_PAREN) {
            open += 1;
            p.bump();
        } else if open > 0 && on(p, 0, K::R_PAREN) {
            open -= 1;
            p.bump();
        } else {
            break;
        }
    }
    if open > 0 {
        p.error("expected `)`");
    }
}

/// `UnknownCommand = name:CommandName (String | UnknownText)*`: a command
/// the grammar does not know, kept so the engine can report it.
#[verus_spec(
    requires
        ready(*old(p)),
        live(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, Some(g::unknown(old(p)@.toks, old(p)@.pos + 1))),
)]
pub(super) fn unknown_command(p: &mut Parser<'_>) {
    proof_decl! { let ghost begun = p@; }
    let m = p.start();
    token_node(p, K::COMMAND_WORD, K::COMMAND_NAME);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            p@.follows(begun),
            p@.level(begun),
            p@.cut() || p@.errors == begun.errors && begun.pos < p@.pos && g::unknown(
                begun.toks,
                begun.pos + 1,
            ) == g::unknown(begun.toks, p@.pos),
        ensures
            ready(*p),
            eats(p@, begun, Some(g::unknown(begun.toks, begun.pos + 1))),
        decreases p@.left(),
    ))]
    loop {
        if at(p, K::STRING_LIT) {
            token_node(p, K::STRING_LIT, K::STRING);
        } else if at(p, K::UNKNOWN_WORD) {
            token_node(p, K::UNKNOWN_WORD, K::UNKNOWN_TEXT);
        } else {
            break;
        }
    }
    m.complete(p, K::UNKNOWN_COMMAND.raw());
}

verus! {

broadcast use group_follows;

} // verus!
