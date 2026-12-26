//! The operators that reshape a table: `parse`, `mv-expand`, `make-series`,
//! `fork`, `scan`, `render`, `reduce` and their like.

use super::{
    operator,
    shared::{
        Item, assignment_or_expr, at_named_option, declared_name, hint_options, list, mv_options,
        named_options, nulls, option_after_name, options, paren_subquery, refuse_own_word,
        table_call, typed_columns, with_options,
    },
    tabular_expression,
};
#[cfg(verus_keep_ghost)]
use crate::grammar as g;
use crate::parser::reserved::Place;
use crate::parser::{P, expr, statement};
#[cfg(verus_keep_ghost)]
use crate::parser::{bad, lemma_kinds, reads, ready, within};
use crate::syntax::SyntaxKind as K;
#[cfg(verus_keep_ghost)]
use opentide_parse::{Tok, group_follows};
use vstd::prelude::*;

/// `parse-kv`: the expression, the typed columns and the options.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::PARSE_KV_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::parse_kv_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn parse_kv(p: &mut P<'_>) -> K {
    proof! {
        reveal(g::parse_kv_);
        reveal(g::expr);
        p.0.lemma_length();
    }
    p.bump();
    expr::expr(p);
    if p.expect(K::AS_KW) {
        typed_columns(p);
    }
    // `parse-kv` knows no other option.
    let options = [
        "pair_delimiter",
        "kv_delimiter",
        "quote",
        "escape",
        "greedy",
        "regex",
    ];
    proof! { assert(options@ =~= g::parse_kv_options()); }
    with_options(p, &options);
    K::PARSE_KV_OPERATOR
}

/// `render` and its legacy properties.
// unproved(pending #5185)
#[verus_verify(external_body)]
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::RENDER_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::render_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn render_operator(p: &mut P<'_>) -> K {
    p.bump();
    // `3Dchart` is Kusto's one chart type that starts with a digit (#3440):
    // it rejects `3dchart` as it does any other name of the kind.
    let chart = p.nth_text(0);
    if chart.starts_with(|c: char| c.is_ascii_digit()) && chart != "3Dchart" {
        p.expected("a name");
        if p.name_at(0) {
            p.bump_as(K::IDENT);
        }
    } else {
        p.expect_name();
    }
    // The legacy properties before `with`: `render barchart kind=stacked`.
    // Kusto reads `kind` and `accumulate` as an option value,
    // `title` as a primary expression with no operator after it.
    loop {
        if at_named_option(p, &["kind", "accumulate"]) {
            option_after_name(p, K::OPERATOR_OPTION);
        } else if at_named_option(p, &["title"]) {
            let property = p.start();
            p.bump_as(K::IDENT);
            p.bump();
            expr::postfix(p);
            p.done(property, K::NAMED_ARGUMENT);
        } else {
            break;
        }
    }
    if p.at(K::WITH_KW) {
        render_with(p);
    }
    K::RENDER_OPERATOR
}

/// `fork` and its branches.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::FORK_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::fork_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn fork_operator(p: &mut P<'_>) -> K {
    proof! { reveal(g::fork_); }
    p.bump();
    proof_decl! {
        let ghost begun = p@;
        let ghost whole = g::fork_(old(p)@.toks, old(p)@.pos);
    }
    proof! {
        reveal(g::fork_branches);
        reveal(g::fork_branch);
        p.0.lemma_length();
    }
    let named = at_branch_name(p);
    fork_branch(p, named);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            begun.toks == p@.toks,
            begun.left() < old(p)@.left(),
        invariant_except_break
            ready(*p),
            p@.left() <= begun.left(),
            within(p@, begun, whole, g::more_branches(p@.toks, p@.pos)),
        ensures
            ready(*p),
            within(p@, begun, whole, Some(p@.pos)),
        decreases p@.left(),
    ))]
    loop {
        proof! {
            reveal(g::fork_branches);
            reveal(g::fork_branch);
            p.0.lemma_length();
        }
        let group = p.at(K::L_PAREN);
        let named = !group && at_branch_name(p);
        if !(group || named) {
            break;
        }
        fork_branch(p, named);
    }
    K::FORK_OPERATOR
}

/// Whether a branch of `fork` has a name here.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::branch_named(p@.toks, p@.pos),
)]
fn at_branch_name(p: &P<'_>) -> bool {
    proof! { p.0.lemma_length(); }
    matches!(p.nth(p.name_width(0)), K::EQ) && p.any_name_at(0)
}

/// `parse kind=regex x with * "a" b:long`
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::PARSE_KW) || g::on(old(p)@.toks, old(p)@.pos, K::PARSE_WHERE_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::parse_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn parse_operator(p: &mut P<'_>) -> K {
    proof! {
        reveal(g::parse_);
        reveal(g::options);
        reveal(g::expr);
        p.0.lemma_length();
    }
    let kind = if matches!(p.current(), K::PARSE_KW) {
        K::PARSE_OPERATOR
    } else {
        K::PARSE_WHERE_OPERATOR
    };
    p.bump();
    options(p);
    expr::expr(p);
    p.expect(K::WITH_KW);
    parse_pattern(p);
    kind
}

/// The pattern of `parse`: at least one piece.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        within(final(p)@, old(p)@, g::parse_pieces(old(p)@.toks, old(p)@.pos), Some(final(p)@.pos)),
)]
fn parse_pattern(p: &mut P<'_>) {
    proof_decl! { let ghost whole = g::parse_pieces(old(p)@.toks, old(p)@.pos); }
    if !at_parse_piece(p) {
        proof! {
            reveal(g::parse_pieces);
            p.0.lemma_length();
        }
        p.expected("a pattern");
        return;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant_except_break
            ready(*p),
            p@.cut() || g::parse_piece_starts(p@.toks, p@.pos),
            within(p@, old(p)@, whole, g::parse_pieces(p@.toks, p@.pos)),
        ensures
            ready(*p),
            within(p@, old(p)@, whole, Some(p@.pos)),
        decreases p@.left(),
    ))]
    loop {
        proof! {
            reveal(g::parse_pieces);
            p.0.lemma_length();
        }
        parse_piece(p);
        if !at_parse_piece(p) {
            break;
        }
    }
}

/// Whether a piece of a pattern starts here.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::parse_piece_starts(p@.toks, p@.pos),
)]
fn at_parse_piece(p: &P<'_>) -> bool {
    proof! { p.0.lemma_length(); }
    matches!(p.current(), K::STRING | K::STAR) || p.any_name_at(0)
}

/// `"text"`, `*` or `name:type`, where one of them starts.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.cut() || g::parse_piece_starts(old(p)@.toks, old(p)@.pos),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::parse_piece(old(p)@.toks, old(p)@.pos)),
        old(p)@.live() ==> final(p)@.left() < old(p)@.left(),
)]
fn parse_piece(p: &mut P<'_>) {
    proof! { p.0.lemma_length(); }
    let m = p.start();
    if matches!(p.current(), K::STRING | K::STAR) {
        p.bump();
        p.done(m, K::PARSE_PIECE);
    } else {
        take_name(p, Place::Declared);
        if p.eat(K::COLON) {
            statement::type_(p);
        }
        p.done(m, K::PARSE_COLUMN);
    }
}

/// `mv-expand kind=array a, b = c to typeof(string) limit 10`
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::MV_EXPAND_KW) || g::on(old(p)@.toks, old(p)@.pos, K::MVEXPAND_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::mv_expand_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn mv_expand(p: &mut P<'_>) -> K {
    proof! {
        reveal(g::mv_expand_);
        reveal(g::items);
        reveal(g::expr);
        p.0.lemma_length();
    }
    p.bump();
    mv_options(p);
    list(p, Item::MvExpand);
    if p.eat(K::LIMIT_KW) {
        expr::expr(p);
    }
    K::MV_EXPAND_OPERATOR
}

/// `col`, `x = col`, `col to typeof(int)`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::mv_expand_item(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 26nat,
)]
pub(super) fn mv_expand_item(p: &mut P<'_>) {
    proof! { reveal(g::mv_expand_item); }
    let own = [K::LIMIT_KW, K::TO_KW];
    proof! { assert(own@ =~= seq![K::LIMIT_KW, K::TO_KW]); }
    refuse_own_word(p, &own);
    mv_item(p);
}

/// The same after `mv-apply`, which takes `limit = col` too.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::mv_apply_item(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 26nat,
)]
pub(super) fn mv_apply_item(p: &mut P<'_>) {
    proof! {
        reveal(g::mv_apply_item);
        p.0.lemma_length();
    }
    if !(matches!(p.nth(1), K::EQ) && matches!(p.current(), K::LIMIT_KW)) {
        let own = [K::LIMIT_KW, K::TO_KW];
        proof! { assert(own@ =~= seq![K::LIMIT_KW, K::TO_KW]); }
        refuse_own_word(p, &own);
    }
    mv_item(p);
}

/// One column of `mv-expand` or `mv-apply`, and the type it is read as.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::mv_item(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 25nat, 1nat,
)]
fn mv_item(p: &mut P<'_>) {
    proof! {
        reveal(g::assignment_or_expr);
        reveal(g::assignment);
        reveal(g::expr);
        p.0.lemma_length();
    }
    let m = p.start();
    assignment_or_expr(p);
    if p.eat(K::TO_KW) {
        p.expect(K::TYPEOF_KW);
        p.expect(K::L_PAREN);
        statement::typeof_type(p);
        p.expect(K::R_PAREN);
    }
    p.done(m, K::MV_EXPAND_ITEM);
}

/// `mv-apply x = col to typeof(int) limit 3 on (take 1)`
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::MV_APPLY_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::mv_apply_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn mv_apply(p: &mut P<'_>) -> K {
    proof! {
        reveal(g::mv_apply_);
        reveal(g::items);
        reveal(g::expr);
        reveal(g::paren_subquery);
        p.0.lemma_length();
    }
    p.bump();
    mv_options(p);
    if matches!(p.current(), K::ON_KW) && !matches!(p.nth(1), K::EQ) {
        let own = [K::ON_KW];
        proof! { assert(own@ =~= seq![K::ON_KW]); }
        refuse_own_word(p, &own);
    }
    list(p, Item::MvApply);
    if p.eat(K::LIMIT_KW) {
        expr::expr(p);
    }
    p.expect(K::ON_KW);
    paren_subquery(p);
    K::MV_APPLY_OPERATOR
}

// unproved(pending #5185)
#[verus_verify(external_body)]
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::MAKE_SERIES_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::make_series_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn make_series(p: &mut P<'_>) -> K {
    p.bump();
    mv_options(p);
    list(p, Item::SeriesAggregate);
    p.expect(K::ON_KW);
    expr::expr(p);
    if p.eat(K::IN_KW) {
        if p.current() == K::RANGE_KW && p.nth(1) == K::L_PAREN {
            expr::function_call(p);
        } else {
            p.expected("`range(start, stop, step)`");
        }
    } else {
        if p.eat(K::FROM_KW) {
            expr::expr(p);
        }
        if p.eat(K::TO_KW) {
            expr::expr(p);
        }
        if p.expect(K::STEP_KW) {
            expr::expr(p);
        }
    }
    if p.eat(K::BY_KW) {
        list(p, Item::AssignmentOrExpr);
    }
    K::MAKE_SERIES_OPERATOR
}

/// `x = avg(y) default = 0`
// unproved(pending #5185)
#[verus_verify(external_body)]
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::series_aggregate(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 26nat,
)]
pub(super) fn series_aggregate(p: &mut P<'_>) {
    refuse_own_word(p, &[K::FROM_KW, K::IN_KW, K::ON_KW]);
    let m = p.start();
    assignment_or_expr(p);
    if p.at(K::DEFAULT_KW) {
        let d = p.start();
        p.bump();
        p.expect(K::EQ);
        expr::expr(p);
        p.done(d, K::SERIES_DEFAULT);
    }
    p.done(m, K::SERIES_AGGREGATE);
}

/// `top-nested 3 of x with others = "o" by count() desc nulls last`
// unproved(pending #5185)
#[verus_verify(external_body)]
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::top_nested_clause(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 26nat,
)]
pub(super) fn top_nested_clause(p: &mut P<'_>) {
    let m = p.start();
    p.expect(K::TOP_NESTED_KW);
    if !p.at(K::OF_KW) {
        expr::expr(p);
    }
    let of = p.start();
    p.expect(K::OF_KW);
    assignment_or_expr(p);
    p.done(of, K::TOP_NESTED_OF);
    if p.at(K::WITH_KW) {
        let others = p.start();
        p.bump();
        p.expect(K::OTHERS_KW);
        p.expect(K::EQ);
        expr::expr(p);
        p.done(others, K::TOP_NESTED_OTHERS);
    }
    let by = p.start();
    p.expect(K::BY_KW);
    assignment_or_expr(p);
    if matches!(p.current(), K::ASC_KW | K::DESC_KW) {
        p.bump();
    }
    nulls(p);
    p.done(by, K::TOP_NESTED_BY);
    p.done(m, K::TOP_NESTED_CLAUSE);
}

/// `name = (subquery)` or `(subquery)`, `named` as [`at_branch_name`] says.
#[verus_spec(
    requires
        ready(*old(p)),
        named ==> old(p)@.live(),
        old(p)@.cut() || named == g::branch_named(old(p)@.toks, old(p)@.pos),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::fork_branch(old(p)@.toks, old(p)@.pos)),
        named || old(p)@.live() && g::on(old(p)@.toks, old(p)@.pos, K::L_PAREN)
            ==> final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 33nat,
)]
fn fork_branch(p: &mut P<'_>, named: bool) {
    proof! {
        reveal(g::fork_branch);
        reveal(g::paren_subquery);
        p.0.lemma_length();
    }
    let m = p.start();
    if named {
        take_name(p, Place::Listed);
        p.expect(K::EQ);
    }
    paren_subquery(p);
    p.done(m, K::FORK_BRANCH);
}

/// Consumes the name at the front, bracketed or not, and reports a word that
/// Kusto keeps at `place`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.cut() || g::any_name(old(p)@.toks, old(p)@.pos),
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        final(p)@.level(old(p)@),
        old(p)@.live() ==> final(p)@.left() < old(p)@.left(),
        bad(old(p)@) || final(p)@.cut() || final(p)@.failed() == g::reserved(old(p)@.toks, old(p)@.pos, place),
        bad(final(p)@) || final(p)@.pos == g::past_name(old(p)@.toks, old(p)@.pos),
)]
fn take_name(p: &mut P<'_>, place: Place) {
    proof! {
        p.0.lemma_length();
        lemma_kinds();
    }
    p.refuse_reserved(place);
    // Still at the name, which an error takes nothing of. The look tells the
    // proof so, and reads nothing new.
    let _ = p.current();
    p.bump_any_name();
}

/// `facet by a, b`, and what `with` hands each column's values to: a
/// sub-query in parentheses, or one operator.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::FACET_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::facet_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn facet(p: &mut P<'_>) -> K {
    proof! {
        lemma_facet(old(p)@.toks, old(p)@.pos);
        p.0.lemma_length();
    }
    p.bump();
    p.expect(K::BY_KW);
    list(p, Item::Ident);
    if p.eat(K::WITH_KW) {
        if p.at(K::L_PAREN) {
            paren_subquery(p);
        } else if p.enter() {
            operator(p);
            p.exit();
        }
    }
    K::FACET_OPERATOR
}

/// `partition hint.strategy=native by k in dynamic([1]) (take 1)`
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::PARTITION_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::partition_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn partition(p: &mut P<'_>) -> K {
    proof! {
        lemma_partition(old(p)@.toks, old(p)@.pos);
        p.0.lemma_length();
    }
    p.bump();
    hint_options(p);
    p.expect(K::BY_KW);
    p.expect_name_at(Place::Read);
    partition_rest(p);
    K::PARTITION_OPERATOR
}

/// What follows `partition by k`: `in` and the keys, then the operators.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::partition_rest(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 34nat,
)]
fn partition_rest(p: &mut P<'_>) {
    proof! {
        reveal(g::partition_rest);
        reveal(g::dynamic);
        reveal(g::table_call);
        reveal(g::paren_subquery);
        p.0.lemma_length();
    }
    if p.eat(K::IN_KW) {
        partition_keys(p);
    }
    if p.at(K::L_BRACE) {
        p.bump();
        tabular_expression(p);
        p.expect(K::R_BRACE);
    } else {
        paren_subquery(p);
    }
}

/// What follows `partition by k in`: a `dynamic` list, or a call.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::partition_keys(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 8nat,
)]
fn partition_keys(p: &mut P<'_>) {
    proof! {
        reveal(g::dynamic);
        reveal(g::table_call);
        p.0.lemma_length();
    }
    if p.at(K::DYNAMIC_KW) && matches!(p.nth(1), K::L_PAREN) {
        expr::dynamic_literal(p);
    } else if p.call_at(0) {
        table_call(p, false);
    } else {
        p.expected("a call or a dynamic list");
    }
}

// unproved(pending #5185)
#[verus_verify(external_body)]
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::SCAN_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::scan_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn scan(p: &mut P<'_>) -> K {
    p.bump();
    options(p);
    if p.at(K::ORDER_KW) {
        p.bump();
        p.expect(K::BY_KW);
        list(p, Item::Sort);
    }
    if p.at(K::PARTITION_KW) {
        p.bump();
        p.expect(K::BY_KW);
        list(p, Item::Expr);
    }
    if p.eat(K::DECLARE_KW) {
        p.expect(K::L_PAREN);
        if !p.at(K::R_PAREN) {
            list(p, Item::Parameter);
        }
        p.expect(K::R_PAREN);
    }
    p.expect(K::WITH_KW);
    p.expect(K::L_PAREN);
    scan_step(p);
    while p.at(K::STEP_KW) {
        scan_step(p);
    }
    p.expect(K::R_PAREN);
    K::SCAN_OPERATOR
}

/// `step s optional output = last: predicate => n = s.n + 1;`
fn scan_step(p: &mut P<'_>) {
    let m = p.start();
    if !p.expect(K::STEP_KW) {
        p.done(m, K::SCAN_STEP);
        return;
    }
    p.expect_name_at(Place::Declared);
    p.eat(K::OPTIONAL_KW);
    if p.eat(K::OUTPUT_KW) {
        p.expect(K::EQ);
        if matches!(p.current(), K::ALL_KW | K::LAST_KW | K::NONE_KW) {
            p.bump();
        } else {
            p.expected("`all`, `last` or `none`");
        }
    }
    p.expect(K::COLON);
    expr::expr(p);
    if p.eat(K::FAT_ARROW) {
        list(p, Item::Assignment);
    }
    p.expect(K::SEMICOLON);
    p.done(m, K::SCAN_STEP);
}

/// The properties of `render`: after a list of columns, one of these names is
/// no column but a property that misses its value.
const RENDER_PROPERTIES: &[&str] = &[
    "accumulate",
    "anomalycolumns",
    "legend",
    "series",
    "title",
    "xaxis",
    "xcolumn",
    "xmax",
    "xmin",
    "xtitle",
    "yaxis",
    "ycolumns",
    "ymax",
    "ymin",
    "ysplit",
    "ytitle",
];

/// `with (title = "x", ycolumns = a, b)`: a property's value is a primary
/// expression with no operator after it, or a list of columns' names.
fn render_with(p: &mut P<'_>) {
    let m = p.start();
    p.bump();
    p.expect(K::L_PAREN);
    if !p.at(K::R_PAREN) {
        // Whether a bare name may come: only after a property whose value is
        // a list of columns, as Kusto reads them.
        let mut in_list = false;
        loop {
            if p.name_at(0) && p.nth(1) == K::EQ {
                in_list = matches!(p.nth_text(0), "ycolumns" | "series" | "anomalycolumns");
                let property = p.start();
                p.bump_as(K::IDENT);
                p.bump();
                if in_list {
                    declared_name(p);
                } else {
                    expr::signed(p);
                }
                p.done(property, K::NAMED_ARGUMENT);
            } else if in_list && p.any_name_at(0) && !RENDER_PROPERTIES.contains(&p.nth_text(0)) {
                declared_name(p);
            } else {
                p.expected("`name = value`");
                break;
            }
            if !p.eat(K::COMMA) {
                break;
            }
        }
    }
    p.expect(K::R_PAREN);
    p.done(m, K::RENDER_WITH);
}

/// `reduce kind=source by x with threshold=0.1, characters="ab"`
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::REDUCE_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::reduce_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn reduce(p: &mut P<'_>) -> K {
    proof! {
        reveal(g::reduce_);
        reveal(g::expr);
        p.0.lemma_length();
    }
    p.bump();
    let kind = ["kind"];
    proof! { assert(kind@ =~= seq!["kind"]); }
    named_options(p, &kind);
    p.expect(K::BY_KW);
    expr::expr(p);
    // Kusto accepts a `with` that no option follows.
    if p.eat(K::WITH_KW) && p.name_at(0) && matches!(p.nth(1), K::EQ) {
        reduce_options(p);
    }
    K::REDUCE_OPERATOR
}

/// `threshold=0.1, characters="ab"`, after `with`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::option_list(old(p)@.toks, old(p)@.pos, g::reduce_options())),
)]
fn reduce_options(p: &mut P<'_>) {
    let names = ["kind", "threshold", "characters"];
    proof! { assert(names@ =~= g::reduce_options()); }
    proof_decl! { let ghost whole = g::option_list(old(p)@.toks, old(p)@.pos, g::reduce_options()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            names@ == g::reduce_options(),
        invariant_except_break
            ready(*p),
            within(p@, old(p)@, whole, g::option_list(p@.toks, p@.pos, g::reduce_options())),
        ensures
            ready(*p),
            reads(p@, old(p)@, whole),
        decreases p@.left(),
    ))]
    loop {
        proof! { reveal(g::option_list); }
        if !at_named_option(p, &names) {
            p.expected("`threshold`, `characters` or `kind`");
            break;
        }
        option_after_name(p, K::OPERATOR_OPTION);
        if !p.eat(K::COMMA) {
            break;
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {

broadcast use group_follows;
// A rule that calls an opaque rule of its own recursion: Verus unfolds it only
// where that rule is revealed too, which the function that reads it would pay
// for at every step.

proof fn lemma_facet(t: Seq<Tok>, i: int)
    ensures
        g::facet_(t, i) == (if g::on(t, i, K::FACET_KW) && g::on(t, i + 1, K::BY_KW) {
            match g::items(t, i + 2, Item::Ident) {
                Some(e) => if !g::on(t, e, K::WITH_KW) {
                    Some(e)
                } else if !g::ahead(t, i, e) {
                    None
                } else if g::on(t, e + 1, K::L_PAREN) {
                    g::paren_subquery(t, e + 1)
                } else {
                    g::stage(t, e + 1)
                },
                None => None,
            }
        } else {
            None
        }),
{
    reveal(g::facet_);
    reveal(g::items);
    reveal(g::paren_subquery);
    reveal(g::stage);
}

proof fn lemma_partition(t: Seq<Tok>, i: int)
    ensures
        g::partition_(t, i) == (if g::on(t, i, K::PARTITION_KW) {
            match g::then(t, g::hint_options(t, i + 1), K::BY_KW) {
                Some(n) => if g::ahead(t, i, n) && g::named(t, n, Place::Read) {
                    g::partition_rest(t, g::past_name(t, n))
                } else {
                    None
                },
                None => None,
            }
        } else {
            None
        }),
{
    reveal(g::partition_);
    reveal(g::hint_options);
    reveal(g::partition_rest);
}

} // verus!
