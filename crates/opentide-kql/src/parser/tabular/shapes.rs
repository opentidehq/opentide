//! The operators that reshape a table: `parse`, `mv-expand`, `make-series`,
//! `fork`, `scan`, `render`, `reduce` and their like.

use super::{
    operator,
    shared::{
        Item, Values, assignment_or_expr, at_named_option, declared_name, hint_options, list,
        listed, mv_options, named_options, nulls, option_after_name, options, paren_subquery,
        refuse_own_word, table_call, typed_columns, with_options,
    },
    tabular_expression,
};
#[cfg(verus_keep_ghost)]
use crate::grammar as g;
use crate::parser::reserved::Place;
use crate::parser::{P, expr, reserved, statement};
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

/// `render`: the chart, the legacy properties and `with`.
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
    proof! {
        lemma_render(old(p)@.toks, old(p)@.pos);
        p.0.lemma_length();
    }
    p.bump();
    // `3Dchart` is Kusto's one chart type that starts with a digit (#3440).
    let chart = p.nth_text(0);
    if starts_with_digit(chart) && !reserved::same(chart, "3Dchart") {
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
    let legacy = ["kind", "accumulate"];
    let title = ["title"];
    proof! {
        assert(legacy@ =~= g::legacy_options());
        assert(title@ =~= g::legacy_title());
    }
    proof_decl! {
        let ghost begun = p@;
        let ghost whole = g::render_legacy(begun.toks, begun.pos);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            begun.toks == p@.toks,
            begun.left() < old(p)@.left(),
            legacy@ == g::legacy_options(),
            title@ == g::legacy_title(),
        invariant_except_break
            ready(*p),
            within(p@, begun, whole, g::render_legacy(p@.toks, p@.pos)),
        ensures
            ready(*p),
            within(p@, begun, whole, Some(p@.pos)),
        decreases p@.left(),
    ))]
    loop {
        proof! {
            lemma_render_legacy(p@.toks, p@.pos);
            p.0.lemma_length();
        }
        if at_named_option(p, &legacy) {
            option_after_name(p, K::OPERATOR_OPTION, Values::Free);
        } else if at_named_option(p, &title) {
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

/// Whether `text` starts with a digit.
#[verus_spec(r => ensures r == g::digit_first(text@))]
fn starts_with_digit(text: &str) -> bool {
    text.unicode_len() > 0 && text.get_char(0).is_ascii_digit()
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
    options(p, Values::Parse);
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
            scalar(p);
        }
        p.done(m, K::PARSE_COLUMN);
    }
}

/// A scalar type, `dynamic` one of them.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::scalar(old(p)@.toks, old(p)@.pos)),
)]
fn scalar(p: &mut P<'_>) {
    let m = p.start();
    if matches!(p.current(), K::DYNAMIC_KW) {
        p.bump();
    } else if p.name_at(0) {
        statement::scalar_type_name(p, false);
    } else {
        p.expected("a scalar type");
    }
    p.done(m, K::TYPE);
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

/// `make-series`: its options and aggregates, the column after `on` with its
/// values, and the columns after `by`.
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
    proof! {
        lemma_make_series(old(p)@.toks, old(p)@.pos);
        p.0.lemma_length();
    }
    p.bump();
    mv_options(p);
    list(p, Item::SeriesAggregate);
    p.expect(K::ON_KW);
    expr::expr(p);
    series_axis(p);
    if p.eat(K::BY_KW) {
        list(p, Item::AssignmentOrExpr);
    }
    K::MAKE_SERIES_OPERATOR
}

/// The values of the column after `on`: `in range(1, 9, 1)`, or
/// `from a to b step c`, the first two optional.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::series_axis(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 27nat,
)]
fn series_axis(p: &mut P<'_>) {
    proof! {
        p.0.lemma_length();
        lemma_series_axis(p@.toks, p@.pos);
        lemma_series_to(p@.toks, p@.pos);
        lemma_series_step(p@.toks, p@.pos);
    }
    if p.eat(K::IN_KW) {
        if matches!(p.current(), K::RANGE_KW) && matches!(p.nth(1), K::L_PAREN) {
            expr::function_call(p);
        } else {
            p.expected("`range(start, stop, step)`");
        }
    } else {
        if p.eat(K::FROM_KW) {
            expr::expr(p);
        }
        proof! {
            lemma_series_to(p@.toks, p@.pos);
            lemma_series_step(p@.toks, p@.pos);
        }
        if p.eat(K::TO_KW) {
            expr::expr(p);
        }
        proof! { lemma_series_step(p@.toks, p@.pos); }
        if p.expect(K::STEP_KW) {
            expr::expr(p);
        }
    }
}

/// `x = avg(y) default = 0`
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::series_aggregate(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 26nat,
)]
pub(super) fn series_aggregate(p: &mut P<'_>) {
    proof! {
        reveal(g::series_aggregate);
        reveal(g::assignment_or_expr);
        reveal(g::expr);
    }
    let own = [K::FROM_KW, K::IN_KW, K::ON_KW];
    proof! { assert(own@ =~= seq![K::FROM_KW, K::IN_KW, K::ON_KW]); }
    refuse_own_word(p, &own);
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
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::top_nested_clause(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 26nat,
)]
pub(super) fn top_nested_clause(p: &mut P<'_>) {
    proof! { lemma_top_nested(old(p)@.toks, old(p)@.pos); }
    let m = p.start();
    p.expect(K::TOP_NESTED_KW);
    if !p.at(K::OF_KW) {
        expr::expr(p);
    }
    let of = p.start();
    p.expect(K::OF_KW);
    assignment_or_expr(p);
    p.done(of, K::TOP_NESTED_OF);
    top_nested_others(p);
    top_nested_by(p);
    p.done(m, K::TOP_NESTED_CLAUSE);
}

/// `with others = "o"`, where a level of `top-nested` has it.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        within(final(p)@, old(p)@, g::top_nested_others(old(p)@.toks, old(p)@.pos), Some(final(p)@.pos)),
    decreases old(p)@.left(), 25nat,
)]
fn top_nested_others(p: &mut P<'_>) {
    proof! { lemma_top_nested_others(old(p)@.toks, old(p)@.pos); }
    if p.at(K::WITH_KW) {
        let others = p.start();
        p.bump();
        p.expect(K::OTHERS_KW);
        p.expect(K::EQ);
        expr::expr(p);
        p.done(others, K::TOP_NESTED_OTHERS);
    }
}

/// `by count() desc nulls last`, which ends a level of `top-nested`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::top_nested_by(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 25nat,
)]
fn top_nested_by(p: &mut P<'_>) {
    proof! { lemma_top_nested_by(old(p)@.toks, old(p)@.pos); }
    let by = p.start();
    p.expect(K::BY_KW);
    assignment_or_expr(p);
    if matches!(p.current(), K::ASC_KW | K::DESC_KW) {
        p.bump();
    }
    nulls(p);
    p.done(by, K::TOP_NESTED_BY);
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

/// `scan`: its options, order, partition and declared columns, then its steps.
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
    proof! {
        lemma_scan(old(p)@.toks, old(p)@.pos);
        p.0.lemma_length();
    }
    p.bump();
    options(p, Values::Free);
    scan_order(p);
    scan_partition(p);
    scan_declare(p);
    scan_with(p);
    K::SCAN_OPERATOR
}

/// `order by` and its sort keys, where `scan` has them.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        within(final(p)@, old(p)@, g::scan_order(old(p)@.toks, old(p)@.pos), Some(final(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
fn scan_order(p: &mut P<'_>) {
    proof! {
        lemma_scan_order(old(p)@.toks, old(p)@.pos);
        p.0.lemma_length();
    }
    if p.at(K::ORDER_KW) {
        p.bump();
        p.expect(K::BY_KW);
        list(p, Item::Sort);
    }
}

/// `partition by` and its expressions, where `scan` has them.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        within(final(p)@, old(p)@, g::scan_partition(old(p)@.toks, old(p)@.pos), Some(final(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
fn scan_partition(p: &mut P<'_>) {
    proof! {
        lemma_scan_partition(old(p)@.toks, old(p)@.pos);
        p.0.lemma_length();
    }
    if p.at(K::PARTITION_KW) {
        p.bump();
        p.expect(K::BY_KW);
        list(p, Item::Expr);
    }
}

/// `declare (name: type = literal, ...)`, where `scan` has it.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        within(final(p)@, old(p)@, g::scan_declare(old(p)@.toks, old(p)@.pos), Some(final(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
fn scan_declare(p: &mut P<'_>) {
    proof! {
        lemma_scan_declare(old(p)@.toks, old(p)@.pos);
        p.0.lemma_length();
    }
    if p.eat(K::DECLARE_KW) {
        p.expect(K::L_PAREN);
        if !p.at(K::R_PAREN) {
            list(p, Item::Parameter);
        }
        p.expect(K::R_PAREN);
    }
}

/// `with ( step ... )`, the steps of `scan`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::scan_with(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 30nat,
)]
fn scan_with(p: &mut P<'_>) {
    proof! {
        lemma_scan_with(old(p)@.toks, old(p)@.pos);
        p.0.lemma_length();
    }
    p.expect(K::WITH_KW);
    p.expect(K::L_PAREN);
    proof_decl! {
        let ghost begun = p@;
        let ghost whole = g::scan_steps(begun.toks, begun.pos);
    }
    proof! { lemma_scan_steps(p@.toks, p@.pos); }
    scan_step(p);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            begun.toks == p@.toks,
            begun.left() <= old(p)@.left(),
        invariant_except_break
            ready(*p),
            p@.left() <= begun.left(),
            within(p@, begun, whole, if g::on(p@.toks, p@.pos, K::STEP_KW) {
                g::scan_steps(p@.toks, p@.pos)
            } else {
                Some(p@.pos)
            }),
        ensures
            ready(*p),
            within(p@, begun, whole, Some(p@.pos)),
        decreases p@.left(),
    ))]
    loop {
        proof! { lemma_scan_steps(p@.toks, p@.pos); }
        if !p.at(K::STEP_KW) {
            break;
        }
        scan_step(p);
    }
    p.expect(K::R_PAREN);
}

/// `step s optional output = last: predicate => n = s.n + 1;`
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::scan_step(old(p)@.toks, old(p)@.pos)),
        old(p)@.live() && g::on(old(p)@.toks, old(p)@.pos, K::STEP_KW) ==> final(p)@.left()
            < old(p)@.left(),
    decreases old(p)@.left(), 29nat,
)]
fn scan_step(p: &mut P<'_>) {
    proof! {
        lemma_scan_step(old(p)@.toks, old(p)@.pos);
        p.0.lemma_length();
    }
    let m = p.start();
    if !p.expect(K::STEP_KW) {
        p.done(m, K::SCAN_STEP);
        return;
    }
    p.expect_name_at(Place::Declared);
    p.eat(K::OPTIONAL_KW);
    scan_output(p);
    scan_condition(p);
    p.done(m, K::SCAN_STEP);
}

/// `output = last`, where a step of `scan` has it.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        within(final(p)@, old(p)@, g::scan_output(old(p)@.toks, old(p)@.pos), Some(final(p)@.pos)),
)]
fn scan_output(p: &mut P<'_>) {
    proof! { p.0.lemma_length(); }
    if p.eat(K::OUTPUT_KW) {
        p.expect(K::EQ);
        if matches!(p.current(), K::ALL_KW | K::LAST_KW | K::NONE_KW) {
            p.bump();
        } else {
            p.expected("`all`, `last` or `none`");
        }
    }
}

/// `: predicate => n = s.n + 1;`, what a step of `scan` ends with.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::scan_condition(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
fn scan_condition(p: &mut P<'_>) {
    proof! {
        lemma_scan_condition(old(p)@.toks, old(p)@.pos);
        p.0.lemma_length();
    }
    p.expect(K::COLON);
    expr::expr(p);
    if p.eat(K::FAT_ARROW) {
        list(p, Item::Assignment);
    }
    p.expect(K::SEMICOLON);
}

/// `with (title = "x", ycolumns = a, b)`: a property's value is a primary
/// expression with no operator after it, or a list of columns' names.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::WITH_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::render_with(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 27nat,
)]
fn render_with(p: &mut P<'_>) {
    proof! {
        lemma_render_with(old(p)@.toks, old(p)@.pos);
        p.0.lemma_length();
    }
    let m = p.start();
    p.bump();
    p.expect(K::L_PAREN);
    if !p.at(K::R_PAREN) {
        // The properties of `render`: after a list of columns, one of these
        // names is no column but a property that misses its value.
        let properties = [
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
        proof! { assert(properties@ =~= g::render_property_words()); }
        // Whether a bare name may come: only after a property whose value is
        // a list of columns, as Kusto reads them.
        let mut in_list = false;
        proof_decl! {
            let ghost begun = p@;
            let ghost whole = g::render_properties(begun.toks, begun.pos, false);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                begun.toks == p@.toks,
                begun.left() <= old(p)@.left(),
                properties@ == g::render_property_words(),
            invariant_except_break
                ready(*p),
                within(p@, begun, whole, g::render_properties(p@.toks, p@.pos, in_list)),
            ensures
                ready(*p),
                reads(p@, begun, whole),
            decreases p@.left(),
        ))]
        loop {
            proof! {
                lemma_render_properties(p@.toks, p@.pos, in_list);
                p.0.lemma_length();
            }
            if p.name_at(0) && matches!(p.nth(1), K::EQ) {
                let word = p.nth_text(0);
                in_list = is_column_property(word);
                let title = is_title(word);
                let bound = is_bound(word);
                let property = p.start();
                p.bump_as(K::IDENT);
                p.bump();
                if in_list {
                    declared_name(p);
                } else {
                    render_value(p, title, bound);
                }
                p.done(property, K::NAMED_ARGUMENT);
            } else if in_list && p.any_name_at(0) && !listed(&properties, p.nth_text(0)) {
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

/// Whether the value of the property `word` is a list of columns.
#[verus_spec(r => ensures r == g::column_property(word@))]
fn is_column_property(word: &str) -> bool {
    reserved::same(word, "ycolumns")
        || reserved::same(word, "series")
        || reserved::same(word, "anomalycolumns")
}

/// Whether the value of the property `word` is an expression with no operator.
#[verus_spec(r => ensures r == g::title_property(word@))]
fn is_title(word: &str) -> bool {
    reserved::same(word, "title")
        || reserved::same(word, "xtitle")
        || reserved::same(word, "ytitle")
}

/// Whether the property `word` takes a signed number, and no signed timespan.
#[verus_spec(r => ensures r == g::bound_property(word@))]
fn is_bound(word: &str) -> bool {
    reserved::same(word, "ymin") || reserved::same(word, "ymax")
}

/// The value of a property of `render`, one of a `title` or a `bound` (`ymin`,
/// `ymax`). Kusto takes a sign that touches its number, and none in a title. A
/// value that is refused is read all the same.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::render_value(old(p)@.toks, old(p)@.pos, title, bound)),
    decreases old(p)@.left(), 11nat,
)]
fn render_value(p: &mut P<'_>, title: bool, bound: bool) {
    proof! {
        reveal(g::signed);
        // No value starts with a sign.
        reveal(g::value);
        reveal(g::primary);
    }
    let sign = matches!(p.current(), K::MINUS | K::PLUS);
    let number = p.touches(0)
        && (matches!(p.nth(1), K::NUMBER) || matches!(p.nth(1), K::TIMESPAN) && !bound)
        && !matches!(p.nth(2), K::DOT | K::L_BRACKET | K::QUOTED_IDENT);
    if title && !sign || !title && sign && number {
        expr::signed(p);
    } else if title || sign || render_refused(p) {
        p.expected(if title {
            "a value with no sign"
        } else {
            "a literal or a name"
        });
        expr::signed(p);
    } else {
        expr::plain_value(p);
    }
}

/// Whether what comes is no value of a property but a title: a group, a call,
/// or a word that Kusto keeps.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::render_refused(p@.toks, p@.pos),
)]
fn render_refused(p: &P<'_>) -> bool {
    match p.current() {
        K::L_PAREN => true,
        K::DYNAMIC_KW | K::TYPEOF_KW => false,
        kind => {
            p.any_name_at(0) && matches!(p.nth(p.name_width(0)), K::L_PAREN)
                || !matches!(kind, K::BOOLEAN)
                    && p.name_at(0)
                    && reserved::at(Place::Listed, p.nth_text(0))
        }
    }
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
        option_after_name(p, K::OPERATOR_OPTION, Values::Free);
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

proof fn lemma_make_series(t: Seq<Tok>, i: int)
    ensures
        g::make_series_(t, i) == (if g::on(t, i, K::MAKE_SERIES_KW) {
            match g::mv_options(t, i + 1) {
                Some(o) => if g::ahead(t, i, o) {
                    match g::then(t, g::items(t, o, Item::SeriesAggregate), K::ON_KW) {
                        Some(x) => if g::ahead(t, i, x) {
                            match g::expr(t, x) {
                                Some(e) => if g::ahead(t, i, e) {
                                    match g::series_axis(t, e) {
                                        Some(a) => if !g::on(t, a, K::BY_KW) {
                                            Some(a)
                                        } else if g::ahead(t, i, a) {
                                            g::items(t, a + 1, Item::AssignmentOrExpr)
                                        } else {
                                            None
                                        },
                                        None => None,
                                    }
                                } else {
                                    None
                                },
                                None => None,
                            }
                        } else {
                            None
                        },
                        None => None,
                    }
                } else {
                    None
                },
                None => None,
            }
        } else {
            None
        }),
{
    reveal(g::make_series_);
    reveal(g::items);
    reveal(g::expr);
    reveal(g::call);
}

proof fn lemma_scan(t: Seq<Tok>, i: int)
    ensures
        g::scan_(t, i) == (if g::on(t, i, K::SCAN_KW) {
            match g::options(t, i + 1, Values::Free) {
                Some(o) => if g::ahead(t, i, o) {
                    match g::scan_order(t, o) {
                        Some(a) => if g::ahead(t, i, a) {
                            match g::scan_partition(t, a) {
                                Some(b) => if g::ahead(t, i, b) {
                                    match g::scan_declare(t, b) {
                                        Some(c) => if g::ahead(t, i, c) {
                                            g::scan_with(t, c)
                                        } else {
                                            None
                                        },
                                        None => None,
                                    }
                                } else {
                                    None
                                },
                                None => None,
                            }
                        } else {
                            None
                        },
                        None => None,
                    }
                } else {
                    None
                },
                None => None,
            }
        } else {
            None
        }),
{
    reveal(g::scan_);
    reveal(g::items);
    reveal(g::scan_steps);
}

proof fn lemma_scan_steps(t: Seq<Tok>, i: int)
    ensures
        g::scan_steps(t, i) == (match g::scan_step(t, i) {
            Some(e) => if g::ahead(t, i, e) && g::on(t, e, K::STEP_KW) {
                g::scan_steps(t, e)
            } else {
                Some(e)
            },
            None => None,
        }),
{
    reveal(g::scan_steps);
    reveal(g::scan_step);
}

proof fn lemma_render(t: Seq<Tok>, i: int)
    ensures
        g::render_(t, i) == (if g::on(t, i, K::RENDER_KW) && g::chart_name(t, i + 1) {
            match g::render_legacy(t, i + 2) {
                Some(e) => if g::ahead(t, i, e) {
                    g::render_with(t, e)
                } else {
                    None
                },
                None => None,
            }
        } else {
            None
        }),
{
    reveal(g::render_);
    reveal(g::render_legacy);
    reveal(g::render_properties);
}

proof fn lemma_render_legacy(t: Seq<Tok>, i: int)
    ensures
        g::render_legacy(t, i) == (if g::named_option(t, i, g::legacy_options()) {
            match g::option_after_name(t, i, Values::Free) {
                Some(e) => if g::ahead(t, i, e) {
                    g::render_legacy(t, e)
                } else {
                    None
                },
                None => None,
            }
        } else if g::named_option(t, i, g::legacy_title()) {
            match g::value(t, i + 2) {
                Some(e) => if g::ahead(t, i, e) {
                    g::render_legacy(t, e)
                } else {
                    None
                },
                None => None,
            }
        } else {
            Some(i)
        }),
{
    reveal(g::render_legacy);
    reveal(g::value);
}

proof fn lemma_render_properties(t: Seq<Tok>, i: int, listing: bool)
    ensures
        g::render_properties(t, i, listing) == ({
            let property = g::name(t, i) && g::on(t, i + 1, K::EQ);
            let columns = if property {
                g::column_property(g::text(t, i))
            } else {
                listing
            };
            let end = if property {
                if columns {
                    g::declared_name(t, i + 2)
                } else {
                    g::render_value(
                        t,
                        i + 2,
                        g::title_property(g::text(t, i)),
                        g::bound_property(g::text(t, i)),
                    )
                }
            } else if listing && g::any_name(t, i) && !g::among(
                g::render_property_words(),
                g::text(t, i),
            ) {
                g::declared_name(t, i)
            } else {
                None
            };
            match end {
                Some(e) => if g::ahead(t, i, e) && g::on(t, e, K::COMMA) {
                    g::render_properties(t, e + 1, columns)
                } else {
                    Some(e)
                },
                None => None,
            }
        }),
{
    reveal(g::render_properties);
}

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

proof fn lemma_series_axis(t: Seq<Tok>, i: int)
    ensures
        g::series_axis(t, i) == (if g::on(t, i, K::IN_KW) {
            if g::on(t, i + 1, K::RANGE_KW) && g::on(t, i + 2, K::L_PAREN) {
                g::call(t, i + 1, false)
            } else {
                None
            }
        } else if g::on(t, i, K::FROM_KW) {
            match g::expr(t, i + 1) {
                Some(e) => if g::ahead(t, i, e) {
                    g::series_to(t, e)
                } else {
                    None
                },
                None => None,
            }
        } else {
            g::series_to(t, i)
        }),
{
    reveal(g::expr);
    reveal(g::call);
}

proof fn lemma_series_to(t: Seq<Tok>, i: int)
    ensures
        g::series_to(t, i) == (if g::on(t, i, K::TO_KW) {
            match g::expr(t, i + 1) {
                Some(e) => if g::ahead(t, i, e) {
                    g::series_step(t, e)
                } else {
                    None
                },
                None => None,
            }
        } else {
            g::series_step(t, i)
        }),
{
    reveal(g::expr);
}

proof fn lemma_series_step(t: Seq<Tok>, i: int)
    ensures
        g::series_step(t, i) == (if g::on(t, i, K::STEP_KW) {
            g::expr(t, i + 1)
        } else {
            None
        }),
{
    reveal(g::expr);
}

proof fn lemma_scan_order(t: Seq<Tok>, i: int)
    ensures
        g::scan_order(t, i) == (if !g::on(t, i, K::ORDER_KW) {
            Some(i)
        } else if g::on(t, i + 1, K::BY_KW) {
            g::items(t, i + 2, Item::Sort)
        } else {
            None
        }),
{
    reveal(g::items);
}

proof fn lemma_scan_partition(t: Seq<Tok>, i: int)
    ensures
        g::scan_partition(t, i) == (if !g::on(t, i, K::PARTITION_KW) {
            Some(i)
        } else if g::on(t, i + 1, K::BY_KW) {
            g::items(t, i + 2, Item::Expr)
        } else {
            None
        }),
{
    reveal(g::items);
}

proof fn lemma_scan_declare(t: Seq<Tok>, i: int)
    ensures
        g::scan_declare(t, i) == (if !g::on(t, i, K::DECLARE_KW) {
            Some(i)
        } else if !g::on(t, i + 1, K::L_PAREN) {
            None
        } else if g::on(t, i + 2, K::R_PAREN) {
            Some(i + 3)
        } else {
            g::then(t, g::items(t, i + 2, Item::Parameter), K::R_PAREN)
        }),
{
    reveal(g::items);
}

proof fn lemma_scan_with(t: Seq<Tok>, i: int)
    ensures
        g::scan_with(t, i) == (if g::on(t, i, K::WITH_KW) && g::on(t, i + 1, K::L_PAREN) {
            g::then(t, g::scan_steps(t, i + 2), K::R_PAREN)
        } else {
            None
        }),
{
    reveal(g::scan_steps);
}

proof fn lemma_scan_condition(t: Seq<Tok>, i: int)
    ensures
        g::scan_condition(t, i) == (if g::on(t, i, K::COLON) {
            match g::expr(t, i + 1) {
                Some(e) => if !g::on(t, e, K::FAT_ARROW) {
                    g::then(t, Some(e), K::SEMICOLON)
                } else if g::ahead(t, i, e) {
                    g::then(t, g::items(t, e + 1, Item::Assignment), K::SEMICOLON)
                } else {
                    None
                },
                None => None,
            }
        } else {
            None
        }),
{
    reveal(g::expr);
    reveal(g::items);
}

proof fn lemma_scan_step(t: Seq<Tok>, i: int)
    ensures
        g::scan_step(t, i) == (if g::on(t, i, K::STEP_KW) && g::named(t, i + 1, Place::Declared) {
            let name_end = g::past_name(t, i + 1);
            match g::scan_output(
                t,
                if g::on(t, name_end, K::OPTIONAL_KW) {
                    name_end + 1
                } else {
                    name_end
                },
            ) {
                Some(c) => if g::ahead(t, i, c) {
                    g::scan_condition(t, c)
                } else {
                    None
                },
                None => None,
            }
        } else {
            None
        }),
{
    reveal(g::scan_step);
    reveal(g::expr);
    reveal(g::items);
}

proof fn lemma_render_with(t: Seq<Tok>, i: int)
    ensures
        g::render_with(t, i) == (if !g::on(t, i, K::WITH_KW) {
            Some(i)
        } else if !g::on(t, i + 1, K::L_PAREN) {
            None
        } else if g::on(t, i + 2, K::R_PAREN) {
            Some(i + 3)
        } else {
            g::then(t, g::render_properties(t, i + 2, false), K::R_PAREN)
        }),
{
    reveal(g::render_properties);
}

proof fn lemma_top_nested(t: Seq<Tok>, i: int)
    ensures
        g::top_nested_clause(t, i) == (if g::on(t, i, K::TOP_NESTED_KW) {
            let count = if g::on(t, i + 1, K::OF_KW) {
                Some(i + 1)
            } else {
                g::expr(t, i + 1)
            };
            match g::then(t, count, K::OF_KW) {
                Some(o) => if g::ahead(t, i, o) {
                    match g::assignment_or_expr(t, o) {
                        Some(e) => if g::ahead(t, i, e) {
                            match g::top_nested_others(t, e) {
                                Some(w) => if g::ahead(t, i, w) {
                                    g::top_nested_by(t, w)
                                } else {
                                    None
                                },
                                None => None,
                            }
                        } else {
                            None
                        },
                        None => None,
                    }
                } else {
                    None
                },
                None => None,
            }
        } else {
            None
        }),
{
    reveal(g::top_nested_clause);
    reveal(g::expr);
    reveal(g::assignment_or_expr);
}

proof fn lemma_top_nested_others(t: Seq<Tok>, i: int)
    ensures
        g::top_nested_others(t, i) == (if !g::on(t, i, K::WITH_KW) {
            Some(i)
        } else if g::on(t, i + 1, K::OTHERS_KW) && g::on(t, i + 2, K::EQ) {
            g::expr(t, i + 3)
        } else {
            None
        }),
{
    reveal(g::expr);
}

proof fn lemma_top_nested_by(t: Seq<Tok>, i: int)
    ensures
        g::top_nested_by(t, i) == (if g::on(t, i, K::BY_KW) {
            match g::assignment_or_expr(t, i + 1) {
                Some(e) => g::nulls(
                    t,
                    if g::on(t, e, K::ASC_KW) || g::on(t, e, K::DESC_KW) {
                        e + 1
                    } else {
                        e
                    },
                ),
                None => None,
            }
        } else {
            None
        }),
{
    reveal(g::assignment_or_expr);
}

} // verus!
