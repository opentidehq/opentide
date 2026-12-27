//! The operators on rows and columns: `where`, `project`, `extend`,
//! `summarize`, `sort`, `top` and their like.

use super::shared::{
    Item, Values, assignment_or_expr, at_known_hint, at_named_option, column_types, hint_options,
    list, named_options, option_after_name, sort_item,
};
#[cfg(verus_keep_ghost)]
use crate::grammar as g;
use crate::parser::reserved::{self, Place};
use crate::parser::{P, expr};
#[cfg(verus_keep_ghost)]
use crate::parser::{bad, lemma_group_end, reads, ready, within};
use crate::syntax::SyntaxKind as K;
#[cfg(verus_keep_ghost)]
use opentide_parse::group_follows;
use vstd::prelude::*;

/// `count`, or `count as Total`: the name a bare word.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::COUNT_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::count_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn count_operator(p: &mut P<'_>) -> K {
    proof! { reveal(g::count_); }
    p.bump();
    if p.eat(K::AS_KW) {
        if matches!(p.current(), K::IDENT) {
            p.refuse_reserved(Place::Called);
            p.bump();
        } else {
            p.expected("a name");
        }
    }
    K::COUNT_OPERATOR
}

/// `top n by x`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::TOP_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::top_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn top_operator(p: &mut P<'_>) -> K {
    proof! { reveal(g::top_); reveal(g::expr); }
    p.bump();
    hint_options(p);
    // `top by x`: the count is missing, not a column named `by`.
    if p.at(K::BY_KW) {
        p.expected("an expression");
    } else {
        expr::expr(p);
    }
    // Kusto requires the `by`: `top 10` alone is an error.
    // It takes one sort key: `top 1 by a, b` is an error too.
    if p.expect(K::BY_KW) {
        sort_item(p);
    }
    K::TOP_OPERATOR
}

/// `evaluate` and its plugin call.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::EVALUATE_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::evaluate_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn evaluate_operator(p: &mut P<'_>) -> K {
    proof! { reveal(g::evaluate_); reveal(g::call); }
    p.bump();
    hint_options(p);
    if p.call_at(0) {
        p.refuse_reserved(Place::Called);
        expr::function_call(p);
    } else {
        p.expected("a plugin call");
    }
    if p.eat(K::COLON) {
        evaluate_schema(p);
    }
    K::EVALUATE_OPERATOR
}

/// The columns a plugin returns: `(Name: string, Port: int)`, after a `*` for
/// those it is given. Kusto takes `()`, and `(* a: int)` with no comma.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::evaluate_schema(old(p)@.toks, old(p)@.pos)),
)]
fn evaluate_schema(p: &mut P<'_>) {
    let m = p.start();
    p.expect(K::L_PAREN);
    let columns = !p.eat(K::STAR) || p.eat(K::COMMA) || !matches!(p.current(), K::R_PAREN);
    if columns && !matches!(p.current(), K::R_PAREN) {
        column_types(p);
    }
    p.expect(K::R_PAREN);
    p.done(m, K::EVALUATE_SCHEMA);
}

/// `distinct` and its columns, `*` among them.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::DISTINCT_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::distinct_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn distinct_operator(p: &mut P<'_>) -> K {
    proof! { reveal(g::distinct_); }
    p.bump();
    hint_options(p);
    list(p, Item::Distinct);
    K::DISTINCT_OPERATOR
}

/// A column, or `*` for all of them.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::distinct_item(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 26nat,
)]
pub(super) fn distinct_item(p: &mut P<'_>) {
    proof! { reveal(g::distinct_item); reveal(g::assignment_or_expr); }
    if p.at(K::STAR) {
        let star = p.start();
        p.bump();
        p.done(star, K::STAR_ARG);
    } else {
        assignment_or_expr(p);
    }
}

/// `as` and its hint and name.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::AS_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::as_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn as_operator(p: &mut P<'_>) -> K {
    proof! { reveal(g::as_); }
    p.bump();
    // `hint.materialized` is the one hint `as` takes.
    proof_decl! { let ghost whole = g::materialized_hints(old(p)@.toks, old(p)@.pos + 1); }
    proof_decl! { let ghost begun = p@; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            begun.toks == p@.toks,
        invariant_except_break
            ready(*p),
            within(p@, begun, whole, g::materialized_hints(p@.toks, p@.pos)),
        ensures
            ready(*p),
            within(p@, begun, whole, Some(p@.pos)),
        decreases p@.left(),
    ))]
    loop {
        proof! { reveal(g::materialized_hints); }
        if !(p.at(K::HINT_NAME)
            && reserved::same(p.nth_text(0), "hint.materialized")
            && matches!(p.nth(1), K::EQ))
        {
            break;
        }
        option_after_name(p, K::HINT_OPTION, Values::Free);
    }
    p.expect_name_at(Place::Listed);
    K::AS_OPERATOR
}

/// `top-hitters n of x by y`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::TOP_HITTERS_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::top_hitters_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn top_hitters_operator(p: &mut P<'_>) -> K {
    proof! { reveal(g::top_hitters_); reveal(g::expr); }
    p.bump();
    expr::expr(p);
    p.expect(K::OF_KW);
    expr::expr(p);
    if p.at(K::BY_KW) {
        let by = p.start();
        p.bump();
        expr::expr(p);
        p.done(by, K::TOP_HITTERS_BY);
    }
    K::TOP_HITTERS_OPERATOR
}

/// `sample-distinct n of x`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::SAMPLE_DISTINCT_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::sample_distinct_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn sample_distinct_operator(p: &mut P<'_>) -> K {
    proof! { reveal(g::sample_distinct_); reveal(g::expr); }
    p.bump();
    hint_options(p);
    expr::expr(p);
    p.expect(K::OF_KW);
    expr::expr(p);
    K::SAMPLE_DISTINCT_OPERATOR
}

/// An operator keyword the grammar does not know: a name and an optional expression.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::unknown_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 27nat,
)]
pub(super) fn unknown_operator(p: &mut P<'_>) -> K {
    proof! { reveal(g::unknown_); reveal(g::expr); }
    let print = matches!(p.current(), K::PRINT_KW);
    if p.name_at(0) {
        p.bump_as(K::IDENT);
    } else {
        p.expected("an operator");
    }
    // `T | print` prints nothing: an error.
    if print || expr::at_expr_start(p) {
        expr::expr(p);
    }
    K::UNKNOWN_OPERATOR
}

/// `project` and its columns.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::PROJECT_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::project_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn project(p: &mut P<'_>) -> K {
    proof! { reveal(g::project_); }
    p.bump();
    list(p, Item::AssignmentOrExpr);
    K::PROJECT_OPERATOR
}

/// `project-away` and `project-keep`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::PROJECT_AWAY_KW) || g::on(old(p)@.toks, old(p)@.pos, K::PROJECT_KEEP_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::project_away_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn project_away_keep(p: &mut P<'_>) -> K {
    proof! { reveal(g::project_away_); }
    let kind = if matches!(p.current(), K::PROJECT_AWAY_KW) {
        K::PROJECT_AWAY_OPERATOR
    } else {
        K::PROJECT_KEEP_OPERATOR
    };
    p.bump();
    list(p, Item::ColumnRef);
    kind
}

/// `project-reorder`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::PROJECT_REORDER_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::project_reorder_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn project_reorder(p: &mut P<'_>) -> K {
    proof! { reveal(g::project_reorder_); }
    p.bump();
    list(p, Item::Reorder);
    K::PROJECT_REORDER_OPERATOR
}

/// `project-rename`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::PROJECT_RENAME_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::project_rename_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn project_rename(p: &mut P<'_>) -> K {
    proof! { reveal(g::project_rename_); }
    p.bump();
    list(p, Item::Rename);
    K::PROJECT_RENAME_OPERATOR
}

/// `take n` and `limit n`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::TAKE_KW) || g::on(old(p)@.toks, old(p)@.pos, K::LIMIT_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::take_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn take_limit(p: &mut P<'_>) -> K {
    proof! { reveal(g::take_); reveal(g::expr); }
    let kind = if matches!(p.current(), K::TAKE_KW) {
        K::TAKE_OPERATOR
    } else {
        K::LIMIT_OPERATOR
    };
    p.bump();
    hint_options(p);
    // `take -1`, `take 1 + 1`, `take toint(n)`: the count is an
    // expression to Kusto.
    expr::expr(p);
    kind
}

/// `extend` and its columns.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::EXTEND_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::extend_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn extend(p: &mut P<'_>) -> K {
    proof! { reveal(g::extend_); }
    p.bump();
    list(p, Item::AssignmentOrExpr);
    K::EXTEND_OPERATOR
}

/// The option names Kusto reads after `serialize`: those of every operator.
#[rustfmt::skip]
#[verus_verify]
const SERIALIZE_OPTIONS: [&str; 19] = [
    "__crossCluster", "__crossDB", "__id", "__isFuzzy", "__noWithSource", "__packedColumn",
    "__sourceColumnIndex", "bagexpansion", "cycles", "decodeblocks", "expandoutput",
    "force_remote", "isfuzzy", "kind", "with_itemindex", "with_match_id", "with_source",
    "with_step_name", "withsource",
];

/// `serialize` and its optional columns.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::SERIALIZE_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::serialize_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn serialize_operator(p: &mut P<'_>) -> K {
    proof! { reveal(g::serialize_); }
    p.bump();
    // Kusto reads any operator's option before the columns: `kind = 1` here
    // names no column.
    proof! { assert(SERIALIZE_OPTIONS@ =~= g::serialize_options()); }
    named_options(p, &SERIALIZE_OPTIONS);
    if expr::at_expr_start(p) {
        list(p, Item::AssignmentOrExpr);
    }
    K::SERIALIZE_OPERATOR
}

/// `invoke f()`, `getschema`, `sample 5`, `consume`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::INVOKE_KW) || g::on(old(p)@.toks, old(p)@.pos, K::GETSCHEMA_KW) || g::on(old(p)@.toks, old(p)@.pos, K::SAMPLE_KW) || g::on(old(p)@.toks, old(p)@.pos, K::EXTERNALDATA_KW) || g::on(old(p)@.toks, old(p)@.pos, K::CONSUME_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::keyword_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn keyword_operator(p: &mut P<'_>) -> K {
    proof! { reveal(g::keyword_); reveal(g::invoke_); reveal(g::getschema_); reveal(g::sample_); reveal(g::consume_); reveal(g::expr); }
    match p.current() {
        K::INVOKE_KW => {
            p.bump();
            invoked(p);
        }
        K::GETSCHEMA_KW => {
            p.bump();
            // `getschema kind=csl`: its one option.
            let names = ["kind"];
            proof! { assert(names@ =~= seq!["kind"]); }
            if at_named_option(p, &names) {
                option_after_name(p, K::OPERATOR_OPTION, Values::Free);
            }
        }
        K::SAMPLE_KW => {
            p.bump();
            hint_options(p);
            expr::expr(p);
        }
        K::CONSUME_KW => {
            p.bump();
            consume_options(p);
        }
        // `externaldata` starts a query, and is no operator.
        _ => {
            p.expected("an operator");
            p.bump();
        }
    }
    K::KEYWORD_OPERATOR
}

/// `decodeblocks` and the known hints, as `consume` takes them.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        within(final(p)@, old(p)@, g::consume_options(old(p)@.toks, old(p)@.pos), Some(final(p)@.pos)),
)]
fn consume_options(p: &mut P<'_>) {
    proof_decl! { let ghost whole = g::consume_options(old(p)@.toks, old(p)@.pos); }
    let names = ["decodeblocks"];
    proof! { assert(names@ =~= seq!["decodeblocks"]); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            names@ == seq!["decodeblocks"],
        invariant_except_break
            ready(*p),
            within(p@, old(p)@, whole, g::consume_options(p@.toks, p@.pos)),
        ensures
            ready(*p),
            within(p@, old(p)@, whole, Some(p@.pos)),
        decreases p@.left(),
    ))]
    loop {
        proof! { reveal(g::consume_options); }
        if at_named_option(p, &names) {
            option_after_name(p, K::OPERATOR_OPTION, Values::Free);
        } else if at_known_hint(p) {
            option_after_name(p, K::HINT_OPTION, Values::Free);
        } else {
            break;
        }
    }
}

/// What `invoke` takes: calls, joined by dots (`f(1)`, `database("d").f()`),
/// and nothing else a value may be.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, if g::calls_alone(old(p)@.toks, old(p)@.pos) && !(g::reserved(old(p)@.toks, old(p)@.pos, Place::Called)
            && !g::uncallable(g::text(old(p)@.toks, old(p)@.pos))) {
            g::value(old(p)@.toks, old(p)@.pos)
        } else {
            None
        }),
    decreases old(p)@.left(), 10nat,
)]
fn invoked(p: &mut P<'_>) {
    if !at_calls(p) {
        // `invoke long(1)` too: a conversion, one token to the lexer.
        p.expected("a function to invoke");
        return;
    }
    // The other keywords the expression reports.
    if !reserved::in_calls(p.nth_text(0)) {
        p.refuse_reserved(Place::Called);
    }
    expr::postfix(p);
}

/// Whether calls joined by dots start here, and end the value.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        p@.cut() || r == g::calls_alone(p@.toks, p@.pos),
)]
fn at_calls(p: &P<'_>) -> bool {
    proof! {
        p.0.lemma_length();
    }
    if !p.call_at(0) {
        return false;
    }
    let width = p.name_width(0);
    let mut n = p.after_group(width);
    proof! { lemma_group_end(p@.toks, p@.pos + width + 1, 1); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            p@.toks.len() <= usize::MAX,
            p@.pos + n <= p@.toks.len(),
        invariant_except_break
            p@.cut() || g::calls_alone(p@.toks, p@.pos) == match g::more_calls(p@.toks, p@.pos + n) {
                Some(e) => !g::goes_on(p@.toks, e),
                None => false,
            },
        ensures
            p@.cut() || g::calls_alone(p@.toks, p@.pos) == !g::goes_on(p@.toks, p@.pos + n),
        decreases p@.toks.len() - p@.pos - n,
    ))]
    loop {
        if !matches!(p.nth(n), K::DOT) {
            break;
        }
        // `.f(1)`, or `.['f'](1)`, three tokens after a dot.
        if !p.call_at(n + 1) {
            return false;
        }
        let width = p.name_width(n + 1);
        proof! { lemma_group_end(p@.toks, p@.pos + n + 1 + width + 1, 1); }
        n = p.after_group(n + 1 + width);
    }
    !p.value_goes_on(n)
}

/// `sort by` and `order by`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::SORT_KW) || g::on(old(p)@.toks, old(p)@.pos, K::ORDER_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::sort_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn sort_operator(p: &mut P<'_>) -> K {
    proof! { reveal(g::sort_); }
    p.bump();
    hint_options(p);
    p.expect(K::BY_KW);
    list(p, Item::Sort);
    K::SORT_OPERATOR
}

/// `where predicate`
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::WHERE_KW) || g::on(old(p)@.toks, old(p)@.pos, K::FILTER_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::where_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn predicate(p: &mut P<'_>, kind: K) -> K {
    proof! { reveal(g::where_); reveal(g::expr); }
    p.bump();
    expr::expr(p);
    kind
}

#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::SUMMARIZE_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::summarize_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn summarize(p: &mut P<'_>) -> K {
    proof! { reveal(g::summarize_); }
    p.bump();
    hint_options(p);
    if !p.at(K::BY_KW) && expr::at_expr_start(p) {
        list(p, Item::AssignmentOrExpr);
    }
    if p.eat(K::BY_KW) {
        list(p, Item::AssignmentOrExpr);
    }
    K::SUMMARIZE_OPERATOR
}

#[cfg(verus_keep_ghost)]
verus! {

broadcast use group_follows;

} // verus!
