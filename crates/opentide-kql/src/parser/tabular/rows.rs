//! The operators on rows and columns: `where`, `project`, `extend`,
//! `summarize`, `sort`, `top` and their like.

use super::shared::{
    Item, assignment_or_expr, at_known_hint, at_named_option, column_types, hint_options, list,
    option_after_name, sort_item,
};
use crate::parser::reserved::{self, Place};
use crate::parser::{P, expr};
use crate::syntax::SyntaxKind as K;

/// `count`, or `count as Total`: the name a bare word.
pub(super) fn count_operator(p: &mut P<'_>) -> K {
    p.bump();
    if p.eat(K::AS_KW) {
        if p.current() == K::IDENT {
            p.refuse_reserved(Place::Called);
            p.bump();
        } else {
            p.expected("a name");
        }
    }
    K::COUNT_OPERATOR
}

/// `top n by x`.
pub(super) fn top_operator(p: &mut P<'_>) -> K {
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
pub(super) fn evaluate_operator(p: &mut P<'_>) -> K {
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
fn evaluate_schema(p: &mut P<'_>) {
    let m = p.start();
    p.expect(K::L_PAREN);
    let columns = !p.eat(K::STAR) || p.eat(K::COMMA) || p.current() != K::R_PAREN;
    if columns && p.current() != K::R_PAREN {
        column_types(p);
    }
    p.expect(K::R_PAREN);
    p.done(m, K::EVALUATE_SCHEMA);
}

/// `distinct` and its columns, `*` among them.
pub(super) fn distinct_operator(p: &mut P<'_>) -> K {
    p.bump();
    hint_options(p);
    list(p, Item::Distinct);
    K::DISTINCT_OPERATOR
}

/// A column, or `*` for all of them.
pub(super) fn distinct_item(p: &mut P<'_>) {
    if p.at(K::STAR) {
        let star = p.start();
        p.bump();
        p.done(star, K::STAR_ARG);
    } else {
        assignment_or_expr(p);
    }
}

/// `as` and its hint and name.
pub(super) fn as_operator(p: &mut P<'_>) -> K {
    p.bump();
    // `hint.materialized` is the one hint `as` takes.
    while p.at(K::HINT_NAME) && p.nth_text(0) == "hint.materialized" && p.nth(1) == K::EQ {
        option_after_name(p, K::HINT_OPTION);
    }
    p.expect_name_at(Place::Listed);
    K::AS_OPERATOR
}

/// `top-hitters n of x by y`.
pub(super) fn top_hitters_operator(p: &mut P<'_>) -> K {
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
pub(super) fn sample_distinct_operator(p: &mut P<'_>) -> K {
    p.bump();
    hint_options(p);
    expr::expr(p);
    p.expect(K::OF_KW);
    expr::expr(p);
    K::SAMPLE_DISTINCT_OPERATOR
}

/// An operator keyword the grammar does not know: a name and an optional expression.
pub(super) fn unknown_operator(p: &mut P<'_>) -> K {
    let print = p.current() == K::PRINT_KW;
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

/// `project-away` and `project-keep`.
pub(super) fn project_away_keep(p: &mut P<'_>) -> K {
    let kind = if p.current() == K::PROJECT_AWAY_KW {
        K::PROJECT_AWAY_OPERATOR
    } else {
        K::PROJECT_KEEP_OPERATOR
    };
    p.bump();
    list(p, Item::ColumnRef);
    kind
}

/// `take n` and `limit n`.
pub(super) fn take_limit(p: &mut P<'_>) -> K {
    let kind = if p.current() == K::TAKE_KW {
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

/// The option names Kusto reads after `serialize`: those of every operator.
#[rustfmt::skip]
const SERIALIZE_OPTIONS: &[&str] = &[
    "__crossCluster", "__crossDB", "__id", "__isFuzzy", "__noWithSource", "__packedColumn",
    "__sourceColumnIndex", "bagexpansion", "cycles", "decodeblocks", "expandoutput",
    "force_remote", "isfuzzy", "kind", "with_itemindex", "with_match_id", "with_source",
    "with_step_name", "withsource",
];

/// `serialize` and its optional columns.
pub(super) fn serialize_operator(p: &mut P<'_>) -> K {
    p.bump();
    // Kusto reads any operator's option before the columns: `kind = 1` here
    // names no column.
    while at_named_option(p, SERIALIZE_OPTIONS) {
        option_after_name(p, K::OPERATOR_OPTION);
    }
    if expr::at_expr_start(p) {
        list(p, Item::AssignmentOrExpr);
    }
    K::SERIALIZE_OPERATOR
}

/// `invoke f()`, `getschema`, `sample 5`, `consume`.
pub(super) fn keyword_operator(p: &mut P<'_>) -> K {
    match p.current() {
        K::INVOKE_KW => {
            p.bump();
            invoked(p);
        }
        K::GETSCHEMA_KW => {
            p.bump();
            // `getschema kind=csl`: its one option.
            if at_named_option(p, &["kind"]) {
                option_after_name(p, K::OPERATOR_OPTION);
            }
        }
        K::SAMPLE_KW => {
            p.bump();
            hint_options(p);
            expr::expr(p);
        }
        K::CONSUME_KW => {
            p.bump();
            loop {
                if at_named_option(p, &["decodeblocks"]) {
                    option_after_name(p, K::OPERATOR_OPTION);
                } else if at_known_hint(p) {
                    option_after_name(p, K::HINT_OPTION);
                } else {
                    break;
                }
            }
        }
        // `externaldata` starts a query, and is no operator.
        _ => {
            p.expected("an operator");
            p.bump();
        }
    }
    K::KEYWORD_OPERATOR
}

/// What `invoke` takes: calls, joined by dots (`f(1)`, `database("d").f()`),
/// and nothing else a value may be.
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
fn at_calls(p: &P<'_>) -> bool {
    if !p.call_at(0) {
        return false;
    }
    let mut n = p.after_group(p.name_width(0));
    while p.nth(n) == K::DOT {
        // `.f(1)`, or `.['f'](1)`, three tokens after a dot.
        if !p.call_at(n + 1) {
            return false;
        }
        n = p.after_group(n + 1 + p.name_width(n + 1));
    }
    !p.value_goes_on(n)
}

/// `sort by` and `order by`.
pub(super) fn sort_operator(p: &mut P<'_>) -> K {
    p.bump();
    hint_options(p);
    p.expect(K::BY_KW);
    list(p, Item::Sort);
    K::SORT_OPERATOR
}

/// `where predicate`
pub(super) fn predicate(p: &mut P<'_>, kind: K) -> K {
    p.bump();
    expr::expr(p);
    kind
}

pub(super) fn summarize(p: &mut P<'_>) -> K {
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
