//! What the operators of two or more groups share: lists and their items,
//! names, column patterns, options, sort keys and typed columns.

use super::{
    graph::{graph_to_table_item, make_graph_node_table},
    rows::distinct_item,
    shapes::{mv_apply_item, mv_expand_item, series_aggregate, top_nested_clause},
    sources::{find_column, search_table, union_leg},
    subquery,
};
use crate::parser::reserved::{self, Place};
use crate::parser::{P, expr, statement};
use crate::syntax::SyntaxKind as K;

/// What a comma-separated list holds: a value, and not a function pointer, so
/// that the proof knows which rule each item reads.
#[derive(Clone, Copy)]
pub(super) enum Item {
    /// `name = value` or an expression.
    AssignmentOrExpr,
    /// `name = value`.
    Assignment,
    /// The name an assignment gives.
    DeclaredName,
    /// An expression.
    Expr,
    /// A column of `distinct`, or `*`.
    Distinct,
    /// A column or a pattern of columns.
    ColumnRef,
    /// A column and its order.
    Reorder,
    /// `new = old`.
    Rename,
    /// A sort key.
    Sort,
    /// A level of `top-nested`.
    TopNested,
    /// A table of `union`.
    UnionLeg,
    /// What `mv-expand` expands.
    MvExpand,
    /// What `mv-apply` expands.
    MvApply,
    /// An aggregate of `make-series`.
    SeriesAggregate,
    /// A column of `facet`.
    Ident,
    /// A parameter, or a column `scan` declares.
    Parameter,
    /// A table of a search's `in` list.
    SearchTable,
    /// A column of `find ... project`.
    FindColumn,
    /// A table of nodes and its key.
    NodeTable,
    /// A table `graph-to-table` makes.
    GraphToTable,
    /// A value of `datatable`.
    DatatableValue,
}

/// One item of a list.
fn item(p: &mut P<'_>, item: Item) {
    match item {
        Item::AssignmentOrExpr => assignment_or_expr(p),
        Item::Assignment => assignment(p),
        Item::DeclaredName => declared_name(p),
        Item::Expr => {
            expr::expr(p);
        }
        Item::Distinct => distinct_item(p),
        Item::ColumnRef => column_ref(p),
        Item::Reorder => reorder_item(p),
        Item::Rename => rename_item(p),
        Item::Sort => sort_item(p),
        Item::TopNested => top_nested_clause(p),
        Item::UnionLeg => union_leg(p),
        Item::MvExpand => mv_expand_item(p),
        Item::MvApply => mv_apply_item(p),
        Item::SeriesAggregate => series_aggregate(p),
        Item::Ident => ident(p),
        Item::Parameter => statement::parameter(p),
        Item::SearchTable => search_table(p),
        Item::FindColumn => find_column(p),
        Item::NodeTable => make_graph_node_table(p),
        Item::GraphToTable => graph_to_table_item(p),
        Item::DatatableValue => expr::literal(p, "a value of `datatable`"),
    }
}

/// `item, item, ...`
pub(super) fn list(p: &mut P<'_>, of: Item) {
    loop {
        item(p, of);
        if !p.eat(K::COMMA) {
            break;
        }
    }
}

/// `item, item,` up to `close`, a trailing comma allowed.
pub(super) fn list_until(p: &mut P<'_>, close: K, of: Item) {
    loop {
        item(p, of);
        if !p.eat(K::COMMA) || p.at(close) {
            break;
        }
    }
}

/// `( subquery )`
pub(super) fn paren_subquery(p: &mut P<'_>) {
    p.expect(K::L_PAREN);
    subquery(p);
    p.expect(K::R_PAREN);
}

/// A call where a table or a list may stand, its name no keyword.
pub(super) fn table_call(p: &mut P<'_>, typeof_: bool) {
    let word = p.nth_text(0);
    if p.current() == K::BOOLEAN || reserved::in_table_calls(word) {
        let message = reserved::called_message(word);
        p.error(&message);
    }
    expr::call(p, typeof_);
}

/// `name = value` or an expression.
pub(super) fn assignment_or_expr(p: &mut P<'_>) {
    let named = (p.name_at(0) || p.at(K::QUOTED_IDENT) || p.open_name_at(0))
        && p.nth(p.name_width(0)) == K::EQ;
    // `current`, not `at`: a `(` is no token to offer where the item is
    // missing (`project long` says only that `long` is a keyword).
    let tuple = p.current() == K::L_PAREN && p.nth(p.after_group(0)) == K::EQ;
    if named || tuple {
        assignment(p);
    } else {
        expr::expr(p);
    }
}

/// `Name = expr`, or `(A, B) = expr` (a tuple assignment).
fn assignment(p: &mut P<'_>) {
    let m = p.start();
    let kind = if p.at(K::L_PAREN) {
        let tuple = p.start();
        p.bump();
        list(p, Item::DeclaredName);
        p.expect(K::R_PAREN);
        p.done(tuple, K::NAME_TUPLE);
        K::TUPLE_ASSIGNMENT
    } else {
        declared_name(p);
        K::ASSIGNMENT
    };
    p.expect(K::EQ);
    expr::expr(p);
    p.done(m, kind);
}

/// A plain or quoted name.
fn name_ref(p: &mut P<'_>) {
    if p.at(K::QUOTED_IDENT) || p.any_name_at(0) {
        expr::name_ref(p);
    } else {
        let m = p.start();
        p.expected("a name");
        p.done(m, K::NAME_REF);
    }
}

/// The name an assignment gives.
pub(super) fn declared_name(p: &mut P<'_>) {
    p.refuse_reserved(Place::Declared);
    name_ref(p);
}

/// Reports a reserved word where a pattern may stand. A pattern may start
/// with a word of the language (`where*`), but not with an option's name or a
/// boolean (`kind*`).
pub(super) fn refuse_unless_pattern(p: &mut P<'_>, place: Place) {
    let alone = p.nth(1) != K::STAR || !p.touches(0);
    if alone || p.current() == K::BOOLEAN || !reserved::at(Place::Read, p.nth_text(0)) {
        p.refuse_reserved(place);
    }
}

/// Whether the current token can be part of a column pattern.
fn gluable(p: &P<'_>) -> bool {
    matches!(p.current(), K::NUMBER | K::TIMESPAN | K::STAR) || p.name_at(0)
}

/// A name, or a pattern (`User*`, `3p*`, `*Id`, `*`): a run of touching
/// words, numbers and stars with a star in it. A single token is a name.
fn column_ref(p: &mut P<'_>) {
    if p.at(K::QUOTED_IDENT) || p.open_name_at(0) {
        expr::name_ref(p);
        return;
    }
    // A number starts neither (`project-away 3*`).
    if !gluable(p) || matches!(p.current(), K::NUMBER | K::TIMESPAN) {
        name_ref(p);
        return;
    }
    refuse_unless_pattern(p, Place::Listed);
    let m = p.start();
    let mut star = false;
    let mut end = None;
    loop {
        let range = p.current_range();
        if end.is_some() && range.map(|r| r.start()) != end {
            break;
        }
        end = range.map(|r| r.end());
        match p.current() {
            K::STAR => {
                star = true;
                p.bump();
            }
            K::NUMBER | K::TIMESPAN => p.bump(),
            _ => p.bump_as(K::IDENT),
        }
        if !gluable(p) {
            break;
        }
    }
    p.done(m, if star { K::COLUMN_PATTERN } else { K::NAME_REF });
}

/// `a`, `a desc`, `*`.
fn reorder_item(p: &mut P<'_>) {
    let m = p.start();
    column_ref(p);
    if matches!(
        p.current(),
        K::ASC_KW | K::DESC_KW | K::GRANNY_ASC_KW | K::GRANNY_DESC_KW
    ) {
        p.bump();
    }
    p.done(m, K::REORDER_ITEM);
}

/// `new = old`
fn rename_item(p: &mut P<'_>) {
    let m = p.start();
    declared_name(p);
    p.expect(K::EQ);
    if p.current() != K::BOOLEAN {
        p.refuse_reserved(Place::Read);
    }
    name_ref(p);
    p.done(m, K::RENAME_ITEM);
}

/// `expr asc nulls first`
pub(super) fn sort_item(p: &mut P<'_>) {
    let m = p.start();
    expr::expr(p);
    if matches!(p.current(), K::ASC_KW | K::DESC_KW) {
        p.bump();
    }
    nulls(p);
    p.done(m, K::SORT_ITEM);
}

/// `nulls first`, `nulls last`
pub(super) fn nulls(p: &mut P<'_>) {
    if p.eat(K::NULLS_KW) && !p.eat(K::FIRST_KW) {
        p.expect(K::LAST_KW);
    }
}

/// Whether `name = value` starts here, the name being a word or a hint.
fn at_option(p: &P<'_>) -> bool {
    (p.name_at(0) || p.current() == K::HINT_NAME) && p.nth(1) == K::EQ
}

/// The options whose value names a column.
const NAMING: &[&str] = &[
    "with_itemindex",
    "with_node_id",
    "with_source",
    "with_source_id",
    "with_target_id",
    "withsource",
];

/// `name = value`: the value is a word, a boolean, a number or a run of
/// strings.
fn option_value(p: &mut P<'_>) {
    let v = p.start();
    match p.current() {
        // `threshold=-0.1`: Kusto takes a sign that touches its number.
        K::MINUS | K::PLUS if matches!(p.nth(1), K::NUMBER | K::TIMESPAN) && p.touches(0) => {
            p.bump();
            p.bump();
        }
        K::BOOLEAN | K::NUMBER | K::TIMESPAN => p.bump(),
        K::STRING => {
            while p.current() == K::STRING {
                p.bump();
            }
        }
        _ if p.name_at(0) => p.bump_as(K::IDENT),
        _ => p.expected("an option value"),
    }
    p.done(v, K::OPTION_VALUE);
}

pub(super) fn option_after_name(p: &mut P<'_>, kind: K) {
    let naming = NAMING.contains(&p.nth_text(0));
    let m = p.start();
    if p.at(K::HINT_NAME) {
        p.bump();
    } else {
        p.bump_as(K::IDENT);
    }
    p.expect(K::EQ);
    if naming && p.current() != K::BOOLEAN {
        p.refuse_reserved(Place::Listed);
    }
    named_option_value(p, naming);
    p.done(m, kind);
}

/// An option's value, which may be bracketed when it names a column
/// (`naming`): `kind=['inner']` means no kind to Kusto.
fn named_option_value(p: &mut P<'_>, naming: bool) {
    if naming && (p.current() == K::QUOTED_IDENT || p.open_name_at(0)) {
        let v = p.start();
        p.bump_any_name();
        p.done(v, K::OPTION_VALUE);
    } else {
        option_value(p);
    }
}

/// `kind=inner isfuzzy=true hint.strategy=shuffle`: any name.
pub(super) fn options(p: &mut P<'_>) {
    while at_option(p) {
        if p.current() == K::HINT_NAME && !HINTS.contains(&p.nth_text(0)) {
            let message = format!("`{}` is no hint Kusto knows", p.nth_text(0));
            p.error(&message);
        }
        option_after_name(p, K::OPERATOR_OPTION);
    }
}

/// The options of `mv-expand`: a fixed set of names.
/// The option names are keywords here, as in the old grammar: `bagexpansion`
/// without `=` is an error, not a column.
pub(super) fn mv_options(p: &mut P<'_>) {
    while matches!(
        p.current(),
        K::KIND_KW | K::BAGEXPANSION_KW | K::WITH_ITEMINDEX_KW | K::HINT_NAME
    ) {
        // `mv-expand kind`: without its `=`, `kind` is a column.
        if p.current() == K::KIND_KW && p.nth(1) != K::EQ {
            break;
        }
        let naming = p.current() == K::WITH_ITEMINDEX_KW;
        let m = p.start();
        p.bump();
        p.expect(K::EQ);
        if naming && p.current() != K::BOOLEAN {
            p.refuse_reserved(Place::Listed);
        }
        named_option_value(p, naming);
        p.done(m, K::MV_OPTION);
    }
}

/// `hint.*` options only, of the names Kusto knows (`HINTS`): any other
/// (`hint.x=1`) is left for the operator's next step to report, as Kusto
/// reports it.
pub(super) fn hint_options(p: &mut P<'_>) {
    while at_known_hint(p) {
        option_after_name(p, K::HINT_OPTION);
    }
}

/// Whether `hint.name = value` starts here, the name one of [`HINTS`].
pub(super) fn at_known_hint(p: &P<'_>) -> bool {
    p.current() == K::HINT_NAME && p.nth(1) == K::EQ && HINTS.contains(&p.nth_text(0))
}

/// The `hint.*` names Kusto's parser knows, spelt as it spells them: it
/// matches case-sensitively, so `hint.Strategy` is no hint either.
pub(super) const HINTS: &[&str] = &[
    "hint.concurrency",
    "hint.distribution",
    "hint.materialized",
    "hint.num_partitions",
    "hint.pass_filters",
    "hint.pass_filters_column",
    "hint.progressive_top",
    "hint.remote",
    "hint.shufflekey",
    "hint.spread",
    "hint.strategy",
];

/// Reports a word of the operator's own (`own`) where an item starts:
/// `mv-expand limit`, `make-series on = count()`. What the expression reports
/// by itself is left to it.
pub(super) fn refuse_own_word(p: &mut P<'_>, own: &[K]) {
    let word = own.contains(&p.current());
    if word && (p.nth(1) == K::EQ || !reserved::at(Place::Read, p.nth_text(0))) {
        p.keyword_error();
    }
}

fn ident(p: &mut P<'_>) {
    refuse_own_word(p, &[K::WITH_KW]);
    p.expect_name_at(Place::Read);
}

/// `(a: string, b: int, ...)`, with an optional trailing comma, or `()`: a
/// table of no columns (#5200).
pub(super) fn typed_columns(p: &mut P<'_>) {
    p.expect(K::L_PAREN);
    if !p.at(K::R_PAREN) {
        column_types(p);
    }
    p.expect(K::R_PAREN);
}

/// `a: string, b: int`, with an optional trailing comma before the `)`.
pub(super) fn column_types(p: &mut P<'_>) {
    loop {
        let c = p.start();
        p.expect_name_at(Place::Declared);
        p.expect(K::COLON);
        statement::type_(p);
        p.done(c, K::DATATABLE_COLUMN);
        if !p.eat(K::COMMA) || p.at(K::R_PAREN) {
            break;
        }
    }
}

/// `with (format = "csv", ignoreFirstRecord = true)`, when `with` comes: the
/// options of `names`, or any where there is none. `with ()` has none.
pub(super) fn with_options(p: &mut P<'_>, names: &[&str]) {
    if p.eat(K::WITH_KW) {
        p.expect(K::L_PAREN);
        if p.current() == K::R_PAREN {
            p.bump();
            return;
        }
        loop {
            let known = names.is_empty() || at_named_option(p, names);
            if known && at_option(p) {
                option_after_name(p, K::OPERATOR_OPTION);
            } else {
                p.expected("an option");
                break;
            }
            if !p.eat(K::COMMA) {
                break;
            }
        }
        p.expect(K::R_PAREN);
    }
}

/// Whether `name = value` starts here with one of `names`, spelt exactly.
pub(super) fn at_named_option(p: &P<'_>, names: &[&str]) -> bool {
    p.name_at(0) && p.nth(1) == K::EQ && names.contains(&p.nth_text(0))
}
