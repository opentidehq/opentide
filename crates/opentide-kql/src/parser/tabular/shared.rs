//! What the operators of two or more groups share: lists and their items,
//! names, column patterns, options, sort keys and typed columns.
//!
//! Ranks at one position, for the proof that the recursion ends: an assignment
//! 24, one or an expression (25, 0), what an item reads 26, an item 27, a list
//! 28. A table of nodes holds a source (30), so its item is 40 and its
//! function 39. A function between an item's and one or an expression takes
//! (25, 1).

use super::{
    graph::{graph_to_table_item, make_graph_node_table},
    rows::distinct_item,
    shapes::{mv_apply_item, mv_expand_item, series_aggregate, top_nested_clause},
    sources::{find_column, search_table, union_leg},
    subquery,
};
#[cfg(verus_keep_ghost)]
use crate::grammar as g;
use crate::parser::reserved::{self, Place};
use crate::parser::{P, expr, statement};
#[cfg(verus_keep_ghost)]
use crate::parser::{bad, lemma_kinds, read, reads, ready, within};
use crate::syntax::SyntaxKind as K;
#[cfg(verus_keep_ghost)]
use opentide_parse::{Tok, group_follows};
use vstd::prelude::*;

/// What a comma-separated list holds: a value, and not a function pointer, so
/// that the proof knows which rule each item reads.
#[verus_verify]
#[derive(Clone, Copy)]
pub enum Item {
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

/// Which words that Kusto keeps the value of an option may be. A bracketed
/// name, `true` and `false` it may always be.
#[verus_verify]
#[derive(Clone, Copy)]
pub enum Values {
    /// None: only a free word (`kind=inner`, not `with_source=where`).
    Free,
    /// None but `kind=relaxed` and `kind=simple`, of a `parse`.
    Parse,
    /// Those an assignment may give: a property of `externaldata`.
    Property,
    /// Any: the operator checks the value itself.
    Checked,
}

/// One item of a list.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::item(old(p)@.toks, old(p)@.pos, of)),
    decreases old(p)@.left(), rank_of(of),
)]
fn item(p: &mut P<'_>, of: Item) {
    proof! {
        reveal(g::item);
        reveal(g::assignment_or_expr);
        reveal(g::assignment);
        reveal(g::expr);
        reveal(g::sort_item);
    }
    match of {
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
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::items(old(p)@.toks, old(p)@.pos, of)),
    decreases old(p)@.left(), rank_of(of) + 1,
)]
pub(super) fn list(p: &mut P<'_>, of: Item) {
    proof_decl! { let ghost whole = g::items(old(p)@.toks, old(p)@.pos, of); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant_except_break
            ready(*p),
            within(p@, old(p)@, whole, g::items(p@.toks, p@.pos, of)),
            p@.left() <= old(p)@.left(),
        ensures
            ready(*p),
            reads(p@, old(p)@, whole),
        decreases p@.left(),
    ))]
    loop {
        proof! { lemma_items(p@.toks, p@.pos, of); }
        item(p, of);
        if !p.eat(K::COMMA) {
            break;
        }
    }
}

/// `item, item,` up to `close`, a trailing comma allowed.
#[verus_spec(
    requires
        ready(*old(p)),
        read(close),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::items_until(old(p)@.toks, old(p)@.pos, close, of)),
    decreases old(p)@.left(), rank_of(of) + 1,
)]
pub(super) fn list_until(p: &mut P<'_>, close: K, of: Item) {
    proof_decl! { let ghost whole = g::items_until(old(p)@.toks, old(p)@.pos, close, of); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            read(close),
        invariant_except_break
            ready(*p),
            within(p@, old(p)@, whole, g::items_until(p@.toks, p@.pos, close, of)),
            p@.left() <= old(p)@.left(),
        ensures
            ready(*p),
            reads(p@, old(p)@, whole),
        decreases p@.left(),
    ))]
    loop {
        proof! { lemma_items_until(p@.toks, p@.pos, close, of); }
        item(p, of);
        if !p.eat(K::COMMA) || p.at(close) {
            break;
        }
    }
}

/// `( subquery )`
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::paren_subquery(old(p)@.toks, old(p)@.pos)),
        old(p)@.live() && g::on(old(p)@.toks, old(p)@.pos, K::L_PAREN) ==> final(p)@.left()
            < old(p)@.left(),
    decreases old(p)@.left(), 32nat,
)]
pub(super) fn paren_subquery(p: &mut P<'_>) {
    proof! { reveal(g::paren_subquery); }
    p.expect(K::L_PAREN);
    subquery(p);
    p.expect(K::R_PAREN);
}

/// A call where a table or a list may stand, its name no keyword.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, g::past_name(old(p)@.toks, old(p)@.pos), K::L_PAREN),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::table_call(old(p)@.toks, old(p)@.pos, typeof_)),
    decreases old(p)@.left(), 7nat,
)]
pub(super) fn table_call(p: &mut P<'_>, typeof_: bool) {
    proof! { reveal(g::table_call); }
    let word = p.nth_text(0);
    if matches!(p.current(), K::BOOLEAN) || reserved::in_table_calls(word) {
        let message = reserved::called_message(word);
        p.error(&message);
    }
    expr::call(p, typeof_);
}

/// `name = value` or an expression.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::assignment_or_expr(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 25nat, 0nat,
)]
pub(super) fn assignment_or_expr(p: &mut P<'_>) {
    proof! {
        reveal(g::assignment_or_expr);
        reveal(g::assignment);
        reveal(g::expr);
        p.0.lemma_length();
    }
    let named = (p.name_at(0) || p.at(K::QUOTED_IDENT) || p.open_name_at(0))
        && matches!(p.nth(p.name_width(0)), K::EQ);
    // `current`, not `at`: a `(` is no token to offer where the item is
    // missing (`project long` says only that `long` is a keyword).
    let tuple = matches!(p.current(), K::L_PAREN) && matches!(p.nth(p.after_group(0)), K::EQ);
    if named || tuple {
        assignment(p);
    } else {
        expr::expr(p);
    }
}

/// `Name = expr`, or `(A, B) = expr` (a tuple assignment).
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::assignment(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 24nat,
)]
fn assignment(p: &mut P<'_>) {
    proof! {
        reveal(g::assignment);
        reveal(g::items);
        reveal(g::expr);
    }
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
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::name_ref(old(p)@.toks, old(p)@.pos)),
)]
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
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::declared_name(old(p)@.toks, old(p)@.pos)),
)]
pub(super) fn declared_name(p: &mut P<'_>) {
    p.refuse_reserved(Place::Declared);
    name_ref(p);
}

/// Reports a reserved word where a pattern may stand. Before its star a word
/// is one an assignment may give (`where*`, not `kind*` or `long*`), and alone
/// one that `place` takes.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        final(p)@.level(old(p)@),
        final(p)@.pos == old(p)@.pos,
        bad(old(p)@) || final(p)@.cut() || final(p)@.failed() == g::pattern_refused(old(p)@.toks, old(p)@.pos, place),
)]
pub(super) fn refuse_unless_pattern(p: &mut P<'_>, place: Place) {
    let pattern = matches!(p.nth(1), K::STAR) && p.touches(0);
    if !pattern {
        p.refuse_reserved(place);
    } else if p.name_at(0)
        && (matches!(p.current(), K::BOOLEAN) || reserved::at(Place::Declared, p.nth_text(0)))
    {
        let message = reserved::pattern_message(p.nth_text(0));
        p.error(&message);
    }
}

/// Whether the number `text` may be part of a pattern: its digits, or a
/// hexadecimal one (`0x1e3`), and no `1.5` or `1e3`.
#[verus_spec(r => ensures r == g::whole(text@))]
fn whole(text: &str) -> bool {
    let length = text.unicode_len();
    if length > 1 && matches!(text.get_char(1), 'x' | 'X') {
        return true;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= length,
            length == text@.len(),
            !(length > 1 && (text@[1] == 'x' || text@[1] == 'X')),
            forall|j: int| 0 <= j < i ==> '0' <= #[trigger] text@[j] <= '9',
        decreases length - i,
    ))]
    while i < length {
        if !text.get_char(i).is_ascii_digit() {
            proof! { assert(!('0' <= text@[i as int] <= '9')); }
            return false;
        }
        i += 1;
    }
    true
}

/// Whether the current token can go on with a pattern: a star, a whole number,
/// or a word that an assignment may give (`*Id`, not `*long`).
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::gluable(p@.toks, p@.pos),
)]
pub(super) fn gluable(p: &P<'_>) -> bool {
    match p.current() {
        K::STAR => true,
        K::NUMBER => whole(p.nth_text(0)),
        K::BOOLEAN => false,
        _ => p.name_at(0) && !reserved::at(Place::Declared, p.nth_text(0)),
    }
}

/// A name, or a pattern (`User*`, `3p*`, `*Id`, `*`): a run of touching
/// words, numbers and stars with a star in it. A single token is a name.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::column_ref(old(p)@.toks, old(p)@.pos)),
)]
fn column_ref(p: &mut P<'_>) {
    if p.at(K::QUOTED_IDENT) || p.open_name_at(0) {
        expr::name_ref(p);
        return;
    }
    // A number starts neither (`project-away 3*`).
    if !(matches!(p.current(), K::STAR) || p.name_at(0)) {
        name_ref(p);
        return;
    }
    refuse_unless_pattern(p, Place::Listed);
    let m = p.start();
    let mut star = false;
    proof_decl! { let ghost whole = g::column_ref(old(p)@.toks, old(p)@.pos); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            p@.follows(old(p)@),
            p@.level(old(p)@),
        invariant_except_break
            p@.cut() || p@.live(),
            within(p@, old(p)@, whole, Some(g::glued(p@.toks, p@.pos + 1))),
        ensures
            within(p@, old(p)@, whole, Some(p@.pos)),
            bad(old(p)@) || p@.cut() || p@.failed() || old(p)@.pos < p@.pos,
        decreases p@.left(),
    ))]
    loop {
        // Looked at before the token is taken: whether the next one touches it.
        let touches = p.touches(0);
        match p.current() {
            K::STAR => {
                star = true;
                p.bump();
            }
            K::NUMBER => p.bump(),
            _ => p.bump_as(K::IDENT),
        }
        if !(touches && gluable(p)) {
            break;
        }
    }
    p.done(m, if star { K::COLUMN_PATTERN } else { K::NAME_REF });
}

/// `a`, `a desc`, `*`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::reorder_item(old(p)@.toks, old(p)@.pos)),
)]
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
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::rename_item(old(p)@.toks, old(p)@.pos)),
)]
fn rename_item(p: &mut P<'_>) {
    let m = p.start();
    declared_name(p);
    p.expect(K::EQ);
    if !matches!(p.current(), K::BOOLEAN) {
        p.refuse_reserved(Place::Read);
    }
    name_ref(p);
    p.done(m, K::RENAME_ITEM);
}

/// `expr asc nulls first`
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::sort_item(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 26nat,
)]
pub(super) fn sort_item(p: &mut P<'_>) {
    proof! {
        reveal(g::sort_item);
        reveal(g::expr);
    }
    let m = p.start();
    expr::expr(p);
    if matches!(p.current(), K::ASC_KW | K::DESC_KW) {
        p.bump();
    }
    nulls(p);
    p.done(m, K::SORT_ITEM);
}

/// `nulls first`, `nulls last`
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        within(final(p)@, old(p)@, g::nulls(old(p)@.toks, old(p)@.pos), Some(final(p)@.pos)),
)]
pub(super) fn nulls(p: &mut P<'_>) {
    if p.eat(K::NULLS_KW) && !p.eat(K::FIRST_KW) {
        p.expect(K::LAST_KW);
    }
}

/// Whether `name = value` starts here, the name being a word or a hint.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::at_option(p@.toks, p@.pos),
)]
fn at_option(p: &P<'_>) -> bool {
    (p.name_at(0) || matches!(p.current(), K::HINT_NAME)) && matches!(p.nth(1), K::EQ)
}

/// Reports the value at the front of an option when it is one that Kusto
/// refuses there: `kind` says whether the option is a `kind`, and `column`
/// whether it names a column, for the message. Consumes nothing.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        final(p)@.level(old(p)@),
        final(p)@.pos == old(p)@.pos,
        bad(old(p)@) || final(p)@.cut() || final(p)@.failed() == g::value_refused(old(p)@.toks, old(p)@.pos, kind, values),
)]
fn refuse_value(p: &mut P<'_>, kind: bool, column: bool, values: Values) {
    let place = match values {
        Values::Free | Values::Parse => Place::Listed,
        Values::Property => {
            if matches!(p.current(), K::MINUS | K::PLUS | K::TIMESPAN) {
                p.expected("a name, a string or a number with no sign");
                return;
            }
            Place::Declared
        }
        Values::Checked => return,
    };
    let word = p.nth_text(0);
    let own = matches!(values, Values::Parse)
        && kind
        && (reserved::same(word, "relaxed") || reserved::same(word, "simple"));
    if own || matches!(p.current(), K::BOOLEAN) || !p.name_at(0) || !reserved::at(place, word) {
        return;
    }
    if column {
        p.keyword_error();
    } else {
        let message = reserved::value_message(word);
        p.error(&message);
    }
}

/// `name = value`: the value is a name, bracketed or not, a boolean, a number
/// or a run of strings.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::option_value(old(p)@.toks, old(p)@.pos)),
)]
fn option_value(p: &mut P<'_>) {
    let v = p.start();
    // `threshold=-0.1`: Kusto takes a sign that touches its number.
    let signed = matches!(p.current(), K::MINUS | K::PLUS)
        && matches!(p.nth(1), K::NUMBER | K::TIMESPAN)
        && p.touches(0);
    match p.current() {
        K::MINUS if signed => {
            p.bump();
            p.bump();
        }
        K::PLUS if signed => {
            p.bump();
            p.bump();
        }
        K::BOOLEAN | K::NUMBER | K::TIMESPAN => p.bump(),
        K::STRING => expr::string_run(p),
        _ if p.any_name_at(0) => p.bump_any_name(),
        _ => p.expected("an option value"),
    }
    p.done(v, K::OPTION_VALUE);
}

/// `name = value`, from the name, whatever it is.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::option_after_name(old(p)@.toks, old(p)@.pos, values)),
        old(p)@.live() ==> final(p)@.left() < old(p)@.left(),
)]
pub(super) fn option_after_name(p: &mut P<'_>, node: K, values: Values) {
    let name = p.nth_text(0);
    let kind = reserved::same(name, "kind");
    let column = reserved::names_column(name);
    let m = p.start();
    if p.at(K::HINT_NAME) {
        p.bump();
    } else {
        p.bump_as(K::IDENT);
    }
    p.expect(K::EQ);
    refuse_value(p, kind, column, values);
    option_value(p);
    p.done(m, node);
}

/// The message for a `hint.*` name Kusto does not know.
#[verus_verify(external_body)]
fn no_hint(name: &str) -> String {
    format!("`{name}` is no hint Kusto knows")
}

/// Reports a `hint.*` name at the front that Kusto does not know. Consumes
/// nothing.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        final(p)@.level(old(p)@),
        final(p)@.pos == old(p)@.pos,
        bad(old(p)@) || final(p)@.cut() || final(p)@.failed() == (g::on(old(p)@.toks, old(p)@.pos, K::HINT_NAME)
            && !g::hint(g::text(old(p)@.toks, old(p)@.pos))),
)]
fn refuse_unknown_hint(p: &mut P<'_>) {
    if matches!(p.current(), K::HINT_NAME) && !is_hint(p.nth_text(0)) {
        let message = no_hint(p.nth_text(0));
        p.error(&message);
    }
}

/// `kind=inner isfuzzy=true hint.strategy=shuffle`: any name.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        within(final(p)@, old(p)@, g::options(old(p)@.toks, old(p)@.pos, values), Some(final(p)@.pos)),
)]
pub(super) fn options(p: &mut P<'_>, values: Values) {
    proof_decl! { let ghost whole = g::options(old(p)@.toks, old(p)@.pos, values); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant_except_break
            ready(*p),
            within(p@, old(p)@, whole, g::options(p@.toks, p@.pos, values)),
        ensures
            ready(*p),
            within(p@, old(p)@, whole, Some(p@.pos)),
        decreases p@.left(),
    ))]
    loop {
        proof! { reveal(g::options); }
        if !at_option(p) {
            break;
        }
        refuse_unknown_hint(p);
        option_after_name(p, K::OPERATOR_OPTION, values);
    }
}

/// The options of `mv-expand`: a fixed set of names.
/// The option names are keywords here, as in the old grammar: `bagexpansion`
/// without `=` is an error, not a column.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        within(final(p)@, old(p)@, g::mv_options(old(p)@.toks, old(p)@.pos), Some(final(p)@.pos)),
)]
pub(super) fn mv_options(p: &mut P<'_>) {
    proof_decl! { let ghost whole = g::mv_options(old(p)@.toks, old(p)@.pos); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant_except_break
            ready(*p),
            within(p@, old(p)@, whole, g::mv_options(p@.toks, p@.pos)),
        ensures
            ready(*p),
            within(p@, old(p)@, whole, Some(p@.pos)),
        decreases p@.left(),
    ))]
    loop {
        proof! { reveal(g::mv_options); }
        if !matches!(
            p.current(),
            K::KIND_KW | K::BAGEXPANSION_KW | K::WITH_ITEMINDEX_KW | K::HINT_NAME
        ) {
            break;
        }
        // `mv-expand kind`: without its `=`, `kind` is a column.
        if matches!(p.current(), K::KIND_KW) && !matches!(p.nth(1), K::EQ) {
            break;
        }
        refuse_unknown_hint(p);
        let kind = matches!(p.current(), K::KIND_KW);
        let column = matches!(p.current(), K::WITH_ITEMINDEX_KW);
        let m = p.start();
        p.bump();
        p.expect(K::EQ);
        refuse_value(p, kind, column, Values::Free);
        option_value(p);
        p.done(m, K::MV_OPTION);
    }
}

/// `hint.*` options only, of the names Kusto knows ([`is_hint`]): any other
/// (`hint.x=1`) is left for the operator's next step to report, as Kusto
/// reports it.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        within(final(p)@, old(p)@, g::hint_options(old(p)@.toks, old(p)@.pos), Some(final(p)@.pos)),
)]
pub(super) fn hint_options(p: &mut P<'_>) {
    proof_decl! { let ghost whole = g::hint_options(old(p)@.toks, old(p)@.pos); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant_except_break
            ready(*p),
            within(p@, old(p)@, whole, g::hint_options(p@.toks, p@.pos)),
        ensures
            ready(*p),
            within(p@, old(p)@, whole, Some(p@.pos)),
        decreases p@.left(),
    ))]
    loop {
        proof! { reveal(g::hint_options); }
        if !at_known_hint(p) {
            break;
        }
        option_after_name(p, K::HINT_OPTION, Values::Free);
    }
}

/// Whether `hint.name = value` starts here, the name one of [`is_hint`]'s.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::known_hint(p@.toks, p@.pos),
)]
pub(super) fn at_known_hint(p: &P<'_>) -> bool {
    matches!(p.current(), K::HINT_NAME) && matches!(p.nth(1), K::EQ) && is_hint(p.nth_text(0))
}

/// Whether `name` is a `hint.*` name Kusto's parser knows, spelt as it spells
/// them: it matches case-sensitively, so `hint.Strategy` is no hint either.
#[verus_spec(r => ensures r == g::hint(name@))]
pub(super) fn is_hint(name: &str) -> bool {
    reserved::same(name, "hint.concurrency")
        || reserved::same(name, "hint.distribution")
        || reserved::same(name, "hint.materialized")
        || reserved::same(name, "hint.num_partitions")
        || reserved::same(name, "hint.pass_filters")
        || reserved::same(name, "hint.pass_filters_column")
        || reserved::same(name, "hint.progressive_top")
        || reserved::same(name, "hint.remote")
        || reserved::same(name, "hint.shufflekey")
        || reserved::same(name, "hint.spread")
        || reserved::same(name, "hint.strategy")
}

/// Whether `kind` is one of `kinds`.
#[verus_spec(r => ensures r == kinds@.contains(kind))]
fn among_kinds(kinds: &[K], kind: K) -> bool {
    proof! { lemma_kinds(); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= kinds@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] kinds@[j] != kind,
        decreases kinds@.len() - i,
    ))]
    while i < kinds.len() {
        if kinds[i].raw().0 == kind.raw().0 {
            proof! { lemma_kinds(); }
            return true;
        }
        i += 1;
    }
    false
}

/// Reports a word of the operator's own (`own`) where an item starts:
/// `mv-expand limit`, `make-series on = count()`. What the expression reports
/// by itself is left to it.
#[verus_spec(
    requires
        ready(*old(p)),
        forall|j: int| 0 <= j < own@.len() ==> read(#[trigger] own@[j]),
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        final(p)@.level(old(p)@),
        final(p)@.pos == old(p)@.pos,
        bad(old(p)@) || final(p)@.cut() || final(p)@.failed() == g::own_word_refused(old(p)@.toks, old(p)@.pos, own@),
)]
pub(super) fn refuse_own_word(p: &mut P<'_>, own: &[K]) {
    let kind = p.current();
    let word = among_kinds(own, kind);
    proof! {
        if !p@.cut() {
            if word {
                let j = choose|j: int| 0 <= j < own@.len() && own@[j] == kind;
                assert(g::on(p@.toks, p@.pos, own@[j]));
            }
            assert forall|j: int| 0 <= j < own@.len() && g::on(p@.toks, p@.pos, #[trigger] own@[j]) implies word by {
                assert(own@[j] == kind);
            }
        }
    }
    if word && (matches!(p.nth(1), K::EQ) || !reserved::at(Place::Read, p.nth_text(0))) {
        p.keyword_error();
    }
}

/// A column of `facet`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::ident(old(p)@.toks, old(p)@.pos)),
)]
fn ident(p: &mut P<'_>) {
    let own = [K::WITH_KW];
    proof! { assert(own@ =~= seq![K::WITH_KW]); }
    refuse_own_word(p, &own);
    p.expect_name_at(Place::Read);
}

/// `(a: string, b: int, ...)`, with an optional trailing comma, or `()`: a
/// table of no columns (#5200).
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::typed_columns(old(p)@.toks, old(p)@.pos)),
)]
pub(super) fn typed_columns(p: &mut P<'_>) {
    proof! { reveal(g::column_types); }
    p.expect(K::L_PAREN);
    if !p.at(K::R_PAREN) {
        column_types(p);
    }
    p.expect(K::R_PAREN);
}

/// `a: string, b: int`, with an optional trailing comma before the `)`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::column_types(old(p)@.toks, old(p)@.pos)),
)]
pub(super) fn column_types(p: &mut P<'_>) {
    proof_decl! { let ghost whole = g::column_types(old(p)@.toks, old(p)@.pos); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant_except_break
            ready(*p),
            within(p@, old(p)@, whole, g::column_types(p@.toks, p@.pos)),
        ensures
            ready(*p),
            reads(p@, old(p)@, whole),
        decreases p@.left(),
    ))]
    loop {
        proof! { reveal(g::column_types); }
        proof_decl! { let ghost turn = p@; }
        let c = p.start();
        p.expect_name_at(Place::Declared);
        p.expect(K::COLON);
        statement::type_(p);
        p.done(c, K::DATATABLE_COLUMN);
        proof! { assert(reads(p@, turn, g::column(turn.toks, turn.pos))); }
        if !p.eat(K::COMMA) || p.at(K::R_PAREN) {
            break;
        }
    }
}

/// Whether a property of the `with` list of `externaldata` starts here: its
/// name any that an assignment may give.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::property(p@.toks, p@.pos),
)]
fn at_property(p: &P<'_>) -> bool {
    p.name_at(0)
        && matches!(p.nth(1), K::EQ)
        && !matches!(p.current(), K::BOOLEAN)
        && !reserved::at(Place::Declared, p.nth_text(0))
}

/// `with (format = "csv", ignoreFirstRecord = true)`, when `with` comes: the
/// options of `names`, or any property where there is none. `with ()` has none.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        within(final(p)@, old(p)@, g::with_options(old(p)@.toks, old(p)@.pos, names@), Some(final(p)@.pos)),
)]
pub(super) fn with_options(p: &mut P<'_>, names: &[&str]) {
    if p.eat(K::WITH_KW) {
        p.expect(K::L_PAREN);
        if matches!(p.current(), K::R_PAREN) {
            p.bump();
            return;
        }
        proof_decl! {
            let ghost begun = p@;
            let ghost whole = g::option_list(begun.toks, begun.pos, names@);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                begun.toks == p@.toks,
            invariant_except_break
                ready(*p),
                within(p@, begun, whole, g::option_list(p@.toks, p@.pos, names@)),
            ensures
                ready(*p),
                reads(p@, begun, whole),
            decreases p@.left(),
        ))]
        loop {
            proof! { reveal(g::option_list); }
            let any = names.is_empty();
            let found = if any {
                at_property(p)
            } else {
                at_named_option(p, names)
            };
            if found {
                let values = if any { Values::Property } else { Values::Free };
                option_after_name(p, K::OPERATOR_OPTION, values);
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

/// `name = value` as long as the name is one of `names`, with no commas.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        within(final(p)@, old(p)@, g::named_options(old(p)@.toks, old(p)@.pos, names@), Some(final(p)@.pos)),
)]
pub(super) fn named_options(p: &mut P<'_>, names: &[&str]) {
    proof_decl! { let ghost whole = g::named_options(old(p)@.toks, old(p)@.pos, names@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant_except_break
            ready(*p),
            within(p@, old(p)@, whole, g::named_options(p@.toks, p@.pos, names@)),
        ensures
            ready(*p),
            within(p@, old(p)@, whole, Some(p@.pos)),
        decreases p@.left(),
    ))]
    loop {
        proof! { reveal(g::named_options); }
        if !at_named_option(p, names) {
            break;
        }
        option_after_name(p, K::OPERATOR_OPTION, Values::Free);
    }
}

/// Whether `word` is one of `names`.
#[verus_spec(r => ensures r == g::among(names@, word@))]
pub(super) fn listed(names: &[&str], word: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] names@[j])@ != word@,
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        if reserved::same(names[i], word) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether `name = value` starts here with one of `names`, spelt exactly.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::named_option(p@.toks, p@.pos, names@),
)]
pub(super) fn at_named_option(p: &P<'_>, names: &[&str]) -> bool {
    p.name_at(0) && matches!(p.nth(1), K::EQ) && listed(names, p.nth_text(0))
}

#[cfg(verus_keep_ghost)]
verus! {

broadcast use group_follows;
// A list calls its item's opaque rule, of the same recursion: Verus unfolds it
// only where that rule is revealed too.

proof fn lemma_items(t: Seq<Tok>, i: int, of: Item)
    ensures
        g::items(t, i, of) == (match g::item(t, i, of) {
            Some(e) => if g::ahead(t, i, e) && g::on(t, e, K::COMMA) {
                g::items(t, e + 1, of)
            } else {
                Some(e)
            },
            None => None,
        }),
{
    reveal(g::items);
    reveal(g::item);
}

proof fn lemma_items_until(t: Seq<Tok>, i: int, close: K, of: Item)
    ensures
        g::items_until(t, i, close, of) == (match g::item(t, i, of) {
            Some(e) => if g::ahead(t, i, e) && g::on(t, e, K::COMMA) {
                if g::on(t, e + 1, close) {
                    Some(e + 1)
                } else {
                    g::items_until(t, e + 1, close, of)
                }
            } else {
                Some(e)
            },
            None => None,
        }),
{
    reveal(g::items_until);
    reveal(g::item);
}

/// Where the function that reads an item of `of` stands among those that may
/// be entered at one position.
pub(super) open spec fn rank_of(of: Item) -> nat {
    if of is NodeTable {
        40
    } else {
        27
    }
}

} // verus!
