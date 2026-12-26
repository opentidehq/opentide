//! Where a table comes from, and the operators that bring one in: table names
//! and calls, `print`, `range`, `union`, `join`, `datatable`, `externaldata`,
//! `search` and `find`.

use super::{
    paren_tabular, range_starts,
    shared::{
        Item, Values, at_known_hint, at_named_option, gluable, list, list_until, option_after_name,
        options, refuse_unless_pattern, table_call, typed_columns, with_options,
    },
    source,
};
#[cfg(verus_keep_ghost)]
use crate::grammar as g;
use crate::parser::reserved::{self, Place};
use crate::parser::{P, expr, statement};
#[cfg(verus_keep_ghost)]
use crate::parser::{bad, reads, ready, within};
use crate::syntax::SyntaxKind as K;
#[cfg(verus_keep_ghost)]
use opentide_parse::group_follows;
use vstd::prelude::*;

/// The index of the token after the table in another scope that starts here
/// (`database("d").T`, `cluster("c").database("d").f(1)`), if one does.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r matches Some(n) ==> p@.pos + n <= p@.toks.len(),
        p@.cut() || match r {
            Some(n) => g::after_qualified(p@.toks, p@.pos) == Some(p@.pos + n),
            None => g::after_qualified(p@.toks, p@.pos) is None,
        },
)]
pub(in crate::parser) fn after_qualified_table(p: &P<'_>) -> Option<usize> {
    proof! { p.0.lemma_length(); }
    if !at_scope(p, 0) {
        return None;
    }
    let mut n = p.after_group(p.name_width(0));
    if !matches!(p.nth(n), K::DOT) {
        return None;
    }
    // `cluster(...)` names the cluster a `database(...)` is in.
    if is_cluster(p.name_text(0)) {
        if !at_scope(p, n + 1) {
            return None;
        }
        n = p.after_group(n + 1 + p.name_width(n + 1));
        if !matches!(p.nth(n), K::DOT) {
            return None;
        }
    }
    // The dot and the name of the table, three tokens for `.['T']`.
    let mut left: usize = 1 + p.name_width(n + 1);
    proof_decl! { let ghost end = g::within_text(p@.toks, p@.pos + n + left); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            p@.pos + n <= p@.toks.len() <= usize::MAX,
            p@.cut() || g::within_text(p@.toks, p@.pos + n + left) == end,
        ensures
            p@.cut() || p@.pos + n == end,
        decreases left,
    ))]
    loop {
        if left == 0 || matches!(p.nth(n), K::EOF) {
            break;
        }
        n += 1;
        left -= 1;
    }
    Some(if matches!(p.nth(n), K::L_PAREN) {
        p.after_group(n)
    } else {
        n
    })
}

/// Whether a scope is called at the token `n` ahead: `database("d")`.
#[verus_spec(r =>
    requires
        ready(*p),
        p@.pos + n <= p@.toks.len(),
    ensures
        r ==> p@.pos + n + 1 < p@.toks.len(),
        p@.cut() || r == g::scope(p@.toks, p@.pos + n),
)]
fn at_scope(p: &P<'_>, n: usize) -> bool {
    proof! { p.0.lemma_length(); }
    p.call_at(n) && is_scope(p.name_text(n))
}

/// The name that `text` holds, without its brackets and quotes. Trusted: the
/// grammar takes the name as it is.
// `unquote_name` cuts a `&str` with library calls; held by
// `the_trusted_reads_of_a_text_are_as_stated`
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == g::unquoted(text@))]
fn unquoted(text: &str) -> &str {
    crate::schema::unquote_name(text)
}

/// Whether `text`, bracketed or not, is one of the functions that name another
/// scope's table (`g::scope_name`).
#[verus_spec(r => ensures r == g::scope_name(text@))]
pub(in crate::parser) fn is_scope(text: &str) -> bool {
    let name = unquoted(text);
    reserved::same(name, "cluster")
        || reserved::same(name, "database")
        || reserved::same(name, "workspace")
        || reserved::same(name, "app")
        || reserved::same(name, "arg")
        || reserved::same(name, "adx")
}

/// Whether `text`, bracketed or not, is `cluster`.
#[verus_spec(r => ensures r == g::cluster_name(text@))]
pub(in crate::parser) fn is_cluster(text: &str) -> bool {
    reserved::same(unquoted(text), "cluster")
}

/// Whether `text`, bracketed or not, is `database`.
#[verus_spec(r => ensures r == g::database_name(text@))]
fn is_database(text: &str) -> bool {
    reserved::same(unquoted(text), "database")
}

/// A table by name, quoted (`['My Table']`) or not, or "expected a name".
/// `starts` when it starts a query, and is no operand (`union T`, `join T`).
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::table_name(old(p)@.toks, old(p)@.pos, starts)),
)]
pub(super) fn table_name(p: &mut P<'_>, starts: bool) {
    let m = p.start();
    // `.['My Table']` after a scope: the lexer reads a `[` after a dot as an
    // index, so the quoted name comes as its three tokens.
    if p.at(K::QUOTED_IDENT) || p.at(K::L_BRACKET) && p.open_name_at(0) {
        p.bump_any_name();
    } else {
        // Kusto starts a query at these two operators: no table is meant.
        let word = p.nth_text(0);
        if !starts
            || !(reserved::same(word, "project") || reserved::same(word, "__executeAndCache"))
        {
            p.refuse_reserved(Place::Read);
        }
        p.expect_name();
    }
    p.done(m, K::TABLE_REF);
}

/// A call (`f(x)`), or a table in another scope: a scope call, then a
/// dot and the table's name (`database("d").SecurityEvent`,
/// `workspace("w").['T']`, `app("a").requests`), with `cluster("c")`
/// before a `database(...)` (`cluster("c").database("d").T`). A pattern
/// (`database("d").Sec*`) only where a union takes one (`patterns`). Kusto's
/// scope functions are spelled in lower case; a scope call with no dot after
/// it stays a call, and one with a dot but no table after it is an error.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::any_name(old(p)@.toks, old(p)@.pos) && g::on(old(p)@.toks, g::past_name(old(p)@.toks, old(p)@.pos), K::L_PAREN),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::qualified_table(old(p)@.toks, old(p)@.pos, patterns)),
    decreases old(p)@.left(), 8nat,
)]
pub(super) fn call_or_qualified_table(p: &mut P<'_>, patterns: bool) {
    proof! {
        reveal(g::qualified_table);
        p.0.lemma_length();
    }
    if !at_scope(p, 0) {
        let typeof_ = matches!(p.current(), K::TYPEOF_KW);
        table_call(p, typeof_);
        return;
    }
    let cluster = is_cluster(p.name_text(0));
    let call = expr::function_call(p);
    if !p.at(K::DOT) {
        return;
    }
    let m = p.precede(call);
    p.bump();
    // `cluster(...)` names the cluster a `database(...)` is in.
    if cluster {
        proof! { p.0.lemma_length(); }
        if at_scope(p, 0) && is_database(p.name_text(0)) {
            expr::function_call(p);
        } else {
            p.expected("`database(...)` after `cluster(...)`");
        }
        if !p.eat(K::DOT) {
            p.expected("`.` and a table name");
            p.done(m, K::QUALIFIED_TABLE);
            return;
        }
    }
    proof! { p.0.lemma_length(); }
    if p.call_at(0) {
        // `database("d").f(1)`: a function stored there.
        p.refuse_reserved(Place::Called);
        expr::function_call(p);
    } else if !(patterns && table_run(p, Some(K::TABLE_REF))) {
        table_name(p, false);
    }
    p.done(m, K::QUALIFIED_TABLE);
}

/// `search` as an operator.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::SEARCH_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::search_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn search_operator(p: &mut P<'_>) -> K {
    proof! { reveal(g::search_); }
    // `T | search kind=case_sensitive in (U) "x"`: a source's grammar.
    p.bump();
    search_options(p);
    search_body(p, Find::No);
    K::SEARCH_OPERATOR
}

#[verus_verify]
const OPERATOR_BARE: &str = "a `join` or a `lookup` takes `print`, `union`, `range`, `search` and `find` in parentheses only: `join (union A, B) on x`";

/// Whether a source operator starts here: `print`, `union`, `search`, `find`,
/// or a `range` that is no name.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        p@.cut() || r == g::operator_starts(p@.toks, p@.pos),
)]
fn at_operator(p: &P<'_>) -> bool {
    match p.current() {
        K::PRINT_KW | K::UNION_KW | K::SEARCH_KW | K::FIND_KW => true,
        K::RANGE_KW => range_starts(p),
        _ => false,
    }
}

/// `join` and `lookup`: options, the right side, `on`, conditions. A `join`
/// may say `where` and one predicate over both sides in place of its `on`
/// (#5200); Kusto refuses that of a `lookup`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::JOIN_KW) || g::on(old(p)@.toks, old(p)@.pos, K::LOOKUP_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::join_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn join(p: &mut P<'_>) -> K {
    proof! { reveal(g::join_); }
    let join = matches!(p.current(), K::JOIN_KW);
    p.bump();
    options(p, Values::Free);
    let s = p.start();
    if at_operator(p) {
        p.error(OPERATOR_BARE);
    }
    source(p);
    p.done(s, K::TABULAR_SOURCE);
    if join && p.eat(K::WHERE_KW) {
        expr::expr(p);
    } else {
        p.expect(K::ON_KW);
        list(p, Item::Expr);
    }
    if join {
        K::JOIN_OPERATOR
    } else {
        K::LOOKUP_OPERATOR
    }
}

#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::UNION_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::union_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn union_operator(p: &mut P<'_>) {
    proof! { reveal(g::union_); }
    let m = p.start();
    p.bump();
    options(p, Values::Free);
    list(p, Item::UnionLeg);
    p.done(m, K::UNION_OPERATOR);
}

#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::union_leg(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 26nat,
)]
pub(super) fn union_leg(p: &mut P<'_>) {
    proof! {
        reveal(g::union_leg);
        reveal(g::qualified_table);
        p.0.lemma_length();
    }
    if p.at(K::L_PAREN) {
        paren_tabular(p);
    } else if p.call_at(0) {
        call_or_qualified_table(p, true);
    } else if !table_run(p, Some(K::TABLE_REF)) {
        table_name(p, false);
    }
}

/// A table or a table pattern (`Sec*`, `*Events`, `Sec*Events`, `*`): a run
/// of touching words, numbers, timespans and stars that starts with a word or
/// a star, consumed as it is read, as [`column_ref`] reads a column pattern.
/// With a star it is a pattern, as Kusto takes in a union and a search's `in`
/// list; without one it is a single name, closed as `plain`, or left a bare
/// token when `plain` is `None`. Returns false, consuming nothing, at
/// anything else.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        r ==> reads(final(p)@, old(p)@, g::table_run(old(p)@.toks, old(p)@.pos)),
        r ==> final(p)@.cut() || g::name(old(p)@.toks, old(p)@.pos) || g::on(old(p)@.toks, old(p)@.pos, K::STAR),
        !r ==> final(p)@.quiet(old(p)@),
        !r ==> final(p)@.cut() || !(g::name(old(p)@.toks, old(p)@.pos) || g::on(old(p)@.toks, old(p)@.pos, K::STAR)),
)]
fn table_run(p: &mut P<'_>, plain: Option<K>) -> bool {
    if !(p.at(K::STAR) || p.name_at(0)) {
        return false;
    }
    refuse_unless_pattern(p, Place::Read);
    let m = p.start();
    let mut star = false;
    proof_decl! { let ghost whole = g::table_run(old(p)@.toks, old(p)@.pos); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            p@.follows(old(p)@),
            p@.level(old(p)@),
            p@.cut() || g::name(old(p)@.toks, old(p)@.pos) || g::on(old(p)@.toks, old(p)@.pos, K::STAR),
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
    match (star, plain) {
        (true, _) => {
            p.done(m, K::TABLE_PATTERN);
        }
        (false, Some(kind)) => {
            p.done(m, kind);
        }
        (false, None) => p.abandon(m),
    }
    true
}

/// A bracketed name, or a word as one, or "expected a name".
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::name_ref(old(p)@.toks, old(p)@.pos)),
)]
fn quoted_or_expect_name(p: &mut P<'_>) {
    if p.at(K::QUOTED_IDENT) || p.open_name_at(0) {
        p.bump_any_name();
    } else {
        p.expect_name();
    }
}

/// One table of a search's `in` list: a name, a pattern, or a table in
/// another scope (`database("d").T`, `cluster("c").database("d").T*`).
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::search_table(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 26nat,
)]
pub(super) fn search_table(p: &mut P<'_>) {
    proof! {
        reveal(g::search_table);
        reveal(g::qualified_table);
        p.0.lemma_length();
    }
    if at_scope(p, 0) && matches!(p.nth(p.after_group(p.name_width(0))), K::DOT) {
        call_or_qualified_table(p, true);
    } else if !table_run(p, None) {
        quoted_or_expect_name(p);
    }
}

/// `range x from 1 to 10 step 1`
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::RANGE_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::range_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn range_operator(p: &mut P<'_>) {
    proof! { reveal(g::range_); }
    let m = p.start();
    p.bump();
    p.expect_name_at(Place::Listed);
    p.expect(K::FROM_KW);
    expr::expr(p);
    p.expect(K::TO_KW);
    expr::expr(p);
    p.expect(K::STEP_KW);
    expr::expr(p);
    p.done(m, K::RANGE_OPERATOR);
}

/// `print a = 1, 2`
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::PRINT_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::print_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn print_operator(p: &mut P<'_>) {
    proof! { reveal(g::print_); }
    let m = p.start();
    p.bump();
    list(p, Item::AssignmentOrExpr);
    p.done(m, K::PRINT_OPERATOR);
}

/// `datatable (a: string, b: int) [ "x", 1 ]`
#[verus_spec(
    requires
        ready(*old(p)),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::DATATABLE_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::datatable_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), if old(p)@.live() {
        3nat
    } else {
        41nat
    },
)]
pub(super) fn datatable(p: &mut P<'_>) {
    proof! { reveal(g::datatable_); }
    let m = p.start();
    p.bump();
    typed_columns(p);
    p.expect(K::L_BRACKET);
    if !p.at(K::R_BRACKET) {
        list_until(p, K::R_BRACKET, Item::DatatableValue);
    }
    p.expect(K::R_BRACKET);
    p.done(m, K::DATATABLE_EXPRESSION);
}

/// `externaldata (c: string) [@"https://..."] with (format = "csv")`
#[verus_spec(
    requires
        ready(*old(p)),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::EXTERNALDATA_KW) || g::on(old(p)@.toks, old(p)@.pos, K::EXTERNAL_DATA_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::externaldata_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), if old(p)@.live() {
        3nat
    } else {
        41nat
    },
)]
pub(super) fn externaldata(p: &mut P<'_>) {
    proof! { reveal(g::externaldata_); }
    let m = p.start();
    p.bump();
    options(p, Values::Free);
    typed_columns(p);
    p.expect(K::L_BRACKET);
    list_until(p, K::R_BRACKET, Item::Expr);
    p.expect(K::R_BRACKET);
    let any: [&str; 0] = [];
    proof! { assert(any@ =~= Seq::<&str>::empty()); }
    with_options(p, &any);
    p.done(m, K::EXTERNALDATA_EXPRESSION);
}

/// `search "x"`, `search in (A, B) x`, `find in (T) where x`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::SEARCH_KW) || g::on(old(p)@.toks, old(p)@.pos, K::FIND_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, if g::on(old(p)@.toks, old(p)@.pos, K::FIND_KW) {
            g::find_(old(p)@.toks, old(p)@.pos)
        } else {
            g::search_(old(p)@.toks, old(p)@.pos)
        }),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn search_source(p: &mut P<'_>) {
    proof! { reveal(g::search_); }
    let m = p.start();
    if p.at(K::FIND_KW) {
        find_rest(p);
    } else {
        p.bump();
        search_options(p);
        search_body(p, Find::No);
    }
    p.done(m, K::SEARCH_SOURCE);
}

/// `find in (T) where x project a`, at the start of a query or after a pipe.
/// The `where` may be left out only when neither an option nor an `in`
/// list comes before it (`find "x"`), as Kusto reads it, but for a
/// `datascope` alone (#5514).
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::FIND_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::find_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 27nat,
)]
pub(super) fn find_rest(p: &mut P<'_>) {
    proof! { reveal(g::find_); }
    p.bump();
    let options = find_options(p);
    search_body(
        p,
        if options {
            Find::Where
        } else {
            Find::MaybeWhere
        },
    );
    if p.at(K::PROJECT_KW) {
        find_project(p);
    }
}

/// The options `find` takes, as Kusto reads them: `datascope` (`all` or
/// `hotcache`) first if at all, then `kind`, `withsource` (or
/// `with_source`), `isfuzzy`, `bagexpansion`, `decodeblocks` and the hints
/// Kusto knows. Any other name is no option (`find foo=1 where x`), nor is
/// a `datascope` after another option. Whether there was one.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        bad(final(p)@) || r == (old(p)@.pos < final(p)@.pos),
        within(final(p)@, old(p)@, match g::find_datascope(old(p)@.toks, old(p)@.pos) {
            Some(d) => g::find_options(old(p)@.toks, d),
            None => None,
        }, Some(final(p)@.pos)),
)]
fn find_options(p: &mut P<'_>) -> bool {
    let names = [
        "kind",
        "withsource",
        "with_source",
        "isfuzzy",
        "bagexpansion",
        "decodeblocks",
    ];
    proof! {
        assert(names@ =~= seq!["kind", "withsource", "with_source", "isfuzzy", "bagexpansion", "decodeblocks"]);
    }
    let mut any = false;
    let scope = ["datascope"];
    proof! { assert(scope@ =~= seq!["datascope"]); }
    if at_named_option(p, &scope) {
        let value_ok = p.name_at(2) && {
            let value = p.nth_text(2);
            reserved::same(value, "all") || reserved::same(value, "hotcache")
        };
        option_after_name(p, K::OPERATOR_OPTION, Values::Checked);
        if !value_ok {
            p.expected("`all` or `hotcache`");
        }
        any = true;
    }
    proof_decl! {
        let ghost begun = p@;
        let ghost whole = match g::find_datascope(old(p)@.toks, old(p)@.pos) {
            Some(d) => g::find_options(old(p)@.toks, d),
            None => None,
        };
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            names@ =~= seq!["kind", "withsource", "with_source", "isfuzzy", "bagexpansion", "decodeblocks"],
            p@.follows(old(p)@),
            p@.level(old(p)@),
            bad(p@) || any == (old(p)@.pos < p@.pos),
        invariant_except_break
            ready(*p),
            within(p@, old(p)@, whole, g::find_options(p@.toks, p@.pos)),
        ensures
            ready(*p),
            within(p@, old(p)@, whole, Some(p@.pos)),
        decreases p@.left(),
    ))]
    loop {
        proof! { reveal(g::find_options); }
        if !(at_named_option(p, &names) || p.at(K::HINT_NAME) && at_known_hint(p)) {
            break;
        }
        option_after_name(p, K::OPERATOR_OPTION, Values::Free);
        any = true;
    }
    any
}

/// What a search's body takes before its predicate.
#[verus_verify]
#[derive(Clone, Copy)]
enum Find {
    /// `search`: no `where`.
    No,
    /// `find` with no option: a `where`, or none.
    MaybeWhere,
    /// `find` after an option or an `in` list: the `where` is required.
    Where,
}

/// The options `search` takes, as Kusto reads them: `kind` with one
/// of its three values, `withsource` (or `with_source`), `bagexpansion` and
/// `isfuzzy`. Any other name is not an option (`search foo=1 "x"`).
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        within(final(p)@, old(p)@, g::search_options(old(p)@.toks, old(p)@.pos), Some(final(p)@.pos)),
)]
fn search_options(p: &mut P<'_>) {
    let names = [
        "kind",
        "withsource",
        "with_source",
        "bagexpansion",
        "isfuzzy",
    ];
    proof! {
        assert(names@ =~= seq!["kind", "withsource", "with_source", "bagexpansion", "isfuzzy"]);
    }
    proof_decl! { let ghost whole = g::search_options(old(p)@.toks, old(p)@.pos); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            names@ =~= seq!["kind", "withsource", "with_source", "bagexpansion", "isfuzzy"],
        invariant_except_break
            ready(*p),
            within(p@, old(p)@, whole, g::search_options(p@.toks, p@.pos)),
        ensures
            ready(*p),
            within(p@, old(p)@, whole, Some(p@.pos)),
        decreases p@.left(),
    ))]
    loop {
        proof! { reveal(g::search_options); }
        if !at_named_option(p, &names) {
            break;
        }
        let kind = reserved::same(p.nth_text(0), "kind");
        let value_ok = p.name_at(2) && {
            let value = p.nth_text(2);
            reserved::same(value, "default")
                || reserved::same(value, "case_insensitive")
                || reserved::same(value, "case_sensitive")
        };
        option_after_name(p, K::OPERATOR_OPTION, Values::Free);
        if kind && !value_ok {
            p.expected("`default`, `case_insensitive` or `case_sensitive`");
        }
    }
}

/// What follows a search's options: its tables, then its predicate, after a
/// `where` only in a `find`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, match find {
            Find::No => g::search_rest(old(p)@.toks, old(p)@.pos),
            Find::MaybeWhere => g::find_body(old(p)@.toks, old(p)@.pos, false),
            Find::Where => g::find_body(old(p)@.toks, old(p)@.pos, true),
        }),
    decreases old(p)@.left(), 24nat,
)]
fn search_body(p: &mut P<'_>, find: Find) {
    proof! { p.0.lemma_length(); }
    // `in` after `search` starts the table list.
    let mut tables = false;
    if p.at(K::IN_KW) {
        p.bump();
        if p.expect(K::L_PAREN) {
            list(p, Item::SearchTable);
            p.expect(K::R_PAREN);
        }
        tables = true;
    }
    proof! { p.0.lemma_length(); }
    match find {
        Find::No => {}
        Find::MaybeWhere if !tables => {
            p.eat(K::WHERE_KW);
        }
        Find::MaybeWhere | Find::Where => {
            p.expect(K::WHERE_KW);
        }
    }
    let find = !matches!(find, Find::No);
    // `search * and a == 1`: the star is every row, and stands first or not
    // at all, so it is no part of the predicate.
    if !find && p.at(K::STAR) && matches!(p.nth(1), K::AND_KW) {
        p.bump();
        p.bump();
        expr::expr(p);
        return;
    }
    // `search *`: every row, the star standing alone where the predicate is.
    // Elsewhere a bare `*` is no expression (`T | where *` is an error).
    if !find && p.at(K::STAR) && statement::value_ends(p, 1) {
        let m = p.start();
        p.bump();
        p.done(m, K::STAR_EXPR);
        return;
    }
    expr::expr(p);
}

/// `project a, ['b c']:long` or `project-smart` after a `find`: the columns
/// are names with an optional scalar type, no expressions. `project-smart`
/// is three tokens here, which must touch, as Kusto reads them.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::PROJECT_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::find_project(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 24nat,
)]
fn find_project(p: &mut P<'_>) {
    proof! { p.0.lemma_length(); }
    let m = p.start();
    let smart = matches!(p.nth(1), K::MINUS)
        && matches!(p.nth(2), K::IDENT)
        && reserved::same(p.nth_text(2), "smart")
        && p.touches(0)
        && p.touches(1);
    p.bump();
    if smart {
        p.bump();
        p.bump();
    } else {
        list(p, Item::FindColumn);
    }
    p.done(m, K::FIND_PROJECT);
}

/// `name` or `name: type`, the type a scalar one. A word Kusto keeps
/// (`project long`, `project where`, `project kind`) is no column unless
/// bracketed.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::find_column(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 26nat,
)]
pub(super) fn find_column(p: &mut P<'_>) {
    proof! { reveal(g::find_column); }
    let m = p.start();
    if p.name_at(0)
        && (matches!(p.current(), K::BOOLEAN) || reserved::in_find_project(p.nth_text(0)))
    {
        p.keyword_error();
    }
    quoted_or_expect_name(p);
    if p.eat(K::COLON) {
        let t = p.start();
        if matches!(p.current(), K::DYNAMIC_KW) {
            p.bump();
        } else {
            statement::scalar_type_name(p, true);
        }
        p.done(t, K::TYPE);
    }
    p.done(m, K::FIND_COLUMN);
}

verus! {

broadcast use group_follows;

} // verus!
