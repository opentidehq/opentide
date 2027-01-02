//! `parse kind=regex`: the plans of `parsed_by_pattern` make the rows that
//! `parsed::parses_regex` allows, at the rows that are sure ([`regex_sure`]).
//!
//! A sure row is one whose text is covered and stops only as a row does; for whose text
//! the expression is read; and where each typed
//! column of a match comes to one value, on the row and on the marked row, for the module
//! writes that conversion twice.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::values::{by_box, by_row};
use opentide_semantics::env::{
    Fate, Scope, Stop, Table as Tuples, Tuple, as_map, each, each_row, taken, taken_if,
};
use opentide_semantics::function::{group_text, numbered_group};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means_as;
use opentide_semantics::perl_alike::lemma_first_is_part;
use opentide_semantics::test::{compare, conversion, lemma_compared_plain, on_texts, test};
use opentide_semantics::text::{Asks, Match, regex_matches};
use opentide_semantics::truth::{Truth, all};
use opentide_semantics::unicode::unicode_space;
use opentide_semantics::value::{Record, Text, Value, in_order, one, over, with};
use opentide_semantics::words::{Case, Dialect, Elements, Span};
use vstd::prelude::*;

use super::{
    Steps, all_apart, are_steps, check_a_column_is_covered, covers_text, flat, has_mark, hidden,
    is_alone, is_made_in_steps, is_parsed, lemma_all_flat, lemma_all_good, lemma_as_it_is,
    lemma_column_read, lemma_drops_mark, lemma_first_names, lemma_flat_alike, lemma_flat_more,
    lemma_mark_tells, lemma_marked_fits, lemma_no_drop, lemma_piece_columns, lemma_same_stops,
    lemma_sifted_flat, lemma_tells_text, lemma_unmarked, marked, reads_argument, reads_text,
    tells_text, text_at, unmarked,
};
use crate::cql::flow::maps::lemma_replaces;
use crate::esql::value::doubled;
use crate::form::{Op, Predicate, Term, Value as _};
use crate::kql::Kql;
use crate::kql::extended::{bared, lemma_bare_each, lemma_set_fits};
use crate::kql::frame::{had_room, is_converted, known, walks_term};
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::found as meaning_found;
use crate::kql::meaning::tables::on_row;
use crate::kql::meaning::tables::parsed::{
    parses_regex, piece_columns, regex_all_read, regex_at, regex_case, regex_count, regex_covered,
    regex_missed, regex_nothing, regex_of, regex_of_value, regex_row, regex_rows, regex_takes,
    regex_value, text_groups, trimmed_back, trimmed_front,
};
use crate::kql::meaning::tables::rows::{picks, then};
use crate::kql::meaning::texts::text_of as meant;
use crate::kql::meaning::values::{asks, converted as value_converted, read_constant, type_name};
use crate::kql::meaning::{Asked, Tabled, type_of, value};
use crate::kql::parse::names_texts;
use crate::kql::patterned::{
    column_types, fate, lemma_last_piece, lemma_types_named, named, truth,
};
use crate::kql::renamed::lemma_all_there;
use crate::kql::scalar::Row;
use crate::kql::sourced::lemma_map_read;
use crate::kql::staged::{
    all_fit, at_work, bare, bare_rows, carries, fits_row, gives, gives_so, reads_table, runs, sees,
    stands, stood,
};
use crate::kql::sure::{lemma_name_there, lemma_picked_over, picked_row};
use crate::kql::tabular::parse_regex::{
    all_hold, gives_column, has_value, read_of, tells_test, trimmed_may, typed_before,
};
use crate::kql::texts::first_group;
use crate::kql::texts::reads::{lemma_single, lemma_text_worth, texts};
#[cfg(verus_keep_ghost)]
use crate::kql::tree::Says;
use crate::kql::tree::{Expr, Parse, Piece};
use crate::kql::types::{Table, Type};
use crate::made::{
    Reads as _, case_says, compares, each as each_values, op_says, says, says_plan, says_term,
};
use crate::profile::RowsSay;
use crate::told::alike;
use crate::told::applied::lemma_column_there;
use crate::told::exact::{
    May, all_of, comes_to, drawn as drawn_truths, heard, in_order as in_truths, joined_all,
    lemma_all_comes, lemma_filter_comes_on, lemma_wider, may_be,
};
use crate::told::outcomes::drafts::{
    lemma_bool_worth_any, lemma_usual_test_may_be, lemma_wider_may_be, lemma_wider_worth_any,
    usual_test,
};
use crate::told::outcomes::in_order as in_turn;
use crate::told::outcomes::{
    self, Comes, comes, compared, drawn, found as found_may, just, presence, told_value, tried,
    worth_any,
};
use crate::told::rows::{lemma_map_each, mapped as mapped_row, set_fates, set_on};
use crate::told::there;

verus! {

// ------------------------------------------------------------------ what is covered
/// What the meaning finds in a text.
pub(in crate::kql) open spec fn found_in(p: Parse, s: Text) -> Option<Seq<Match>> {
    regex_matches(
        Dialect::Kusto,
        regex_of(p.parts@, p.flags@),
        Seq::empty(),
        regex_case(p.flags@),
        Asks::First,
        s,
    )
}

/// Whether the test, which asks whether there is a part that matches, and the meaning,
/// which asks for the first match, find one in a text or not together.
pub(in crate::kql) open spec fn reads_alike(pattern: Text, case: Case, s: Text) -> bool {
    &&& regex_matches(Dialect::Kusto, pattern, Seq::empty(), case, Asks::First, s) matches Some(a)
    &&& regex_matches(Dialect::Kusto, pattern, Seq::empty(), case, Asks::Part, s) matches Some(b)
    &&& (a.len() > 0 <==> b.len() > 0)
}

/// They do, for every pattern that is read.
pub(in crate::kql) proof fn lemma_reads_alike(p: Parse, s: Text)
    requires
        found_in(p, s) is Some,
    ensures
        reads_alike(regex_of(p.parts@, p.flags@), regex_case(p.flags@), s),
{
    reveal(regex_matches);
    lemma_first_is_part(regex_of(p.parts@, p.flags@), regex_case(p.flags@), s);
}

/// Whether a test says of a text whether the meaning finds a match in it.
pub(in crate::kql) open spec fn test_says(
    pattern: Text,
    case: Case,
    text: Term,
    r: Predicate,
) -> bool {
    &&& forall|w: World, at: Scope, s: Text| #[trigger]
        worth_any(w, text, at, fate(Ok(Value::Str(s)))) && #[trigger] reads_alike(pattern, case, s)
            ==> may_be(
            w,
            r,
            at,
            truth(
                Ok(
                    if regex_matches(
                        Dialect::Kusto,
                        pattern,
                        Seq::empty(),
                        case,
                        Asks::First,
                        s,
                    )->0.len() > 0 {
                        Truth::True
                    } else {
                        Truth::False
                    },
                ),
            ),
        )
    // A text that stops is tested with its stop.
    &&& forall|w: World, at: Scope, stop: Stop| #[trigger]
        worth_any(w, text, at, fate(Err(stop))) ==> may_be(w, r, at, truth(Err(stop)))
}

/// Whether some outcomes are this value and no other.
pub(in crate::kql) open spec fn only_value(may: spec_fn(Fate<Value>) -> bool, v: Value) -> bool {
    &&& may(Ok(v))
    &&& forall|g: Fate<Value>| #[trigger]
        may(g) ==> g == Ok::<Value, opentide_semantics::env::Stop>(v)
}

/// Whether the column of the piece at `i` comes to one value of a match, asked on the row
/// and on the marked row, which is there or null.
pub(in crate::kql) open spec fn converts_once(
    q: Asked,
    t: Tabled,
    row: Record,
    parts: Seq<Piece>,
    found: Match,
    i: int,
) -> bool {
    exists|v: Value|
        {
            &&& #[trigger] only_value(regex_value(on_row(q, t, row), parts, found, i), v)
            &&& only_value(regex_value(on_row(q, t, marked(row, true)), parts, found, i), v)
            &&& v is Missing || there(v)
        }
}

/// Whether the column of the piece at `i` reads the text of a group that took nothing with
/// no stop.
pub(in crate::kql) open spec fn never_stops(
    q: Asked,
    t: Tabled,
    row: Record,
    parts: Seq<Piece>,
    i: int,
) -> bool {
    parts[i] matches Piece::Column(_, ty, _) && forall|g: Fate<Value>| #[trigger]
        value_converted(on_row(q, t, row), just(Value::Str(Seq::empty())), Type::Str, ty)(g)
            ==> g is Ok
}

/// Whether the column of the piece at `i` stops with the stop of its text.
pub(in crate::kql) open spec fn passes_stop(
    q: Asked,
    t: Tabled,
    row: Record,
    parts: Seq<Piece>,
    i: int,
    stop: Stop,
) -> bool {
    parts[i] matches Piece::Column(_, ty, _) && forall|g: Fate<Value>| #[trigger]
        value_converted(on_row(q, t, row), fate(Err(stop)), Type::Str, ty)(g) ==> g == Err::<
            Value,
            Stop,
        >(stop)
}

/// A row of which the stage is covered.
pub(in crate::kql) open spec fn regex_sure(
    q: Asked,
    t: Tabled,
    row: Record,
    e: Expr,
    p: Parse,
) -> bool {
    &&& covers_text(
        q,
        t,
        row,
        e,
    )
    // A row whose text stops goes, so the test stops as it does and not otherwise.
    &&& text_at(q, t, row, e) matches Err(stop) ==> stop is Row && forall|i: int|
        0 <= i < p.parts@.len() && (#[trigger] p.parts@[i] matches Piece::Column(_, ty, _) && ty
            != Type::Str) ==> passes_stop(q, t, row, p.parts@, i, stop)
    &&& text_at(q, t, row, e) matches Ok(v) ==> {
        &&& found_in(
            p,
            meant(v),
        ) is Some
        // A column of another type is converted in the test also where nothing matches.
        &&& found_in(p, meant(v))->0.len() == 0 ==> forall|i: int|
            0 <= i < p.parts@.len() && (#[trigger] p.parts@[i] matches Piece::Column(_, ty, _) && ty
                != Type::Str) ==> never_stops(q, t, row, p.parts@, i)
        &&& found_in(p, meant(v))->0.len() > 0 ==> forall|i: int|
            0 <= i < p.parts@.len() && (#[trigger] p.parts@[i] matches Piece::Column(_, ty, _) && ty
                != Type::Str) ==> converts_once(q, t, row, p.parts@, found_in(p, meant(v))->0[0], i)
    }
}

/// Whether the proof covers a `parse kind=regex` over the rows of a table.
pub(in crate::kql) open spec fn covers_regex(q: Asked, t: Tabled, p: Parse) -> bool {
    &&& p.regex
    &&& regex_covered(
        p.parts@,
        p.flags@,
    )
    // As of every `parse`: no column has a name that a module writes otherwise.
    &&& all_apart(named(p.parts@))
    &&& p.of matches Some(e) && {
        &&& exists|row: Record| fits_row(q, t, row) && #[trigger] regex_sure(q, t, row, e, p)
        &&& forall|rows: Seq<Record>, i: int|
            (t.may)(Ok(rows)) && all_fit(q, t, rows) && 0 <= i < rows.len() ==> regex_sure(
                q,
                t,
                #[trigger] rows[i],
                e,
                p,
            )
    }
}

/// What the stage makes of a table.
pub(in crate::kql) open spec fn regex_made(q: Asked, t: Tabled, p: Parse, e: Expr) -> Tabled {
    Tabled {
        columns: piece_columns(t.columns, p.parts@, p.parts@.len()),
        may: then(t.may, regex_rows(q, t, p, e)),
        ..t
    }
}

/// Whether the terms are those of the stage: the test and the columns, each with the number
/// of its group.
pub(in crate::kql) open spec fn regex_terms(
    rows: RowsSay,
    p: Parse,
    text: Term,
    fits: Predicate,
    set: Seq<(String, Term)>,
    columns: Seq<(String, Type)>,
) -> bool {
    let pattern = regex_of(p.parts@, p.flags@);
    let case = regex_case(p.flags@);
    &&& names_texts(columns, p.parts@)
    &&& set.len() == columns.len()
    &&& exists|numbers: Seq<i64>, whole: Seq<Predicate>|
        {
            &&& #[trigger] tells_test(rows, pattern, case, columns, numbers, text, fits, whole)
            &&& numbers.len() == columns.len()
            &&& forall|i: int|
                0 <= i < p.parts@.len() && #[trigger] p.parts@[i] is Column ==> numbers[named(
                    p.parts@.take(i),
                ).len() as int] == regex_count(p.parts@, i as nat) + 1
            &&& forall|c: int|
                0 <= c < columns.len() ==> {
                    &&& (#[trigger] set[c]).0@ == columns[c].0@
                    &&& numbers[c] >= 0 ==> gives_column(
                        rows,
                        pattern,
                        case,
                        numbers[c] as nat,
                        columns[c].1,
                        text,
                        set[c].1,
                    )
                }
        }
}

/// What the walk of a written `parse kind=regex` promises: the table that it makes carries
/// what the stage makes, where that is covered.
pub(in crate::kql) open spec fn walks_regex(
    before: Kql,
    from: Table,
    after: Kql,
    to: Table,
    p: Parse,
) -> bool {
    forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(before, from, q, t), sees(q, w)]
        at_work(before, from, q, t) && sees(q, w) && covers_regex(q, t, p) ==> carries(
            before,
            from,
            after,
            to,
            q,
            t,
            regex_made(q, t, p, p.of->0),
        )
}

// ------------------------------------------------------------------ what a row comes to
/// The match of a sure row's text.
spec fn matches_at(q: Asked, t: Tabled, row: Record, e: Expr, p: Parse) -> Seq<Match> {
    found_in(p, meant(text_at(q, t, row, e)->Ok_0))->0
}

/// What the columns take of a match, by piece.
spec fn got_at(q: Asked, t: Tabled, row: Record, e: Expr, p: Parse) -> Seq<Value> {
    let found = matches_at(q, t, row, e, p)[0];
    Seq::new(
        p.parts@.len(),
        |i: int|
            if p.parts@[i] is Column {
                choose|v: Value| only_value(regex_value(on_row(q, t, row), p.parts@, found, i), v)
            } else {
                Value::Missing
            },
    )
}

/// Whether a row has a match, every value of which is there.
spec fn fit_at(q: Asked, t: Tabled, row: Record, e: Expr, p: Parse) -> bool {
    &&& matches_at(q, t, row, e, p).len() > 0
    &&& regex_all_read(p.parts@, got_at(q, t, row, e, p))
}

/// The values that a row's columns are set to.
spec fn vals_at(q: Asked, t: Tabled, row: Record, e: Expr, p: Parse) -> Seq<Value> {
    if fit_at(q, t, row, e, p) {
        got_at(q, t, row, e, p)
    } else {
        regex_nothing(p.parts@)
    }
}

/// The row with them.
spec fn out_at(q: Asked, t: Tabled, row: Record, e: Expr, p: Parse) -> Record {
    regex_row(t, p.parts@, row, vals_at(q, t, row, e, p), p.parts@.len())
}

/// What the stage makes of a sure row.
spec fn row_out(q: Asked, t: Tabled, row: Record, e: Expr, p: Parse) -> Fate<Seq<Record>> {
    match text_at(q, t, row, e) {
        Err(stop) => Err(stop),
        Ok(_) => Ok(
            if p.only && !fit_at(q, t, row, e, p) {
                Seq::empty()
            } else {
                seq![out_at(q, t, row, e, p)]
            },
        ),
    }
}

/// The value of a typed column of a match is the one that both rows come to.
proof fn lemma_got(q: Asked, t: Tabled, row: Record, e: Expr, p: Parse, i: int)
    requires
        regex_sure(q, t, row, e, p),
        text_at(q, t, row, e) is Ok,
        matches_at(q, t, row, e, p).len() > 0,
        0 <= i < p.parts@.len(),
        p.parts@[i] matches Piece::Column(_, ty, _) && ty != Type::Str,
    ensures
        ({
            let found = matches_at(q, t, row, e, p)[0];
            let v = got_at(q, t, row, e, p)[i];
            &&& only_value(regex_value(on_row(q, t, row), p.parts@, found, i), v)
            &&& only_value(regex_value(on_row(q, t, marked(row, true)), p.parts@, found, i), v)
            &&& v is Missing || there(v)
        }),
{
    let found = matches_at(q, t, row, e, p)[0];
    assert(converts_once(q, t, row, p.parts@, found, i));
    let one = regex_value(on_row(q, t, row), p.parts@, found, i);
    let v = choose|v: Value|
        {
            &&& #[trigger] only_value(one, v)
            &&& only_value(regex_value(on_row(q, t, marked(row, true)), p.parts@, found, i), v)
            &&& v is Missing || there(v)
        };
    let picked = got_at(q, t, row, e, p)[i];
    assert(only_value(one, picked));
    assert(one(Ok(v)));
}

/// A `string` column takes the text of its group.
proof fn lemma_got_text(q: Asked, t: Tabled, row: Record, e: Expr, p: Parse, i: int)
    requires
        0 <= i < p.parts@.len(),
        p.parts@[i] matches Piece::Column(_, ty, _) && ty == Type::Str,
    ensures
        got_at(q, t, row, e, p)[i] == Value::Str(
            group_text(
                numbered_group(matches_at(q, t, row, e, p)[0], regex_count(p.parts@, i as nat) + 1),
            ),
        ),
{
    let found = matches_at(q, t, row, e, p)[0];
    let took = Value::Str(group_text(numbered_group(found, regex_count(p.parts@, i as nat) + 1)));
    let one = regex_value(on_row(q, t, row), p.parts@, found, i);
    assert(only_value(one, took));
    let picked = got_at(q, t, row, e, p)[i];
    assert(only_value(one, picked));
    assert(one(Ok(took)));
}

/// Whether a truth is settled as false.
spec fn is_no(may: May) -> bool {
    forall|a: Fate<Truth>| #[trigger] may(a) ==> a == Ok::<Truth, Stop>(Truth::False)
}

/// What `all` of some truths that are settled comes to.
proof fn lemma_all_settled(
    w: World,
    r: Predicate,
    whole: Seq<Predicate>,
    at: Scope,
    of: Seq<May>,
    yes: bool,
)
    requires
        all_hold(r, whole),
        whole.len() == of.len(),
        whole.len() > 0,
        forall|k: int| 0 <= k < whole.len() ==> may_be(w, #[trigger] whole[k], at, of[k]),
        forall|k: int, a: Fate<Truth>| 0 <= k < of.len() && #[trigger] of[k](a) ==> a is Ok,
        yes ==> forall|k: int, a: Fate<Truth>|
            0 <= k < of.len() && #[trigger] of[k](a) ==> a == Ok::<Truth, Stop>(Truth::True),
        !yes ==> exists|k: int| 0 <= k < of.len() && #[trigger] is_no(of[k]),
    ensures
        may_be(
            w,
            r,
            at,
            truth(
                Ok(
                    if yes {
                        Truth::True
                    } else {
                        Truth::False
                    },
                ),
            ),
        ),
{
    let out = truth(
        Ok(
            if yes {
                Truth::True
            } else {
                Truth::False
            },
        ),
    );
    if whole.len() == 1 {
        assert(may_be(w, whole[0], at, of[0]));
        assert forall|p: means_as::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
            w,
            p,
            at,
            out,
        ) by {
            lemma_wider(w, p, at, of[0], out);
        }
    } else {
        assert forall|p: means_as::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
            w,
            p,
            at,
            out,
        ) by {
            let ps = p->All_0;
            assert forall|j: int| 0 <= j < ps.len() implies comes_to(
                w,
                #[trigger] ps[j],
                at,
                of[j],
            ) by {
                assert(may_be(w, whole[j], at, of[j]));
                assert(says(whole[j].formal(), ps[j]));
            }
            lemma_all_comes(w, ps, at, of);
            assert forall|a: Fate<Truth>| #[trigger] all_of(of)(a) implies out(a) by {
                let fates = choose|fates: Seq<Fate<Truth>>| #[trigger]
                    drawn_truths(of, fates) && a == joined_all(fates);
                let said = Seq::new(fates.len(), |k: int| fates[k]->Ok_0);
                assert forall|k: int| 0 <= k < fates.len() implies #[trigger] fates[k] == Ok::<
                    Truth,
                    Stop,
                >(said[k]) by {
                    assert(of[k](fates[k]));
                }
                lemma_in_truths(fates, said);
                if yes {
                    assert forall|k: int| 0 <= k < said.len() implies #[trigger] said[k]
                        == Truth::True by {
                        assert(of[k](fates[k]));
                    }
                    assert(!said.contains(Truth::False));
                    assert(!said.contains(Truth::Unknown));
                } else {
                    let k = choose|k: int| 0 <= k < of.len() && #[trigger] is_no(of[k]);
                    assert(of[k](fates[k]));
                    assert(said[k] == Truth::False);
                    assert(said.contains(Truth::False));
                }
            }
            lemma_wider(w, p, at, all_of(of), out);
        }
    }
}

proof fn lemma_in_truths(fates: Seq<Fate<Truth>>, said: Seq<Truth>)
    requires
        fates.len() == said.len(),
        forall|k: int| 0 <= k < fates.len() ==> #[trigger] fates[k] == Ok::<Truth, Stop>(said[k]),
    ensures
        in_truths(fates) == Ok::<Seq<Truth>, Stop>(said),
    decreases fates.len(),
{
    assert(in_truths(fates) =~= Ok::<Seq<Truth>, Stop>(said)) by {
        lemma_each_of(fates.len(), |k: int| fates[k], said);
    }
}

proof fn lemma_each_of(n: nat, f: spec_fn(int) -> Fate<Truth>, said: Seq<Truth>)
    requires
        n == said.len(),
        forall|k: int| 0 <= k < n ==> #[trigger] f(k) == Ok::<Truth, Stop>(said[k]),
    ensures
        each(n, f) == Ok::<Seq<Truth>, Stop>(said),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_each_of(m, f, said.drop_last());
        assert(f(m as int) == Ok::<Truth, Stop>(said[m as int]));
        assert(said.drop_last().push(said.last()) =~= said);
    } else {
        assert(said =~= Seq::empty());
    }
}

// ------------------------------------------------------------------ the test
/// The same of a term that is written the same.
pub(in crate::kql) proof fn lemma_test_says_again(
    pattern: Text,
    case: Case,
    x: Term,
    text: Term,
    r: Predicate,
)
    requires
        x.formal() == text.formal(),
        test_says(pattern, case, x, r),
    ensures
        test_says(pattern, case, text, r),
{
    assert forall|w: World, at: Scope, may: Comes| #[trigger]
        worth_any(w, text, at, may) implies worth_any(w, x, at, may) by {}
}

/// The test that `matches` makes says whether the meaning finds a match, of either letter
/// case.
pub(in crate::kql) proof fn lemma_test_regex(
    r: Predicate,
    x: Term,
    op: Op,
    values: Seq<Term>,
    pattern: Text,
    case: Case,
)
    requires
        op matches Op::Regex(c, dialect, flags, span) && c.formal() == case.formal()
            && dialect is Kusto && flags@.len() == 0 && span is Part,
        compares(r.formal(), x.formal(), op, each_values(values), Truth::False.formal()),
        values.len() == 1,
        forall|y: means_as::Term| #[trigger]
            says_term(values[0].formal(), y) ==> y == means_as::Term::Const(Value::Str(pattern)),
    ensures
        test_says(pattern, case, x, r),
{
    assert forall|w: World, at: Scope, stop: Stop| #[trigger]
        worth_any(w, x, at, fate(Err(stop))) implies may_be(w, r, at, truth(Err(stop))) by {
        let is = fate(Err(stop));
        let out = truth(Err(stop));
        let b = seq![just(Value::Str(pattern))];
        let flags = match op {
            Op::Regex(_, _, flags, _) => flags@,
            _ => arbitrary(),
        };
        assert(flags =~= Seq::empty());
        let how = means_as::Op::Regex(
            means_as::Choice::Set(Dialect::Kusto),
            Seq::empty(),
            means_as::Choice::Set(Span::Part),
        );
        Dialect::Kusto.lemma_reads();
        Span::Part.lemma_reads();
        case.lemma_reads();
        assert(op_says(op, how) && case_says(op, means_as::Choice::Set(case)));
        lemma_text_worth(w, values[0], at, pattern);
        let p = usual_test(how, case, Truth::False);
        lemma_usual_test_may_be(w, r, x, op, values, Truth::False, how, case, at, is, b);
        let may = tried(w.env, w.module.tokenizers, p, is, b);
        assert forall|t: Fate<Truth>| #[trigger] may(t) implies out(t) by {
            let (g, fates) = choose|g: Fate<Value>, fates: Seq<Fate<Value>>|
                #![trigger is(g), drawn(b, fates)]
                is(g) && drawn(b, fates) && t == compared(
                    w.env,
                    w.module.tokenizers,
                    p,
                    g,
                    in_turn(fates),
                );
            assert(b[0](fates[0]));
            lemma_single(fates);
            assert(g == Err::<Value, Stop>(stop));
            assert(in_turn(fates) == Ok::<Seq<Value>, Stop>(seq![Value::Str(pattern)]));

        }
        lemma_wider_may_be(w, r, at, may, out);
    }
    assert forall|w: World, at: Scope, s: Text| #[trigger]
        worth_any(w, x, at, fate(Ok(Value::Str(s)))) && #[trigger] reads_alike(
            pattern,
            case,
            s,
        ) implies may_be(
        w,
        r,
        at,
        truth(
            Ok(
                if regex_matches(
                    Dialect::Kusto,
                    pattern,
                    Seq::empty(),
                    case,
                    Asks::First,
                    s,
                )->0.len() > 0 {
                    Truth::True
                } else {
                    Truth::False
                },
            ),
        ),
    ) by {
        let is = fate(Ok(Value::Str(s)));
        let first = regex_matches(Dialect::Kusto, pattern, Seq::empty(), case, Asks::First, s);
        let out = truth(
            Ok(
                if first->0.len() > 0 {
                    Truth::True
                } else {
                    Truth::False
                },
            ),
        );
        let literal = Value::Str(pattern);
        let b = seq![just(literal)];
        let flags = match op {
            Op::Regex(_, _, flags, _) => flags@,
            _ => arbitrary(),
        };
        assert(flags =~= Seq::empty());
        let how = means_as::Op::Regex(
            means_as::Choice::Set(Dialect::Kusto),
            Seq::empty(),
            means_as::Choice::Set(Span::Part),
        );
        Dialect::Kusto.lemma_reads();
        Span::Part.lemma_reads();
        case.lemma_reads();
        assert(op_says(op, how) && case_says(op, means_as::Choice::Set(case)));
        lemma_text_worth(w, values[0], at, pattern);
        let p = usual_test(how, case, Truth::False);
        lemma_usual_test_may_be(w, r, x, op, values, Truth::False, how, case, at, is, b);
        let may = tried(w.env, w.module.tokenizers, p, is, b);
        assert forall|t: Fate<Truth>| #[trigger] may(t) implies out(t) by {
            let (g, fates) = choose|g: Fate<Value>, fates: Seq<Fate<Value>>|
                #![trigger is(g), drawn(b, fates)]
                is(g) && drawn(b, fates) && t == compared(
                    w.env,
                    w.module.tokenizers,
                    p,
                    g,
                    in_turn(fates),
                );
            assert(b[0](fates[0]));
            lemma_single(fates);
            assert(in_turn(fates) == Ok::<Seq<Value>, Stop>(seq![literal]));
            lemma_one_regex(w, p, how, case, s, pattern);
        }
        lemma_wider_may_be(w, r, at, may, out);
    }
}

/// What an expression says of one text, in a letter case.
spec fn part_says(pattern: Text, case: Case, s: Text) -> Truth {
    match regex_matches(Dialect::Kusto, pattern, Seq::empty(), case, Asks::Part, s) {
        Some(all) => if all.len() > 0 {
            Truth::True
        } else {
            Truth::False
        },
        None => Truth::Unknown,
    }
}

proof fn lemma_one_regex(
    w: World,
    p: means_as::Test,
    how: means_as::Op,
    case: Case,
    s: Text,
    pattern: Text,
)
    requires
        p == usual_test(how, case, Truth::False),
        how == means_as::Op::Regex(
            means_as::Choice::Set(Dialect::Kusto),
            Seq::empty(),
            means_as::Choice::Set(Span::Part),
        ),
        part_says(pattern, case, s) != Truth::Unknown,
    ensures
        test(w.env, w.module.tokenizers, p, Value::Str(s), seq![Value::Str(pattern)]) == part_says(
            pattern,
            case,
            s,
        ),
{
    hide(compare);
    let (e, own) = (w.env, w.module.tokenizers);
    let (v, x) = (Value::Str(s), Value::Str(pattern));
    lemma_one_regex_compared(w, p, how, case, s, pattern);
    let values = seq![x];
    lemma_compared_plain(values, Elements::Any);
    let each = values.map_values(|x: Value| compare(e, own, p, v, x));
    assert(each =~= seq![compare(e, own, p, v, x)]);
    assert(each[0] == compare(e, own, p, v, x));
    assert(each.contains(each[0]));
    reveal(test);
}

proof fn lemma_one_regex_compared(
    w: World,
    p: means_as::Test,
    how: means_as::Op,
    case: Case,
    s: Text,
    pattern: Text,
)
    requires
        p == usual_test(how, case, Truth::False),
        how == means_as::Op::Regex(
            means_as::Choice::Set(Dialect::Kusto),
            Seq::empty(),
            means_as::Choice::Set(Span::Part),
        ),
    ensures
        compare(w.env, w.module.tokenizers, p, Value::Str(s), Value::Str(pattern)) == part_says(
            pattern,
            case,
            s,
        ),
{
    let (e, own) = (w.env, w.module.tokenizers);
    assert(conversion(p.op, taken_if(e, p.convert)) is None);
    assert(compare(e, own, p, Value::Str(s), Value::Str(pattern)) == on_texts(
        e,
        own,
        how,
        case,
        s,
        pattern,
    ));
    reveal(on_texts);
    assert(taken(e, means_as::Choice::Set(Dialect::Kusto)) == Dialect::Kusto);
    assert(taken(e, means_as::Choice::Set(Span::Part)) == Span::Part);
}

// ------------------------------------------------------------------ the theorem
/// A `string` column of a row that the stage makes has a value.
proof fn lemma_out_fits(
    q: Asked,
    t: Tabled,
    parts: Seq<Piece>,
    row: Record,
    got: Seq<Value>,
    n: nat,
)
    requires
        fits_row(q, t, row),
        t.stored == Map::<Text, Text>::empty(),
        all_apart(named(parts)),
        n <= parts.len(),
        forall|i: int|
            0 <= i < parts.len() ==> (#[trigger] parts[i] matches Piece::Column(_, read, declared)
                ==> read == declared && (declared == Type::Str ==> !(one(got[i]) is Missing))),
    ensures
        fits_row(
            q,
            Tabled { columns: piece_columns(t.columns, parts, n), ..t },
            regex_row(t, parts, row, got, n),
        ),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_out_fits(q, t, parts, row, got, m);
        if let Piece::Column(name, read, declared) = parts[n - 1] {
            let k = named(parts.take(m as int)).len() as int;
            lemma_last_piece(parts, m as int);
            lemma_first_names(parts, n as int);
            assert(named(parts)[k] == name@) by {
                assert(named(parts.take(n as int))[k] == name@);
            }
            assert(doubled(named(parts)[k]) == name@);
            assert(read == declared);
            lemma_set_fits(
                q,
                Tabled { columns: piece_columns(t.columns, parts, m), ..t },
                Tabled { columns: piece_columns(t.columns, parts, n), ..t },
                regex_row(t, parts, row, got, m),
                name@,
                declared,
                got[n - 1],
            );
        }
    }
}

/// The rows of a sure row are rows of the new columns.
proof fn lemma_row_fits(q: Asked, t: Tabled, row: Record, e: Expr, p: Parse)
    requires
        fits_row(q, t, row),
        t.stored == Map::<Text, Text>::empty(),
        regex_covered(p.parts@, p.flags@),
        all_apart(named(p.parts@)),
    ensures
        row_out(q, t, row, e, p) matches Ok(more) ==> forall|j: int|
            0 <= j < more.len() ==> fits_row(q, regex_made(q, t, p, e), #[trigger] more[j]),
{
    let parts = p.parts@;
    let vals = vals_at(q, t, row, e, p);
    assert forall|i: int| 0 <= i < parts.len() implies (#[trigger] parts[i] matches Piece::Column(
        _,
        read,
        declared,
    ) ==> read == declared && (declared == Type::Str ==> !(one(vals[i]) is Missing))) by {
        if parts[i] matches Piece::Column(_, Type::Str, _) && fit_at(q, t, row, e, p) {
            lemma_got_text(q, t, row, e, p, i);
        }
    }
    lemma_out_fits(q, t, parts, row, vals, parts.len());
    assert(fits_row(q, regex_made(q, t, p, e), out_at(q, t, row, e, p)));
}

/// The test of a row whose text stops comes to that stop.
proof fn lemma_stopped_test(
    q: Asked,
    t: Tabled,
    row: Record,
    e: Expr,
    p: Parse,
    w: World,
    here: Scope,
    text: Term,
    fits: Predicate,
    rule: Term,
    columns: Seq<(String, Type)>,
    numbers: Seq<i64>,
    whole: Seq<Predicate>,
)
    requires
        regex_sure(q, t, row, e, p),
        regex_covered(p.parts@, p.flags@),
        text_at(q, t, row, e) is Err,
        tells_test(
            q.rows,
            regex_of(p.parts@, p.flags@),
            regex_case(p.flags@),
            columns,
            numbers,
            text,
            fits,
            whole,
        ),
        names_texts(columns, p.parts@),
        numbers.len() == columns.len(),
        forall|i: int|
            0 <= i < p.parts@.len() && #[trigger] p.parts@[i] is Column ==> numbers[named(
                p.parts@.take(i),
            ).len() as int] == regex_count(p.parts@, i as nat) + 1,
        on_row(q, t, row).rows == q.rows,
        asks(on_row(q, t, row), w, here),
        worth_any(w, text, here, fate(text_at(q, t, row, e))),
        forall|y: means_as::Term| #[trigger]
            says_term(rule.formal(), y) ==> (y matches means_as::Term::Bool(b) && says(
                fits.formal(),
                *b,
            )),
    ensures
        worth_any(w, rule, here, fate(Err(text_at(q, t, row, e)->Err_0))),
{
    let stop = text_at(q, t, row, e)->Err_0;
    let pattern = regex_of(p.parts@, p.flags@);
    let case = regex_case(p.flags@);
    let out = truth(Err(stop));
    let one = on_row(q, t, row);
    let f = Err::<Value, Stop>(stop);
    assert(text_at(q, t, row, e) == f);
    assert(may_be(w, whole[0], here, out));
    lemma_typed_places(columns, columns.len() as int);
    assert forall|k: int| 0 <= k < whole.len() implies may_be(
        w,
        #[trigger] whole[k],
        here,
        out,
    ) by {
        if k > 0 {
            assert(has_typed(columns, columns.len() as int, k - 1));
            let c = choose|c: int|
                0 <= c < columns.len() && #[trigger] stands_typed(columns, c, k - 1);
            let i = lemma_column(p, columns, numbers, c);
            let n = numbers[c] as nat;
            let ty = columns[c].1;
            let group = first_group(fate(f), pattern, case, n);
            assert forall|g: Fate<Value>| #[trigger] group(g) <==> g == f by {
                assert(fate(f)(f));
            }
            assert(group =~= fate(f));
            let cut = trimmed_may(group);
            assert forall|g: Fate<Value>| #[trigger] cut(g) <==> g == f by {
                assert(group(f));
            }
            assert(cut =~= fate(f));
            assert(texts(group));
            assert(has_value(
                q.rows,
                pattern,
                case,
                n,
                ty,
                text,
                whole[1 + typed_before(columns, c)],
            ));
            let read = read_of(one, f, pattern, case, n, ty);
            assert(may_be(w, whole[k], here, found_may(read)));
            assert(passes_stop(q, t, row, p.parts@, i, stop));
            assert forall|p: means_as::Predicate| #[trigger]
                says(whole[k].formal(), p) implies comes_to(w, p, here, out) by {
                assert forall|a: Fate<Truth>| #[trigger] found_may(read)(a) implies out(a) by {
                    let g = choose|g: Fate<Value>| #[trigger] read(g) && a == presence(g);
                    assert(g == f);
                }
                lemma_wider(w, p, here, found_may(read), out);
            }
        }
    }
    assert(may_be(w, fits, here, out)) by {
        if whole.len() > 1 {
            let of = Seq::new(whole.len(), |k: int| out);
            assert forall|p: means_as::Predicate| #[trigger]
                says(fits.formal(), p) implies comes_to(w, p, here, out) by {
                let ps = p->All_0;
                assert forall|j: int| 0 <= j < ps.len() implies comes_to(
                    w,
                    #[trigger] ps[j],
                    here,
                    of[j],
                ) by {
                    assert(may_be(w, whole[j], here, out));
                    assert(says(whole[j].formal(), ps[j]));
                }
                lemma_all_comes(w, ps, here, of);
                assert forall|a: Fate<Truth>| #[trigger] all_of(of)(a) implies out(a) by {
                    let fates = choose|fates: Seq<Fate<Truth>>| #[trigger]
                        drawn_truths(of, fates) && a == joined_all(fates);
                    assert forall|j: int| 0 <= j < fates.len() implies #[trigger] fates[j] == Err::<
                        Truth,
                        Stop,
                    >(stop) by {
                        assert(of[j](fates[j]));
                    }
                    lemma_all_stop(fates.len(), |k: int| fates[k], stop);
                    assert(in_truths(fates) == Err::<Seq<Truth>, Stop>(stop));
                }
                lemma_wider(w, p, here, all_of(of), out);
            }
        }
    }
    lemma_bool_worth_any(w, rule, fits, here, out);
    lemma_wider_worth_any(w, rule, here, told_value(out), fate(Err(stop)));
}

proof fn lemma_all_stop(n: nat, f: spec_fn(int) -> Fate<Truth>, stop: Stop)
    requires
        n > 0,
        forall|k: int| 0 <= k < n ==> #[trigger] f(k) == Err::<Truth, Stop>(stop),
    ensures
        each(n, f) == Err::<Seq<Truth>, Stop>(stop),
    decreases n,
{
    assert(f(n - 1) == Err::<Truth, Stop>(stop));
    if n > 1 {
        lemma_all_stop((n - 1) as nat, f, stop);
    } else {
        assert(each(0, f) == Ok::<Seq<Truth>, Stop>(Seq::empty()));
    }
}

/// The first `map` of a row: the row with what the test comes to, or its stop.
proof fn lemma_mark_map(
    w: World,
    x: means_as::Term,
    drop: means_as::Naming,
    one: Tuple,
    here: Scope,
    told: Fate<Value>,
)
    requires
        comes(w, x, here, fate(told)),
        drop.names.len() == 0,
        drop.like.len() == 0,
    ensures
        bared(mapped_row(w, seq![(hidden(), x)], None, drop, one, here)) == (match told {
            Ok(v) => Ok::<Seq<Record>, Stop>(seq![with(one.row, hidden(), v)]),
            Err(stop) => Err(stop),
        }),
{
    let set = seq![(hidden(), x)];
    let vs = set_fates(w, set, here);
    reveal(outcomes::comes);
    assert(alike(here.part(0), here));
    assert(vs[0] == told);
    lemma_single(vs);
    if let Ok(v) = told {
        let values = seq![v];
        assert(in_turn(vs) == Ok::<Seq<Value>, Stop>(values));
        lemma_no_drop(one.row, drop);
        let put = Seq::new(1, |k: int| (set[k].0, values[k]));
        assert(put =~= seq![(hidden(), v)]);
        assert(put.drop_last() =~= Seq::empty());
        assert(over(one.row, put.drop_last()) == one.row);
        assert(over(one.row, put) == with(one.row, hidden(), v));
        let made = set_on(one.row, set, None, drop, values);
        assert(bare_rows(seq![Tuple { row: made, ..one }]) =~= seq![made]);
    }
}

/// What is in the rows of a list's rows is in those of one of it.
proof fn lemma_of_flat(of: Seq<Record>, make: spec_fn(Record) -> Seq<Record>, j: int)
    requires
        0 <= j < flat(of, make).len(),
    ensures
        exists|n: int| 0 <= n < of.len() && #[trigger] make(of[n]).contains(flat(of, make)[j]),
    decreases of.len(),
{
    let front = flat(of.drop_last(), make);
    if j < front.len() {
        lemma_of_flat(of.drop_last(), make, j);
        let n = choose|n: int|
            0 <= n < of.drop_last().len() && #[trigger] make(of.drop_last()[n]).contains(front[j]);
        assert(of.drop_last()[n] == of[n]);
        assert(make(of[n]).contains(flat(of, make)[j]));
    } else {
        let n = of.len() - 1;
        assert(make(of[n])[j - front.len()] == flat(of, make)[j]);
        assert(make(of[n]).contains(flat(of, make)[j]));
    }
}

// ---- the terms at a row
/// What a group of a match gives.
spec fn taken_text(found: Seq<Match>, n: nat) -> Text {
    if found.len() == 0 {
        Seq::empty()
    } else {
        group_text(numbered_group(found[0], n))
    }
}

proof fn lemma_group(v: Value, pattern: Text, case: Case, n: nat)
    requires
        regex_matches(Dialect::Kusto, pattern, Seq::empty(), case, Asks::First, meant(v)) is Some,
    ensures
        ({
            let found = regex_matches(
                Dialect::Kusto,
                pattern,
                Seq::empty(),
                case,
                Asks::First,
                meant(v),
            )->0;
            let took = taken_text(found, n);
            &&& first_group(fate(Ok(v)), pattern, case, n) =~= just(Value::Str(took))
            &&& texts(first_group(fate(Ok(v)), pattern, case, n))
            &&& trimmed_may(first_group(fate(Ok(v)), pattern, case, n)) =~= just(
                Value::Str(trimmed_back(trimmed_front(took))),
            )
        }),
{
    let found = regex_matches(
        Dialect::Kusto,
        pattern,
        Seq::empty(),
        case,
        Asks::First,
        meant(v),
    )->0;
    let took = taken_text(found, n);
    let group = first_group(fate(Ok(v)), pattern, case, n);
    assert forall|g: Fate<Value>| #[trigger]
        group(g) <==> g == Ok::<Value, Stop>(Value::Str(took)) by {
        assert(fate(Ok(v))(Ok(v)));
    }
    assert(group =~= just(Value::Str(took)));
    let cut = Value::Str(trimmed_back(trimmed_front(took)));
    let trimmed = trimmed_may(group);
    assert forall|g: Fate<Value>| #[trigger] trimmed(g) <==> g == Ok::<Value, Stop>(cut) by {
        assert(group(Ok(Value::Str(took))));
        assert(meant(Value::Str(took)) == took);
    }
}

/// The piece of the column at a place.
spec fn piece_of(parts: Seq<Piece>, c: int) -> int {
    choose|i: int|
        0 <= i < parts.len() && #[trigger] parts[i] is Column && named(parts.take(i)).len() == c
}

proof fn lemma_pieces_of(parts: Seq<Piece>, n: int)
    requires
        0 <= n <= parts.len(),
    ensures
        column_types(parts.take(n)).len() == named(parts.take(n)).len(),
        forall|c: int| 0 <= c < named(parts.take(n)).len() ==> #[trigger] has_piece(parts, n, c),
    decreases n,
{
    if n == 0 {
        assert(parts.take(0).len() == 0);
    } else {
        lemma_pieces_of(parts, n - 1);
        lemma_last_piece(parts, n - 1);
        assert(parts.take(n).drop_last() =~= parts.take(n - 1));
        assert(parts.take(n).last() == parts[n - 1]);
        assert forall|c: int| 0 <= c < named(parts.take(n)).len() implies #[trigger] has_piece(
            parts,
            n,
            c,
        ) by {
            if c < named(parts.take(n - 1)).len() {
                assert(has_piece(parts, n - 1, c));
                let i = choose|i: int|
                    0 <= i < n - 1 && #[trigger] stands_for(parts, i, parts.take(n - 1), c);
                assert(stands_for(parts, i, parts.take(n), c));
            } else {
                assert(stands_for(parts, n - 1, parts.take(n), c));
            }
        }
    }
}

/// Whether one of the first `n` pieces is the column at the place `c`.
spec fn has_piece(parts: Seq<Piece>, n: int, c: int) -> bool {
    exists|i: int| 0 <= i < n && #[trigger] stands_for(parts, i, parts.take(n), c)
}

/// Whether the piece at `i` is the column at the place `c` of some pieces.
spec fn stands_for(parts: Seq<Piece>, i: int, of: Seq<Piece>, c: int) -> bool {
    &&& parts[i] is Column
    &&& named(parts.take(i)).len() == c
    &&& parts[i] matches Piece::Column(name, read, _) && name@ == named(of)[c] && read
        == column_types(of)[c]
}

/// How many typed columns stand before each, and that each place is one's.
proof fn lemma_typed_places(columns: Seq<(String, Type)>, n: int)
    requires
        0 <= n <= columns.len(),
    ensures
        0 <= typed_before(columns, n),
        forall|c: int|
            0 <= c < n && (#[trigger] columns[c]).1 != Type::Str ==> 0 <= typed_before(columns, c)
                < typed_before(columns, n),
        forall|k: int| 0 <= k < typed_before(columns, n) ==> #[trigger] has_typed(columns, n, k),
    decreases n,
{
    if n > 0 {
        lemma_typed_places(columns, n - 1);
        assert forall|k: int| 0 <= k < typed_before(columns, n) implies #[trigger] has_typed(
            columns,
            n,
            k,
        ) by {
            if k >= typed_before(columns, n - 1) {
                assert(columns[n - 1].1 != Type::Str);
                assert(stands_typed(columns, n - 1, k));
            } else {
                assert(has_typed(columns, n - 1, k));
                let c = choose|c: int| 0 <= c < n - 1 && #[trigger] stands_typed(columns, c, k);
                assert(stands_typed(columns, c, k));
            }
        }
    }
}

/// Whether the column at `c` is the typed one with `k` typed ones before it.
spec fn stands_typed(columns: Seq<(String, Type)>, c: int, k: int) -> bool {
    columns[c].1 != Type::Str && typed_before(columns, c) == k
}

spec fn has_typed(columns: Seq<(String, Type)>, n: int, k: int) -> bool {
    exists|c: int| 0 <= c < n && #[trigger] stands_typed(columns, c, k)
}

/// What the terms of a written pattern are, at a sure row with a text.
spec fn terms_of(
    rows: RowsSay,
    p: Parse,
    text: Term,
    fits: Predicate,
    set: Seq<(String, Term)>,
    columns: Seq<(String, Type)>,
    numbers: Seq<i64>,
    whole: Seq<Predicate>,
) -> bool {
    let pattern = regex_of(p.parts@, p.flags@);
    let case = regex_case(p.flags@);
    &&& tells_test(rows, pattern, case, columns, numbers, text, fits, whole)
    &&& names_texts(columns, p.parts@)
    &&& set.len() == columns.len()
    &&& numbers.len() == columns.len()
    &&& forall|i: int|
        0 <= i < p.parts@.len() && #[trigger] p.parts@[i] is Column ==> numbers[named(
            p.parts@.take(i),
        ).len() as int] == regex_count(p.parts@, i as nat) + 1
    &&& forall|c: int|
        0 <= c < columns.len() ==> {
            &&& (#[trigger] set[c]).0@ == columns[c].0@
            &&& numbers[c] >= 0 ==> gives_column(
                rows,
                pattern,
                case,
                numbers[c] as nat,
                columns[c].1,
                text,
                set[c].1,
            )
        }
}

/// The column at a place, its piece and its number.
proof fn lemma_column(p: Parse, columns: Seq<(String, Type)>, numbers: Seq<i64>, c: int) -> (i: int)
    requires
        regex_covered(p.parts@, p.flags@),
        names_texts(columns, p.parts@),
        forall|i: int|
            0 <= i < p.parts@.len() && #[trigger] p.parts@[i] is Column ==> numbers[named(
                p.parts@.take(i),
            ).len() as int] == regex_count(p.parts@, i as nat) + 1,
        0 <= c < columns.len(),
    ensures
        0 <= i < p.parts@.len(),
        p.parts@[i] matches Piece::Column(name, ty, _) && ty == columns[c].1 && name@ == named(
            p.parts@,
        )[c],
        named(p.parts@.take(i)).len() == c,
        numbers[c] == regex_count(p.parts@, i as nat) + 1,
{
    let parts = p.parts@;
    lemma_pieces_of(parts, parts.len() as int);
    assert(parts.take(parts.len() as int) =~= parts);
    assert(has_piece(parts, parts.len() as int, c));
    let i = choose|i: int| 0 <= i < parts.len() && #[trigger] stands_for(parts, i, parts, c);
    assert(stands_for(parts, i, parts, c));
    assert(columns[c].1 == column_types(parts)[c]);
    i
}

/// The part of the test of a sure row for a column of another type.
proof fn lemma_row_part(
    q: Asked,
    t: Tabled,
    row: Record,
    e: Expr,
    p: Parse,
    w: World,
    here: Scope,
    text: Term,
    fits: Predicate,
    columns: Seq<(String, Type)>,
    numbers: Seq<i64>,
    whole: Seq<Predicate>,
    c: int,
)
    requires
        regex_sure(q, t, row, e, p),
        regex_covered(p.parts@, p.flags@),
        text_at(q, t, row, e) is Ok,
        text_at(q, t, row, e)->Ok_0 is Str,
        tells_test(
            q.rows,
            regex_of(p.parts@, p.flags@),
            regex_case(p.flags@),
            columns,
            numbers,
            text,
            fits,
            whole,
        ),
        names_texts(columns, p.parts@),
        numbers.len() == columns.len(),
        forall|i: int|
            0 <= i < p.parts@.len() && #[trigger] p.parts@[i] is Column ==> numbers[named(
                p.parts@.take(i),
            ).len() as int] == regex_count(p.parts@, i as nat) + 1,
        on_row(q, t, row).rows == q.rows,
        asks(on_row(q, t, row), w, here),
        worth_any(w, text, here, fate(text_at(q, t, row, e))),
        0 <= c < columns.len(),
        columns[c].1 != Type::Str,
    ensures
        ({
            let may = found_may(
                read_of(
                    on_row(q, t, row),
                    text_at(q, t, row, e),
                    regex_of(p.parts@, p.flags@),
                    regex_case(p.flags@),
                    numbers[c] as nat,
                    columns[c].1,
                ),
            );
            &&& may_be(w, whole[1 + typed_before(columns, c)], here, may)
            &&& forall|a: Fate<Truth>| #[trigger] may(a) ==> a is Ok
            &&& fit_at(q, t, row, e, p) ==> forall|a: Fate<Truth>| #[trigger]
                may(a) ==> a == Ok::<Truth, Stop>(Truth::True)
            &&& matches_at(q, t, row, e, p).len() > 0 && got_at(q, t, row, e, p)[piece_of(
                p.parts@,
                c,
            )] is Missing ==> forall|a: Fate<Truth>| #[trigger]
                may(a) ==> a == Ok::<Truth, Stop>(Truth::False)
        }),
{
    let parts = p.parts@;
    let pattern = regex_of(parts, p.flags@);
    let case = regex_case(p.flags@);
    let f = text_at(q, t, row, e);
    let v = f->Ok_0;
    let found = matches_at(q, t, row, e, p);
    let one = on_row(q, t, row);
    let i = lemma_column(p, columns, numbers, c);
    lemma_same_place(parts, i, piece_of(parts, c));
    let n = numbers[c] as nat;
    let ty = columns[c].1;
    assert(v == Value::Str(meant(v)));
    lemma_reads_alike(p, meant(v));
    lemma_group(v, pattern, case, n);
    assert(has_value(q.rows, pattern, case, n, ty, text, whole[1 + typed_before(columns, c)]));
    let tok = Value::Str(trimmed_back(trimmed_front(taken_text(found, n))));
    let read = read_of(one, f, pattern, case, n, ty);
    assert(read == value_converted(one, just(tok), Type::Str, ty));
    assert forall|a: Fate<Truth>| #[trigger] found_may(read)(a) implies a is Ok && (fit_at(
        q,
        t,
        row,
        e,
        p,
    ) ==> a == Ok::<Truth, Stop>(Truth::True)) && (found.len() > 0 && got_at(
        q,
        t,
        row,
        e,
        p,
    )[i] is Missing ==> a == Ok::<Truth, Stop>(Truth::False)) by {
        let g = choose|g: Fate<Value>| #[trigger] read(g) && a == presence(g);
        if found.len() == 0 {
            assert(never_stops(q, t, row, parts, i));
            assert(trimmed_back(trimmed_front(Seq::<char>::empty())) =~= Seq::<char>::empty());
            assert(g is Ok);
        } else {
            lemma_got(q, t, row, e, p, i);
            let x = got_at(q, t, row, e, p)[i];
            assert(regex_value(one, parts, found[0], i)(g));
            assert(g == Ok::<Value, Stop>(x));
            if fit_at(q, t, row, e, p) {
                assert(!(x is Missing));
            }
        }
    }
}

/// No count is less than none.
proof fn lemma_typed_count(columns: Seq<(String, Type)>, n: int)
    ensures
        typed_before(columns, n) >= 0,
    decreases n,
{
    if n > 0 {
        lemma_typed_count(columns, n - 1);
    }
}

/// What the part of the test of a sure row at a place may say.
spec fn part_may(
    q: Asked,
    t: Tabled,
    row: Record,
    e: Expr,
    p: Parse,
    columns: Seq<(String, Type)>,
    numbers: Seq<i64>,
    k: int,
) -> May {
    if k == 0 {
        truth(
            Ok(
                if matches_at(q, t, row, e, p).len() > 0 {
                    Truth::True
                } else {
                    Truth::False
                },
            ),
        )
    } else {
        let c = choose|c: int| 0 <= c < columns.len() && #[trigger] stands_typed(columns, c, k - 1);
        found_may(
            read_of(
                on_row(q, t, row),
                text_at(q, t, row, e),
                regex_of(p.parts@, p.flags@),
                regex_case(p.flags@),
                numbers[c] as nat,
                columns[c].1,
            ),
        )
    }
}

/// Each of them.
spec fn parts_may(
    q: Asked,
    t: Tabled,
    row: Record,
    e: Expr,
    p: Parse,
    columns: Seq<(String, Type)>,
    numbers: Seq<i64>,
    len: nat,
) -> Seq<May> {
    Seq::new(len, |k: int| part_may(q, t, row, e, p, columns, numbers, k))
}

/// The first part of the test of a sure row: whether the expression finds a match.
#[verifier::spinoff_prover]
proof fn lemma_first_part(
    q: Asked,
    t: Tabled,
    row: Record,
    e: Expr,
    p: Parse,
    w: World,
    here: Scope,
    text: Term,
    r: Predicate,
)
    requires
        regex_sure(q, t, row, e, p),
        text_at(q, t, row, e) is Ok,
        text_at(q, t, row, e)->Ok_0 is Str,
        test_says(regex_of(p.parts@, p.flags@), regex_case(p.flags@), text, r),
        worth_any(w, text, here, fate(text_at(q, t, row, e))),
    ensures
        may_be(
            w,
            r,
            here,
            truth(
                Ok(
                    if matches_at(q, t, row, e, p).len() > 0 {
                        Truth::True
                    } else {
                        Truth::False
                    },
                ),
            ),
        ),
{
    let s = meant(text_at(q, t, row, e)->Ok_0);
    lemma_reads_alike(p, s);
    assert(text_at(q, t, row, e) == Ok::<Value, Stop>(Value::Str(s)));
    assert(worth_any(w, text, here, fate(Ok(Value::Str(s)))));
}

/// What one part of the test of a sure row says.
#[verifier::spinoff_prover]
proof fn lemma_test_part(
    q: Asked,
    t: Tabled,
    row: Record,
    e: Expr,
    p: Parse,
    w: World,
    here: Scope,
    text: Term,
    fits: Predicate,
    columns: Seq<(String, Type)>,
    numbers: Seq<i64>,
    whole: Seq<Predicate>,
    k: int,
)
    requires
        regex_sure(q, t, row, e, p),
        regex_covered(p.parts@, p.flags@),
        text_at(q, t, row, e) is Ok,
        text_at(q, t, row, e)->Ok_0 is Str,
        tells_test(
            q.rows,
            regex_of(p.parts@, p.flags@),
            regex_case(p.flags@),
            columns,
            numbers,
            text,
            fits,
            whole,
        ),
        names_texts(columns, p.parts@),
        numbers.len() == columns.len(),
        forall|i: int|
            0 <= i < p.parts@.len() && #[trigger] p.parts@[i] is Column ==> numbers[named(
                p.parts@.take(i),
            ).len() as int] == regex_count(p.parts@, i as nat) + 1,
        on_row(q, t, row).rows == q.rows,
        asks(on_row(q, t, row), w, here),
        worth_any(w, text, here, fate(text_at(q, t, row, e))),
        0 <= k < whole.len(),
    ensures
        may_be(w, whole[k], here, part_may(q, t, row, e, p, columns, numbers, k)),
        forall|a: Fate<Truth>| #[trigger]
            part_may(q, t, row, e, p, columns, numbers, k)(a) ==> a is Ok && (fit_at(
                q,
                t,
                row,
                e,
                p,
            ) ==> a == Ok::<Truth, Stop>(Truth::True)),
{
    lemma_typed_places(columns, columns.len() as int);
    if k == 0 {
        lemma_first_part(q, t, row, e, p, w, here, text, whole[0]);
    } else {
        assert(has_typed(columns, columns.len() as int, k - 1));
        let c = choose|c: int| 0 <= c < columns.len() && #[trigger] stands_typed(columns, c, k - 1);
        lemma_row_part(q, t, row, e, p, w, here, text, fits, columns, numbers, whole, c);
    }
}

/// What all of them say.
#[verifier::spinoff_prover]
proof fn lemma_test_parts(
    q: Asked,
    t: Tabled,
    row: Record,
    e: Expr,
    p: Parse,
    w: World,
    here: Scope,
    text: Term,
    fits: Predicate,
    columns: Seq<(String, Type)>,
    numbers: Seq<i64>,
    whole: Seq<Predicate>,
)
    requires
        regex_sure(q, t, row, e, p),
        regex_covered(p.parts@, p.flags@),
        text_at(q, t, row, e) is Ok,
        text_at(q, t, row, e)->Ok_0 is Str,
        tells_test(
            q.rows,
            regex_of(p.parts@, p.flags@),
            regex_case(p.flags@),
            columns,
            numbers,
            text,
            fits,
            whole,
        ),
        names_texts(columns, p.parts@),
        numbers.len() == columns.len(),
        forall|i: int|
            0 <= i < p.parts@.len() && #[trigger] p.parts@[i] is Column ==> numbers[named(
                p.parts@.take(i),
            ).len() as int] == regex_count(p.parts@, i as nat) + 1,
        on_row(q, t, row).rows == q.rows,
        asks(on_row(q, t, row), w, here),
        worth_any(w, text, here, fate(text_at(q, t, row, e))),
    ensures
        whole.len() > 0,
        forall|k: int|
            0 <= k < whole.len() ==> may_be(
                w,
                #[trigger] whole[k],
                here,
                parts_may(q, t, row, e, p, columns, numbers, whole.len())[k],
            ),
        forall|k: int, a: Fate<Truth>|
            0 <= k < whole.len() && #[trigger] parts_may(
                q,
                t,
                row,
                e,
                p,
                columns,
                numbers,
                whole.len(),
            )[k](a) ==> a is Ok && (fit_at(q, t, row, e, p) ==> a == Ok::<Truth, Stop>(
                Truth::True,
            )),
{
    let of = parts_may(q, t, row, e, p, columns, numbers, whole.len());
    lemma_some_parts(
        columns,
        whole,
        q.rows,
        regex_of(p.parts@, p.flags@),
        regex_case(p.flags@),
        numbers,
        text,
        fits,
    );
    assert forall|k: int| 0 <= k < whole.len() implies may_be(
        w,
        #[trigger] whole[k],
        here,
        of[k],
    ) by {
        lemma_test_part(q, t, row, e, p, w, here, text, fits, columns, numbers, whole, k);
    }
    assert forall|k: int, a: Fate<Truth>|
        0 <= k < whole.len() && #[trigger] of[k](a) implies a is Ok && (fit_at(q, t, row, e, p)
        ==> a == Ok::<Truth, Stop>(Truth::True)) by {
        lemma_test_part(q, t, row, e, p, w, here, text, fits, columns, numbers, whole, k);
    }
}

/// There is a first part.
proof fn lemma_some_parts(
    columns: Seq<(String, Type)>,
    whole: Seq<Predicate>,
    rows: RowsSay,
    pattern: Text,
    case: Case,
    numbers: Seq<i64>,
    text: Term,
    fits: Predicate,
)
    requires
        tells_test(rows, pattern, case, columns, numbers, text, fits, whole),
    ensures
        whole.len() > 0,
        all_hold(fits, whole),
{
    lemma_typed_count(columns, columns.len() as int);
}

/// Where a value of a match is not there, a part of the test says no.
#[verifier::spinoff_prover]
proof fn lemma_one_no(
    q: Asked,
    t: Tabled,
    row: Record,
    e: Expr,
    p: Parse,
    w: World,
    here: Scope,
    text: Term,
    fits: Predicate,
    set: Seq<(String, Term)>,
    columns: Seq<(String, Type)>,
    numbers: Seq<i64>,
    whole: Seq<Predicate>,
)
    requires
        regex_sure(q, t, row, e, p),
        regex_covered(p.parts@, p.flags@),
        text_at(q, t, row, e) is Ok,
        text_at(q, t, row, e)->Ok_0 is Str,
        terms_of(q.rows, p, text, fits, set, columns, numbers, whole),
        on_row(q, t, row).rows == q.rows,
        asks(on_row(q, t, row), w, here),
        worth_any(w, text, here, fate(text_at(q, t, row, e))),
        matches_at(q, t, row, e, p).len() > 0,
        !fit_at(q, t, row, e, p),
    ensures
        exists|k: int|
            0 <= k < whole.len() && #[trigger] is_no(
                parts_may(q, t, row, e, p, columns, numbers, whole.len())[k],
            ),
{
    let parts = p.parts@;
    lemma_typed_places(columns, columns.len() as int);
    let of = parts_may(q, t, row, e, p, columns, numbers, whole.len());
    let i = choose|i: int|
        0 <= i < parts.len() && !(#[trigger] parts[i] matches Piece::Column(_, ty, _) ==> ty
            != Type::Str ==> !(got_at(q, t, row, e, p)[i] is Missing));
    assert(parts[i] is Column);
    let c = named(parts.take(i)).len() as int;
    lemma_name_there(parts, i);
    let j = lemma_column(p, columns, numbers, c);
    lemma_same_place(parts, i, j);
    lemma_same_place(parts, i, piece_of(parts, c));
    let k = typed_before(columns, c);
    assert(columns[c].1 != Type::Str);
    assert(stands_typed(columns, c, k));
    assert(has_typed(columns, columns.len() as int, k));
    let other = choose|o: int| 0 <= o < columns.len() && #[trigger] stands_typed(columns, o, k);
    lemma_places_apart(columns, other, c);
    lemma_got(q, t, row, e, p, i);
    lemma_row_part(q, t, row, e, p, w, here, text, fits, columns, numbers, whole, c);
    assert forall|a: Fate<Truth>| #[trigger] of[k + 1](a) implies a == Ok::<Truth, Stop>(
        Truth::False,
    ) by {}
    assert(is_no(of[k + 1]));
}

/// The test of a sure row says whether it has a match with every value there.
#[verifier::spinoff_prover]
proof fn lemma_row_test(
    q: Asked,
    t: Tabled,
    row: Record,
    e: Expr,
    p: Parse,
    w: World,
    here: Scope,
    text: Term,
    fits: Predicate,
    set: Seq<(String, Term)>,
    columns: Seq<(String, Type)>,
    numbers: Seq<i64>,
    whole: Seq<Predicate>,
)
    requires
        regex_sure(q, t, row, e, p),
        regex_covered(p.parts@, p.flags@),
        text_at(q, t, row, e) is Ok,
        text_at(q, t, row, e)->Ok_0 is Str,
        terms_of(q.rows, p, text, fits, set, columns, numbers, whole),
        on_row(q, t, row).rows == q.rows,
        asks(on_row(q, t, row), w, here),
        worth_any(w, text, here, fate(text_at(q, t, row, e))),
    ensures
        may_be(
            w,
            fits,
            here,
            truth(
                Ok(
                    if fit_at(q, t, row, e, p) {
                        Truth::True
                    } else {
                        Truth::False
                    },
                ),
            ),
        ),
{
    let yes = fit_at(q, t, row, e, p);
    let of = parts_may(q, t, row, e, p, columns, numbers, whole.len());
    lemma_test_parts(q, t, row, e, p, w, here, text, fits, columns, numbers, whole);
    lemma_some_parts(
        columns,
        whole,
        q.rows,
        regex_of(p.parts@, p.flags@),
        regex_case(p.flags@),
        numbers,
        text,
        fits,
    );
    assert(of.len() == whole.len()) by {}
    if !yes {
        if matches_at(q, t, row, e, p).len() == 0 {
            assert(is_no(of[0])) by {}
        } else {
            lemma_one_no(q, t, row, e, p, w, here, text, fits, set, columns, numbers, whole);
        }
    }
    lemma_all_settled(w, fits, whole, here, of, yes);
}

proof fn lemma_same_place(parts: Seq<Piece>, i: int, j: int)
    requires
        0 <= i < parts.len(),
        0 <= j < parts.len(),
        parts[i] is Column,
        parts[j] is Column,
        named(parts.take(i)).len() == named(parts.take(j)).len(),
    ensures
        i == j,
{
    if i < j {
        lemma_more_names(parts, i, j);
    } else if j < i {
        lemma_more_names(parts, j, i);
    }
}

proof fn lemma_more_names(parts: Seq<Piece>, i: int, j: int)
    requires
        0 <= i < j <= parts.len(),
        parts[i] is Column,
    ensures
        named(parts.take(i)).len() < named(parts.take(j)).len(),
    decreases j - i,
{
    lemma_last_piece(parts, j - 1);
    if j - 1 > i {
        lemma_more_names(parts, i, j - 1);
    }
}

proof fn lemma_places_apart(columns: Seq<(String, Type)>, a: int, b: int)
    requires
        0 <= a < columns.len(),
        0 <= b < columns.len(),
        columns[a].1 != Type::Str,
        columns[b].1 != Type::Str,
        typed_before(columns, a) == typed_before(columns, b),
    ensures
        a == b,
{
    if a < b {
        lemma_typed_places(columns, b);
    } else if b < a {
        lemma_typed_places(columns, a);
    }
}

/// Whether a row's mark says that it has a match.
spec fn is_kept(made: Record) -> bool {
    as_map(made)[hidden()] == Value::Bool(true)
}

/// The row that the first `map` makes of a sure one.
spec fn mark_of(q: Asked, t: Tabled, row: Record, e: Expr, p: Parse) -> Record {
    marked(row, fit_at(q, t, row, e, p))
}

/// What is known of it.
proof fn lemma_mark_of(q: Asked, t: Tabled, row: Record, e: Expr, p: Parse)
    requires
        fits_row(q, t, row),
        t.stored == Map::<Text, Text>::empty(),
        regex_sure(q, t, row, e, p),
    ensures
        ({
            let made = mark_of(q, t, row, e, p);
            &&& unmarked(made) == row
            &&& fits_row(q, t, made)
            &&& reads_text(q, t, made, e)
            &&& text_at(q, t, made, e) == text_at(q, t, row, e)
            &&& as_map(made).contains_key(hidden())
            &&& as_map(made)[hidden()] == Value::Bool(fit_at(q, t, row, e, p))
            &&& is_kept(made) == fit_at(q, t, row, e, p)
        }),
{
    let fits = fit_at(q, t, row, e, p);
    lemma_unmarked(row, fits);
    lemma_marked_fits(q, t, row, fits);
}

/// Each column of a marked row is set to the value that the stage takes.
proof fn lemma_row_column(
    q: Asked,
    t: Tabled,
    row: Record,
    e: Expr,
    p: Parse,
    w: World,
    here: Scope,
    text: Term,
    fits: Predicate,
    set: Seq<(String, Term)>,
    columns: Seq<(String, Type)>,
    numbers: Seq<i64>,
    whole: Seq<Predicate>,
    c: int,
) -> (i: int)
    requires
        fits_row(q, t, row),
        t.stored == Map::<Text, Text>::empty(),
        regex_sure(q, t, row, e, p),
        regex_covered(p.parts@, p.flags@),
        text_at(q, t, row, e) is Ok,
        text_at(q, t, row, e)->Ok_0 is Str,
        terms_of(q.rows, p, text, fits, set, columns, numbers, whole),
        on_row(q, t, mark_of(q, t, row, e, p)).rows == q.rows,
        asks(on_row(q, t, mark_of(q, t, row, e, p)), w, here),
        has_mark(here, fit_at(q, t, row, e, p)),
        worth_any(w, text, here, fate(text_at(q, t, row, e))),
        0 <= c < columns.len(),
    ensures
        0 <= i < p.parts@.len(),
        p.parts@[i] is Column,
        named(p.parts@.take(i)).len() == c,
        worth_any(w, set[c].1, here, just(vals_at(q, t, row, e, p)[i])),
{
    let parts = p.parts@;
    let pattern = regex_of(parts, p.flags@);
    let case = regex_case(p.flags@);
    let f = text_at(q, t, row, e);
    let v = f->Ok_0;
    let found = matches_at(q, t, row, e, p);
    let made = mark_of(q, t, row, e, p);
    let two = on_row(q, t, made);
    let yes = fit_at(q, t, row, e, p);
    assert(v == Value::Str(meant(v)));
    lemma_reads_alike(p, meant(v));
    let i = lemma_column(p, columns, numbers, c);
    let n = numbers[c] as nat;
    let ty = columns[c].1;
    assert(set[c].0@ == columns[c].0@);
    assert(gives_column(q.rows, pattern, case, n, ty, text, set[c].1));
    lemma_group(v, pattern, case, n);
    let value = vals_at(q, t, row, e, p)[i];
    let may = if ty == Type::Str {
        if yes {
            first_group(fate(f), pattern, case, n)
        } else {
            just(Value::Str(Seq::empty()))
        }
    } else {
        if yes {
            read_of(two, f, pattern, case, n, ty)
        } else {
            just(Value::Missing)
        }
    };
    assert(worth_any(w, set[c].1, here, may));
    assert forall|g: Fate<Value>| #[trigger] may(g) implies just(value)(g) by {
        if yes {
            if ty == Type::Str {
                lemma_got_text(q, t, row, e, p, i);
                assert(first_group(fate(f), pattern, case, n) =~= just(
                    Value::Str(taken_text(found, n)),
                ));
            } else {
                lemma_got(q, t, row, e, p, i);
                let tok = Value::Str(trimmed_back(trimmed_front(taken_text(found, n))));
                assert(read_of(two, f, pattern, case, n, ty) == value_converted(
                    two,
                    just(tok),
                    Type::Str,
                    ty,
                ));
                assert(made == marked(row, true));
                assert(regex_value(two, parts, found[0], i)(g));
            }
        }
    }
    lemma_wider_worth_any(w, set[c].1, here, may, just(value));
    i
}

/// A row with some columns set by name is the row that the meaning sets them in.
proof fn lemma_set_row(
    t: Tabled,
    parts: Seq<Piece>,
    row: Record,
    got: Seq<Value>,
    values: Seq<Value>,
    n: nat,
)
    requires
        t.stored == Map::<Text, Text>::empty(),
        all_apart(named(parts)),
        n <= parts.len(),
        forall|i: int|
            0 <= i < parts.len() && #[trigger] parts[i] is Column ==> values[named(
                parts.take(i),
            ).len() as int] == got[i],
    ensures
        regex_row(t, parts, row, got, n) == picked_row(parts, row, values, n),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_set_row(t, parts, row, got, values, m);
        if let Piece::Column(name, _, _) = parts[n - 1] {
            lemma_name_there(parts, n - 1);
            lemma_last_piece(parts, n - 1);
            lemma_first_names(parts, n as int);
            let k = named(parts.take(n - 1)).len() as int;
            assert(named(parts.take(n as int))[k] == name@);
            assert(named(parts)[k] == name@);
            assert(doubled(named(parts)[k]) == name@);
        }
    }
}

/// What the last `map` makes of a marked row: one row, its columns set.
proof fn lemma_regex_last_row(
    q: Asked,
    t: Tabled,
    row: Record,
    e: Expr,
    p: Parse,
    w: World,
    sets: Seq<(Text, means_as::Term)>,
    drop: means_as::Naming,
    one: Tuple,
    here: Scope,
    text: Term,
    fits: Predicate,
    set: Seq<(String, Term)>,
    columns: Seq<(String, Type)>,
    numbers: Seq<i64>,
    whole: Seq<Predicate>,
)
    requires
        fits_row(q, t, row),
        t.stored == Map::<Text, Text>::empty(),
        regex_sure(q, t, row, e, p),
        regex_covered(p.parts@, p.flags@),
        all_apart(named(p.parts@)),
        text_at(q, t, row, e) is Ok,
        text_at(q, t, row, e)->Ok_0 is Str,
        terms_of(q.rows, p, text, fits, set, columns, numbers, whole),
        on_row(q, t, mark_of(q, t, row, e, p)).rows == q.rows,
        one.row == mark_of(q, t, row, e, p),
        asks(on_row(q, t, one.row), w, here),
        worth_any(w, text, here, fate(text_at(q, t, row, e))),
        sets.len() == set.len(),
        forall|c: int|
            0 <= c < set.len() ==> (#[trigger] sets[c]).0 == set[c].0@ && says_term(
                set[c].1.formal(),
                sets[c].1,
            ),
        drop.names == seq![hidden()],
        drop.like.len() == 0,
    ensures
        bared(mapped_row(w, sets, None, drop, one, here)) == Ok::<Seq<Record>, Stop>(
            seq![out_at(q, t, row, e, p)],
        ),
{
    let parts = p.parts@;
    let yes = fit_at(q, t, row, e, p);
    lemma_mark_of(q, t, row, e, p);
    lemma_column_there(one.row, hidden());
    assert(has_mark(here, yes));
    let vals = vals_at(q, t, row, e, p);
    let values = Seq::new(sets.len(), |c: int| vals[piece_of(parts, c)]);
    let vs = set_fates(w, sets, here);
    assert forall|c: int| 0 <= c < vs.len() implies #[trigger] vs[c] == Ok::<Value, Stop>(
        values[c],
    ) by {
        let i = lemma_row_column(
            q,
            t,
            row,
            e,
            p,
            w,
            here,
            text,
            fits,
            set,
            columns,
            numbers,
            whole,
            c,
        );
        assert(parts[i] is Column && named(parts.take(i)).len() == c);
        lemma_same_place(parts, i, piece_of(parts, c));
        assert(says_term(set[c].1.formal(), sets[c].1));
        assert(comes(w, sets[c].1, here, just(values[c])));
        reveal(outcomes::comes);
        assert(alike(here.part(c as nat), here));
    }
    lemma_all_there(vs, values);
    lemma_drops_mark(one.row, drop);
    assert forall|i: int|
        0 <= i < parts.len() && #[trigger] parts[i] is Column implies values[named(
        parts.take(i),
    ).len() as int] == vals[i] by {
        lemma_name_there(parts, i);
        let c = named(parts.take(i)).len() as int;
        lemma_column(p, columns, numbers, c);
        lemma_same_place(parts, i, piece_of(parts, c));
    }
    lemma_picked_over(parts, unmarked(one.row), values, parts.len());
    lemma_set_row(t, parts, row, vals, values, parts.len());
    assert(parts.take(parts.len() as int) =~= parts);
    assert(Seq::new(sets.len(), |k: int| (sets[k].0, values[k])) =~= Seq::new(
        named(parts).len(),
        |k: int| (named(parts)[k], values[k]),
    )) by {
        assert forall|k: int| 0 <= k < sets.len() implies (#[trigger] sets[k]).0 == named(
            parts,
        )[k] by {
            assert(set[k].0@ == columns[k].0@);
        }
    }
    let after = set_on(one.row, sets, None, drop, values);
    assert(after == out_at(q, t, row, e, p));
    assert(bare_rows(seq![Tuple { row: after, ..one }]) =~= seq![after]);
}

/// A text of a row, and what the meaning makes of it.
#[verifier::spinoff_prover]
proof fn lemma_at_text(
    q: Asked,
    t: Tabled,
    p: Parse,
    e: Expr,
    rows: Seq<Record>,
    n: int,
    f: Fate<Value>,
    g: Fate<Seq<Record>>,
)
    requires
        value_converted(
            on_row(q, t, rows[n]),
            value(on_row(q, t, rows[n]), e),
            type_of(on_row(q, t, rows[n]), e),
            Type::Str,
        )(f),
        regex_of_value(on_row(q, t, rows[n]), t, p, rows[n], f, g),
    ensures
        regex_at(q, t, p, e, rows)(n, g),
{
}

/// The meaning allows what a sure row comes to.
#[verifier::spinoff_prover]
proof fn lemma_row_allowed(
    q: Asked,
    t: Tabled,
    row: Record,
    e: Expr,
    p: Parse,
    rows: Seq<Record>,
    n: int,
)
    requires
        0 <= n < rows.len(),
        rows[n] == row,
        regex_sure(q, t, row, e, p),
        regex_covered(p.parts@, p.flags@),
    ensures
        regex_at(q, t, p, e, rows)(n, row_out(q, t, row, e, p)),
{
    let one = on_row(q, t, row);
    let f = text_at(q, t, row, e);
    let g = row_out(q, t, row, e, p);
    assert(reads_text(q, t, row, e));
    assert(is_alone(value(one, e), f));
    lemma_as_it_is(one, value(one, e), f);
    let may = crate::kql::meaning::values::converted(
        one,
        value(one, e),
        type_of(one, e),
        Type::Str,
    );
    assert(may(f));
    if let Ok(v) = f {
        let parts = p.parts@;
        let s = meant(v);
        lemma_reads_alike(p, s);
        let all = found_in(p, s)->0;
        if all.len() > 0 {
            lemma_row_takes(q, t, row, e, p);
        }
        let missed = regex_missed(t, p, row);
        assert(p.only ==> missed =~= Seq::empty());
        if all.len() == 0 {
            assert(!fit_at(q, t, row, e, p));
            assert(g == Ok::<Seq<Record>, Stop>(missed));
        } else {
            let got = got_at(q, t, row, e, p);
            assert(fit_at(q, t, row, e, p) == regex_all_read(parts, got));
            assert(g == Ok::<Seq<Record>, Stop>(
                if regex_all_read(parts, got) {
                    seq![regex_row(t, parts, row, got, parts.len())]
                } else {
                    missed
                },
            ));
        }
        assert(parses_regex(one, t, p, row, s, g));
        assert(v == Value::Str(s));
    }
    assert(on_row(q, t, rows[n]) == one);
    assert(regex_of_value(one, t, p, row, f, g));
    lemma_at_text(q, t, p, e, rows, n, f, g);
}

/// What a match gives a sure row is what the meaning takes of it.
proof fn lemma_row_takes(q: Asked, t: Tabled, row: Record, e: Expr, p: Parse)
    requires
        regex_sure(q, t, row, e, p),
        regex_covered(p.parts@, p.flags@),
        text_at(q, t, row, e) is Ok,
        matches_at(q, t, row, e, p).len() > 0,
    ensures
        regex_takes(
            on_row(q, t, row),
            p.parts@,
            matches_at(q, t, row, e, p)[0],
            got_at(q, t, row, e, p),
        ),
{
    let one = on_row(q, t, row);
    let parts = p.parts@;
    let all = matches_at(q, t, row, e, p);
    let got = got_at(q, t, row, e, p);
    assert forall|i: int| 0 <= i < parts.len() && #[trigger] parts[i] is Column implies regex_value(
        one,
        parts,
        all[0],
        i,
    )(Ok(got[i])) by {
        if parts[i] matches Piece::Column(_, Type::Str, _) {
            lemma_got_text(q, t, row, e, p, i);
        } else {
            lemma_got(q, t, row, e, p, i);
        }
    }
}

/// What the first `map` makes of one sure row.
proof fn lemma_first_row(
    q: Asked,
    t: Tabled,
    e: Expr,
    p: Parse,
    w: World,
    one: Tuple,
    here: Scope,
    text: Term,
    fits: Predicate,
    set: Seq<(String, Term)>,
    columns: Seq<(String, Type)>,
    numbers: Seq<i64>,
    whole: Seq<Predicate>,
    rule: Term,
    x: means_as::Term,
    nothing: means_as::Naming,
)
    requires
        regex_sure(q, t, one.row, e, p),
        regex_covered(p.parts@, p.flags@),
        fits_row(q, t, one.row),
        terms_of(q.rows, p, text, fits, set, columns, numbers, whole),
        tells_text(w, text, q, t, e),
        sees(q, w),
        t.stored == Map::<Text, Text>::empty(),
        bare(here) || asks(on_row(q, t, one.row), w, here),
        asks(on_row(q, t, one.row), w, here),
        says_term(rule.formal(), x),
        forall|y: means_as::Term| #[trigger]
            says_term(rule.formal(), y) ==> (y matches means_as::Term::Bool(b) && says(
                fits.formal(),
                *b,
            )),
        nothing.names.len() == 0,
        nothing.like.len() == 0,
    ensures
        bared(mapped_row(w, seq![(hidden(), x)], None, nothing, one, here)) == (match text_at(
            q,
            t,
            one.row,
            e,
        ) {
            Err(stop) => Err::<Seq<Record>, Stop>(stop),
            Ok(_) => Ok(seq![mark_of(q, t, one.row, e, p)]),
        }),
{
    let row = one.row;
    assert(reads_text(q, t, row, e));
    let fv = text_at(q, t, row, e);
    assert(is_alone(value(on_row(q, t, row), e), fv));
    assert(worth_any(w, text, here, fate(fv)));
    let told: Fate<Value> = match fv {
        Ok(_) => Ok(Value::Bool(fit_at(q, t, row, e, p))),
        Err(stop) => Err(stop),
    };
    if let Ok(_) = fv {
        lemma_row_test(q, t, row, e, p, w, here, text, fits, set, columns, numbers, whole);
        let may = truth(
            Ok(
                if fit_at(q, t, row, e, p) {
                    Truth::True
                } else {
                    Truth::False
                },
            ),
        );
        lemma_bool_worth_any(w, rule, fits, here, may);
        lemma_wider_worth_any(w, rule, here, told_value(may), fate(told));
    } else {
        lemma_stopped_test(q, t, row, e, p, w, here, text, fits, rule, columns, numbers, whole);
    }
    assert(comes(w, x, here, fate(told)));
    lemma_mark_map(w, x, nothing, one, here, told);
}

/// Whether a row is the mark of a row of these that has a text.
spec fn from_rows(q: Asked, t: Tabled, e: Expr, p: Parse, all: Seq<Record>, made: Record) -> bool {
    exists|n: int|
        0 <= n < all.len() && text_at(q, t, all[n], e) is Ok && #[trigger] mark_of(
            q,
            t,
            all[n],
            e,
            p,
        ) == made
}

/// What the first `map` makes of each row.
spec fn mark_rows(q: Asked, t: Tabled, e: Expr, p: Parse) -> spec_fn(Record) -> Seq<Record> {
    |r: Record|
        if text_at(q, t, r, e) is Ok {
            seq![mark_of(q, t, r, e, p)]
        } else {
            Seq::<Record>::empty()
        }
}

/// What the last one makes of each marked row.
spec fn put_rows(q: Asked, t: Tabled, e: Expr, p: Parse) -> spec_fn(Record) -> Seq<Record> {
    |m: Record| seq![out_at(q, t, unmarked(m), e, p)]
}

/// What the stage makes of each row.
spec fn out_rows(q: Asked, t: Tabled, e: Expr, p: Parse) -> spec_fn(Record) -> Seq<Record> {
    |r: Record|
        if text_at(q, t, r, e) is Err || (p.only && !fit_at(q, t, r, e, p)) {
            Seq::<Record>::empty()
        } else {
            seq![out_at(q, t, r, e, p)]
        }
}

/// Whether the rows of a list are each covered.
spec fn all_sure(q: Asked, t: Tabled, e: Expr, p: Parse, all: Seq<Record>) -> bool {
    forall|n: int|
        0 <= n < all.len() ==> fits_row(q, t, #[trigger] all[n]) && regex_sure(q, t, all[n], e, p)
}

/// The marked rows are marks of rows, and so are those that the filter leaves.
proof fn lemma_from_rows(q: Asked, t: Tabled, e: Expr, p: Parse, all: Seq<Record>)
    ensures
        ({
            let marks = flat(all, mark_rows(q, t, e, p));
            let left = flat(marks, sift_rows(p.only));
            &&& forall|j: int|
                0 <= j < marks.len() ==> from_rows(q, t, e, p, all, #[trigger] marks[j])
            &&& forall|j: int|
                0 <= j < left.len() ==> from_rows(q, t, e, p, all, #[trigger] left[j])
        }),
{
    let single = mark_rows(q, t, e, p);
    let sift = sift_rows(p.only);
    let marks = flat(all, single);
    let left = flat(marks, sift);
    assert forall|j: int| 0 <= j < marks.len() implies from_rows(
        q,
        t,
        e,
        p,
        all,
        #[trigger] marks[j],
    ) by {
        lemma_of_flat(all, single, j);
        let n = choose|n: int| 0 <= n < all.len() && #[trigger] single(all[n]).contains(marks[j]);
        assert(mark_of(q, t, all[n], e, p) == marks[j]);
    }
    assert forall|j: int| 0 <= j < left.len() implies from_rows(
        q,
        t,
        e,
        p,
        all,
        #[trigger] left[j],
    ) by {
        lemma_of_flat(marks, sift, j);
        let m = choose|m: int| 0 <= m < marks.len() && #[trigger] sift(marks[m]).contains(left[j]);
        assert(marks[m] == left[j]);
    }
}

/// Marked, sifted and set, the rows are what the stage makes of each.
#[verifier::spinoff_prover]
proof fn lemma_all_outs(
    q: Asked,
    t: Tabled,
    e: Expr,
    p: Parse,
    all: Seq<Record>,
    pick: spec_fn(int) -> Fate<Seq<Record>>,
)
    requires
        t.stored == Map::<Text, Text>::empty(),
        all_sure(q, t, e, p, all),
        forall|i: int| 0 <= i < all.len() ==> #[trigger] pick(i) == row_out(q, t, all[i], e, p),
    ensures
        each_row(all.len(), pick) == Ok::<Seq<Record>, Stop>(
            flat(flat(flat(all, mark_rows(q, t, e, p)), sift_rows(p.only)), put_rows(q, t, e, p)),
        ),
{
    let single = mark_rows(q, t, e, p);
    let sift = sift_rows(p.only);
    let put = put_rows(q, t, e, p);
    let per = out_rows(q, t, e, p);
    assert forall|j: int| 0 <= j < all.len() implies flat(
        flat(single(#[trigger] all[j]), sift),
        put,
    ) == per(all[j]) by {
        if text_at(q, t, all[j], e) is Ok {
            lemma_mark_of(q, t, all[j], e, p);
            let m = mark_of(q, t, all[j], e, p);
            lemma_flat_one(m, sift);
            if !p.only || is_kept(m) {
                lemma_flat_one(m, put);
            }
        }
    }
    lemma_flat_through(all, single, sift, put, per);
    assert forall|i: int| 0 <= i < all.len() implies #[trigger] pick(i) == Ok::<Seq<Record>, Stop>(
        per(all[i]),
    ) || (pick(i) == Err::<Seq<Record>, Stop>(Stop::Row) && per(all[i]).len() == 0) by {
        assert(regex_sure(q, t, all[i], e, p));
    }
    lemma_each_flat(all, per, pick);
}

/// What is made of one row alone.
proof fn lemma_flat_one(m: Record, make: spec_fn(Record) -> Seq<Record>)
    ensures
        flat(seq![m], make) == make(m),
{
    assert(seq![m].drop_last() =~= Seq::<Record>::empty());
    assert(flat(Seq::<Record>::empty(), make) =~= Seq::<Record>::empty());
    assert(flat(seq![m], make) =~= make(m));
}

/// The rows of the first `map` that the filter of `parse-where` leaves, and all without it.
#[verifier::spinoff_prover]
proof fn lemma_sifted(
    q: Asked,
    t: Tabled,
    e: Expr,
    p: Parse,
    w: World,
    all: Seq<Record>,
    marks: Tuples,
    mid: means_as::Plan,
    at: Scope,
)
    requires
        bare(at),
        t.stored == Map::<Text, Text>::empty(),
        forall|n: int|
            0 <= n < all.len() ==> fits_row(q, t, #[trigger] all[n]) && regex_sure(
                q,
                t,
                all[n],
                e,
                p,
            ),
        forall|j: int|
            0 <= j < marks.len() ==> from_rows(q, t, e, p, all, (#[trigger] marks[j]).row),
        p.only ==> mid is Filter && table(w, *mid->Filter_input, at.part(0).part(0)) == Ok::<
            Tuples,
            Stop,
        >(marks) && mid->Filter_condition == means_as::Predicate::Truth(
            means_as::Term::Field(hidden(), None),
        ),
        !p.only ==> table(w, mid, at.part(0)) == Ok::<Tuples, Stop>(marks),
    ensures
        table(w, mid, at.part(0)) is Ok,
        bare_rows(table(w, mid, at.part(0))->Ok_0) == flat(bare_rows(marks), sift_rows(p.only)),
{
    let sift = sift_rows(p.only);
    let came = table(w, mid, at.part(0));
    let marked_rows = bare_rows(marks);
    if p.only {
        if let means_as::Plan::Filter { input: under, condition } = mid {
            let may = |k: int|
                truth(
                    Ok(
                        if is_kept(marks[k].row) {
                            Truth::True
                        } else {
                            Truth::False
                        },
                    ),
                );
            assert forall|k: int| 0 <= k < marks.len() implies comes_to(
                w,
                condition,
                at.part(0).part(9).on(k as nat, (#[trigger] marks[k]).row),
                may(k),
            ) by {
                let here = at.part(0).part(9).on(k as nat, marks[k].row);
                assert(from_rows(q, t, e, p, all, marks[k].row));
                let n = choose|n: int|
                    0 <= n < all.len() && text_at(q, t, all[n], e) is Ok && #[trigger] mark_of(
                        q,
                        t,
                        all[n],
                        e,
                        p,
                    ) == marks[k].row;
                lemma_mark_of(q, t, all[n], e, p);
                lemma_column_there(marks[k].row, hidden());
                assert(has_mark(here, is_kept(marks[k].row)));
                lemma_mark_tells(w, here, is_kept(marks[k].row));
            }
            lemma_filter_comes_on(w, mid, at.part(0), may);
            let said = heard(w, condition, at.part(0).part(9), marks);
            let keep = |r: Record| is_kept(r);
            let good = |r: Record| true;
            let same = |r: Record| r;
            assert forall|k: int| 0 <= k < marks.len() implies good((#[trigger] marks[k]).row)
                && said[k] == Ok::<Truth, Stop>(
                if keep(marks[k].row) {
                    Truth::True
                } else {
                    Truth::False
                },
            ) by {
                assert(may(k)(said[k]));
            }
            lemma_sifted_flat(marks, said, keep, good, same);
            let each = |r: Record|
                if keep(r) {
                    seq![same(r)]
                } else {
                    Seq::<Record>::empty()
                };
            lemma_flat_alike(bare_rows(marks), each, sift);
            assert(bare_rows(came->Ok_0).map_values(same) =~= bare_rows(came->Ok_0));
        }
    } else {
        let same = |r: Record| r;
        lemma_all_flat(marked_rows, same);
        lemma_flat_alike(marked_rows, |r: Record| seq![same(r)], sift);
        assert(marked_rows.map_values(same) =~= marked_rows);
    }
}

spec fn sift_rows(only: bool) -> spec_fn(Record) -> Seq<Record> {
    |m: Record|
        if !only || is_kept(m) {
            seq![m]
        } else {
            Seq::<Record>::empty()
        }
}

/// Of the rows of a list each for its part, one after the other.
proof fn lemma_flat_through(
    all: Seq<Record>,
    first: spec_fn(Record) -> Seq<Record>,
    sift: spec_fn(Record) -> Seq<Record>,
    out: spec_fn(Record) -> Seq<Record>,
    per: spec_fn(Record) -> Seq<Record>,
)
    requires
        forall|j: int|
            0 <= j < all.len() ==> flat(flat(first(#[trigger] all[j]), sift), out) == per(all[j]),
    ensures
        flat(flat(flat(all, first), sift), out) == flat(all, per),
    decreases all.len(),
{
    if all.len() > 0 {
        let less = all.drop_last();
        let last = first(all.last());
        assert forall|j: int| 0 <= j < less.len() implies flat(
            flat(first(#[trigger] less[j]), sift),
            out,
        ) == per(less[j]) by {
            assert(less[j] == all[j]);
        }
        lemma_flat_through(less, first, sift, out, per);
        lemma_flat_more(flat(less, first), last, sift);
        lemma_flat_more(flat(flat(less, first), sift), flat(last, sift), out);
        assert(flat(flat(first(all[all.len() - 1]), sift), out) == per(all[all.len() - 1]));
    }
}

/// Rows that each make their own, or go with none, are one after the other what they make.
proof fn lemma_each_flat(
    rows: Seq<Record>,
    make: spec_fn(Record) -> Seq<Record>,
    f: spec_fn(int) -> Fate<Seq<Record>>,
)
    requires
        forall|i: int|
            0 <= i < rows.len() ==> #[trigger] f(i) == Ok::<Seq<Record>, Stop>(make(rows[i])) || (f(
                i,
            ) == Err::<Seq<Record>, Stop>(Stop::Row) && make(rows[i]).len() == 0),
    ensures
        each_row(rows.len(), f) == Ok::<Seq<Record>, Stop>(flat(rows, make)),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let m = (rows.len() - 1) as nat;
        let x = f(m as int);
        assert forall|i: int| 0 <= i < rows.drop_last().len() implies #[trigger] f(i) == Ok::<
            Seq<Record>,
            Stop,
        >(make(rows.drop_last()[i])) || (f(i) == Err::<Seq<Record>, Stop>(Stop::Row) && make(
            rows.drop_last()[i],
        ).len() == 0) by {
            assert(rows.drop_last()[i] == rows[i]);
        }
        lemma_each_flat(rows.drop_last(), make, f);
        if x == Err::<Seq<Record>, Stop>(Stop::Row) {
            assert(flat(rows, make) =~= flat(rows.drop_last(), make));
        }
    }
}

/// What the walk of a written pattern promises, of the terms that it writes.
pub(in crate::kql) proof fn lemma_regex_walks(
    k: Kql,
    from: Table,
    row0: Row,
    after: Kql,
    row1: Row,
    p: Parse,
    e: Expr,
    made: (Term, Type),
    text: Term,
    fits: Predicate,
    set: Seq<(String, Term)>,
    columns: Seq<(String, Type)>,
    to: Table,
)
    requires
        walks_term(k, row0, after, row1, e, made),
        row0.columns@ == from.columns@,
        row0.open == from.open,
        row0.side is None,
        row0.stands is None,
        row0.search is None,
        row0.aggregates is None,
        is_converted(after.s.follows().says().rows, made.0, made.1, Type::Str, text),
        p.of == Some(e),
        regex_terms(after.s.follows().says().rows, p, text, fits, set, columns),
        from.copies.keeps_none() ==> is_parsed(from, to, p.only, fits, set, columns),
    ensures
        walks_regex(k, from, after, to, p),
{
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, from, q, t), sees(q, w)]
        at_work(k, from, q, t) && sees(q, w) && covers_regex(q, t, p) implies carries(
        k,
        from,
        after,
        to,
        q,
        t,
        regex_made(q, t, p, p.of->0),
    ) by {
        lemma_regex_carries(
            k,
            from,
            row0,
            after,
            row1,
            p,
            e,
            made,
            text,
            fits,
            set,
            columns,
            to,
            q,
            w,
            t,
        );
    }
}

proof fn lemma_regex_carries(
    k: Kql,
    from: Table,
    row0: Row,
    after: Kql,
    row1: Row,
    p: Parse,
    e: Expr,
    made: (Term, Type),
    text: Term,
    fits: Predicate,
    set: Seq<(String, Term)>,
    columns: Seq<(String, Type)>,
    to: Table,
    q: Asked,
    w0: World,
    t: Tabled,
)
    requires
        walks_term(k, row0, after, row1, e, made),
        row0.columns@ == from.columns@,
        row0.open == from.open,
        row0.side is None,
        row0.stands is None,
        row0.search is None,
        row0.aggregates is None,
        is_converted(after.s.follows().says().rows, made.0, made.1, Type::Str, text),
        p.of == Some(e),
        regex_terms(after.s.follows().says().rows, p, text, fits, set, columns),
        from.copies.keeps_none() ==> is_parsed(from, to, p.only, fits, set, columns),
        at_work(k, from, q, t),
        sees(q, w0),
        covers_regex(q, t, p),
    ensures
        carries(k, from, after, to, q, t, regex_made(q, t, p, e)),
{
    let parts = p.parts@;
    let u = regex_made(q, t, p, e);
    crate::kql::sourced::lemma_at_hand(k, q);
    assert(reads_table(k, row0, q, t));
    let some = choose|row: Record| fits_row(q, t, row) && #[trigger] regex_sure(q, t, row, e, p);
    assert(reads_text(q, t, some, e));
    lemma_tells_text(k, row0, after, row1, e, made, text, q, t, w0);
    assert forall|i: int| 0 <= i < parts.len() implies (#[trigger] parts[i] matches Piece::Column(
        _,
        read,
        declared,
    ) ==> read == declared) by {}
    if had_room(k, after) {
        lemma_types_named(parts);
        lemma_piece_columns(t.columns, parts, known(columns), parts.len());
        assert(parts.take(parts.len() as int) =~= parts);
        crate::kql::staged::lemma_at_work_on(k, after, from, q, t);
        assert(at_work(after, to, q, u));
        if stands(k, from, q, t) {
            let plans = after.s.named();
            crate::kql::staged::lemma_more_named(from.plan.formal(), k.s.named(), plans, q, t);
            let (j, r) = (from.plan.formal(), to.plan.formal());
            assert forall|w: World, last: means_as::Plan, at: Scope|
                says_plan(r, last) && runs(q, w, plans) && stood(u, at) implies #[trigger] gives_so(
                q,
                u,
                w,
                last,
                at,
            ) by {
                crate::kql::frame::lemma_fewer_plans(k.s.named(), plans, w);
                lemma_tells_text(k, row0, after, row1, e, made, text, q, t, w);
                lemma_regex_here(q, t, e, p, w, plans, j, r, fits, set, columns, text, last, at);
            }
            reveal(gives);
        }
    }
}

/// What the first `map` gives: each row that has a text, marked.
#[verifier::spinoff_prover]
proof fn lemma_marks_made(
    q: Asked,
    t: Tabled,
    e: Expr,
    p: Parse,
    w: World,
    all: Seq<Record>,
    text: Term,
    fits: Predicate,
    set: Seq<(String, Term)>,
    columns: Seq<(String, Type)>,
    numbers: Seq<i64>,
    whole: Seq<Predicate>,
    first: means_as::Plan,
    rule: Term,
    x: means_as::Term,
    nothing: means_as::Naming,
    at: Scope,
)
    requires
        bare(at),
        sees(q, w),
        t.stored == Map::<Text, Text>::empty(),
        regex_covered(p.parts@, p.flags@),
        all_apart(named(p.parts@)),
        all_sure(q, t, e, p, all),
        terms_of(q.rows, p, text, fits, set, columns, numbers, whole),
        tells_text(w, text, q, t, e),
        first matches means_as::Plan::Map { input, set: ones, keep, drop } && ones == seq![
            (hidden(), x),
        ] && keep is None && drop == nothing && (table(w, *input, at.part(0)) matches Ok(rows)
            && bare_rows(rows) == all),
        says_term(rule.formal(), x),
        forall|y: means_as::Term| #[trigger]
            says_term(rule.formal(), y) ==> (y matches means_as::Term::Bool(b) && says(
                fits.formal(),
                *b,
            )),
        nothing.names.len() == 0,
        nothing.like.len() == 0,
    ensures
        table(w, first, at) matches Ok(marks) && bare_rows(marks) == flat(
            all,
            mark_rows(q, t, e, p),
        ),
{
    lemma_map_each(w, first, at);
    let rows = table(w, *first->Map_input, at.part(0))->Ok_0;
    let ones = first->Map_set;
    let f = |i: int|
        mapped_row(w, ones, None, nothing, rows[i], at.part(9).on(i as nat, rows[i].row));
    let g = |i: int|
        match text_at(q, t, all[i], e) {
            Err(stop) => Err::<Seq<Record>, Stop>(stop),
            Ok(_) => Ok(seq![mark_of(q, t, all[i], e, p)]),
        };
    assert forall|i: int| 0 <= i < rows.len() implies (#[trigger] g(i)) == bared(f(i)) by {
        let here = at.part(9).on(i as nat, rows[i].row);
        assert(all[i] == rows[i].row);
        lemma_first_row(
            q,
            t,
            e,
            p,
            w,
            rows[i],
            here,
            text,
            fits,
            set,
            columns,
            numbers,
            whole,
            rule,
            x,
            nothing,
        );
    }
    lemma_bare_each(rows.len(), f, g, |r: Record| true);
    let single = mark_rows(q, t, e, p);
    assert forall|i: int| 0 <= i < all.len() implies #[trigger] g(i) == Ok::<Seq<Record>, Stop>(
        single(all[i]),
    ) || (g(i) == Err::<Seq<Record>, Stop>(Stop::Row) && single(all[i]).len() == 0) by {
        assert(regex_sure(q, t, all[i], e, p));
    }
    lemma_each_flat(all, single, g);
    assert(bared(table(w, first, at)) == each_row(rows.len(), g));
}

/// What the last `map` gives of marked rows: each with its columns, without the mark.
#[verifier::spinoff_prover]
proof fn lemma_outs_made(
    q: Asked,
    t: Tabled,
    e: Expr,
    p: Parse,
    w: World,
    all: Seq<Record>,
    text: Term,
    fits: Predicate,
    set: Seq<(String, Term)>,
    columns: Seq<(String, Type)>,
    numbers: Seq<i64>,
    whole: Seq<Predicate>,
    left: Tuples,
    last: means_as::Plan,
    at: Scope,
)
    requires
        bare(at),
        sees(q, w),
        t.stored == Map::<Text, Text>::empty(),
        regex_covered(p.parts@, p.flags@),
        all_apart(named(p.parts@)),
        all_sure(q, t, e, p, all),
        terms_of(q.rows, p, text, fits, set, columns, numbers, whole),
        tells_text(w, text, q, t, e),
        last matches means_as::Plan::Map { input, set: sets, keep, drop } && keep is None
            && drop.names == seq![hidden()] && drop.like.len() == 0 && sets.len() == set.len() && (
        forall|c: int|
            0 <= c < set.len() ==> (#[trigger] sets[c]).0 == set[c].0@ && says_term(
                set[c].1.formal(),
                sets[c].1,
            )) && table(w, *input, at.part(0)) == Ok::<Tuples, Stop>(left),
        forall|j: int| 0 <= j < left.len() ==> from_rows(q, t, e, p, all, (#[trigger] left[j]).row),
    ensures
        table(w, last, at) matches Ok(out) && bare_rows(out) == flat(
            bare_rows(left),
            put_rows(q, t, e, p),
        ),
{
    lemma_map_each(w, last, at);
    let put = put_rows(q, t, e, p);
    let (sets, drop) = (last->Map_set, last->Map_drop);
    let fl = |j: int|
        mapped_row(w, sets, None, drop, left[j], at.part(9).on(j as nat, left[j].row));
    let gl = |j: int| Ok::<Seq<Record>, Stop>(put(bare_rows(left)[j]));
    assert forall|j: int| 0 <= j < left.len() implies #[trigger] gl(j) == bared(fl(j)) by {
        let here = at.part(9).on(j as nat, left[j].row);
        assert(from_rows(q, t, e, p, all, left[j].row));
        let n = choose|n: int|
            0 <= n < all.len() && text_at(q, t, all[n], e) is Ok && #[trigger] mark_of(
                q,
                t,
                all[n],
                e,
                p,
            ) == left[j].row;
        let row = all[n];
        lemma_mark_of(q, t, row, e, p);
        assert(asks(on_row(q, t, left[j].row), w, here));
        assert(reads_text(q, t, left[j].row, e));
        let fv = text_at(q, t, row, e);
        assert(is_alone(value(on_row(q, t, left[j].row), e), fv));
        assert(worth_any(w, text, here, fate(fv)));
        lemma_regex_last_row(
            q,
            t,
            row,
            e,
            p,
            w,
            sets,
            drop,
            left[j],
            here,
            text,
            fits,
            set,
            columns,
            numbers,
            whole,
        );
        assert(bare_rows(left)[j] == left[j].row);
    }
    lemma_bare_each(left.len(), fl, gl, |r: Record| true);
    lemma_each_flat(bare_rows(left), put, gl);
    assert(bared(table(w, last, at)) == each_row(left.len(), gl));
}

/// The plans give what the stage allows, at one place.
#[verifier::spinoff_prover]
proof fn lemma_regex_here(
    q: Asked,
    t: Tabled,
    e: Expr,
    p: Parse,
    w: World,
    plans: Seq<(Text, formal::Json)>,
    from: formal::Json,
    to: formal::Json,
    fits: Predicate,
    set: Seq<(String, Term)>,
    columns: Seq<(String, Type)>,
    text: Term,
    last: means_as::Plan,
    at: Scope,
)
    requires
        stood(regex_made(q, t, p, e), at),
        runs(q, w, plans),
        sees(q, w),
        t.stored == Map::<Text, Text>::empty(),
        covers_regex(q, t, p),
        p.of == Some(e),
        gives(from, plans, q, t),
        is_made_in_steps(from, to, p.only, fits, set),
        regex_terms(q.rows, p, text, fits, set, columns),
        tells_text(w, text, q, t, e),
        says_plan(to, last),
    ensures
        gives_so(q, regex_made(q, t, p, e), w, last, at),
{
    reveal(gives);
    let (numbers, whole) = choose|numbers: Seq<i64>, whole: Seq<Predicate>|
        {
            &&& #[trigger] tells_test(
                q.rows,
                regex_of(p.parts@, p.flags@),
                regex_case(p.flags@),
                columns,
                numbers,
                text,
                fits,
                whole,
            )
            &&& numbers.len() == columns.len()
            &&& forall|i: int|
                0 <= i < p.parts@.len() && #[trigger] p.parts@[i] is Column ==> numbers[named(
                    p.parts@.take(i),
                ).len() as int] == regex_count(p.parts@, i as nat) + 1
            &&& forall|c: int|
                0 <= c < columns.len() ==> {
                    &&& (#[trigger] set[c]).0@ == columns[c].0@
                    &&& numbers[c] >= 0 ==> gives_column(
                        q.rows,
                        regex_of(p.parts@, p.flags@),
                        regex_case(p.flags@),
                        numbers[c] as nat,
                        columns[c].1,
                        text,
                        set[c].1,
                    )
                }
        };
    assert(terms_of(q.rows, p, text, fits, set, columns, numbers, whole));
    let of = choose|of: Steps| #[trigger] are_steps(from, to, p.only, fits, set, of);
    lemma_replaces(to, of.mid, set, of.drop, last);
    if let means_as::Plan::Map { input: mid, set: sets, keep, drop } = last {
        assert(drop.names =~= seq![hidden()]);
        let (first, first_at) = if p.only {
            (*mid->Filter_input, at.part(0).part(0))
        } else {
            (*mid, at.part(0))
        };
        lemma_map_read(of.first, from, of.one, first);
        if let means_as::Plan::Map { input, set: ones, keep: none, drop: nothing } = first {
            let x = ones[0].1;
            let rule = of.one[0].1;
            assert(says_term(rule.formal(), x));
            assert(ones =~= seq![(hidden(), x)]);
            let source = table(w, *input, first_at.part(0));
            assert(gives_so(q, t, w, *input, first_at.part(0)));
            lemma_map_each(w, first, first_at);
            match source {
                Err(stop) => {
                    assert((t.may)(Err::<Seq<Record>, Stop>(stop)));
                    assert(table(w, first, first_at) == Err::<Tuples, Stop>(stop));
                    if p.only {
                        if let means_as::Plan::Filter { input: under, condition } = *mid {
                            lemma_filter_comes_on(
                                w,
                                *mid,
                                at.part(0),
                                |k: int| truth(Ok(Truth::True)),
                            );
                        }
                    }
                    lemma_map_each(w, last, at);
                },
                Ok(rows) => {
                    let all = bare_rows(rows);
                    assert(all_sure(q, t, e, p, all));
                    lemma_marks_made(
                        q,
                        t,
                        e,
                        p,
                        w,
                        all,
                        text,
                        fits,
                        set,
                        columns,
                        numbers,
                        whole,
                        first,
                        rule,
                        x,
                        nothing,
                        first_at,
                    );
                    lemma_from_rows(q, t, e, p, all);
                    let marks = table(w, first, first_at)->Ok_0;
                    assert forall|j: int| 0 <= j < marks.len() implies from_rows(
                        q,
                        t,
                        e,
                        p,
                        all,
                        (#[trigger] marks[j]).row,
                    ) by {
                        assert(bare_rows(marks)[j] == marks[j].row);
                    }
                    lemma_sifted(q, t, e, p, w, all, marks, *mid, at);
                    let left = table(w, *mid, at.part(0))->Ok_0;
                    assert forall|j: int| 0 <= j < left.len() implies from_rows(
                        q,
                        t,
                        e,
                        p,
                        all,
                        (#[trigger] left[j]).row,
                    ) by {
                        assert(bare_rows(left)[j] == left[j].row);
                    }
                    lemma_outs_made(
                        q,
                        t,
                        e,
                        p,
                        w,
                        all,
                        text,
                        fits,
                        set,
                        columns,
                        numbers,
                        whole,
                        left,
                        last,
                        at,
                    );
                    let pick = |i: int| row_out(q, t, all[i], e, p);
                    lemma_all_outs(q, t, e, p, all, pick);
                    lemma_allowed(q, t, e, p, all, pick);
                },
            }
        }
    }
}

/// What the rows come to, each for itself, is what the stage allows, and its rows are rows
/// of its columns.
proof fn lemma_allowed(
    q: Asked,
    t: Tabled,
    e: Expr,
    p: Parse,
    all: Seq<Record>,
    pick: spec_fn(int) -> Fate<Seq<Record>>,
)
    requires
        (t.may)(Ok(all)),
        all_fit(q, t, all),
        covers_regex(q, t, p),
        p.of == Some(e),
        forall|i: int| 0 <= i < all.len() ==> #[trigger] pick(i) == row_out(q, t, all[i], e, p),
        t.stored == Map::<Text, Text>::empty(),
    ensures
        (regex_made(q, t, p, e).may)(each_row(all.len(), pick)),
        each_row(all.len(), pick) matches Ok(out) ==> all_fit(q, regex_made(q, t, p, e), out),
{
    let u = regex_made(q, t, p, e);
    let good = |r: Record| fits_row(q, u, r);
    assert forall|i: int| 0 <= i < all.len() implies ((#[trigger] pick(i)) matches Ok(more)
        ==> forall|j: int| 0 <= j < more.len() ==> good(#[trigger] more[j])) by {
        assert(fits_row(q, t, all[i]));
        lemma_row_fits(q, t, all[i], e, p);
    }
    lemma_all_good(all.len(), pick, good);
    assert forall|i: int| 0 <= i < all.len() implies regex_at(q, t, p, e, all)(
        i,
        #[trigger] pick(i),
    ) by {
        assert(regex_sure(q, t, all[i], e, p));
        lemma_row_allowed(q, t, all[i], e, p, all, i);
    }
    assert(picks(all.len(), regex_at(q, t, p, e, all), pick, each_row(all.len(), pick)));
    assert(regex_rows(q, t, p, e)(all)(each_row(all.len(), pick)));
}

// ------------------------------------------------------------------ that it covers something
/// The name of a column's piece.
spec fn name_of(piece: Piece) -> Text {
    match piece {
        Piece::Column(name, _, _) => name@,
        _ => Seq::empty(),
    }
}

/// The pattern `"n=" a b:long`, without flags.
spec fn is_mixed(p: Parse) -> bool {
    &&& p.regex
    &&& p.flags@.len() == 0
    &&& p.parts@.len() == 3
    &&& p.parts@[0] matches Piece::Text(t) && t@ == "n="@ && text_groups(t@) == Some(0nat)
    &&& p.parts@[1] matches Piece::Column(a, read, declared) && read == Type::Str && declared
        == Type::Str && doubled(a@) == a@
    &&& p.parts@[2] matches Piece::Column(b, read, declared) && read == Type::Long && declared
        == Type::Long && doubled(b@) == b@
    &&& name_of(p.parts@[1]) != name_of(p.parts@[2])
}

/// A row with a column of a text that has one match, whose group for the `long` column is
/// `5`, is sure. What the profile's row of the conversion gives of `5` is a premise.
proof fn check_a_regex_column_is_covered(
    q: Asked,
    t: Tabled,
    row: Record,
    e: Expr,
    p: Parse,
    name: Text,
    s: Text,
    found: Match,
    five: Value,
)
    requires
        is_mixed(p),
        found_in(p, s) == Some(seq![found]),
        numbered_group(found, 2) == Some("5"@),
        !unicode_space('5'),
        there(five),
        // `5` is also what the meaning reads of the text itself, where it reads it.
        read_constant(Type::Str, Type::Long, Value::Str("5"@)) matches Some(w) ==> w == five,
        reads_argument(q, t, Type::Str, Type::Long),
        forall|g: Fate<Value>| #[trigger]
            value_converted(on_row(q, t, row), just(Value::Str("5"@)), Type::Str, Type::Long)(g)
                <==> g == Ok::<Value, Stop>(five),
        e.says matches Says::Name(n) && n.text@ == name,
        name != hidden(),
        doubled(name) == name,
        meaning_found(t.columns, name) == Some(Type::Str),
        q.names.contains(name),
        t.stored == Map::<Text, Text>::empty(),
        in_order(row),
        !as_map(row).contains_key(hidden()),
        as_map(row).contains_key(name),
        as_map(row)[name] == Value::Str(s),
    ensures
        regex_sure(q, t, row, e, p),
{
    let parts = p.parts@;
    let v = Value::Str(s);
    check_a_column_is_covered(q, t, row, e, name);
    lemma_column_read(q, t, row, e, name);
    assert(is_alone(value(on_row(q, t, row), e), Ok(v)));
    assert(text_at(q, t, row, e) == Ok::<Value, Stop>(v));
    assert(meant(v) == s);
    assert(regex_count(parts, 0) == 0);
    assert(regex_count(parts, 1) == 0);
    assert(regex_count(parts, 2) == 1);
    let five_text = "5"@;
    reveal_strlit("5");
    assert(five_text[0] == '5' && five_text.last() == '5');
    assert(trimmed_front(five_text) == five_text);
    assert(trimmed_back(five_text) == five_text);
    let tok = Value::Str(five_text);
    let may = just(tok);
    let (a, b) = (on_row(q, t, marked(row, true)), on_row(q, t, row));
    let from = type_name(Type::Str) + "::"@ + type_name(Type::Long);
    assert(by_box(a, from, seq![may]) =~= by_box(b, from, seq![may]));
    assert(by_row(a, "conversion"@, from, seq![may]) =~= by_row(b, "conversion"@, from, seq![may]));
    assert(value_converted(a, may, Type::Str, Type::Long) =~= value_converted(
        b,
        may,
        Type::Str,
        Type::Long,
    ));
    assert forall|i: int|
        0 <= i < parts.len() && (#[trigger] parts[i] matches Piece::Column(_, ty, _) && ty
            != Type::Str) implies converts_once(q, t, row, parts, found, i) by {
        assert(i == 2);
        assert(only_value(regex_value(b, parts, found, i), five));
        assert(only_value(regex_value(a, parts, found, i), five));
    }
}

/// So is a table whose only rows are that one.
proof fn check_a_regex_table_is_covered(q: Asked, t: Tabled, row: Record, e: Expr, p: Parse)
    requires
        is_mixed(p),
        p.of == Some(e),
        fits_row(q, t, row),
        regex_sure(q, t, row, e, p),
        forall|rows: Seq<Record>| #[trigger] (t.may)(Ok(rows)) ==> rows == seq![row],
    ensures
        covers_regex(q, t, p),
{
    let parts = p.parts@;
    reveal_with_fuel(named, 4);
    assert(parts.drop_last().drop_last() =~= seq![parts[0]]);
    assert(parts.drop_last().drop_last().drop_last() =~= Seq::empty());
    assert(named(parts) =~= seq![name_of(parts[1]), name_of(parts[2])]);
}

} // verus!
