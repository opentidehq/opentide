//! `parse` and `parse-where` (#5243): the lowering of a stage that reads columns out of a text
//! makes the rows that KQL's meaning allows.
//!
//! What is covered is a pattern of texts, `*`s and columns of a text, over a `string` that
//! comes to one outcome at a row, as a column does: the module reads it once for the test
//! and once for each column. The module keeps the test in a column of its own for a while
//! ([`hidden`]), so the rows may have none of that name, and what is read may not change by it.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use super::staged::typed_split;
use opentide_semantics::env::{Fate, Scope, Site, Stop, Table as Tuples, Tuple, as_map, each_row};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table, term};
use opentide_semantics::module as means_as;
use opentide_semantics::nodes::{names_it, staying};
use opentide_semantics::truth::Truth;
use opentide_semantics::value::{Record, Text, Value, column, in_order, one, over, with};
use vstd::prelude::*;

use super::Kql;
use super::extended::{bared, lemma_bare_each, lemma_set_fits};
use super::frame::{
    asked, covered, goes_on, had_room, is_converted, known, lemma_given_here, means_term,
    walks_term,
};
use super::meaning::tables::on_row;
use super::meaning::tables::parsed::{
    as_declared, has_match, is_cut, is_match, parse_at, parse_rows, parses, piece_columns,
    read_nothing, read_piece, sets_piece, sets_read, with_pieces,
};
use super::meaning::tables::rows::{picks, row_by_row, set_value, then};
use super::meaning::tables::shapes::set_columns;
use super::meaning::texts::text_of as meant;
use super::meaning::values::asks;
use super::meaning::{Asked, Tabled, constant, found, type_of, value};
use super::narrowed::lemma_one_each;
use super::parse::names_texts;
use super::patterned::{
    all_plain, fate, fitting, holds_columns, lemma_captures, lemma_last_piece, lemma_tests, named,
    pattern_of, taken, taken_of, takes_group, tests_fit, truth,
};
use super::renamed::lemma_all_there;
use super::scalar::Row;
use super::sourced::lemma_map_read;
use super::staged::{
    after_stage, all_fit, at_work, bare, bare_rows, carries, fits_row, gives, gives_so, lemma_fits,
    reads_table, runs, sees, stands, walks_stage,
};
use super::texts::reads::lemma_text_worth;
use super::tree::{Does, Expr, Parse, Piece, Says, Stage};
use super::types::{Table, Type};
use crate::cql::flow::maps::lemma_replaces;
use crate::esql::value::doubled;
use crate::form::{Plan, Predicate, Term, Value as _};
use crate::made::nodes::is_node;
use crate::made::{cases_say, each as each_name, each_pair, says, says_plan, says_term};
use crate::told::applied::{
    lemma_column_there, lemma_filter_in_order, lemma_less_map, lemma_same_columns,
    lemma_with_in_order, lemma_with_map, less,
};
use crate::told::exact::{comes_to, heard, lemma_filter_comes_on, lemma_wider, may_be, sifted};
use crate::told::outcomes::drafts::{
    lemma_bool_worth_any, lemma_choose_worth_any, lemma_wider_worth_any,
};
use crate::told::outcomes::{
    self, Comes, chooses, chosen, comes, just, lemma_truth_of_comes, told_truth, told_value,
    worth_any,
};
use crate::told::rows::{lemma_map_each, mapped, set_fates, set_on};
use crate::told::{alike, lemma_each};

verus! {

// ------------------------------------------------------------------ what is covered
/// The column that says for a while whether a row's text has a match.
pub(in crate::kql) open spec fn hidden() -> Text {
    "parse::fits"@
}

/// Whether an expression is covered at a row and comes to one text there, or to one stop.
pub(in crate::kql) open spec fn reads_text(q: Asked, t: Tabled, row: Record, e: Expr) -> bool {
    let one = on_row(q, t, row);
    &&& covered(one, e)
    &&& type_of(one, e) == Type::Str
    &&& constant(one, e) is None
    &&& exists|f: Fate<Value>| is_alone(value(one, e), f)
}

/// Whether this is the one outcome, and no value but a text.
pub(in crate::kql) open spec fn is_alone(may: Comes, f: Fate<Value>) -> bool {
    &&& may(f)
    &&& f matches Ok(v) ==> v is Str
    &&& forall|g: Fate<Value>| #[trigger] may(g) ==> g == f
}

/// The row with the test beside its own columns.
pub(in crate::kql) open spec fn marked(row: Record, fits: bool) -> Record {
    with(row, hidden(), Value::Bool(fits))
}

/// Whether the text is the same with that column and without it, which the row has not.
pub(in crate::kql) open spec fn covers_text(q: Asked, t: Tabled, row: Record, e: Expr) -> bool {
    &&& !as_map(row).contains_key(hidden())
    &&& reads_text(q, t, row, e)
    &&& forall|fits: bool|
        reads_text(q, t, #[trigger] marked(row, fits), e) && value(
            on_row(q, t, marked(row, fits)),
            e,
        ) == value(on_row(q, t, row), e)
}

/// Whether the columns of a pattern are each of a name of its own.
pub(in crate::kql) open spec fn all_apart(names: Seq<Text>) -> bool {
    &&& forall|i: int, j: int|
        0 <= i < j < names.len() ==> #[trigger] names[i] != #[trigger] names[j]
    &&& forall|i: int| 0 <= i < names.len() ==> doubled(#[trigger] names[i]) == names[i]
}

/// Whether a pattern is covered, whatever is read.
pub(in crate::kql) open spec fn is_simple(p: Parse) -> bool {
    &&& !p.regex
    &&& p.flags@.len() == 0
    &&& 0 < p.parts@.len() < i64::MAX
    &&& all_plain(p.parts@)
    &&& all_apart(named(p.parts@))
}

/// Whether the proof covers a `parse` over the rows of a table: over each that may come, and
/// over some row at all, for a table may be empty and the walk is the same.
pub(in crate::kql) open spec fn covers_parse(q: Asked, t: Tabled, p: Parse) -> bool {
    &&& is_simple(p)
    &&& p.of matches Some(e) && {
        &&& exists|row: Record| fits_row(q, t, row) && #[trigger] covers_text(q, t, row, e)
        &&& forall|rows: Seq<Record>, i: int|
            (t.may)(Ok(rows)) && all_fit(q, t, rows) && 0 <= i < rows.len() ==> covers_text(
                q,
                t,
                #[trigger] rows[i],
                e,
            )
    }
}

/// What the text comes to at a row.
pub(in crate::kql) open spec fn text_at(q: Asked, t: Tabled, row: Record, e: Expr) -> Fate<Value> {
    choose|f: Fate<Value>| is_alone(value(on_row(q, t, row), e), f)
}

/// Whether it has a match.
pub(in crate::kql) open spec fn fits_at(
    q: Asked,
    t: Tabled,
    row: Record,
    e: Expr,
    p: Parse,
) -> bool {
    text_at(q, t, row, e) matches Ok(v) && has_match(meant(v), p.parts@, p.relaxed)
}

// ------------------------------------------------------------------ the row that is made
/// A row with the columns of the first `n` pieces, each what the expression takes of a text.
pub(in crate::kql) open spec fn filled(parts: Seq<Piece>, s: Text, row: Record, n: nat) -> Record
    decreases n,
{
    if 0 < n <= parts.len() {
        let before = filled(parts, s, row, (n - 1) as nat);
        match parts[n - 1] {
            Piece::Column(name, _, _) => with(
                before,
                name@,
                Value::Str(taken(parts, named(parts.take(n - 1)).len() as int, s)),
            ),
            _ => before,
        }
    } else {
        row
    }
}

/// The same columns, one for each name.
pub(in crate::kql) open spec fn columns_taken(parts: Seq<Piece>, s: Text, n: nat) -> Record {
    Seq::new(n, |k: int| (named(parts)[k], Value::Str(taken(parts, k, s))))
}

/// The names of the first pieces are the first names.
proof fn lemma_first_names(parts: Seq<Piece>, n: int)
    requires
        0 <= n <= parts.len(),
    ensures
        named(parts.take(n)).len() <= named(parts).len(),
        named(parts.take(n)) == named(parts).take(named(parts.take(n)).len() as int),
    decreases parts.len() - n,
{
    let less = named(parts.take(n));
    if n == parts.len() {
        assert(parts.take(n) =~= parts);
        assert(less =~= less.take(less.len() as int));
    } else {
        lemma_first_names(parts, n + 1);
        lemma_last_piece(parts, n);
        let more = named(parts.take(n + 1));
        assert(less =~= more.take(less.len() as int));
        assert(less =~= named(parts).take(less.len() as int));
    }
}

/// It is what a `map` of them makes.
proof fn lemma_filled_over(parts: Seq<Piece>, s: Text, row: Record, n: nat)
    requires
        n <= parts.len(),
    ensures
        filled(parts, s, row, n) == over(
            row,
            columns_taken(parts, s, named(parts.take(n as int)).len()),
        ),
    decreases n,
{
    let all = columns_taken(parts, s, named(parts.take(n as int)).len());
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_filled_over(parts, s, row, m);
        lemma_last_piece(parts, m as int);
        lemma_first_names(parts, n as int);
        let k = named(parts.take(m as int)).len();
        if let Piece::Column(name, _, _) = parts[n - 1] {
            assert(all.drop_last() =~= columns_taken(parts, s, k));
            assert(named(parts.take(n as int))[k as int] == name@);
            assert(all.last() == (name@, Value::Str(taken(parts, k as int, s))));
        }
    } else {
        assert(parts.take(0).len() == 0);
        assert(all =~= Seq::empty());
    }
}

/// It is what KQL says of the match that the expression finds, or of none, and has its texts.
proof fn lemma_filled_means(
    q: Asked,
    t: Tabled,
    parts: Seq<Piece>,
    s: Text,
    relaxed: bool,
    of: Option<Seq<Text>>,
    row: Record,
    n: nat,
)
    requires
        n <= parts.len(),
        all_plain(parts),
        all_apart(named(parts)),
        t.stored == Map::<Text, Text>::empty(),
        fits_row(q, t, row),
        of is None ==> forall|k: int| #[trigger] taken(parts, k, s) == Seq::<char>::empty(),
        of matches Some(of) ==> forall|i: int|
            0 <= i < parts.len() && #[trigger] parts[i] is Column ==> taken(
                parts,
                named(parts.take(i)).len() as int,
                s,
            ) == of[i],
    ensures
        with_pieces(q, t, parts, relaxed, row, of, n, filled(parts, s, row, n)),
        fits_row(
            q,
            Tabled { columns: piece_columns(t.columns, parts, n), ..t },
            filled(parts, s, row, n),
        ),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_filled_means(q, t, parts, s, relaxed, of, row, m);
        let before = filled(parts, s, row, m);
        assert(super::patterned::is_plain(parts[m as int]));
        if let Piece::Column(name, read, declared) = parts[n - 1] {
            let k = named(parts.take(m as int)).len();
            let v = Value::Str(taken(parts, k as int, s));
            lemma_last_piece(parts, m as int);
            lemma_first_names(parts, n as int);
            assert(named(parts)[k as int] == name@) by {
                assert(named(parts.take(n as int))[k as int] == name@);
            }
            assert(doubled(name@) == name@);
            lemma_set_fits(
                q,
                Tabled { columns: piece_columns(t.columns, parts, m), ..t },
                Tabled { columns: piece_columns(t.columns, parts, n), ..t },
                before,
                name@,
                Type::Str,
                v,
            );
            assert(with_pieces(q, t, parts, relaxed, row, of, m, before));
            let got = match of {
                Some(of) => read_piece(read, is_cut(parts, n - 1, relaxed), of[n - 1]),
                None => read_nothing(read),
            };
            assert(got == v);
            assert(as_declared(q, read, declared, got, v));
            let out = filled(parts, s, row, n);
            assert(out == set_value(t.stored, before, name@, v));
            assert(sets_read(q, t, read, declared, name@, got, before, out));
            assert(sets_piece(q, t, parts, relaxed, of, n, before, out));
            assert(with_pieces(q, t, parts, relaxed, row, of, n, out));
        }
    }
}

/// What the stage makes of a row whose text comes to this.
pub(in crate::kql) open spec fn made_of(p: Parse, row: Record, f: Fate<Value>) -> Fate<
    Seq<Record>,
> {
    match f {
        Err(stop) => Err(stop),
        Ok(v) => if p.only && !has_match(meant(v), p.parts@, p.relaxed) {
            Ok(Seq::empty())
        } else {
            Ok(seq![filled(p.parts@, meant(v), row, p.parts@.len())])
        },
    }
}

/// Nothing is taken of a text with no match.
proof fn lemma_nothing_taken(parts: Seq<Piece>, s: Text, relaxed: bool, k: int)
    requires
        parts.len() > 0,
        all_plain(parts),
        !has_match(s, parts, relaxed),
    ensures
        taken(parts, k, s) == Seq::<char>::empty(),
{
    lemma_tests(parts, s, relaxed, opentide_semantics::text::Asks::First);
}

/// The row that is made of a text with a match.
proof fn lemma_match_means(q: Asked, t: Tabled, p: Parse, row: Record, s: Text) -> (r: (
    Text,
    Seq<Text>,
))
    requires
        is_simple(p),
        t.stored == Map::<Text, Text>::empty(),
        fits_row(q, t, row),
        has_match(s, p.parts@, p.relaxed),
    ensures
        is_match(s, p.parts@, p.relaxed, r.0, r.1),
        with_pieces(
            q,
            t,
            p.parts@,
            p.relaxed,
            row,
            Some(r.1),
            p.parts@.len(),
            filled(p.parts@, s, row, p.parts@.len()),
        ),
        fits_row(q, more_columns(t, p), filled(p.parts@, s, row, p.parts@.len())),
{
    let parts = p.parts@;
    lemma_captures(parts, s, p.relaxed);
    let all = opentide_semantics::text::regex_matches(
        opentide_semantics::words::Dialect::Kusto,
        pattern_of(parts),
        Seq::empty(),
        opentide_semantics::words::Case::Exact,
        opentide_semantics::text::Asks::First,
        s,
    )->0;
    let (pre, of) = choose|pre: Text, of: Seq<Text>| #[trigger]
        is_match(s, parts, p.relaxed, pre, of) && holds_columns(parts, all[0].groups, of);
    lemma_filled_means(q, t, parts, s, p.relaxed, Some(of), row, parts.len());
    (pre, of)
}

/// The same where there is none.
proof fn lemma_no_match_means(q: Asked, t: Tabled, p: Parse, row: Record, s: Text)
    requires
        is_simple(p),
        t.stored == Map::<Text, Text>::empty(),
        fits_row(q, t, row),
        !has_match(s, p.parts@, p.relaxed),
    ensures
        with_pieces(
            q,
            t,
            p.parts@,
            p.relaxed,
            row,
            None,
            p.parts@.len(),
            filled(p.parts@, s, row, p.parts@.len()),
        ),
        fits_row(q, more_columns(t, p), filled(p.parts@, s, row, p.parts@.len())),
{
    let parts = p.parts@;
    assert forall|k: int| #[trigger] taken(parts, k, s) == Seq::<char>::empty() by {
        lemma_nothing_taken(parts, s, p.relaxed, k);
    }
    lemma_filled_means(q, t, parts, s, p.relaxed, None, row, parts.len());
}

/// The table with the columns of a pattern.
pub(in crate::kql) open spec fn more_columns(t: Tabled, p: Parse) -> Tabled {
    Tabled { columns: piece_columns(t.columns, p.parts@, p.parts@.len()), ..t }
}

/// It is what KQL says.
proof fn lemma_made_means(q: Asked, t: Tabled, p: Parse, row: Record, f: Fate<Value>)
    requires
        is_simple(p),
        t.stored == Map::<Text, Text>::empty(),
        fits_row(q, t, row),
        f matches Ok(v) ==> v is Str,
    ensures
        parses(q, t, p, row, f, made_of(p, row, f)),
        made_of(p, row, f) matches Ok(all) ==> forall|j: int|
            0 <= j < all.len() ==> fits_row(q, more_columns(t, p), #[trigger] all[j]),
{
    let parts = p.parts@;
    if let Ok(v) = f {
        let s = meant(v);
        if has_match(s, parts, p.relaxed) {
            let (pre, of) = lemma_match_means(q, t, p, row, s);
            lemma_parses_match(q, t, p, row, v, pre, of);
        } else {
            lemma_no_match_means(q, t, p, row, s);
        }
    }
}

proof fn lemma_parses_match(
    q: Asked,
    t: Tabled,
    p: Parse,
    row: Record,
    v: Value,
    pre: Text,
    of: Seq<Text>,
)
    requires
        v is Str,
        is_match(meant(v), p.parts@, p.relaxed, pre, of),
        with_pieces(
            q,
            t,
            p.parts@,
            p.relaxed,
            row,
            Some(of),
            p.parts@.len(),
            filled(p.parts@, meant(v), row, p.parts@.len()),
        ),
    ensures
        parses(q, t, p, row, Ok(v), made_of(p, row, Ok(v))),
{
    let s = v->Str_0;
    let parts = p.parts@;
    assert(meant(v) == s);
    assert(has_match(s, parts, p.relaxed));
    let out = filled(parts, s, row, parts.len());
    let g = made_of(p, row, Ok(v));
    assert(g == Ok::<Seq<Record>, Stop>(seq![out]));
    assert(is_match(s, parts, p.relaxed, pre, of) && with_pieces(
        q,
        t,
        parts,
        p.relaxed,
        row,
        Some(of),
        parts.len(),
        out,
    ));
}

// ------------------------------------------------------------------ rows after rows
/// What something makes of each of some rows, one after the other.
spec fn flat(of: Seq<Record>, make: spec_fn(Record) -> Seq<Record>) -> Seq<Record>
    decreases of.len(),
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        flat(of.drop_last(), make) + make(of.last())
    }
}

proof fn lemma_flat_more(a: Seq<Record>, b: Seq<Record>, make: spec_fn(Record) -> Seq<Record>)
    ensures
        flat(a + b, make) == flat(a, make) + flat(b, make),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(flat(a, make) + flat(b, make) =~= flat(a, make));
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        lemma_flat_more(a, b.drop_last(), make);
        assert(flat(a + b, make) =~= flat(a, make) + flat(b, make));
    }
}

/// What is made of the rows that some places give is what each place's rows give.
proof fn lemma_flat_each(
    n: nat,
    f: spec_fn(int) -> Fate<Seq<Record>>,
    pick: spec_fn(int) -> Fate<Seq<Record>>,
    make: spec_fn(Record) -> Seq<Record>,
)
    requires
        forall|i: int|
            0 <= i < n ==> #[trigger] pick(i) == match f(i) {
                Err(stop) => Err::<Seq<Record>, Stop>(stop),
                Ok(rows) => Ok(flat(rows, make)),
            },
    ensures
        each_row(n, pick) == match each_row(n, f) {
            Err(stop) => Err::<Seq<Record>, Stop>(stop),
            Ok(rows) => Ok(flat(rows, make)),
        },
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_flat_each(m, f, pick, make);
        assert(pick(m as int) == pick(n - 1));
        if let (Ok(done), Ok(more)) = (each_row(m, f), f(n - 1)) {
            lemma_flat_more(done, more, make);
        }
    }
}

/// What is made of those of some rows that a test keeps.
proof fn lemma_sifted_flat(
    rows: Tuples,
    said: Seq<Fate<Truth>>,
    keep: spec_fn(Record) -> bool,
    good: spec_fn(Record) -> bool,
    make: spec_fn(Record) -> Record,
)
    requires
        said.len() == rows.len(),
        forall|k: int|
            0 <= k < rows.len() ==> good((#[trigger] rows[k]).row) && said[k] == Ok::<Truth, Stop>(
                if keep(rows[k].row) {
                    Truth::True
                } else {
                    Truth::False
                },
            ),
    ensures
        sifted(rows, said) matches Ok(left) && {
            &&& forall|j: int|
                0 <= j < left.len() ==> good((#[trigger] left[j]).row) && keep(left[j].row)
            &&& bare_rows(left).map_values(make) == flat(
                bare_rows(rows),
                |r: Record|
                    if keep(r) {
                        seq![make(r)]
                    } else {
                        Seq::empty()
                    },
            )
        },
    decreases rows.len(),
{
    let each = |r: Record|
        if keep(r) {
            seq![make(r)]
        } else {
            Seq::empty()
        };
    if rows.len() == 0 {
        assert(bare_rows(Seq::<Tuple>::empty()).map_values(make) =~= Seq::empty());
    } else {
        let (less, last) = (rows.drop_last(), rows.last());
        assert forall|k: int| 0 <= k < less.len() implies good((#[trigger] less[k]).row)
            && said.drop_last()[k] == Ok::<Truth, Stop>(
            if keep(less[k].row) {
                Truth::True
            } else {
                Truth::False
            },
        ) by {
            assert(less[k] == rows[k]);
        }
        lemma_sifted_flat(less, said.drop_last(), keep, good, make);
        let done = sifted(less, said.drop_last())->Ok_0;
        assert(rows[rows.len() - 1] == last);
        assert(said.last() == said[rows.len() - 1]);
        assert(bare_rows(rows).drop_last() =~= bare_rows(less));
        assert(bare_rows(rows).last() == last.row);
        if keep(last.row) {
            assert(bare_rows(done.push(last)).map_values(make) =~= bare_rows(done).map_values(make)
                + seq![make(last.row)]);
        } else {
            assert(bare_rows(done).map_values(make) + Seq::empty() =~= bare_rows(done).map_values(
                make,
            ));
        }
    }
}

/// What is made of all of them.
proof fn lemma_all_flat(rows: Seq<Record>, make: spec_fn(Record) -> Record)
    ensures
        rows.map_values(make) == flat(rows, |r: Record| seq![make(r)]),
    decreases rows.len(),
{
    if rows.len() > 0 {
        lemma_all_flat(rows.drop_last(), make);
        assert(rows.map_values(make) =~= rows.drop_last().map_values(make) + seq![
            make(rows.last()),
        ]);
    } else {
        assert(rows.map_values(make) =~= Seq::empty());
    }
}

/// Two ways to make rows that agree on each of some make the same of them.
proof fn lemma_flat_alike(
    of: Seq<Record>,
    a: spec_fn(Record) -> Seq<Record>,
    b: spec_fn(Record) -> Seq<Record>,
)
    requires
        forall|j: int| 0 <= j < of.len() ==> a(#[trigger] of[j]) == b(of[j]),
    ensures
        flat(of, a) == flat(of, b),
    decreases of.len(),
{
    if of.len() > 0 {
        let less = of.drop_last();
        assert forall|j: int| 0 <= j < less.len() implies a(#[trigger] less[j]) == b(less[j]) by {
            assert(less[j] == of[j]);
        }
        lemma_flat_alike(less, a, b);
        assert(of[of.len() - 1] == of.last());
    }
}

// ------------------------------------------------------------------ the hidden column
/// A row without the test, as it was.
spec fn unmarked(row: Record) -> Record {
    less(row, |n: Text| n == hidden())
}

proof fn lemma_unmarked(row: Record, fits: bool)
    requires
        in_order(row),
        !as_map(row).contains_key(hidden()),
    ensures
        unmarked(marked(row, fits)) == row,
        in_order(marked(row, fits)),
        as_map(marked(row, fits)) == as_map(row).insert(hidden(), Value::Bool(fits)),
{
    let gone = |n: Text| n == hidden();
    let more = marked(row, fits);
    lemma_with_in_order(row, hidden(), Value::Bool(fits));
    lemma_with_map(row, hidden(), Value::Bool(fits));
    lemma_less_map(more, gone);
    lemma_filter_in_order(more, |c: (Text, Value)| !gone(c.0));
    assert(as_map(unmarked(more)) =~= as_map(row));
    lemma_same_columns(unmarked(more), row);
}

/// A row with the test has its texts.
proof fn lemma_marked_fits(q: Asked, t: Tabled, row: Record, fits: bool)
    requires
        fits_row(q, t, row),
        t.stored == Map::<Text, Text>::empty(),
        !as_map(row).contains_key(hidden()),
    ensures
        fits_row(q, t, marked(row, fits)),
{
    lemma_unmarked(row, fits);
}

/// A row that the first `map` makes: one that had the text, with whether it has a match.
spec fn is_marked(q: Asked, t: Tabled, p: Parse, e: Expr, made: Record) -> bool {
    exists|row: Record|
        #![trigger covers_text(q, t, row, e)]
        fits_row(q, t, row) && covers_text(q, t, row, e) && text_at(q, t, row, e) is Ok && made
            == marked(row, fits_at(q, t, row, e, p))
}

/// What is known of it.
proof fn lemma_marked(q: Asked, t: Tabled, p: Parse, e: Expr, row: Record)
    requires
        fits_row(q, t, row),
        t.stored == Map::<Text, Text>::empty(),
        covers_text(q, t, row, e),
    ensures
        ({
            let fits = fits_at(q, t, row, e, p);
            let made = marked(row, fits);
            &&& unmarked(made) == row
            &&& fits_row(q, t, made)
            &&& reads_text(q, t, made, e)
            &&& text_at(q, t, made, e) == text_at(q, t, row, e)
            &&& fits_at(q, t, made, e, p) == fits
            &&& as_map(made).contains_key(hidden())
            &&& as_map(made)[hidden()] == Value::Bool(fits)
        }),
{
    let fits = fits_at(q, t, row, e, p);
    lemma_unmarked(row, fits);
    lemma_marked_fits(q, t, row, fits);
}

// ------------------------------------------------------------------ what the terms come to
/// What the first `map` sets at a row: whether its text has a match, or the text's stop.
spec fn told_fits(q: Asked, t: Tabled, row: Record, e: Expr, p: Parse) -> Fate<Value> {
    match text_at(q, t, row, e) {
        Ok(_) => Ok(Value::Bool(fits_at(q, t, row, e, p))),
        Err(stop) => Err(stop),
    }
}

/// Whether a term comes to that at each row that is covered.
spec fn tells_fits(w: World, x: means_as::Term, q: Asked, t: Tabled, e: Expr, p: Parse) -> bool {
    forall|row: Record, here: Scope|
        fits_row(q, t, row) && #[trigger] covers_text(q, t, row, e) && #[trigger] asks(
            on_row(q, t, row),
            w,
            here,
        ) ==> comes(w, x, here, fate(told_fits(q, t, row, e, p)))
}

/// What a column takes at a row that is marked.
spec fn told_column(q: Asked, t: Tabled, row: Record, e: Expr, p: Parse, k: int) -> Value {
    Value::Str(taken(p.parts@, k, meant(text_at(q, t, row, e)->Ok_0)))
}

/// Whether the terms of the last `map` are the columns of the pattern, each of which comes
/// to what it takes at each row that is marked.
spec fn tells_columns(
    w: World,
    sets: Seq<(Text, means_as::Term)>,
    q: Asked,
    t: Tabled,
    e: Expr,
    p: Parse,
) -> bool {
    &&& sets.len() == named(p.parts@).len()
    &&& forall|k: int| 0 <= k < sets.len() ==> (#[trigger] sets[k]).0 == named(p.parts@)[k]
    &&& forall|row: Record, here: Scope, k: int|
        0 <= k < sets.len() && #[trigger] is_marked(q, t, p, e, row) && #[trigger] asks(
            on_row(q, t, row),
            w,
            here,
        ) ==> comes(w, (#[trigger] sets[k]).1, here, fate(Ok(told_column(q, t, row, e, p, k))))
}

/// Whether a condition is the test that a row is marked with.
spec fn tells_mark(
    w: World,
    c: means_as::Predicate,
    q: Asked,
    t: Tabled,
    e: Expr,
    p: Parse,
) -> bool {
    forall|row: Record, here: Scope| #[trigger]
        is_marked(q, t, p, e, row) && #[trigger] asks(on_row(q, t, row), w, here) ==> comes_to(
            w,
            c,
            here,
            truth(
                Ok(
                    if fits_at(q, t, row, e, p) {
                        Truth::True
                    } else {
                        Truth::False
                    },
                ),
            ),
        )
}

/// A marked row is one that has its texts, and its text is there.
proof fn lemma_is_marked(q: Asked, t: Tabled, p: Parse, e: Expr, made: Record)
    requires
        is_marked(q, t, p, e, made),
        t.stored == Map::<Text, Text>::empty(),
    ensures
        fits_row(q, t, made),
        reads_text(q, t, made, e),
        text_at(q, t, made, e) is Ok,
        as_map(made).contains_key(hidden()),
        as_map(made)[hidden()] == Value::Bool(fits_at(q, t, made, e, p)),
{
    let row = choose|row: Record|
        #![trigger covers_text(q, t, row, e)]
        fits_row(q, t, row) && covers_text(q, t, row, e) && text_at(q, t, row, e) is Ok && made
            == marked(row, fits_at(q, t, row, e, p));
    lemma_marked(q, t, p, e, row);
}

/// What the first `map` makes of a row.
spec fn first_row(q: Asked, t: Tabled, row: Record, e: Expr, p: Parse) -> Fate<Seq<Record>> {
    match text_at(q, t, row, e) {
        Ok(_) => Ok(seq![marked(row, fits_at(q, t, row, e, p))]),
        Err(stop) => Err(stop),
    }
}

proof fn lemma_first_row(
    w: World,
    x: means_as::Term,
    name: Text,
    drop: means_as::Naming,
    q: Asked,
    t: Tabled,
    e: Expr,
    p: Parse,
    one: Tuple,
    here: Scope,
)
    requires
        tells_fits(w, x, q, t, e, p),
        name == hidden(),
        drop.names.len() == 0,
        drop.like.len() == 0,
        fits_row(q, t, one.row),
        covers_text(q, t, one.row, e),
        asks(on_row(q, t, one.row), w, here),
    ensures
        bared(mapped(w, seq![(name, x)], None, drop, one, here)) == first_row(q, t, one.row, e, p),
{
    let set = seq![(name, x)];
    let vs = set_fates(w, set, here);
    let f = told_fits(q, t, one.row, e, p);
    assert(comes(w, x, here, fate(f)));
    reveal(outcomes::comes);
    assert(alike(here.part(0), here));
    assert(vs[0] == f);
    super::texts::reads::lemma_single(vs);
    if let Ok(v) = f {
        let values = seq![v];
        assert(outcomes::in_order(vs) == Ok::<Seq<Value>, Stop>(values));
        lemma_no_drop(one.row, drop);
        let put = Seq::new(1, |k: int| (set[k].0, values[k]));
        assert(put =~= seq![(name, v)]);
        assert(put.drop_last() =~= Seq::empty());
        assert(over(one.row, put.drop_last()) == one.row);
        assert(over(one.row, put) == marked(one.row, fits_at(q, t, one.row, e, p)));
        let made = set_on(one.row, set, None, drop, values);
        assert(bare_rows(seq![Tuple { row: made, ..one }]) =~= seq![made]);
    }
}

/// A `map` that drops nothing leaves a row as it is.
proof fn lemma_no_drop(row: Record, drop: means_as::Naming)
    requires
        drop.names.len() == 0,
        drop.like.len() == 0,
    ensures
        staying(row, None, drop) == row,
{
    let none = None::<means_as::Naming>;
    let stays = |c: (Text, Value)|
        !names_it(drop, c.0) && match none {
            Some(of) => names_it(of, c.0),
            None => true,
        };
    assert forall|j: int| 0 <= j < row.len() implies stays(#[trigger] row[j]) by {
        assert(!drop.names.contains(row[j].0));
    }
    crate::told::lemma_all_stay(row, stays);
}

/// One that drops the test leaves the row without it.
proof fn lemma_drops_mark(row: Record, drop: means_as::Naming)
    requires
        drop.names == seq![hidden()],
        drop.like.len() == 0,
    ensures
        staying(row, None, drop) == unmarked(row),
{
    let none = None::<means_as::Naming>;
    let stays = |c: (Text, Value)|
        !names_it(drop, c.0) && match none {
            Some(of) => names_it(of, c.0),
            None => true,
        };
    let gone = |n: Text| n == hidden();
    let left = |c: (Text, Value)| !gone(c.0);
    assert forall|c: (Text, Value)| #[trigger] stays(c) == left(c) by {
        assert(drop.names[0] == hidden());
        assert(drop.names.contains(c.0) <==> c.0 == hidden());
    }
    assert(stays =~= left);
}

/// What the last `map` makes of a marked row.
spec fn last_row(q: Asked, t: Tabled, e: Expr, p: Parse) -> spec_fn(Record) -> Record {
    |made: Record|
        filled(p.parts@, meant(text_at(q, t, made, e)->Ok_0), unmarked(made), p.parts@.len())
}

proof fn lemma_last_row(
    w: World,
    sets: Seq<(Text, means_as::Term)>,
    drop: means_as::Naming,
    q: Asked,
    t: Tabled,
    e: Expr,
    p: Parse,
    one: Tuple,
    here: Scope,
)
    requires
        tells_columns(w, sets, q, t, e, p),
        drop.names == seq![hidden()],
        drop.like.len() == 0,
        is_marked(q, t, p, e, one.row),
        asks(on_row(q, t, one.row), w, here),
    ensures
        bared(mapped(w, sets, None, drop, one, here)) == Ok::<Seq<Record>, Stop>(
            seq![last_row(q, t, e, p)(one.row)],
        ),
{
    let parts = p.parts@;
    let s = meant(text_at(q, t, one.row, e)->Ok_0);
    let vs = set_fates(w, sets, here);
    let values = Seq::new(sets.len(), |k: int| told_column(q, t, one.row, e, p, k));
    assert forall|k: int| 0 <= k < vs.len() implies #[trigger] vs[k] == Ok::<Value, Stop>(
        values[k],
    ) by {
        assert(comes(w, sets[k].1, here, fate(Ok(told_column(q, t, one.row, e, p, k)))));
        reveal(outcomes::comes);
        assert(alike(here.part(k as nat), here));
    }
    lemma_all_there(vs, values);
    lemma_drops_mark(one.row, drop);
    lemma_filled_over(parts, s, unmarked(one.row), parts.len());
    assert(parts.take(parts.len() as int) =~= parts);
    assert(Seq::new(sets.len(), |k: int| (sets[k].0, values[k])) =~= columns_taken(
        parts,
        s,
        named(parts).len(),
    ));
    let made = set_on(one.row, sets, None, drop, values);
    assert(made == last_row(q, t, e, p)(one.row));
    assert(bare_rows(seq![Tuple { row: made, ..one }]) =~= seq![made]);
}

// ------------------------------------------------------------------ the tables
/// What all the steps make of a marked row: none where only the rows with a match are kept.
spec fn rest_of(q: Asked, t: Tabled, e: Expr, p: Parse) -> spec_fn(Record) -> Seq<Record> {
    |made: Record|
        if p.only && !fits_at(q, t, made, e, p) {
            Seq::empty()
        } else {
            seq![last_row(q, t, e, p)(made)]
        }
}

/// The rows that the first `map` gives: each marked.
proof fn lemma_first_table(
    q: Asked,
    t: Tabled,
    e: Expr,
    p: Parse,
    w: World,
    first: means_as::Plan,
    at: Scope,
)
    requires
        bare(at),
        sees(q, w),
        t.stored == Map::<Text, Text>::empty(),
        covers_parse(q, t, p),
        p.of == Some(e),
        first matches means_as::Plan::Map { input, set, keep, drop } && {
            &&& gives_so(q, t, w, *input, at.part(0))
            &&& keep is None && drop.names.len() == 0 && drop.like.len() == 0
            &&& set.len() == 1 && set[0].0 == hidden()
            &&& tells_fits(w, set[0].1, q, t, e, p)
        },
    ensures
        bared(table(w, first, at)) == match table(w, *first->Map_input, at.part(0)) {
            Err(stop) => Err::<Seq<Record>, Stop>(stop),
            Ok(rows) => each_row(rows.len(), |i: int| first_row(q, t, rows[i].row, e, p)),
        },
        table(w, first, at) matches Ok(made) ==> forall|j: int|
            0 <= j < made.len() ==> is_marked(q, t, p, e, (#[trigger] made[j]).row),
{
    lemma_map_each(w, first, at);
    if let means_as::Plan::Map { input, set, keep, drop } = first {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let all = bare_rows(rows);
            let f = |i: int|
                mapped(w, set, keep, drop, rows[i], at.part(9).on(i as nat, rows[i].row));
            let g = |i: int| first_row(q, t, rows[i].row, e, p);
            let good = |made: Record| is_marked(q, t, p, e, made);
            assert forall|i: int| 0 <= i < rows.len() implies (#[trigger] g(i)) == bared(f(i)) && (
            g(i) matches Ok(more) ==> forall|j: int|
                0 <= j < more.len() ==> good(#[trigger] more[j])) by {
                let here = at.part(9).on(i as nat, rows[i].row);
                assert(all[i] == rows[i].row);
                assert(fits_row(q, t, all[i]));
                assert(covers_text(q, t, all[i], e));
                assert(asks(on_row(q, t, all[i]), w, here));
                assert(set =~= seq![(hidden(), set[0].1)]);
                lemma_first_row(w, set[0].1, hidden(), drop, q, t, e, p, rows[i], here);
            }
            lemma_bare_each(rows.len(), f, g, good);
            if let Ok(made) = table(w, first, at) {
                let out = each_row(rows.len(), g)->Ok_0;
                assert(out == bare_rows(made));
                assert forall|j: int| 0 <= j < made.len() implies is_marked(
                    q,
                    t,
                    p,
                    e,
                    (#[trigger] made[j]).row,
                ) by {
                    assert(out[j] == made[j].row);
                    assert(good(out[j]));
                }
            }
        }
    }
}

/// What the last `map` makes of marked rows.
proof fn lemma_last_table(
    q: Asked,
    t: Tabled,
    e: Expr,
    p: Parse,
    w: World,
    last: means_as::Plan,
    at: Scope,
)
    requires
        bare(at),
        sees(q, w),
        last matches means_as::Plan::Map { input, set, keep, drop } && {
            &&& table(w, *input, at.part(0)) matches Ok(rows) ==> forall|j: int|
                0 <= j < rows.len() ==> is_marked(q, t, p, e, (#[trigger] rows[j]).row)
            &&& keep is None && drop.names == seq![hidden()] && drop.like.len() == 0
            &&& tells_columns(w, set, q, t, e, p)
        },
    ensures
        bared(table(w, last, at)) == match table(w, *last->Map_input, at.part(0)) {
            Err(stop) => Err::<Seq<Record>, Stop>(stop),
            Ok(rows) => Ok(bare_rows(rows).map_values(last_row(q, t, e, p))),
        },
{
    lemma_map_each(w, last, at);
    if let means_as::Plan::Map { input, set, keep, drop } = last {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let f = |i: int|
                mapped(w, set, keep, drop, rows[i], at.part(9).on(i as nat, rows[i].row));
            let g = |i: int| bared(f(i));
            let made = |i: int| last_row(q, t, e, p)(rows[i].row);
            assert forall|i: int| 0 <= i < rows.len() implies #[trigger] g(i) == Ok::<
                Seq<Record>,
                Stop,
            >(seq![made(i)]) by {
                let here = at.part(9).on(i as nat, rows[i].row);
                assert(asks(on_row(q, t, rows[i].row), w, here));
                lemma_last_row(w, set, drop, q, t, e, p, rows[i], here);
            }
            lemma_bare_each(rows.len(), f, g, |r: Record| true);
            lemma_one_each(rows.len(), made, g);
            assert(Seq::new(rows.len(), made) =~= bare_rows(rows).map_values(last_row(q, t, e, p)));
        }
    }
}

/// The rows that the test keeps, of marked ones, and what is made of them.
proof fn lemma_kept_table(
    q: Asked,
    t: Tabled,
    e: Expr,
    p: Parse,
    w: World,
    kept: means_as::Plan,
    at: Scope,
)
    requires
        bare(at),
        sees(q, w),
        p.only,
        kept matches means_as::Plan::Filter { input, condition } && {
            &&& table(w, *input, at.part(0)) matches Ok(rows) ==> forall|j: int|
                0 <= j < rows.len() ==> is_marked(q, t, p, e, (#[trigger] rows[j]).row)
            &&& tells_mark(w, condition, q, t, e, p)
        },
    ensures
        match table(w, *kept->Filter_input, at.part(0)) {
            Err(stop) => table(w, kept, at) == Err::<Tuples, Stop>(stop),
            Ok(rows) => table(w, kept, at) matches Ok(left) && {
                &&& forall|j: int|
                    0 <= j < left.len() ==> is_marked(q, t, p, e, (#[trigger] left[j]).row)
                &&& bare_rows(left).map_values(last_row(q, t, e, p)) == flat(
                    bare_rows(rows),
                    rest_of(q, t, e, p),
                )
            },
        },
{
    if let means_as::Plan::Filter { input, condition } = kept {
        let here = |k: int, rows: Tuples| at.part(9).on(k as nat, rows[k].row);
        let keep = |r: Record| fits_at(q, t, r, e, p);
        let told = |r: Record|
            truth(
                Ok(
                    if keep(r) {
                        Truth::True
                    } else {
                        Truth::False
                    },
                ),
            );
        let rows = match table(w, *input, at.part(0)) {
            Ok(rows) => rows,
            Err(_) => Seq::empty(),
        };
        let may = |k: int| told(rows[k].row);
        assert forall|k: int| 0 <= k < rows.len() implies comes_to(
            w,
            condition,
            at.part(9).on(k as nat, (#[trigger] rows[k]).row),
            may(k),
        ) by {
            assert(is_marked(q, t, p, e, rows[k].row));
            assert(asks(on_row(q, t, rows[k].row), w, here(k, rows)));
        }
        lemma_filter_comes_on(w, kept, at, may);
        if let Ok(_) = table(w, *input, at.part(0)) {
            let said = heard(w, condition, at.part(9), rows);
            let good = |r: Record| is_marked(q, t, p, e, r);
            let make = last_row(q, t, e, p);
            assert forall|k: int| 0 <= k < rows.len() implies good((#[trigger] rows[k]).row)
                && said[k] == Ok::<Truth, Stop>(
                if keep(rows[k].row) {
                    Truth::True
                } else {
                    Truth::False
                },
            ) by {
                assert(may(k)(said[k]));
            }
            lemma_sifted_flat(rows, said, keep, good, make);
            let each = |r: Record|
                if keep(r) {
                    seq![make(r)]
                } else {
                    Seq::empty()
                };
            lemma_flat_alike(bare_rows(rows), each, rest_of(q, t, e, p));
            let left = table(w, kept, at)->Ok_0;
            assert forall|j: int| 0 <= j < left.len() implies is_marked(
                q,
                t,
                p,
                e,
                (#[trigger] left[j]).row,
            ) by {
                assert(good(left[j].row));
            }
        }
    }
}

/// What is made of a row, one step after the other, is what the stage makes of it.
proof fn lemma_steps(q: Asked, t: Tabled, e: Expr, p: Parse, row: Record)
    requires
        fits_row(q, t, row),
        covers_text(q, t, row, e),
        t.stored == Map::<Text, Text>::empty(),
    ensures
        made_of(p, row, text_at(q, t, row, e)) == match first_row(q, t, row, e, p) {
            Err(stop) => Err::<Seq<Record>, Stop>(stop),
            Ok(rows) => Ok(flat(rows, rest_of(q, t, e, p))),
        },
{
    if text_at(q, t, row, e) is Ok {
        lemma_marked(q, t, p, e, row);
        let made = marked(row, fits_at(q, t, row, e, p));
        let all = seq![made];
        let make = rest_of(q, t, e, p);
        assert(all.drop_last() =~= Seq::empty());
        assert(all.last() == made);
        assert(flat(all.drop_last(), make) == Seq::<Record>::empty());
        assert(flat(all, make) =~= make(made));
    }
}

// ------------------------------------------------------------------ the stage
/// The plans that the code writes, as they are read: the test, the rows that it keeps where
/// only those with a match are wanted, and the columns.
spec fn tells_stage(
    q: Asked,
    t: Tabled,
    e: Expr,
    p: Parse,
    w: World,
    last: means_as::Plan,
    at: Scope,
) -> bool {
    last matches means_as::Plan::Map { input: mid, set, keep, drop } && {
        &&& keep is None && drop.names == seq![hidden()] && drop.like.len() == 0
        &&& tells_columns(w, set, q, t, e, p)
        &&& if p.only {
            *mid matches means_as::Plan::Filter { input: first, condition } && tells_mark(
                w,
                condition,
                q,
                t,
                e,
                p,
            ) && tells_first(q, t, e, p, w, *first, at.part(0).part(0))
        } else {
            tells_first(q, t, e, p, w, *mid, at.part(0))
        }
    }
}

spec fn tells_first(
    q: Asked,
    t: Tabled,
    e: Expr,
    p: Parse,
    w: World,
    first: means_as::Plan,
    at: Scope,
) -> bool {
    first matches means_as::Plan::Map { input, set, keep, drop } && {
        &&& gives_so(q, t, w, *input, at.part(0))
        &&& keep is None && drop.names.len() == 0 && drop.like.len() == 0
        &&& set.len() == 1 && set[0].0 == hidden()
        &&& tells_fits(w, set[0].1, q, t, e, p)
    }
}

/// The rows that they give are those of the first `map`, each with the rest done.
proof fn lemma_tables(
    q: Asked,
    t: Tabled,
    e: Expr,
    p: Parse,
    w: World,
    last: means_as::Plan,
    at: Scope,
) -> (first: (means_as::Plan, Scope))
    requires
        bare(at),
        sees(q, w),
        t.stored == Map::<Text, Text>::empty(),
        covers_parse(q, t, p),
        p.of == Some(e),
        tells_stage(q, t, e, p, w, last, at),
    ensures
        bare(first.1),
        tells_first(q, t, e, p, w, first.0, first.1),
        bared(table(w, last, at)) == match table(w, first.0, first.1) {
            Err(stop) => Err::<Seq<Record>, Stop>(stop),
            Ok(rows) => Ok(flat(bare_rows(rows), rest_of(q, t, e, p))),
        },
{
    let mid = *last->Map_input;
    let make = last_row(q, t, e, p);
    if p.only {
        let first = *mid->Filter_input;
        let here = at.part(0).part(0);
        lemma_first_table(q, t, e, p, w, first, here);
        lemma_kept_table(q, t, e, p, w, mid, at.part(0));
        lemma_last_table(q, t, e, p, w, last, at);
        (first, here)
    } else {
        lemma_first_table(q, t, e, p, w, mid, at.part(0));
        lemma_last_table(q, t, e, p, w, last, at);
        if let Ok(rows) = table(w, mid, at.part(0)) {
            lemma_all_flat(bare_rows(rows), make);
            lemma_flat_alike(bare_rows(rows), |r: Record| seq![make(r)], rest_of(q, t, e, p));
        }
        (mid, at.part(0))
    }
}

/// Such plans give what the stage allows, at one place.
proof fn lemma_parse_here(
    q: Asked,
    t: Tabled,
    e: Expr,
    p: Parse,
    w: World,
    last: means_as::Plan,
    at: Scope,
)
    requires
        bare(at),
        sees(q, w),
        t.stored == Map::<Text, Text>::empty(),
        covers_parse(q, t, p),
        p.of == Some(e),
        tells_stage(q, t, e, p, w, last, at),
    ensures
        gives_so(q, parse_made(q, t, p, e), w, last, at),
{
    let u = parse_made(q, t, p, e);
    let (first, here) = lemma_tables(q, t, e, p, w, last, at);
    lemma_first_table(q, t, e, p, w, first, here);
    match table(w, *first->Map_input, here.part(0)) {
        Err(stop) => {
            assert((t.may)(Err::<Seq<Record>, Stop>(stop)));
        },
        Ok(rows) => {
            let all = bare_rows(rows);
            let f = |i: int| first_row(q, t, rows[i].row, e, p);
            let pick = |i: int| made_of(p, all[i], text_at(q, t, all[i], e));
            let good = |r: Record| fits_row(q, more_columns(t, p), r);
            assert forall|i: int| 0 <= i < rows.len() implies #[trigger] pick(i) == (match f(i) {
                Err(stop) => Err::<Seq<Record>, Stop>(stop),
                Ok(more) => Ok(flat(more, rest_of(q, t, e, p))),
            }) && parse_at(q, t, p, e, all)(i, pick(i)) && (pick(i) matches Ok(more) ==> forall|
                j: int,
            |
                0 <= j < more.len() ==> good(#[trigger] more[j])) by {
                assert(all[i] == rows[i].row);
                assert(fits_row(q, t, all[i]));
                assert(covers_text(q, t, all[i], e));
                lemma_steps(q, t, e, p, all[i]);
                lemma_parse_at(q, t, p, e, all, i);
            }
            lemma_flat_each(rows.len(), f, pick, rest_of(q, t, e, p));
            let g = each_row(rows.len(), pick);
            assert(bared(table(w, last, at)) == g);
            lemma_all_good(rows.len(), pick, good);
            assert(picks(all.len(), parse_at(q, t, p, e, all), pick, g));
            assert(parse_rows(q, t, p, e)(all)(g));
            assert((t.may)(Ok::<Seq<Record>, Stop>(all)));
            if let Ok(out) = g {
                assert forall|j: int| 0 <= j < out.len() implies fits_row(
                    q,
                    u,
                    #[trigger] out[j],
                ) by {
                    assert(good(out[j]));
                }
            }
        },
    }
}

/// What the stage makes of a table.
pub(in crate::kql) open spec fn parse_made(q: Asked, t: Tabled, p: Parse, e: Expr) -> Tabled {
    Tabled { may: then(t.may, parse_rows(q, t, p, e)), ..more_columns(t, p) }
}

/// What is made of a row is what KQL's meaning says of its text.
proof fn lemma_parse_at(q: Asked, t: Tabled, p: Parse, e: Expr, rows: Seq<Record>, i: int)
    requires
        is_simple(p),
        t.stored == Map::<Text, Text>::empty(),
        0 <= i < rows.len(),
        fits_row(q, t, rows[i]),
        reads_text(q, t, rows[i], e),
    ensures
        ({
            let g = made_of(p, rows[i], text_at(q, t, rows[i], e));
            &&& parse_at(q, t, p, e, rows)(i, g)
            &&& g matches Ok(more) ==> forall|j: int|
                0 <= j < more.len() ==> fits_row(q, more_columns(t, p), #[trigger] more[j])
        }),
{
    let one = on_row(q, t, rows[i]);
    let f = text_at(q, t, rows[i], e);
    lemma_made_means(q, t, p, rows[i], f);
    lemma_as_it_is(one, value(one, e), f);
    let g = made_of(p, rows[i], f);
    let may = super::meaning::values::converted(one, value(one, e), type_of(one, e), Type::Str);
    assert(may(f));
    assert(parses(q, t, p, rows[i], f, g));
    assert(parse_at(q, t, p, e, rows)(i, g));
}

/// A text converted to a text is what it was.
proof fn lemma_as_it_is(q: Asked, v: Comes, f: Fate<Value>)
    requires
        v(f),
    ensures
        super::meaning::values::converted(q, v, Type::Str, Type::Str)(f),
{
}

/// Rows that are each good where they are made are good together.
proof fn lemma_all_good(
    n: nat,
    pick: spec_fn(int) -> Fate<Seq<Record>>,
    good: spec_fn(Record) -> bool,
)
    requires
        forall|i: int|
            0 <= i < n ==> ((#[trigger] pick(i)) matches Ok(more) ==> forall|j: int|
                0 <= j < more.len() ==> good(#[trigger] more[j])),
    ensures
        each_row(n, pick) matches Ok(all) ==> forall|j: int|
            0 <= j < all.len() ==> good(#[trigger] all[j]),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_all_good(m, pick, good);
        assert(pick(m as int) == pick(n - 1));
    }
}

// ------------------------------------------------------------------ the drafts
/// Whether a draft's text comes to what the query's does, at each row where that is covered.
pub(in crate::kql) open spec fn tells_text(
    w: World,
    text: Term,
    q: Asked,
    t: Tabled,
    e: Expr,
) -> bool {
    forall|row: Record, here: Scope|
        fits_row(q, t, row) && #[trigger] reads_text(q, t, row, e) && #[trigger] asks(
            on_row(q, t, row),
            w,
            here,
        ) ==> worth_any(w, text, here, fate(text_at(q, t, row, e)))
}

/// The walk of the text goes on, and what it makes comes to it.
pub(in crate::kql) proof fn lemma_tells_text(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    e: Expr,
    made: (Term, Type),
    text: Term,
    q: Asked,
    t: Tabled,
    w: World,
)
    requires
        walks_term(k, row0, after, row1, e, made),
        reads_table(k, row0, q, t),
        sees(q, w),
        exists|row: Record| fits_row(q, t, row) && #[trigger] reads_text(q, t, row, e),
        is_converted(after.s.follows().says().rows, made.0, made.1, Type::Str, text),
    ensures
        goes_on(k, after),
        row1 == row0,
        had_room(k, after) ==> tells_text(w, text, q, t, e),
{
    let some = choose|row: Record| fits_row(q, t, row) && #[trigger] reads_text(q, t, row, e);
    lemma_fits(q, t, some);
    let one = on_row(q, t, some);
    let here = Scope {
        row: one.row,
        of: Map::empty(),
        params: Map::empty(),
        elements: Map::empty(),
        site: Site { run: arbitrary(), way: Seq::empty() },
    };
    lemma_given_here(k.given@, t.given, q, one.row);
    assert(asked(k, row0, one) && asks(one, w, here));
    if had_room(k, after) {
        assert forall|row: Record, here: Scope|
            fits_row(q, t, row) && #[trigger] reads_text(q, t, row, e) && #[trigger] asks(
                on_row(q, t, row),
                w,
                here,
            ) implies worth_any(w, text, here, fate(text_at(q, t, row, e))) by {
            lemma_fits(q, t, row);
            let one = on_row(q, t, row);
            lemma_given_here(k.given@, t.given, q, one.row);
            assert(asked(k, row0, one));
            assert(means_term(made, one, w, here, e));
            let may = value(one, e);
            let f = text_at(q, t, row, e);
            assert(is_alone(may, f));
            assert(worth_any(w, made.0, here, may));
            assert(worth_any(w, text, here, may));
            lemma_wider_worth_any(w, text, here, may, fate(f));
        }
    }
}

/// Whether the plans are made of some others so.
pub(in crate::kql) open spec fn is_made_in_steps(
    from: formal::Json,
    to: formal::Json,
    only: bool,
    fits: Predicate,
    set: Seq<(String, Term)>,
) -> bool {
    exists|steps: Steps| #[trigger] are_steps(from, to, only, fits, set, steps)
}

/// What stands between the two: the first `map`, what it sets, what the last reads and what it
/// drops.
pub(in crate::kql) ghost struct Steps {
    pub(in crate::kql) first: formal::Json,
    pub(in crate::kql) one: Seq<(String, Term)>,
    pub(in crate::kql) mid: formal::Json,
    pub(in crate::kql) drop: Seq<String>,
}

pub(in crate::kql) open spec fn are_steps(
    from: formal::Json,
    to: formal::Json,
    only: bool,
    fits: Predicate,
    set: Seq<(String, Term)>,
    of: Steps,
) -> bool {
    &&& is_node(of.first, "map"@, seq![("input"@, from), ("set"@, each_pair(of.one))])
    &&& of.one.len() == 1 && of.one[0].0@ == hidden()
    &&& forall|x: means_as::Term| #[trigger]
        says_term(of.one[0].1.formal(), x) ==> (x matches means_as::Term::Bool(p) && says(
            fits.formal(),
            *p,
        ))
    &&& if only {
        forall|p: means_as::Plan| #[trigger]
            says_plan(of.mid, p) ==> (p matches means_as::Plan::Filter { input, condition }
                && says_plan(of.first, *input) && condition == means_as::Predicate::Truth(
                means_as::Term::Field(hidden(), None),
            ))
    } else {
        of.mid == of.first
    }
    &&& is_node(
        to,
        "map"@,
        seq![("input"@, of.mid), ("set"@, each_pair(set)), ("drop"@, each_name(of.drop))],
    )
    &&& of.drop.len() == 1 && of.drop[0]@ == hidden()
}

/// Whether the columns are those that a pattern names, each read of a text.
pub(in crate::kql) open spec fn sets_taken(
    set: Seq<(String, Term)>,
    parts: Seq<Piece>,
    text: Term,
    n: int,
) -> bool {
    &&& set.len() == n
    &&& n <= named(parts).len()
    &&& forall|k: int|
        0 <= k < n ==> (#[trigger] set[k]).0@ == named(parts)[k] && tells_column(
            parts,
            k,
            text,
            set[k].1,
        )
}

/// Whether the row at a place is marked so.
pub(in crate::kql) open spec fn has_mark(at: Scope, fits: bool) -> bool {
    one(column(Value::Map(at.row), hidden())) == Value::Bool(fits)
}

/// Whether a term gives what a column takes of a text, where the row is marked with whether
/// it has a match.
pub(in crate::kql) open spec fn tells_column(
    parts: Seq<Piece>,
    k: int,
    text: Term,
    r: Term,
) -> bool {
    forall|w: World, at: Scope, f: Fate<Value>, fits: bool| #[trigger]
        worth_any(w, text, at, fate(f)) && #[trigger] has_mark(at, fits) && (f matches Ok(v)
            && v is Str && (fits || taken(parts, k, meant(v)) == Seq::<char>::empty()))
            ==> worth_any(w, r, at, fate(taken_of(parts, k, f)))
}

/// The value that the code chooses for a column is such a term.
pub(in crate::kql) proof fn lemma_column_told(
    r: Term,
    mark: Predicate,
    got: Term,
    none: Term,
    parts: Seq<Piece>,
    k: int,
    text: Term,
)
    requires
        forall|x: means_as::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means_as::Term::Choose(ps, o) && cases_say(
                seq![(mark, got)],
                ps,
            ) && (o matches Some(y) && says_term(none.formal(), *y))),
        forall|p: means_as::Predicate| #[trigger]
            says(mark.formal(), p) ==> p == means_as::Predicate::Truth(
                means_as::Term::Field(hidden(), None),
            ),
        forall|x: means_as::Term| #[trigger]
            says_term(none.formal(), x) ==> x == means_as::Term::Const(Value::Str(Seq::empty())),
        takes_group(parts, k, text, got),
    ensures
        tells_column(parts, k, text, r),
{
    assert forall|w: World, at: Scope, f: Fate<Value>, fits: bool| #[trigger]
        worth_any(w, text, at, fate(f)) && #[trigger] has_mark(at, fits) && (f matches Ok(v)
            && v is Str && (fits || taken(parts, k, meant(v)) == Seq::<
            char,
        >::empty())) implies worth_any(w, r, at, fate(taken_of(parts, k, f))) by {
        let t = if fits {
            Truth::True
        } else {
            Truth::False
        };
        let out = taken_of(parts, k, f);
        lemma_mark_read(w, mark, at, fits);
        assert(worth_any(w, got, at, fate(out)));
        lemma_text_worth(w, none, at, Seq::empty());
        let may = seq![(truth(Ok(t)), fate(out))];
        let other = just(Value::Str(Seq::empty()));
        lemma_choose_worth_any(w, r, seq![(mark, got)], Some(none), at, may, Some(other));
        assert forall|g: Fate<Value>| #[trigger] chosen(may, Some(other))(g) implies fate(out)(
            g,
        ) by {
            reveal_with_fuel(chooses, 2);
            assert(may.drop_first().len() == 0);
        }
        lemma_wider_worth_any(w, r, at, chosen(may, Some(other)), fate(out));
    }
}

/// The test of the mark is what the row is marked with.
proof fn lemma_mark_read(w: World, mark: Predicate, at: Scope, fits: bool)
    requires
        forall|p: means_as::Predicate| #[trigger]
            says(mark.formal(), p) ==> p == means_as::Predicate::Truth(
                means_as::Term::Field(hidden(), None),
            ),
        has_mark(at, fits),
    ensures
        may_be(
            w,
            mark,
            at,
            truth(
                Ok(
                    if fits {
                        Truth::True
                    } else {
                        Truth::False
                    },
                ),
            ),
        ),
{
    lemma_mark_tells(w, at, fits);
}

proof fn lemma_mark_tells(w: World, at: Scope, fits: bool)
    requires
        has_mark(at, fits),
    ensures
        comes_to(
            w,
            means_as::Predicate::Truth(means_as::Term::Field(hidden(), None)),
            at,
            truth(
                Ok(
                    if fits {
                        Truth::True
                    } else {
                        Truth::False
                    },
                ),
            ),
        ),
{
    let x = means_as::Term::Field(hidden(), None);
    let v = Value::Bool(fits);
    assert forall|here: Scope| #[trigger] alike(here, at) implies just(v)(term(w, x, here)) by {
        reveal_with_fuel(term, 2);
        assert(here.row == at.row);
    }
    reveal(outcomes::comes);
    assert(comes(w, x, at, just(v)));
    lemma_truth_of_comes(w, x, at, just(v));
    let t = Ok::<Truth, Stop>(
        if fits {
            Truth::True
        } else {
            Truth::False
        },
    );
    lemma_wider(w, means_as::Predicate::Truth(x), at, told_truth(just(v)), truth(t));
}

/// What the code's plans are read as is what the stage's steps are.
proof fn lemma_steps_told(
    q: Asked,
    t: Tabled,
    e: Expr,
    p: Parse,
    w: World,
    named_plans: Seq<(Text, formal::Json)>,
    from: formal::Json,
    to: formal::Json,
    fits: Predicate,
    set: Seq<(String, Term)>,
    text: Term,
    last: means_as::Plan,
    at: Scope,
)
    requires
        bare(at),
        runs(q, w, named_plans),
        t.stored == Map::<Text, Text>::empty(),
        is_simple(p),
        gives(from, named_plans, q, t),
        is_made_in_steps(from, to, p.only, fits, set),
        tests_fit(p.parts@, text, fits),
        sets_taken(set, p.parts@, text, named(p.parts@).len() as int),
        tells_text(w, text, q, t, e),
        says_plan(to, last),
    ensures
        tells_stage(q, t, e, p, w, last, at),
{
    reveal(gives);
    let of = choose|of: Steps| #[trigger] are_steps(from, to, p.only, fits, set, of);
    lemma_replaces(to, of.mid, set, of.drop, last);
    if let means_as::Plan::Map { input: mid, set: sets, keep, drop } = last {
        assert(drop.names =~= seq![hidden()]);
        lemma_columns_told(q, t, e, p, w, set, sets, text);
        if p.only {
            if let means_as::Plan::Filter { input: first, condition } = *mid {
                lemma_first_told(q, t, e, p, w, from, fits, text, of, *first);
                lemma_condition_told(q, t, e, p, w, condition);
                let here = at.part(0).part(0);
                assert(gives_so(q, t, w, *first->Map_input, here.part(0)));
            }
        } else {
            lemma_first_told(q, t, e, p, w, from, fits, text, of, *mid);
            assert(gives_so(q, t, w, *mid->Map_input, at.part(0).part(0)));
        }
    }
}

proof fn lemma_condition_told(
    q: Asked,
    t: Tabled,
    e: Expr,
    p: Parse,
    w: World,
    condition: means_as::Predicate,
)
    requires
        t.stored == Map::<Text, Text>::empty(),
        condition == means_as::Predicate::Truth(means_as::Term::Field(hidden(), None)),
    ensures
        tells_mark(w, condition, q, t, e, p),
{
    assert forall|row: Record, here: Scope| #[trigger]
        is_marked(q, t, p, e, row) && #[trigger] asks(on_row(q, t, row), w, here) implies comes_to(
        w,
        condition,
        here,
        truth(
            Ok(
                if fits_at(q, t, row, e, p) {
                    Truth::True
                } else {
                    Truth::False
                },
            ),
        ),
    ) by {
        lemma_has_mark(q, t, e, p, row, here);
        lemma_mark_tells(w, here, fits_at(q, t, row, e, p));
    }
}

/// A marked row has its mark where the module looks for it.
proof fn lemma_has_mark(q: Asked, t: Tabled, e: Expr, p: Parse, row: Record, here: Scope)
    requires
        t.stored == Map::<Text, Text>::empty(),
        is_marked(q, t, p, e, row),
        here.row == row,
    ensures
        has_mark(here, fits_at(q, t, row, e, p)),
{
    lemma_is_marked(q, t, p, e, row);
    lemma_column_there(row, hidden());
}

proof fn lemma_columns_told(
    q: Asked,
    t: Tabled,
    e: Expr,
    p: Parse,
    w: World,
    set: Seq<(String, Term)>,
    sets: Seq<(Text, means_as::Term)>,
    text: Term,
)
    requires
        t.stored == Map::<Text, Text>::empty(),
        is_simple(p),
        sets_taken(set, p.parts@, text, named(p.parts@).len() as int),
        sets.len() == set.len(),
        forall|i: int|
            0 <= i < set.len() ==> (#[trigger] sets[i]).0 == set[i].0@ && says_term(
                set[i].1.formal(),
                sets[i].1,
            ),
        tells_text(w, text, q, t, e),
    ensures
        tells_columns(w, sets, q, t, e, p),
{
    let parts = p.parts@;
    assert forall|k: int| 0 <= k < sets.len() implies (#[trigger] sets[k]).0 == named(parts)[k] by {
        assert(set[k].0@ == named(parts)[k]);
    }
    assert forall|row: Record, here: Scope, k: int|
        0 <= k < sets.len() && #[trigger] is_marked(q, t, p, e, row) && #[trigger] asks(
            on_row(q, t, row),
            w,
            here,
        ) implies comes(
        w,
        (#[trigger] sets[k]).1,
        here,
        fate(Ok(told_column(q, t, row, e, p, k))),
    ) by {
        lemma_is_marked(q, t, p, e, row);
        lemma_has_mark(q, t, e, p, row, here);
        let fits = fits_at(q, t, row, e, p);
        let f = text_at(q, t, row, e);
        assert(is_alone(value(on_row(q, t, row), e), f));
        if let Ok(v) = f {
            if !fits {
                lemma_nothing_taken(parts, meant(v), p.relaxed, k);
            }
        }
        assert(worth_any(w, text, here, fate(f)));
        assert(tells_column(parts, k, text, set[k].1));
        assert(worth_any(w, set[k].1, here, fate(taken_of(parts, k, f))));
        assert(says_term(set[k].1.formal(), sets[k].1));
    }
}

proof fn lemma_first_told(
    q: Asked,
    t: Tabled,
    e: Expr,
    p: Parse,
    w: World,
    from: formal::Json,
    fits: Predicate,
    text: Term,
    of: Steps,
    first: means_as::Plan,
)
    requires
        is_simple(p),
        says_plan(of.first, first),
        is_node(of.first, "map"@, seq![("input"@, from), ("set"@, each_pair(of.one))]),
        of.one.len() == 1 && of.one[0].0@ == hidden(),
        forall|x: means_as::Term| #[trigger]
            says_term(of.one[0].1.formal(), x) ==> (x matches means_as::Term::Bool(p) && says(
                fits.formal(),
                *p,
            )),
        tests_fit(p.parts@, text, fits),
        tells_text(w, text, q, t, e),
    ensures
        first matches means_as::Plan::Map { input, set, keep, drop } && {
            &&& says_plan(from, *input)
            &&& keep is None && drop.names.len() == 0 && drop.like.len() == 0
            &&& set.len() == 1 && set[0].0 == hidden()
            &&& tells_fits(w, set[0].1, q, t, e, p)
        },
{
    lemma_map_read(of.first, from, of.one, first);
    if let means_as::Plan::Map { input, set, keep, drop } = first {
        let x = set[0].1;
        let r = of.one[0].1;
        assert(says_term(r.formal(), x));
        assert forall|row: Record, here: Scope|
            fits_row(q, t, row) && #[trigger] covers_text(q, t, row, e) && #[trigger] asks(
                on_row(q, t, row),
                w,
                here,
            ) implies comes(w, x, here, fate(told_fits(q, t, row, e, p))) by {
            assert(reads_text(q, t, row, e));
            let f = text_at(q, t, row, e);
            assert(is_alone(value(on_row(q, t, row), e), f));
            assert(worth_any(w, text, here, fate(f)));
            let may = truth(fitting(p.parts@, p.relaxed, f));
            assert(may_be(w, fits, here, may));
            lemma_bool_worth_any(w, r, fits, here, may);
            lemma_wider_worth_any(w, r, here, told_value(may), fate(told_fits(q, t, row, e, p)));
        }
    }
}

/// Whether a table is another with the columns of a pattern, each a text.
pub(in crate::kql) open spec fn is_parsed(
    from: Table,
    to: Table,
    only: bool,
    fits: Predicate,
    set: Seq<(String, Term)>,
    columns: Seq<(String, Type)>,
) -> bool {
    &&& is_made_in_steps(from.plan.formal(), to.plan.formal(), only, fits, set)
    &&& known(to.columns@) == set_columns(known(from.columns@), known(columns), columns.len())
    &&& to.open == from.open
    &&& to.order == from.order
    &&& to.copies.keeps_none()
    &&& typed_split(from.split@) ==> typed_split(to.split@)
}

/// The columns of a pattern, one after the other, are those of its pieces.
proof fn lemma_piece_columns(
    before: Seq<(Text, Type)>,
    parts: Seq<Piece>,
    more: Seq<(Text, Type)>,
    n: nat,
)
    requires
        all_plain(parts),
        n <= parts.len(),
        more.len() == named(parts).len(),
        forall|k: int| 0 <= k < more.len() ==> #[trigger] more[k] == (named(parts)[k], Type::Str),
    ensures
        piece_columns(before, parts, n) == set_columns(
            before,
            more,
            named(parts.take(n as int)).len(),
        ),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_piece_columns(before, parts, more, m);
        lemma_last_piece(parts, m as int);
        lemma_first_names(parts, n as int);
        assert(super::patterned::is_plain(parts[m as int]));
        if let Piece::Column(name, _, _) = parts[n - 1] {
            let k = named(parts.take(m as int)).len();
            assert(named(parts.take(n as int))[k as int] == name@);
            assert(more[k as int] == (name@, Type::Str));
        }
    } else {
        assert(parts.take(0).len() == 0);
    }
}

/// What the lowering of `parse` makes of a pattern that is covered is what the stage allows.
pub(in crate::kql) proof fn lemma_parsed(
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
        row0.search is None,
        row0.aggregates is None,
        is_converted(after.s.follows().says().rows, made.0, made.1, Type::Str, text),
        p.of == Some(e),
        is_simple(p) ==> {
            &&& tests_fit(p.parts@, text, fits)
            &&& sets_taken(set, p.parts@, text, named(p.parts@).len() as int)
            &&& names_texts(columns, p.parts@)
        },
        from.copies.keeps_none() ==> is_parsed(from, to, p.only, fits, set, columns),
    ensures
        walks_parse(k, from, after, to, p),
{
    assert forall|s: Stage|
        (s.is matches Does::Parse(of) && of == p) implies #[trigger] walks_stage(
        k,
        from,
        after,
        to,
        s,
    ) by {
        assert forall|q: Asked, w: World, t: Tabled|
            #![trigger at_work(k, from, q, t), sees(q, w)]
            at_work(k, from, q, t) && sees(q, w) && super::staged::covers_stage(
                q,
                t,
                s,
            ) implies carries(k, from, after, to, q, t, after_stage(q, t, s)) by {
            lemma_parsed_for(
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
                s,
                q,
                w,
                t,
            );
        }
    }
}

/// What the walk of a `parse` promises.
pub(in crate::kql) open spec fn walks_parse(
    before: Kql,
    from: Table,
    after: Kql,
    to: Table,
    p: Parse,
) -> bool {
    forall|s: Stage|
        (s.is matches Does::Parse(of) && of == p) ==> #[trigger] walks_stage(
            before,
            from,
            after,
            to,
            s,
        )
}

proof fn lemma_parsed_for(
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
    s: Stage,
    q: Asked,
    w0: World,
    t: Tabled,
)
    requires
        walks_term(k, row0, after, row1, e, made),
        row0.columns@ == from.columns@,
        row0.open == from.open,
        row0.side is None,
        row0.search is None,
        row0.aggregates is None,
        is_converted(after.s.follows().says().rows, made.0, made.1, Type::Str, text),
        p.of == Some(e),
        is_simple(p) ==> {
            &&& tests_fit(p.parts@, text, fits)
            &&& sets_taken(set, p.parts@, text, named(p.parts@).len() as int)
            &&& names_texts(columns, p.parts@)
        },
        from.copies.keeps_none() ==> is_parsed(from, to, p.only, fits, set, columns),
        s.is == Does::Parse(p),
        at_work(k, from, q, t),
        sees(q, w0),
        covers_parse(q, t, p),
    ensures
        carries(k, from, after, to, q, t, after_stage(q, t, s)),
{
    let parts = p.parts@;
    let u = parse_made(q, t, p, e);
    assert(reads_table(k, row0, q, t));
    let some = choose|row: Record| fits_row(q, t, row) && #[trigger] covers_text(q, t, row, e);
    assert(reads_text(q, t, some, e));
    lemma_tells_text(k, row0, after, row1, e, made, text, q, t, w0);
    assert forall|i: int| 0 <= i < parts.len() implies !((#[trigger] parts[i]) is Unread) by {
        assert(super::patterned::is_plain(parts[i]));
    }
    assert(after_stage(q, t, s) == u);
    if had_room(k, after) {
        lemma_piece_columns(t.columns, parts, known(columns), parts.len());
        assert(parts.take(parts.len() as int) =~= parts);
        super::sourced::lemma_knows_on(k, after, q);
        assert(at_work(after, to, q, u));
        if stands(k, from, q, t) {
            let plans = k.s.named();
            let (j, r) = (from.plan.formal(), to.plan.formal());
            assert forall|w: World, last: means_as::Plan, at: Scope|
                says_plan(r, last) && runs(q, w, plans) && bare(at) implies #[trigger] gives_so(
                q,
                u,
                w,
                last,
                at,
            ) by {
                lemma_tells_text(k, row0, after, row1, e, made, text, q, t, w);
                lemma_steps_told(q, t, e, p, w, plans, j, r, fits, set, text, last, at);
                lemma_parse_here(q, t, e, p, w, last, at);
            }
            reveal(gives);
        }
    }
}

/// One more column is set.
pub(in crate::kql) proof fn lemma_set_more(
    before: Seq<(String, Term)>,
    set: Seq<(String, Term)>,
    columns: Seq<(String, Type)>,
    parts: Seq<Piece>,
    text: Term,
    n: int,
)
    requires
        0 <= n < columns.len(),
        names_texts(columns, parts),
        sets_taken(before, parts, text, n),
        set.len() == n + 1,
        set.drop_last() == before,
        set[n].0@ == columns[n].0@,
        tells_column(parts, n, text, set[n].1),
    ensures
        sets_taken(set, parts, text, n + 1),
{
    assert forall|k: int| 0 <= k < n + 1 implies (#[trigger] set[k]).0@ == named(parts)[k]
        && tells_column(parts, k, text, set[k].1) by {
        if k < n {
            assert(set.drop_last()[k] == set[k]);
        } else {
            assert(columns[k].0@ == named(parts)[k]);
        }
    }
}

/// The columns of a pattern whose names are apart are apart.
pub(in crate::kql) proof fn lemma_are_apart(columns: Seq<(String, Type)>, parts: Seq<Piece>)
    requires
        names_texts(columns, parts),
        all_apart(named(parts)),
    ensures
        forall|a: int, b: int|
            0 <= a < b < columns.len() ==> (#[trigger] columns[a]).0@ != (#[trigger] columns[b]).0@,
{
    assert forall|a: int, b: int| 0 <= a < b < columns.len() implies (#[trigger] columns[a]).0@ != (
    #[trigger] columns[b]).0@ by {
        assert(named(parts)[a] != named(parts)[b]);
    }
}

/// A `parse` that is not covered promises nothing.
pub(in crate::kql) proof fn lemma_no_steps(k: Kql, from: Table, after: Kql, to: Table, p: Parse)
    requires
        p.of is None || !is_simple(p),
    ensures
        walks_parse(k, from, after, to, p),
{
}

// ------------------------------------------------------------------ that it covers something
/// A column of a text is covered at a row that has a text there: what is asked of what
/// `parse` reads is not more than can be.
proof fn check_a_column_is_covered(q: Asked, t: Tabled, row: Record, e: Expr, name: Text)
    requires
        e.says matches Says::Name(n) && n.text@ == name,
        name != hidden(),
        doubled(name) == name,
        found(t.columns, name) == Some(Type::Str),
        q.names.contains(name),
        t.stored == Map::<Text, Text>::empty(),
        in_order(row),
        !as_map(row).contains_key(hidden()),
        as_map(row).contains_key(name),
        as_map(row)[name] is Str,
    ensures
        covers_text(q, t, row, e),
{
    lemma_column_read(q, t, row, e, name);
    assert forall|fits: bool|
        reads_text(q, t, #[trigger] marked(row, fits), e) && value(
            on_row(q, t, marked(row, fits)),
            e,
        ) == value(on_row(q, t, row), e) by {
        lemma_unmarked(row, fits);
        lemma_column_read(q, t, marked(row, fits), e, name);
    }
}

proof fn lemma_column_read(q: Asked, t: Tabled, row: Record, e: Expr, name: Text)
    requires
        e.says matches Says::Name(n) && n.text@ == name,
        doubled(name) == name,
        found(t.columns, name) == Some(Type::Str),
        q.names.contains(name),
        t.stored == Map::<Text, Text>::empty(),
        in_order(row),
        as_map(row).contains_key(name),
        as_map(row)[name] is Str,
    ensures
        reads_text(q, t, row, e),
        value(on_row(q, t, row), e) == just(as_map(row)[name]),
{
    lemma_column_there(row, name);
    let v = as_map(row)[name];
    assert(one(v) == v);
    assert(value(on_row(q, t, row), e) == just(v));
    assert(is_alone(just(v), Ok(v)));
}

} // verus!
