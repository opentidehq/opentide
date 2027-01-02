//! `parse` and `parse-where` (#5243): the lowering of a stage that reads columns out of a text
//! makes the rows that KQL's meaning allows.
//!
//! What is covered is a pattern of texts, `*`s and columns of a text, and one with columns
//! of `long`, `int`, `real`, `bool` and `guid` that `takes_typed` takes, over a `string` that
//! comes to one outcome at a row, as a column does: the module reads it once for the test
//! and once for each column. Of a pattern with typed columns that is said of rows whose text
//! is sure (`is_sure`), under the two premises of [`converts_alike`] and under `token_blind`.
//! The rows of a table with a row that is not sure are not claimed. Of the test and the
//! columns alone it is said that where the first match has a value that is not plain, they
//! answer what a box does and nothing of their own (`sure::guesses_nothing`). Nothing is
//! said of `kind=relaxed`, of `datetime` and `timespan`, or of a text behind a typed column
//! that starts with a letter. The module keeps the test in a column of its own for a while
//! ([`hidden`]), so the rows may have none of that name, and what is read may not change by it.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use super::staged::typed_split;
use opentide_semantics::env::{Fate, Scope, Site, Stop, Table as Tuples, Tuple, as_map, each_row};
use opentide_semantics::json as formal;
use opentide_semantics::lazy::{
    Bit, Kind, is_decimal, is_first, lemma_captured, meets, reaches, signs,
};
use opentide_semantics::meaning::{World, table, term};
use opentide_semantics::module as means_as;
use opentide_semantics::nodes::{names_it, staying};
use opentide_semantics::truth::Truth;
use opentide_semantics::unicode::unicode_space;
use opentide_semantics::value::{Record, Text, Value, column, in_order, one, over, with};
use vstd::prelude::*;

use super::Kql;
use super::extended::{bared, lemma_bare_each, lemma_set_fits};
use super::frame::{
    asked, covered, goes_on, had_room, is_converted, known, lemma_given_here, means_term, ready,
    walks_term,
};
use super::meaning::tables::on_row;
use super::meaning::tables::parsed::{
    as_declared, has_match, is_cut, is_match, may_stop, parse_at, parse_rows, parses,
    piece_columns, scans, sets_piece, sets_read, takes, texts_from, white_alone, with_pieces,
    without_sign,
};
use super::meaning::tables::rows::{picks, row_by_row, set_value, then};
use super::meaning::tables::shapes::set_columns;
use super::meaning::texts::text_of as meant;
use super::meaning::values::{
    asks, by_box, by_row, converted as value_converted, expressed, row_for, type_name,
};
use super::meaning::{Asked, Tabled, constant, found, type_of, value};
use super::narrowed::lemma_one_each;
use super::parse::names_texts;
use super::patterned::{
    all_plain, bits_from, column_types, fate, fitting, holds_columns, is_closed, is_plain,
    lemma_captures, lemma_last_piece, lemma_plain_types, lemma_prefix, lemma_tests,
    lemma_types_named, named, pattern_of, scan_bits, taken, taken_of, takes_group, tests_fit,
    truth,
};
use super::renamed::lemma_all_there;
use super::scalar::Row;
use super::scanned::{
    all_scannable, behind, is_typed, lemma_one, off, pieces, plain, pre_of, token_blind, token_of,
    type_of_piece,
};
use super::sourced::lemma_map_read;
use super::staged::{
    after_stage, all_fit, at_work, bare, bare_rows, carries, covers_stage, fits_row, gives,
    gives_so, lemma_fits, reads_table, runs, sees, stands, stood, walks_stage,
};
use super::sure::{
    all_covered, all_fated, all_given, given, is_sure, lemma_fated_alike, lemma_name_column,
    lemma_name_there, lemma_picked_over, lemma_plain_sure, lemma_row_made, lemma_sure_tests,
    lemma_tells_plain, none_lettered, picked_row, plain_tokens, row_made, takes_typed, tells_given,
    texts_picked,
};
use super::texts::reads::lemma_text_worth;
use super::tree::{Does, Expr, Parse, Piece, Says, Stage};
use super::types::{Table, Type};
use crate::cql::flow::maps::lemma_replaces;
use crate::esql::value::doubled;
use crate::form::{Plan, Predicate, Term, Value as _};
use crate::made::nodes::is_node;
use crate::made::{cases_say, each as each_name, each_pair, says, says_plan, says_term};
use crate::profile::RowsSay;
use crate::told::applied::{
    lemma_column_there, lemma_filter_in_order, lemma_less_map, lemma_same_columns,
    lemma_with_in_order, lemma_with_map, less,
};
use crate::told::exact::{comes_to, heard, lemma_filter_comes_on, lemma_wider, may_be, sifted};
use crate::told::outcomes::drafts::{
    lemma_bool_worth_any, lemma_choose_worth_any, lemma_wider_worth_any,
};
use crate::told::outcomes::in_order as in_turn;
use crate::told::outcomes::{
    self, Comes, chooses, chosen, comes, just, lemma_truth_of_comes, told_truth, told_value,
    worth_any,
};
use crate::told::rows::{lemma_map_each, mapped, set_fates, set_on};
use crate::told::{alike, lemma_each};
use opentide_semantics::env::each;

pub(in crate::kql) mod regex;

#[cfg(verus_keep_ghost)]
use self::regex::{covers_regex, regex_made, walks_regex};
#[cfg(verus_keep_ghost)]
use super::frame::goes_with;
#[cfg(verus_keep_ghost)]
use super::meaning::tables::unbound;
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::tables::parsed::regex_covered;
#[cfg(verus_keep_ghost)]
use crate::kql::texts::groups_counted;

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

/// The patterns that the code is proved to lower: all that is covered, but for one with a
/// typed column before a letter of another script.
pub(in crate::kql) open spec fn takes_pattern(parts: Seq<Piece>, relaxed: bool) -> bool {
    all_plain(parts) || none_lettered(parts)
}

/// Whether the tables are proved for a pattern: any that is covered.
pub(in crate::kql) open spec fn is_taken(p: Parse) -> bool {
    &&& !p.regex
    &&& p.flags@.len() == 0
    &&& 0 < p.parts@.len() < i64::MAX
    &&& all_covered(p.parts@, p.relaxed)
    &&& all_apart(named(p.parts@))
}

/// Whether a pattern is covered, whatever is read.
pub(in crate::kql) open spec fn is_simple(p: Parse) -> bool {
    &&& is_taken(p)
    &&& takes_pattern(p.parts@, p.relaxed)
}

/// What a pattern with typed columns asks of a row, for the tokens that its columns can take:
/// its conversion comes to the same on the marked row as on the row, for the module reads it
/// there and KQL says it of the row; and the row's text does not stop the run, for the module
/// marks every row before it converts any, so a later row's stop would come first.
pub(in crate::kql) open spec fn converts_alike(
    q: Asked,
    t: Tabled,
    row: Record,
    e: Expr,
    parts: Seq<Piece>,
) -> bool {
    all_plain(parts) || {
        &&& text_at(q, t, row, e) matches Err(stop) ==> stop is Row
        &&& forall|i: int, tok: Text, fits: bool|
            #![trigger is_typed(parts, i), scans(type_of_piece(parts, i), tok), marked(row, fits)]
            is_typed(parts, i) && scans(type_of_piece(parts, i), tok) ==> value_converted(
                on_row(q, t, marked(row, fits)),
                just(Value::Str(tok)),
                Type::Str,
                type_of_piece(parts, i),
            ) == value_converted(
                on_row(q, t, row),
                just(Value::Str(tok)),
                Type::Str,
                type_of_piece(parts, i),
            )
    }
}

/// A row of which the stage is covered.
pub(in crate::kql) open spec fn covers_row(
    q: Asked,
    t: Tabled,
    row: Record,
    e: Expr,
    p: Parse,
) -> bool {
    &&& covers_text(q, t, row, e)
    &&& text_at(q, t, row, e) matches Ok(v) ==> is_sure(p.parts@, meant(v))
    &&& converts_alike(q, t, row, e, p.parts@)
}

/// Of `string` columns that is no more than that its text is covered.
pub(in crate::kql) proof fn lemma_plain_alike(q: Asked, t: Tabled, row: Record, e: Expr, p: Parse)
    requires
        all_plain(p.parts@),
    ensures
        converts_alike(q, t, row, e, p.parts@),
        covers_row(q, t, row, e, p) == covers_text(q, t, row, e),
{
    if text_at(q, t, row, e) matches Ok(v) {
        lemma_plain_sure(p.parts@, meant(text_at(q, t, row, e)->Ok_0));
    }
}

/// Each row that may come, and some row at all, for a table may be empty and the walk is the
/// same.
pub(in crate::kql) open spec fn covers_rows(q: Asked, t: Tabled, p: Parse) -> bool {
    p.of matches Some(e) && {
        &&& exists|row: Record| fits_row(q, t, row) && #[trigger] covers_row(q, t, row, e, p)
        &&& forall|rows: Seq<Record>, i: int|
            (t.may)(Ok(rows)) && all_fit(q, t, rows) && 0 <= i < rows.len() ==> covers_row(
                q,
                t,
                #[trigger] rows[i],
                e,
                p,
            )
    }
}

/// Whether each text of a pattern of `kind=regex` is one whose groups are counted, and there
/// are few enough of them and of the pieces that the numbers of the groups stay in an `i64`.
pub(in crate::kql) open spec fn written_regex(p: Parse) -> bool {
    &&& p.parts@.len() < 0x1_0000_0000
    &&& forall|i: int|
        0 <= i < p.parts@.len() ==> (#[trigger] p.parts@[i] matches Piece::Text(t)
            ==> groups_counted(t@) matches Some(many) && many < 0x8000_0000)
}

/// Whether the proof covers a `parse` over the rows of a table.
pub(in crate::kql) open spec fn covers_parse(q: Asked, t: Tabled, p: Parse) -> bool {
    ||| is_simple(p) && covers_rows(q, t, p)
    ||| covers_regex(q, t, p) && written_regex(p)
}

/// The walk of a stage of `kind=regex` is the walk of the stage.
pub(in crate::kql) proof fn lemma_regex_parsed(
    before: Kql,
    from: Table,
    after: Kql,
    to: Table,
    p: Parse,
)
    requires
        p.regex || p.flags@.len() > 0,
        written_regex(p) && regex_covered(p.parts@, p.flags@) && all_apart(named(p.parts@))
            ==> walks_regex(before, from, after, to, p),
    ensures
        walks_parse(before, from, after, to, p),
{
    assert forall|s: Stage|
        (s.is matches Does::Parse(of) && of == p) implies #[trigger] walks_stage(
        before,
        from,
        after,
        to,
        s,
    ) by {
        assert forall|q: Asked, w: World, t: Tabled|
            #![trigger at_work(before, from, q, t), sees(q, w)]
            at_work(before, from, q, t) && sees(q, w) && covers_stage(q, t, s) implies carries(
            before,
            from,
            after,
            to,
            q,
            t,
            after_stage(q, t, s),
        ) by {
            assert(covers_regex(q, t, p) && written_regex(p));
            assert(after_stage(q, t, s) == regex_made(q, t, p, p.of->0));
        }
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

/// The names of the first pieces are the first names.
pub(in crate::kql) proof fn lemma_first_names(parts: Seq<Piece>, n: int)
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

/// It is what KQL says of the match that the expression finds, or of none, and has its texts.
proof fn lemma_texts_means(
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
        with_pieces(
            q,
            t,
            parts,
            relaxed,
            row,
            of,
            n,
            picked_row(parts, row, texts_picked(parts, s), n),
        ),
        fits_row(
            q,
            Tabled { columns: piece_columns(t.columns, parts, n), ..t },
            picked_row(parts, row, texts_picked(parts, s), n),
        ),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_texts_means(q, t, parts, s, relaxed, of, row, m);
        let before = picked_row(parts, row, texts_picked(parts, s), m);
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
            assert(texts_picked(parts, s)[k as int] == v);
            let got = v;
            assert(takes(q, parts, relaxed, of, n, got));
            assert(as_declared(q, read, declared, got, v));
            let out = picked_row(parts, row, texts_picked(parts, s), n);
            assert(out == set_value(t.stored, before, name@, v));
            assert(sets_read(q, t, read, declared, name@, got, before, out));
            assert(sets_piece(q, t, parts, relaxed, of, n, before, out));
            assert(with_pieces(q, t, parts, relaxed, row, of, n, out));
        }
    }
}

/// What the stage makes of a row of `string` columns whose text comes to this.
pub(in crate::kql) open spec fn made_of(p: Parse, row: Record, f: Fate<Value>) -> Fate<
    Seq<Record>,
> {
    match f {
        Err(stop) => Err(stop),
        Ok(v) => if p.only && !has_match(meant(v), p.parts@, p.relaxed) {
            Ok(Seq::empty())
        } else {
            Ok(seq![picked_row(p.parts@, row, texts_picked(p.parts@, meant(v)), p.parts@.len())])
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
        is_taken(p),
        all_plain(p.parts@),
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
            picked_row(p.parts@, row, texts_picked(p.parts@, s), p.parts@.len()),
        ),
        fits_row(
            q,
            more_columns(t, p),
            picked_row(p.parts@, row, texts_picked(p.parts@, s), p.parts@.len()),
        ),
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
    lemma_texts_means(q, t, parts, s, p.relaxed, Some(of), row, parts.len());
    (pre, of)
}

/// The same where there is none.
proof fn lemma_no_match_means(q: Asked, t: Tabled, p: Parse, row: Record, s: Text)
    requires
        is_taken(p),
        all_plain(p.parts@),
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
            picked_row(p.parts@, row, texts_picked(p.parts@, s), p.parts@.len()),
        ),
        fits_row(
            q,
            more_columns(t, p),
            picked_row(p.parts@, row, texts_picked(p.parts@, s), p.parts@.len()),
        ),
{
    let parts = p.parts@;
    assert forall|k: int| #[trigger] taken(parts, k, s) == Seq::<char>::empty() by {
        lemma_nothing_taken(parts, s, p.relaxed, k);
    }
    lemma_texts_means(q, t, parts, s, p.relaxed, None, row, parts.len());
}

/// The table with the columns of a pattern.
pub(in crate::kql) open spec fn more_columns(t: Tabled, p: Parse) -> Tabled {
    Tabled { columns: piece_columns(t.columns, p.parts@, p.parts@.len()), ..t }
}

/// It is what KQL says.
proof fn lemma_made_means(q: Asked, t: Tabled, p: Parse, row: Record, f: Fate<Value>)
    requires
        is_taken(p),
        all_plain(p.parts@),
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
            picked_row(p.parts@, row, texts_picked(p.parts@, meant(v)), p.parts@.len()),
        ),
    ensures
        parses(q, t, p, row, Ok(v), made_of(p, row, Ok(v))),
{
    let s = v->Str_0;
    let parts = p.parts@;
    assert(meant(v) == s);
    assert(has_match(s, parts, p.relaxed));
    let out = picked_row(parts, row, texts_picked(parts, s), parts.len());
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

// ------------------------------------------------------------------ the values of a row
/// A row of the columns, each of a value that it may be given, has its texts.
proof fn lemma_picked_fits(
    q: Asked,
    asked_of: Asked,
    t: Tabled,
    p: Parse,
    s: Text,
    row: Record,
    values: Seq<Value>,
    n: nat,
)
    requires
        is_taken(p),
        t.stored == Map::<Text, Text>::empty(),
        fits_row(q, t, row),
        all_given(asked_of, p.parts@, s, values),
        n <= p.parts@.len(),
    ensures
        fits_row(
            q,
            Tabled { columns: piece_columns(t.columns, p.parts@, n), ..t },
            picked_row(p.parts@, row, values, n),
        ),
    decreases n,
{
    let parts = p.parts@;
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_picked_fits(q, asked_of, t, p, s, row, values, m);
        if let Piece::Column(name, read, declared) = parts[n - 1] {
            let k = named(parts.take(m as int)).len() as int;
            lemma_last_piece(parts, m as int);
            lemma_first_names(parts, n as int);
            assert(named(parts)[k] == name@) by {
                assert(named(parts.take(n as int))[k] == name@);
            }
            assert(doubled(name@) == name@);
            assert(given(asked_of, parts, s, m as int)(Ok(values[k])));
            if all_plain(parts) {
                assert(is_plain(parts[m as int]));
            }
            assert(read == declared);
            lemma_set_fits(
                q,
                Tabled { columns: piece_columns(t.columns, parts, m), ..t },
                Tabled { columns: piece_columns(t.columns, parts, n), ..t },
                picked_row(parts, row, values, m),
                name@,
                declared,
                values[k],
            );
        }
    }
}

/// `string` columns come to their texts.
proof fn lemma_fates_texts(q: Asked, parts: Seq<Piece>, s: Text, fates: Seq<Fate<Value>>)
    requires
        all_plain(parts),
        all_fated(q, parts, s, fates),
    ensures
        in_turn(fates) == Ok::<Seq<Value>, Stop>(texts_picked(parts, s)),
{
    assert forall|k: int| 0 <= k < fates.len() implies #[trigger] fates[k] == Ok::<Value, Stop>(
        texts_picked(parts, s)[k],
    ) by {
        assert(parts.take(parts.len() as int) =~= parts);
        lemma_name_column(parts, parts.len() as int, k);
        let i = choose|i: int|
            0 <= i < parts.len() && #[trigger] parts[i] is Column && named(parts.take(i)).len()
                == k;
        assert(is_plain(parts[i]));
        assert(given(q, parts, s, i)(fates[named(parts.take(i)).len() as int]));
    }
    lemma_all_there(fates, texts_picked(parts, s));
}

/// What a `map` makes of the fates of a row's columns is what KQL says of its text.
proof fn lemma_row_parses(
    q: Asked,
    t: Tabled,
    e: Expr,
    p: Parse,
    row: Record,
    fates: Seq<Fate<Value>>,
)
    requires
        is_taken(p),
        t.stored == Map::<Text, Text>::empty(),
        fits_row(q, t, row),
        covers_row(q, t, row, e, p),
        text_at(q, t, row, e) is Ok,
        p.only ==> fits_at(q, t, row, e, p),
        all_fated(
            on_row(q, t, marked(row, fits_at(q, t, row, e, p))),
            p.parts@,
            meant(text_at(q, t, row, e)->Ok_0),
            fates,
        ),
    ensures
        ({
            let g = row_made(p.parts@, row, fates);
            &&& parses(on_row(q, t, row), t, p, row, text_at(q, t, row, e), g)
            &&& g matches Ok(more) ==> forall|j: int|
                0 <= j < more.len() ==> fits_row(q, more_columns(t, p), #[trigger] more[j])
        }),
{
    let parts = p.parts@;
    let v = text_at(q, t, row, e)->Ok_0;
    let s = meant(v);
    let one = on_row(q, t, row);
    let there = on_row(q, t, marked(row, fits_at(q, t, row, e, p)));
    assert(is_alone(value(one, e), text_at(q, t, row, e)));
    assert(v is Str);
    assert(parts.take(parts.len() as int) =~= parts);
    let g = row_made(parts, row, fates);
    if all_plain(parts) {
        lemma_fates_texts(there, parts, s, fates);
        assert(fits_row(one, t, row));
        lemma_made_means(one, t, p, row, Ok(v));
        if p.only {
            lemma_sure_tests(parts, s, p.relaxed, opentide_semantics::text::Asks::First);
        }
        assert(g == made_of(p, row, Ok(v)));
        assert forall|more: Seq<Record>, j: int|
            g == Ok::<Seq<Record>, Stop>(more) && 0 <= j < more.len() implies fits_row(
            q,
            more_columns(t, p),
            #[trigger] more[j],
        ) by {
            assert(fits_row(one, more_columns(t, p), more[j]));
        }
    } else {
        lemma_fated_alike(there, one, parts, s, fates);
        lemma_row_made(one, t, p, row, s, fates);
        if in_turn(fates) is Ok {
            let values = in_turn(fates)->Ok_0;
            lemma_each_values(fates);
            assert(all_given(one, parts, s, values)) by {
                assert forall|i: int|
                    0 <= i < parts.len() && #[trigger] parts[i] is Column implies given(
                    one,
                    parts,
                    s,
                    i,
                )(Ok(values[named(parts.take(i)).len() as int])) by {
                    lemma_name_there(parts, i);
                    let k = named(parts.take(i)).len() as int;
                    assert(given(one, parts, s, i)(fates[k]));
                }
            }
            lemma_picked_fits(q, one, t, p, s, row, values, parts.len());
        }
    }
}

proof fn lemma_each_values(fates: Seq<Fate<Value>>)
    ensures
        in_turn(fates) is Ok ==> in_turn(fates)->Ok_0.len() == fates.len() && forall|k: int|
            0 <= k < fates.len() ==> #[trigger] fates[k] == Ok::<Value, Stop>(
                in_turn(fates)->Ok_0[k],
            ),
{
    let f = |i: int| fates[i];
    lemma_each_fates(fates.len(), f);
    assert(in_turn(fates) == each(fates.len(), f));
    if let Ok(values) = in_turn(fates) {
        assert forall|k: int| 0 <= k < fates.len() implies #[trigger] fates[k] == Ok::<Value, Stop>(
            values[k],
        ) by {
            assert(f(k) == Ok::<Value, Stop>(values[k]));
        }
    }
}

proof fn lemma_each_fates(n: nat, f: spec_fn(int) -> Fate<Value>)
    ensures
        each(n, f) is Ok ==> each(n, f)->Ok_0.len() == n && forall|k: int|
            0 <= k < n ==> f(k) == Ok::<Value, Stop>(#[trigger] each(n, f)->Ok_0[k]),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_each_fates(m, f);
        assert(f(m as int) == f(n - 1));
    }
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
        #![trigger covers_row(q, t, row, e, p)]
        fits_row(q, t, row) && covers_row(q, t, row, e, p) && text_at(q, t, row, e) is Ok && made
            == marked(row, fits_at(q, t, row, e, p))
}

/// What is known of it.
proof fn lemma_marked(q: Asked, t: Tabled, p: Parse, e: Expr, row: Record)
    requires
        fits_row(q, t, row),
        t.stored == Map::<Text, Text>::empty(),
        covers_row(q, t, row, e, p),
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
        fits_row(q, t, row) && #[trigger] covers_row(q, t, row, e, p) && #[trigger] asks(
            on_row(q, t, row),
            w,
            here,
        ) ==> comes(w, x, here, fate(told_fits(q, t, row, e, p)))
}

/// Whether the terms of the last `map` are the columns of the pattern, each of which comes
/// to what it may be given at each row that is marked.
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
    &&& forall|row: Record, here: Scope, i: int|
        0 <= i < p.parts@.len() && #[trigger] p.parts@[i] is Column && #[trigger] is_marked(
            q,
            t,
            p,
            e,
            row,
        ) && #[trigger] asks(on_row(q, t, row), w, here) ==> comes(
            w,
            sets[named(p.parts@.take(i)).len() as int].1,
            here,
            given(on_row(q, t, row), p.parts@, meant(text_at(q, t, row, e)->Ok_0), i),
        )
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
        #![trigger covers_row(q, t, row, e, p)]
        fits_row(q, t, row) && covers_row(q, t, row, e, p) && text_at(q, t, row, e) is Ok && made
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
        covers_row(q, t, one.row, e, p),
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

/// What the last `map` makes of a marked row: its columns' fates, and the row or the first
/// stop of them.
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
        bared(mapped(w, sets, None, drop, one, here)) == row_made(
            p.parts@,
            unmarked(one.row),
            set_fates(w, sets, here),
        ),
        all_fated(
            on_row(q, t, one.row),
            p.parts@,
            meant(text_at(q, t, one.row, e)->Ok_0),
            set_fates(w, sets, here),
        ),
{
    let parts = p.parts@;
    let s = meant(text_at(q, t, one.row, e)->Ok_0);
    let there = on_row(q, t, one.row);
    let vs = set_fates(w, sets, here);
    assert forall|i: int| 0 <= i < parts.len() && #[trigger] parts[i] is Column implies given(
        there,
        parts,
        s,
        i,
    )(vs[named(parts.take(i)).len() as int]) by {
        lemma_name_there(parts, i);
        let k = named(parts.take(i)).len() as int;
        assert(comes(w, sets[k].1, here, given(there, parts, s, i)));
        reveal(outcomes::comes);
        assert(alike(here.part(k as nat), here));
    }
    lemma_each_values(vs);
    if let Ok(values) = in_turn(vs) {
        lemma_all_there(vs, values);
        lemma_drops_mark(one.row, drop);
        lemma_picked_over(parts, unmarked(one.row), values, parts.len());
        assert(parts.take(parts.len() as int) =~= parts);
        assert(Seq::new(sets.len(), |k: int| (sets[k].0, values[k])) =~= Seq::new(
            named(parts).len(),
            |k: int| (named(parts)[k], values[k]),
        ));
        let made = set_on(one.row, sets, None, drop, values);
        assert(made == picked_row(parts, unmarked(one.row), values, parts.len()));
        assert(bare_rows(seq![Tuple { row: made, ..one }]) =~= seq![made]);
    }
}

// ------------------------------------------------------------------ the rows in their order
/// A row that the `map`s keep: its text is there, and has a match where only those are
/// wanted.
spec fn is_kept_row(q: Asked, t: Tabled, e: Expr, p: Parse, row: Record) -> bool {
    text_at(q, t, row, e) is Ok && (!p.only || fits_at(q, t, row, e, p))
}

/// Which marked rows come on to the columns.
spec fn sift(q: Asked, t: Tabled, e: Expr, p: Parse) -> spec_fn(Record) -> Seq<Record> {
    |made: Record|
        if !p.only || fits_at(q, t, made, e, p) {
            seq![made]
        } else {
            Seq::empty()
        }
}

/// The marked rows that come on, of the first `n`.
spec fn listed(q: Asked, t: Tabled, e: Expr, p: Parse, all: Seq<Record>, n: nat) -> Seq<Record>
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else {
        let done = listed(q, t, e, p, all, (n - 1) as nat);
        let row = all[n - 1];
        if is_kept_row(q, t, e, p, row) {
            done.push(marked(row, fits_at(q, t, row, e, p)))
        } else {
            done
        }
    }
}

/// Each row that comes on has its place, after those before it.
proof fn lemma_listed_place(
    q: Asked,
    t: Tabled,
    e: Expr,
    p: Parse,
    all: Seq<Record>,
    n: nat,
    i: nat,
)
    requires
        i < n,
    ensures
        listed(q, t, e, p, all, i).len() <= listed(q, t, e, p, all, n).len(),
        is_kept_row(q, t, e, p, all[i as int]) ==> listed(q, t, e, p, all, i).len() < listed(
            q,
            t,
            e,
            p,
            all,
            n,
        ).len() && listed(q, t, e, p, all, n)[listed(q, t, e, p, all, i).len() as int] == marked(
            all[i as int],
            fits_at(q, t, all[i as int], e, p),
        ),
    decreases n,
{
    if i + 1 < n {
        lemma_listed_place(q, t, e, p, all, (n - 1) as nat, i);
    }
}

/// The first `map`'s rows, sifted, are those.
proof fn lemma_listed(q: Asked, t: Tabled, e: Expr, p: Parse, all: Seq<Record>, n: nat)
    requires
        t.stored == Map::<Text, Text>::empty(),
        n <= all.len(),
        forall|i: int|
            0 <= i < all.len() ==> fits_row(q, t, #[trigger] all[i]) && covers_row(
                q,
                t,
                all[i],
                e,
                p,
            ),
    ensures
        each_row(n, |i: int| first_row(q, t, all[i], e, p)) matches Ok(rows) ==> flat(
            rows,
            sift(q, t, e, p),
        ) == listed(q, t, e, p, all, n),
    decreases n,
{
    let f = |i: int| first_row(q, t, all[i], e, p);
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_listed(q, t, e, p, all, m);
        let row = all[m as int];
        assert(fits_row(q, t, row));
        if let Ok(done) = each_row(m, f) {
            if text_at(q, t, row, e) is Ok {
                lemma_marked(q, t, p, e, row);
                let made = marked(row, fits_at(q, t, row, e, p));
                assert(f(m as int) == Ok::<Seq<Record>, Stop>(seq![made]));
                lemma_flat_more(done, seq![made], sift(q, t, e, p));
                let one = seq![made];
                assert(one.drop_last() =~= Seq::empty());
                assert(one.last() == made);
                assert(flat(one.drop_last(), sift(q, t, e, p)) == Seq::<Record>::empty());
                assert(flat(one, sift(q, t, e, p)) =~= sift(q, t, e, p)(made));
                assert(flat(done + one, sift(q, t, e, p)) =~= listed(q, t, e, p, all, n));
            }
        }
    }
}

/// Rows that stop alike where they stop stop alike together.
proof fn lemma_same_stops(
    n: nat,
    f: spec_fn(int) -> Fate<Seq<Record>>,
    g: spec_fn(int) -> Fate<Seq<Record>>,
)
    requires
        forall|i: int|
            0 <= i < n ==> match #[trigger] f(i) {
                Err(stop) => g(i) == Err::<Seq<Record>, Stop>(stop),
                Ok(_) => g(i) is Ok,
            },
    ensures
        each_row(n, f) matches Err(stop) ==> each_row(n, g) == Err::<Seq<Record>, Stop>(stop),
        each_row(n, f) is Ok ==> each_row(n, g) is Ok,
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_same_stops(m, f, g);
        assert(f(m as int) == f(n - 1));
    }
}

/// Stops that drop their rows stop nothing.
proof fn lemma_rows_only(n: nat, f: spec_fn(int) -> Fate<Seq<Record>>)
    requires
        forall|i: int| 0 <= i < n ==> (#[trigger] f(i) matches Err(stop) ==> stop is Row),
    ensures
        each_row(n, f) is Ok,
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_rows_only(m, f);
        assert(f(m as int) == f(n - 1));
    }
}

/// Where the first `map` stops no run, what the rows give, each at its place among those
/// that come on, is what those give.
proof fn lemma_in_places(
    q: Asked,
    t: Tabled,
    e: Expr,
    p: Parse,
    all: Seq<Record>,
    n: nat,
    pick: spec_fn(int) -> Fate<Seq<Record>>,
    at_place: spec_fn(int) -> Fate<Seq<Record>>,
)
    requires
        forall|i: int|
            0 <= i < n ==> #[trigger] pick(i) == (match text_at(q, t, all[i], e) {
                Err(stop) => Err::<Seq<Record>, Stop>(stop),
                Ok(_) => if is_kept_row(q, t, e, p, all[i]) {
                    at_place(listed(q, t, e, p, all, i as nat).len() as int)
                } else {
                    Ok(Seq::empty())
                },
            }),
        forall|i: int|
            0 <= i < n ==> (#[trigger] text_at(q, t, all[i], e) matches Err(stop) ==> stop is Row),
    ensures
        each_row(n, pick) == each_row(listed(q, t, e, p, all, n).len(), at_place),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_in_places(q, t, e, p, all, m, pick, at_place);
        assert(pick(m as int) == pick(n - 1));
        assert(text_at(q, t, all[m as int], e) matches Err(stop) ==> stop is Row);
        let len = listed(q, t, e, p, all, m).len();
        if is_kept_row(q, t, e, p, all[m as int]) {
            assert(listed(q, t, e, p, all, n).len() == len + 1);
        } else {
            assert(listed(q, t, e, p, all, n) == listed(q, t, e, p, all, m));
            if let Ok(done) = each_row(m, pick) {
                assert(done + Seq::empty() =~= done);
            }
        }
    }
}

// ------------------------------------------------------------------ the tables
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
        stood(t, at),
        sees(q, w),
        t.stored == Map::<Text, Text>::empty(),
        covers_rows(q, t, p),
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
                assert(covers_row(q, t, all[i], e, p));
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

/// What the last `map` makes of each of some marked rows, of its columns' fates at its place.
spec fn made_at(
    parts: Seq<Piece>,
    rows: Seq<Record>,
    fates: spec_fn(int) -> Seq<Fate<Value>>,
) -> spec_fn(int) -> Fate<Seq<Record>> {
    |j: int| row_made(parts, unmarked(rows[j]), fates(j))
}

/// What the last `map` makes of marked rows: at each place, of its columns' fates there.
proof fn lemma_last_table(
    q: Asked,
    t: Tabled,
    e: Expr,
    p: Parse,
    w: World,
    last: means_as::Plan,
    at: Scope,
) -> (fates: spec_fn(int) -> Seq<Fate<Value>>)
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
        match table(w, *last->Map_input, at.part(0)) {
            Err(stop) => bared(table(w, last, at)) == Err::<Seq<Record>, Stop>(stop),
            Ok(rows) => {
                &&& bared(table(w, last, at)) == each_row(
                    rows.len(),
                    made_at(p.parts@, bare_rows(rows), fates),
                )
                &&& forall|j: int|
                    0 <= j < rows.len() ==> all_fated(
                        on_row(q, t, rows[j].row),
                        p.parts@,
                        meant(text_at(q, t, (#[trigger] rows[j]).row, e)->Ok_0),
                        fates(j),
                    )
            },
        },
{
    lemma_map_each(w, last, at);
    let mid = table(w, *last->Map_input, at.part(0));
    let places = |j: int| set_fates(w, last->Map_set, at.part(9).on(j as nat, mid->Ok_0[j].row));
    if let means_as::Plan::Map { input, set, keep, drop } = last {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let f = |i: int|
                mapped(w, set, keep, drop, rows[i], at.part(9).on(i as nat, rows[i].row));
            let g = made_at(p.parts@, bare_rows(rows), places);
            assert forall|i: int| 0 <= i < rows.len() implies #[trigger] g(i) == bared(f(i))
                && all_fated(
                on_row(q, t, rows[i].row),
                p.parts@,
                meant(text_at(q, t, rows[i].row, e)->Ok_0),
                places(i),
            ) by {
                let here = at.part(9).on(i as nat, rows[i].row);
                assert(asks(on_row(q, t, rows[i].row), w, here));
                lemma_last_row(w, set, drop, q, t, e, p, rows[i], here);
            }
            lemma_bare_each(rows.len(), f, g, |r: Record| true);
            assert(bared(table(w, last, at)) == each_row(rows.len(), g));
            assert forall|j: int| 0 <= j < rows.len() implies all_fated(
                on_row(q, t, rows[j].row),
                p.parts@,
                meant(text_at(q, t, (#[trigger] rows[j]).row, e)->Ok_0),
                places(j),
            ) by {
                assert(g(j) == bared(f(j)));
            }
        }
    }
    places
}

/// The rows that the test keeps, of marked ones.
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
                &&& bare_rows(left) == flat(bare_rows(rows), sift(q, t, e, p))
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
            let make = |r: Record| r;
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
            lemma_flat_alike(bare_rows(rows), each, sift(q, t, e, p));
            let left = table(w, kept, at)->Ok_0;
            assert(bare_rows(left).map_values(make) =~= bare_rows(left));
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

/// The rows that they give: of those of the first `map` that come on, each of its columns'
/// fates at its place.
proof fn lemma_tables(
    q: Asked,
    t: Tabled,
    e: Expr,
    p: Parse,
    w: World,
    last: means_as::Plan,
    at: Scope,
) -> (r: ((means_as::Plan, Scope), Seq<Record>, spec_fn(int) -> Seq<Fate<Value>>))
    requires
        stood(t, at),
        sees(q, w),
        t.stored == Map::<Text, Text>::empty(),
        covers_rows(q, t, p),
        p.of == Some(e),
        tells_stage(q, t, e, p, w, last, at),
    ensures
        ({
            let (first, made, fates) = r;
            &&& stood(t, first.1)
            &&& tells_first(q, t, e, p, w, first.0, first.1)
            &&& match table(w, first.0, first.1) {
                Err(stop) => bared(table(w, last, at)) == Err::<Seq<Record>, Stop>(stop),
                Ok(rows) => {
                    &&& made == flat(bare_rows(rows), sift(q, t, e, p))
                    &&& bared(table(w, last, at)) == each_row(
                        made.len(),
                        made_at(p.parts@, made, fates),
                    )
                    &&& forall|j: int|
                        0 <= j < made.len() ==> all_fated(
                            on_row(q, t, made[j]),
                            p.parts@,
                            meant(text_at(q, t, #[trigger] made[j], e)->Ok_0),
                            fates(j),
                        )
                },
            }
        }),
{
    let mid = *last->Map_input;
    let first = if p.only {
        (*mid->Filter_input, at.part(0).part(0))
    } else {
        (mid, at.part(0))
    };
    lemma_first_table(q, t, e, p, w, first.0, first.1);
    if p.only {
        lemma_kept_table(q, t, e, p, w, mid, at.part(0));
    }
    let fates = lemma_last_table(q, t, e, p, w, last, at);
    let made = match table(w, mid, at.part(0)) {
        Ok(rows) => bare_rows(rows),
        Err(_) => Seq::empty(),
    };
    if let Ok(rows) = table(w, first.0, first.1) {
        if !p.only {
            let same = |r: Record| r;
            lemma_all_flat(bare_rows(rows), same);
            lemma_flat_alike(bare_rows(rows), |r: Record| seq![same(r)], sift(q, t, e, p));
            assert(bare_rows(rows).map_values(same) =~= bare_rows(rows));
        }
        let kept = table(w, mid, at.part(0))->Ok_0;
        assert(bare_rows(kept) =~= made);
        assert forall|j: int| 0 <= j < made.len() implies all_fated(
            on_row(q, t, made[j]),
            p.parts@,
            meant(text_at(q, t, #[trigger] made[j], e)->Ok_0),
            fates(j),
        ) by {
            assert(made[j] == kept[j].row);
        }
    }
    (first, made, fates)
}

proof fn lemma_each_alike(
    n: nat,
    f: spec_fn(int) -> Fate<Seq<Record>>,
    g: spec_fn(int) -> Fate<Seq<Record>>,
)
    requires
        forall|i: int| 0 <= i < n ==> #[trigger] f(i) == g(i),
    ensures
        each_row(n, f) == each_row(n, g),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_each_alike(m, f, g);
        assert(f(m as int) == f(n - 1));
    }
}

/// What is picked for a row is what KQL says of its text.
proof fn lemma_picked(
    q: Asked,
    t: Tabled,
    p: Parse,
    e: Expr,
    rows: Seq<Record>,
    i: int,
    g: Fate<Seq<Record>>,
)
    requires
        0 <= i < rows.len(),
        reads_text(q, t, rows[i], e),
        parses(on_row(q, t, rows[i]), t, p, rows[i], text_at(q, t, rows[i], e), g),
    ensures
        parse_at(q, t, p, e, rows)(i, g),
{
    let one = on_row(q, t, rows[i]);
    let f = text_at(q, t, rows[i], e);
    lemma_as_it_is(one, value(one, e), f);
    let may = super::meaning::values::converted(one, value(one, e), type_of(one, e), Type::Str);
    assert(may(f));
}

/// One row's share of what the plans give: it is allowed, and its rows have their texts.
#[verifier::spinoff_prover]
proof fn lemma_share(
    q: Asked,
    t: Tabled,
    e: Expr,
    p: Parse,
    all: Seq<Record>,
    i: int,
    fated: Seq<Fate<Value>>,
    g: Fate<Seq<Record>>,
)
    requires
        is_taken(p),
        t.stored == Map::<Text, Text>::empty(),
        0 <= i < all.len(),
        fits_row(q, t, all[i]),
        covers_row(q, t, all[i], e, p),
        is_kept_row(q, t, e, p, all[i]) ==> all_fated(
            on_row(q, t, marked(all[i], fits_at(q, t, all[i], e, p))),
            p.parts@,
            meant(text_at(q, t, all[i], e)->Ok_0),
            fated,
        ),
        g == (match text_at(q, t, all[i], e) {
            Err(stop) => Err::<Seq<Record>, Stop>(stop),
            Ok(_) => if is_kept_row(q, t, e, p, all[i]) {
                row_made(p.parts@, all[i], fated)
            } else {
                Ok(Seq::empty())
            },
        }),
    ensures
        parse_at(q, t, p, e, all)(i, g),
        g matches Ok(more) ==> forall|j: int|
            0 <= j < more.len() ==> fits_row(q, more_columns(t, p), #[trigger] more[j]),
{
    let row = all[i];
    let one = on_row(q, t, row);
    assert(covers_text(q, t, row, e));
    assert(reads_text(q, t, row, e));
    lemma_text_read(q, t, row, e);
    if is_kept_row(q, t, e, p, row) {
        lemma_row_parses(q, t, e, p, row, fated);
    } else if text_at(q, t, row, e) is Ok {
        lemma_unkept(one, t, p, row, text_at(q, t, row, e)->Ok_0);
    } else {
        lemma_stopped(one, t, p, row, text_at(q, t, row, e)->Err_0);
    }
    lemma_picked(q, t, p, e, all, i, g);
}

/// A row whose text stops comes to that stop.
proof fn lemma_stopped(q: Asked, t: Tabled, p: Parse, row: Record, stop: Stop)
    ensures
        parses(q, t, p, row, Err(stop), Err(stop)),
{
}

/// What is read of a row that is covered is a text.
proof fn lemma_text_read(q: Asked, t: Tabled, row: Record, e: Expr)
    requires
        reads_text(q, t, row, e),
    ensures
        text_at(q, t, row, e) matches Ok(v) ==> v is Str,
{
    assert(is_alone(value(on_row(q, t, row), e), text_at(q, t, row, e)));
}

/// A row with no match, where only those with one are wanted, gives none.
proof fn lemma_unkept(q: Asked, t: Tabled, p: Parse, row: Record, v: Value)
    requires
        v is Str,
        p.only,
        !has_match(meant(v), p.parts@, p.relaxed),
    ensures
        parses(q, t, p, row, Ok(v), Ok(Seq::empty())),
{
}

/// The same of a row of the first `map`'s, whose columns' fates are those at its place.
#[verifier::spinoff_prover]
proof fn lemma_share_at(
    q: Asked,
    t: Tabled,
    e: Expr,
    p: Parse,
    all: Seq<Record>,
    i: int,
    made: Seq<Record>,
    fates: spec_fn(int) -> Seq<Fate<Value>>,
    g: Fate<Seq<Record>>,
)
    requires
        is_taken(p),
        t.stored == Map::<Text, Text>::empty(),
        0 <= i < all.len(),
        fits_row(q, t, all[i]),
        covers_row(q, t, all[i], e, p),
        made == listed(q, t, e, p, all, all.len()),
        forall|j: int|
            0 <= j < made.len() ==> all_fated(
                on_row(q, t, made[j]),
                p.parts@,
                meant(text_at(q, t, #[trigger] made[j], e)->Ok_0),
                fates(j),
            ),
        g == (match text_at(q, t, all[i], e) {
            Err(stop) => Err::<Seq<Record>, Stop>(stop),
            Ok(_) => if is_kept_row(q, t, e, p, all[i]) {
                made_at(p.parts@, made, fates)(listed(q, t, e, p, all, i as nat).len() as int)
            } else {
                Ok(Seq::empty())
            },
        }),
    ensures
        parse_at(q, t, p, e, all)(i, g),
        g matches Ok(more) ==> forall|j: int|
            0 <= j < more.len() ==> fits_row(q, more_columns(t, p), #[trigger] more[j]),
{
    let row = all[i];
    let j = listed(q, t, e, p, all, i as nat).len() as int;
    if is_kept_row(q, t, e, p, row) {
        lemma_place(q, t, e, p, all, i, made, fates);
        lemma_share(q, t, e, p, all, i, fates(j), g);
    } else {
        lemma_share(q, t, e, p, all, i, Seq::empty(), g);
    }
}

/// The fates at the place of a row that comes on are those of its columns.
#[verifier::spinoff_prover]
proof fn lemma_place(
    q: Asked,
    t: Tabled,
    e: Expr,
    p: Parse,
    all: Seq<Record>,
    i: int,
    made: Seq<Record>,
    fates: spec_fn(int) -> Seq<Fate<Value>>,
)
    requires
        t.stored == Map::<Text, Text>::empty(),
        0 <= i < all.len(),
        fits_row(q, t, all[i]),
        covers_row(q, t, all[i], e, p),
        is_kept_row(q, t, e, p, all[i]),
        made == listed(q, t, e, p, all, all.len()),
        forall|j: int|
            0 <= j < made.len() ==> all_fated(
                on_row(q, t, made[j]),
                p.parts@,
                meant(text_at(q, t, #[trigger] made[j], e)->Ok_0),
                fates(j),
            ),
    ensures
        ({
            let j = listed(q, t, e, p, all, i as nat).len() as int;
            &&& made_at(p.parts@, made, fates)(j) == row_made(p.parts@, all[i], fates(j))
            &&& all_fated(
                on_row(q, t, marked(all[i], fits_at(q, t, all[i], e, p))),
                p.parts@,
                meant(text_at(q, t, all[i], e)->Ok_0),
                fates(j),
            )
        }),
{
    let row = all[i];
    let j = listed(q, t, e, p, all, i as nat).len() as int;
    lemma_listed_place(q, t, e, p, all, all.len(), i as nat);
    lemma_kept_place(q, t, e, p, row);
    assert(made[j] == marked(row, fits_at(q, t, row, e, p)));
}

/// A marked row has the text of its row, and is that row without the mark.
proof fn lemma_kept_place(q: Asked, t: Tabled, e: Expr, p: Parse, row: Record)
    requires
        fits_row(q, t, row),
        t.stored == Map::<Text, Text>::empty(),
        covers_row(q, t, row, e, p),
    ensures
        unmarked(marked(row, fits_at(q, t, row, e, p))) == row,
        text_at(q, t, marked(row, fits_at(q, t, row, e, p)), e) == text_at(q, t, row, e),
{
    lemma_marked(q, t, p, e, row);
}

/// A row that stops the first `map`, where nothing is typed: what KQL says of each row's text
/// alone, which stops where that does.
proof fn lemma_text_share(q: Asked, t: Tabled, e: Expr, p: Parse, all: Seq<Record>, i: int)
    requires
        all_plain(p.parts@),
        is_taken(p),
        t.stored == Map::<Text, Text>::empty(),
        0 <= i < all.len(),
        fits_row(q, t, all[i]),
        reads_text(q, t, all[i], e),
    ensures
        ({
            let g = made_of(p, all[i], text_at(q, t, all[i], e));
            &&& parse_at(q, t, p, e, all)(i, g)
            &&& g matches Ok(more) ==> forall|j: int|
                0 <= j < more.len() ==> fits_row(q, more_columns(t, p), #[trigger] more[j])
        }),
{
    let one = on_row(q, t, all[i]);
    let f = text_at(q, t, all[i], e);
    assert(is_alone(value(one, e), f));
    assert(fits_row(one, t, all[i]));
    lemma_made_means(one, t, p, all[i], f);
    let g = made_of(p, all[i], f);
    assert forall|more: Seq<Record>, j: int|
        g == Ok::<Seq<Record>, Stop>(more) && 0 <= j < more.len() implies fits_row(
        q,
        more_columns(t, p),
        #[trigger] more[j],
    ) by {
        assert(fits_row(one, more_columns(t, p), more[j]));
    }
    lemma_picked(q, t, p, e, all, i, g);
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
        stood(parse_made(q, t, p, e), at),
        sees(q, w),
        t.stored == Map::<Text, Text>::empty(),
        is_taken(p),
        covers_rows(q, t, p),
        p.of == Some(e),
        tells_stage(q, t, e, p, w, last, at),
    ensures
        gives_so(q, parse_made(q, t, p, e), w, last, at),
{
    let u = parse_made(q, t, p, e);
    let (first, made, fates) = lemma_tables(q, t, e, p, w, last, at);
    lemma_first_table(q, t, e, p, w, first.0, first.1);
    match table(w, *first.0->Map_input, first.1.part(0)) {
        Err(stop) => {
            assert((t.may)(Err::<Seq<Record>, Stop>(stop)));
        },
        Ok(rows) => {
            let all = bare_rows(rows);
            assert forall|k: int| 0 <= k < all.len() implies fits_row(q, t, #[trigger] all[k])
                && covers_row(q, t, all[k], e, p) by {}
            let f = |i: int| first_row(q, t, rows[i].row, e, p);
            let g = bared(table(w, last, at));
            let good = |r: Record| fits_row(q, more_columns(t, p), r);
            let fa = |i: int| first_row(q, t, all[i], e, p);
            lemma_each_alike(rows.len(), f, fa);
            lemma_listed(q, t, e, p, all, all.len());
            let pick = if each_row(rows.len(), f) is Ok {
                |i: int|
                    match text_at(q, t, all[i], e) {
                        Err(stop) => Err::<Seq<Record>, Stop>(stop),
                        Ok(_) => if is_kept_row(q, t, e, p, all[i]) {
                            made_at(p.parts@, made, fates)(
                                listed(q, t, e, p, all, i as nat).len() as int,
                            )
                        } else {
                            Ok(Seq::empty())
                        },
                    }
            } else {
                |i: int| made_of(p, all[i], text_at(q, t, all[i], e))
            };
            if each_row(rows.len(), f) is Ok {
                assert forall|i: int| 0 <= i < rows.len() implies parse_at(q, t, p, e, all)(
                    i,
                    #[trigger] pick(i),
                ) && (pick(i) matches Ok(more) ==> forall|j: int|
                    0 <= j < more.len() ==> good(#[trigger] more[j])) by {
                    lemma_share_at(q, t, e, p, all, i, made, fates, pick(i));
                }
                assert forall|i: int| 0 <= i < all.len() implies (#[trigger] text_at(
                    q,
                    t,
                    all[i],
                    e,
                ) matches Err(stop) ==> stop is Row) by {
                    assert(covers_row(q, t, all[i], e, p));
                    if let Err(stop) = text_at(q, t, all[i], e) {
                        if !(stop is Row) {
                            assert(all_plain(p.parts@) ==> true);
                            lemma_stops_there(rows.len(), f, i);
                        }
                    }
                }
                let at_place = made_at(p.parts@, made, fates);
                lemma_in_places(q, t, e, p, all, all.len(), pick, at_place);
                assert(g == each_row(all.len(), pick));
            } else {
                assert(all_plain(p.parts@)) by {
                    if !all_plain(p.parts@) {
                        assert forall|i: int| 0 <= i < rows.len() implies (#[trigger] f(
                            i,
                        ) matches Err(stop) ==> stop is Row) by {
                            assert(covers_row(q, t, all[i], e, p));
                        }
                        lemma_rows_only(rows.len(), f);
                    }
                }
                assert forall|i: int| 0 <= i < rows.len() implies parse_at(q, t, p, e, all)(
                    i,
                    #[trigger] pick(i),
                ) && (pick(i) matches Ok(more) ==> forall|j: int|
                    0 <= j < more.len() ==> good(#[trigger] more[j])) by {
                    assert(covers_row(q, t, all[i], e, p));
                    assert(fits_row(q, t, all[i]));
                    lemma_text_share(q, t, e, p, all, i);
                }
                assert forall|i: int| 0 <= i < rows.len() implies match #[trigger] f(i) {
                    Err(stop) => pick(i) == Err::<Seq<Record>, Stop>(stop),
                    Ok(_) => pick(i) is Ok,
                } by {
                    assert(all[i] == rows[i].row);
                }
                lemma_same_stops(rows.len(), f, pick);
                assert(g == each_row(all.len(), pick));
            }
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

/// A run stops where a row stops it and no row before it does.
proof fn lemma_stops_there(n: nat, f: spec_fn(int) -> Fate<Seq<Record>>, i: int)
    requires
        0 <= i < n,
        f(i) matches Err(stop) && !(stop is Row),
    ensures
        each_row(n, f) is Err,
    decreases n,
{
    if i + 1 < n {
        lemma_stops_there((n - 1) as nat, f, i);
    }
}

/// What the stage makes of a table.
pub(in crate::kql) open spec fn parse_made(q: Asked, t: Tabled, p: Parse, e: Expr) -> Tabled {
    Tabled { may: then(t.may, parse_rows(q, t, p, e)), ..more_columns(t, p) }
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
        goes_with(unbound(q), k, after),
        row1 == row0,
        had_room(k, after) && super::frame::plans_said(after.s.named(), w) ==> tells_text(
            w,
            text,
            q,
            t,
            e,
        ),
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
    lemma_given_here(k.given@, t.given, q, one.row, k.s.named());
    assert(asked(k, row0, one) && asks(one, w, here));
    if had_room(k, after) && super::frame::plans_said(after.s.named(), w) {
        assert forall|row: Record, here: Scope|
            fits_row(q, t, row) && #[trigger] reads_text(q, t, row, e) && #[trigger] asks(
                on_row(q, t, row),
                w,
                here,
            ) implies worth_any(w, text, here, fate(text_at(q, t, row, e))) by {
            lemma_fits(q, t, row);
            let one = on_row(q, t, row);
            lemma_given_here(k.given@, t.given, q, one.row, k.s.named());
            assert(asked(k, row0, one));
            assert(asks(one, w, here));
            assert(ready(one, w, k, after));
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

/// Whether the columns' terms are each within what the column may be given, asked as a
/// conversion of the profile's `rows` is.
pub(in crate::kql) open spec fn sets_given(
    rows: RowsSay,
    set: Seq<(String, Term)>,
    parts: Seq<Piece>,
    text: Term,
) -> bool {
    &&& set.len() == named(parts).len()
    &&& forall|k: int| 0 <= k < set.len() ==> (#[trigger] set[k]).0@ == named(parts)[k]
    &&& forall|i: int|
        0 <= i < parts.len() && #[trigger] parts[i] is Column ==> tells_given(
            rows,
            parts,
            i,
            text,
            set[named(parts.take(i)).len() as int].1,
        )
}

/// Of `string` columns, columns that give what the expression takes are such.
pub(in crate::kql) proof fn lemma_sets_given(
    rows: RowsSay,
    set: Seq<(String, Term)>,
    parts: Seq<Piece>,
    text: Term,
)
    requires
        parts.len() > 0,
        all_plain(parts),
        sets_taken(set, parts, text, named(parts).len() as int),
    ensures
        sets_given(rows, set, parts, text),
{
    assert forall|i: int| 0 <= i < parts.len() && #[trigger] parts[i] is Column implies tells_given(
        rows,
        parts,
        i,
        text,
        set[named(parts.take(i)).len() as int].1,
    ) by {
        lemma_name_there(parts, i);
        let k = named(parts.take(i)).len() as int;
        assert(tells_column(parts, k, text, set[k].1));
        lemma_tells_plain(rows, parts, i, text, set[k].1);
    }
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
pub(in crate::kql) proof fn lemma_mark_read(w: World, mark: Predicate, at: Scope, fits: bool)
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
        stood(t, at),
        runs(q, w, named_plans),
        t.stored == Map::<Text, Text>::empty(),
        is_taken(p),
        covers_rows(q, t, p),
        p.of == Some(e),
        gives(from, named_plans, q, t),
        is_made_in_steps(from, to, p.only, fits, set),
        tests_fit(p.parts@, text, fits),
        sets_given(q.rows, set, p.parts@, text),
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
        is_taken(p),
        sets_given(q.rows, set, p.parts@, text),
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
    assert forall|row: Record, here: Scope, i: int|
        0 <= i < parts.len() && #[trigger] parts[i] is Column && #[trigger] is_marked(
            q,
            t,
            p,
            e,
            row,
        ) && #[trigger] asks(on_row(q, t, row), w, here) implies comes(
        w,
        sets[named(parts.take(i)).len() as int].1,
        here,
        given(on_row(q, t, row), parts, meant(text_at(q, t, row, e)->Ok_0), i),
    ) by {
        lemma_is_marked(q, t, p, e, row);
        lemma_has_mark(q, t, e, p, row, here);
        lemma_name_there(parts, i);
        let k = named(parts.take(i)).len() as int;
        let f = text_at(q, t, row, e);
        assert(is_alone(value(on_row(q, t, row), e), f));
        let v = f->Ok_0;
        assert(worth_any(w, text, here, fate(Ok(v))));
        if all_plain(parts) {
            lemma_plain_sure(parts, meant(v));
            lemma_sure_tests(parts, meant(v), false, opentide_semantics::text::Asks::First);
            lemma_sure_tests(parts, meant(v), p.relaxed, opentide_semantics::text::Asks::First);
        }
        assert(has_mark(here, has_match(meant(v), parts, false)));
        assert(tells_given(q.rows, parts, i, text, set[k].1));
        assert(worth_any(w, set[k].1, here, given(on_row(q, t, row), parts, meant(v), i)));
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
        is_taken(p),
        covers_rows(q, t, p),
        p.of == Some(e),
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
            fits_row(q, t, row) && #[trigger] covers_row(q, t, row, e, p) && #[trigger] asks(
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
        forall|i: int|
            0 <= i < parts.len() ==> (#[trigger] parts[i] matches Piece::Column(_, read, declared)
                ==> read == declared),
        n <= parts.len(),
        more.len() == named(parts).len(),
        forall|k: int|
            0 <= k < more.len() ==> #[trigger] more[k] == (named(parts)[k], column_types(parts)[k]),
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
        lemma_prefix(parts, n as int);
        if let Piece::Column(name, read, declared) = parts[n - 1] {
            let k = named(parts.take(m as int)).len();
            assert(named(parts.take(n as int))[k as int] == name@);
            assert(column_types(parts.take(n as int))[k as int] == read);
            assert(read == declared);
            assert(more[k as int] == (name@, declared));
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
        row0.stands is None,
        is_converted(after.s.follows().says().rows, made.0, made.1, Type::Str, text),
        p.of == Some(e),
        is_simple(p) ==> {
            &&& tests_fit(p.parts@, text, fits)
            &&& sets_given(after.s.follows().says().rows, set, p.parts@, text)
            &&& names_texts(columns, p.parts@)
        },
        from.copies.keeps_none() ==> is_parsed(from, to, p.only, fits, set, columns),
        !p.regex,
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
        row0.stands is None,
        is_converted(after.s.follows().says().rows, made.0, made.1, Type::Str, text),
        p.of == Some(e),
        is_simple(p) ==> {
            &&& tests_fit(p.parts@, text, fits)
            &&& sets_given(after.s.follows().says().rows, set, p.parts@, text)
            &&& names_texts(columns, p.parts@)
        },
        from.copies.keeps_none() ==> is_parsed(from, to, p.only, fits, set, columns),
        s.is == Does::Parse(p),
        at_work(k, from, q, t),
        sees(q, w0),
        covers_parse(q, t, p),
        !p.regex,
    ensures
        carries(k, from, after, to, q, t, after_stage(q, t, s)),
{
    let parts = p.parts@;
    let u = parse_made(q, t, p, e);
    super::sourced::lemma_at_hand(k, q);
    assert(reads_table(k, row0, q, t));
    let some = choose|row: Record| fits_row(q, t, row) && #[trigger] covers_text(q, t, row, e);
    assert(reads_text(q, t, some, e));
    lemma_tells_text(k, row0, after, row1, e, made, text, q, t, w0);
    assert forall|i: int| 0 <= i < parts.len() implies !((#[trigger] parts[i]) is Unread) by {
        if all_plain(parts) {
            assert(super::patterned::is_plain(parts[i]));
        } else {
            assert(all_scannable(parts));
        }
    }
    assert forall|i: int| 0 <= i < parts.len() implies (#[trigger] parts[i] matches Piece::Column(
        _,
        read,
        declared,
    ) ==> read == declared) by {
        if all_plain(parts) {
            assert(super::patterned::is_plain(parts[i]));
        }
    }
    assert(after_stage(q, t, s) == u);
    if had_room(k, after) {
        lemma_types_named(parts);
        lemma_piece_columns(t.columns, parts, known(columns), parts.len());
        assert(parts.take(parts.len() as int) =~= parts);
        super::staged::lemma_at_work_on(k, after, from, q, t);
        assert(at_work(after, to, q, u));
        if stands(k, from, q, t) {
            let plans = after.s.named();
            super::staged::lemma_more_named(from.plan.formal(), k.s.named(), plans, q, t);
            let (j, r) = (from.plan.formal(), to.plan.formal());
            assert forall|w: World, last: means_as::Plan, at: Scope|
                says_plan(r, last) && runs(q, w, plans) && stood(u, at) implies #[trigger] gives_so(
                q,
                u,
                w,
                last,
                at,
            ) by {
                super::frame::lemma_fewer_plans(k.s.named(), plans, w);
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
        forall|q: Asked, t: Tabled| !#[trigger] covers_parse(q, t, p),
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

// ------------------------------------------------------------------ and of a typed column
/// The pattern `"n=" x:long ";"`.
spec fn is_counted(parts: Seq<Piece>) -> bool {
    &&& parts.len() == 3
    &&& parts[0] matches Piece::Text(t) && t@ == "n="@
    &&& parts[1] matches Piece::Column(_, read, declared) && read == Type::Long && declared
        == Type::Long
    &&& parts[2] matches Piece::Text(t) && t@ == ";"@
}

/// The profile's row of a conversion, asked as a box or as its expression, reads its
/// argument and nothing of the row of the table. The catalog's rows do so: each is an
/// expression over the argument it is given.
pub(in crate::kql) open spec fn reads_argument(q: Asked, t: Tabled, from: Type, to: Type) -> bool {
    let name = type_name(from) + "::"@ + type_name(to);
    row_for(q.rows, "conversion"@, name, 1) matches Some(made) ==> forall|
        a: Record,
        b: Record,
        args: Seq<Comes>,
    |
        #![trigger expressed(on_row(q, t, a), made, args), expressed(on_row(q, t, b), made, args)]
        expressed(on_row(q, t, a), made, args) == expressed(on_row(q, t, b), made, args)
}

/// Something is claimed of it. That `;` is no white space is a premise: which characters
/// are, the meaning leaves to Unicode's property.
proof fn check_a_typed_column_is_taken(parts: Seq<Piece>)
    requires
        is_counted(parts),
        token_blind(),
        !unicode_space(';'),
    ensures
        all_covered(parts, false),
        takes_typed(parts, false),
        takes_pattern(parts, false),
{
    reveal_strlit("n=");
    reveal_strlit(";");
    reveal_with_fuel(texts_from, 3);
    assert(!is_plain(parts[1]));
    assert(texts_from(parts, 2) =~= seq![';']);
    assert(behind(parts, 1) == texts_from(parts, 2));
    assert(!white_alone(seq![';'])) by {
        assert(seq![';'][0] == ';');
    }
    assert forall|i: int| #[trigger] is_typed(parts, i) implies i == 1 by {}
}

/// A split of `n=5;` that the bits reach has `5` for its token.
proof fn lemma_counted_token(parts: Seq<Piece>, o: Seq<Text>)
    requires
        is_counted(parts),
        reaches(scan_bits(parts), is_closed(parts), "n=5;"@, 0, o),
    ensures
        token_of(parts, o, 1) == "5"@,
{
    reveal_strlit("n=");
    reveal_strlit(";");
    reveal_strlit("n=5;");
    reveal_strlit("5");
    reveal_with_fuel(texts_from, 3);
    reveal_with_fuel(may_stop, 3);
    reveal_with_fuel(bits_from, 4);
    reveal_with_fuel(off, 2);
    let bits = scan_bits(parts);
    let s = "n=5;"@;
    assert(bits =~= seq![
        Bit::Any,
        Bit::Letters("n="@),
        Bit::Blank,
        Bit::Token(Kind::Whole),
        Bit::Gap(false),
        Bit::Letters(";"@),
    ]) by {
        assert(texts_from(parts, 2) =~= seq![';']);
        assert(texts_from(parts, 2) != seq![' ']) by {
            assert(texts_from(parts, 2)[0] != seq![' '][0]);
        }
    }
    let closed = is_closed(parts);
    assert(closed);
    let (b1, o1) = (bits.skip(1), o.skip(1));
    let (b2, o2) = (b1.skip(1), o1.skip(1));
    let (b3, o3) = (b2.skip(1), o2.skip(1));
    let (b4, o4) = (b3.skip(1), o3.skip(1));
    let (b5, o5) = (b4.skip(1), o4.skip(1));
    let (b6, o6) = (b5.skip(1), o5.skip(1));
    let a = o[0].len();
    assert(reaches(b1, closed, s, a, o1));
    assert(o1[0] == "n="@);
    assert(s.subrange(a as int, a + 2int)[0] == 'n');
    assert(a == 0);
    assert(reaches(b2, closed, s, 2, o2));
    let m = o2[0].len();
    assert(reaches(b3, closed, s, 2 + m, o3));
    let k = o3[0].len();
    assert(meets(b3[0], o3[0]));
    assert(k > 0);
    assert(reaches(b4, closed, s, 2 + m + k, o4));
    let g = o4[0].len();
    assert(reaches(b5, closed, s, 2 + m + k + g, o5));
    assert(o5[0] == ";"@);
    assert(reaches(b6, closed, s, 2 + m + k + g + 1, o6));
    assert(m == 0 && k == 1 && g == 0);
    assert(o3[0] =~= "5"@);
    assert(off(parts, 1) == 2);
}

/// `n=5;` is a text of which something is claimed, and it has a match.
proof fn check_a_typed_column_matches(parts: Seq<Piece>)
    requires
        is_counted(parts),
        token_blind(),
        !unicode_space(';'),
    ensures
        is_sure(parts, "n=5;"@),
        has_match("n=5;"@, parts, false),
{
    check_a_typed_column_is_taken(parts);
    reveal_strlit("n=");
    reveal_strlit(";");
    reveal_strlit("n=5;");
    reveal_strlit("5");
    reveal_with_fuel(texts_from, 3);
    reveal_with_fuel(may_stop, 3);
    reveal_with_fuel(bits_from, 4);
    reveal_with_fuel(reaches, 7);
    let bits = scan_bits(parts);
    let closed = is_closed(parts);
    let s = "n=5;"@;
    assert(plain(Type::Long, "5"@)) by {
        assert(without_sign("5"@) == "5"@);
    }
    assert forall|o: Seq<Text>| #[trigger] is_first(bits, closed, s, 0, o) implies plain_tokens(
        parts,
        o,
    ) by {
        lemma_counted_token(parts, o);
    }
    let found = seq![Seq::empty(), "n="@, Seq::empty(), "5"@, Seq::empty(), ";"@];
    assert(reaches(bits, closed, s, 0, found)) by {
        assert(texts_from(parts, 2) =~= seq![';']);
        assert(s.subrange(0, 0) =~= Seq::empty());
        assert(s.subrange(0, 2) =~= "n="@);
        assert(s.subrange(2, 2) =~= Seq::empty());
        assert(s.subrange(2, 3) =~= "5"@);
        assert(s.subrange(3, 3) =~= Seq::empty());
        assert(s.subrange(3, 4) =~= ";"@);
        assert(is_decimal("5"@.skip(signs("5"@))));
    }
    lemma_captured(bits, closed, s);
    let o = choose|o: Seq<Text>| #[trigger] is_first(bits, closed, s, 0, o);
    assert(plain_tokens(parts, o));
    lemma_one(parts, s, o);
    assert(is_match(s, parts, false, pre_of(parts, o), pieces(parts, o)));
}

/// A row with a column of that text is covered.
proof fn check_a_typed_column_is_covered(
    q: Asked,
    t: Tabled,
    row: Record,
    e: Expr,
    p: Parse,
    name: Text,
)
    requires
        is_counted(p.parts@),
        token_blind(),
        !unicode_space(';'),
        reads_argument(q, t, Type::Str, Type::Long),
        e.says matches Says::Name(n) && n.text@ == name,
        name != hidden(),
        doubled(name) == name,
        found(t.columns, name) == Some(Type::Str),
        q.names.contains(name),
        t.stored == Map::<Text, Text>::empty(),
        in_order(row),
        !as_map(row).contains_key(hidden()),
        as_map(row).contains_key(name),
        as_map(row)[name] == Value::Str("n=5;"@),
    ensures
        covers_row(q, t, row, e, p),
{
    let parts = p.parts@;
    let s = "n=5;"@;
    let v = Value::Str(s);
    check_a_typed_column_matches(parts);
    check_a_column_is_covered(q, t, row, e, name);
    lemma_column_read(q, t, row, e, name);
    assert(is_alone(value(on_row(q, t, row), e), Ok(v)));
    assert(text_at(q, t, row, e) == Ok::<Value, Stop>(v));
    assert(meant(v) == s);
    assert forall|i: int, tok: Text, fits: bool|
        #![trigger is_typed(parts, i), scans(type_of_piece(parts, i), tok), marked(row, fits)]
        is_typed(parts, i) && scans(type_of_piece(parts, i), tok) implies value_converted(
        on_row(q, t, marked(row, fits)),
        just(Value::Str(tok)),
        Type::Str,
        type_of_piece(parts, i),
    ) == value_converted(
        on_row(q, t, row),
        just(Value::Str(tok)),
        Type::Str,
        type_of_piece(parts, i),
    ) by {
        assert(i == 1);
        let (a, b) = (on_row(q, t, marked(row, fits)), on_row(q, t, row));
        let may = just(Value::Str(tok));
        let from = type_name(Type::Str) + "::"@ + type_name(Type::Long);
        assert(by_box(a, from, seq![may]) =~= by_box(b, from, seq![may]));
        assert(by_row(a, "conversion"@, from, seq![may]) =~= by_row(
            b,
            "conversion"@,
            from,
            seq![may],
        ));
        assert(value_converted(a, may, Type::Str, Type::Long) =~= value_converted(
            b,
            may,
            Type::Str,
            Type::Long,
        ));
    }
}

} // verus!
