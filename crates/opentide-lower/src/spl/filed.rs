//! `inputlookup`: the rows of a lookup file.
//!
//! What is proved: the table has the rows of the file, in some order, for a table of the module
//! has none; an empty cell of a column that the search names is no value; and the terms after
//! `where` keep what those of a later `search` do.
//!
//! What is taken for granted of the file ([`files_hold_texts`], [`file_in_reach`]): its cells are
//! texts; a column that the search does not name has no empty one, since only the file has its
//! name; and each row is one that the terms are proved for.
//!
//! Left out of what is said, by name ([`told_file`]): an option, a name that is no file's
//! (`.csv`), and a word, a time or a subsearch after `where`.
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, as_map, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::reference_is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table as gives_table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{stored, unbacked};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::compare;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column as column_at, in_order, listed, one};
use vstd::prelude::*;

use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::asked::no_rows;
#[cfg(verus_keep_ghost)]
use super::cells::{
    cell, is_plain_row, lemma_column_of, lemma_kept_cell, lemma_reads_itself, lemma_same_visible,
    lemma_shown,
};
#[cfg(verus_keep_ghost)]
use super::columns::texts_of;
#[cfg(verus_keep_ghost)]
use super::expression::cut_free;
#[cfg(verus_keep_ghost)]
use super::flows::{
    as_splunk, as_told, asks_of, cols_of, flow_in, flowing, flows, goes_on, is_among, is_given,
    is_row, is_run, lemma_declared, lemma_goes_on_itself, lemma_goes_on_same, lemma_mapped_flow,
    lemma_wider_flow, made_flow, may_run, names, order_known, rows_in,
};
#[cfg(verus_keep_ghost)]
use super::held::{Whole, is_flat};
#[cfg(verus_keep_ghost)]
use super::mapped::{
    lemma_all_stay, lemma_made_row, lemma_maps, lemma_maps_made, made_row, maps, no_names, sets,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::joined::{
    file_cols, file_keeps, file_row, from_file, is_file, terms_said, where_said,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{at, finds, same_rows, shown};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, Searched, command, nothing, on_row};
#[cfg(verus_keep_ghost)]
use super::meaning::terms::{comparison, truth_of};
#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, column_of, field, read, whole_row};
#[cfg(verus_keep_ghost)]
use super::plain::Does;
use super::plain::Stage;
use super::plain::{Asked, Asks, Given, Inputlookup, Search};
use super::searched::searched;
#[cfg(verus_keep_ghost)]
use super::searched::{search_in_reach, told_search};
#[cfg(verus_keep_ghost)]
use super::staged::{given, in_reach, reached, stage_said};
use super::table::{Table, own};
#[cfg(verus_keep_ghost)]
use super::whole::lemma_known_runs;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Op, Plan, Term};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{is_node, lemma_reference_says};
#[cfg(verus_keep_ghost)]
use crate::made::{each, says, says_plan};
use crate::tested::{How, tested};
#[cfg(verus_keep_ghost)]
use crate::tested::{lemma_made_so_tells, passes};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_plans, lemma_node, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_text_worth, tells, true_when, worth};
#[cfg(verus_keep_ghost)]
use crate::words::Case;
use crate::words::Truth;
#[cfg(verus_keep_ghost)]
use crate::worked::one_case;
use crate::worked::only_where;

verus! {

// ---- What is taken for granted
/// Whether the cells of a row are texts.
pub open spec fn is_text_row(row: Record) -> bool {
    in_order(row) && forall|i: int| 0 <= i < row.len() ==> (#[trigger] row[i]).1 is Str
}

/// Whether each lookup file holds texts, which is all that it can.
pub open spec fn files_hold_texts(e: Env) -> bool {
    forall|name: Text, i: int|
        is_file(name) && 0 <= i < (e.references)(name).len() ==> is_text_row(
            #[trigger] (e.references)(name)[i],
        )
}

/// Whether the search names a column.
pub open spec fn names_column(columns: Seq<Text>, n: Text) -> bool {
    n.len() > 0 && exists|k: int| 0 <= k < columns.len() && column_of(#[trigger] columns[k]) == n
}

/// Whether the file is within what the command is proved for: a column that the search does not
/// name has no empty cell, and each row is one that the terms are proved for.
pub(in crate::spl) open spec fn file_in_reach(s: Searched, asks: Inputlookup) -> bool {
    let rows = (s.env.references)(asks.name@);
    &&& forall|i: int, n: Text|
        0 <= i < rows.len() && #[trigger] cell(rows[i], n) == no_text() ==> names_column(
            texts_of(asks.columns@),
            n,
        )
    &&& asks.terms matches Some(search) ==> forall|i: int, row: Record|
        0 <= i < rows.len() && is_plain_row(row) && #[trigger] from_file(
            asks.columns@,
            rows[i],
            row,
        ) ==> search_in_reach(s, file_cols(), search, row)
}

/// Whether a run has a table before its first stage, and the file is in reach.
pub(in crate::spl) open spec fn file_reached(
    whole: Whole,
    asks: Inputlookup,
    may: spec_fn(Ground, Flow) -> bool,
) -> bool {
    forall|g: Ground| #[trigger]
        as_splunk(g) && (whole.runs)(g) ==> (exists|f: Flow| #[trigger] may(g, f)) && file_in_reach(
            asks_of(g, whole),
            asks,
        )
}

/// A file's rows in the runs that a proof is of.
pub(in crate::spl) open spec fn file_runs(whole: Whole, name: Text, columns: Seq<Text>) -> spec_fn(
    Ground,
    Flow,
) -> bool {
    |g: Ground, f: Flow| file_flows(name, columns)(g, f) && (whole.runs)(g)
}

/// What the meaning allows of an `inputlookup` that begins a search.
pub(in crate::spl) open spec fn file_made(whole: Whole, of: Stage) -> spec_fn(
    Ground,
    Flow,
) -> bool {
    given(whole, of, true, only_nothing())
}

/// The table before the first stage, and no other.
pub(in crate::spl) open spec fn only_nothing() -> spec_fn(Ground, Flow) -> bool {
    |g: Ground, b: Flow| b == nothing()
}

/// What the first stage promises where it is one: that of a run that has the file in reach.
pub(in crate::spl) open spec fn filed_so(
    was: Lowering,
    me: Lowering,
    to: Table,
    of: Stage,
    asks: Inputlookup,
) -> bool {
    told_file(of, asks) ==> {
        &&& goes_on(me, was)
        &&& cut_free(me, was) && was.elements() == Map::<Text, Text>::empty() ==> {
            &&& cols_of(to) == file_cols()
            &&& (forall|g: Ground| #[trigger]
                (was.whole().runs)(g) ==> file_in_reach(asks_of(g, was.whole()), asks)) ==> flows(
                me,
                to,
                file_made(was.whole(), of),
            )
        }
    }
}

/// Whether an order (`<`, `<=`, `>` or `>=`) is among some terms.
pub(in crate::spl) open spec fn has_order(of: Asked) -> bool
    decreases of,
{
    match of.asks {
        Asks::All(items) => exists|i: int| 0 <= i < items@.len() && has_order(#[trigger] items@[i]),
        Asks::Any(items) => exists|i: int| 0 <= i < items@.len() && has_order(#[trigger] items@[i]),
        Asks::Not(inner) => has_order(*inner),
        Asks::Compare(c) => c.sign matches Some(sign) && !(sign is Eq || sign is Ne),
        _ => false,
    }
}

/// Whether the terms after `where` are comparisons and lists of values, put together, with no `NOT`
/// over an order, of which a row without the field is not known (Splunk keeps it): what the
/// meaning says of them (`terms_said`, [`lemma_terms_said`]).
pub(in crate::spl) open spec fn are_said(of: Asked) -> bool
    decreases of,
{
    match of.asks {
        Asks::All(items) => forall|i: int| 0 <= i < items@.len() ==> are_said(#[trigger] items@[i]),
        Asks::Any(items) => forall|i: int| 0 <= i < items@.len() ==> are_said(#[trigger] items@[i]),
        Asks::Not(inner) => are_said(*inner) && !has_order(*inner),
        Asks::Compare(c) => !c.is_time && c.field is Some && c.sign is Some && c.value matches Some(
            Given::Written(_),
        ),
        Asks::Among(a) => a.field is Some && a.values is Some,
        _ => false,
    }
}

/// The same of the `where` as a whole, where there is one.
pub(in crate::spl) open spec fn is_said(of: Option<Search>) -> bool {
    of matches Some(search) ==> search.times@.len() == 0 && (search.terms matches Some(terms)
        && are_said(terms))
}

/// Whether something is said of an `inputlookup`.
pub(in crate::spl) open spec fn told_file(of: Stage, asks: Inputlookup) -> bool {
    of.options@.len() == 0 && is_file(asks.name@) && is_said(asks.terms)
}

/// The empty text.
pub open spec fn no_text() -> Value {
    Value::Str(Seq::empty())
}

/// A cell of a file, of which an empty one is no value.
pub open spec fn full(v: Value) -> Value {
    if v == no_text() {
        Value::Missing
    } else {
        v
    }
}

/// What a column of a row holds.
pub open spec fn held_at(row: Record, name: Text) -> Value {
    one(column_at(Value::Map(row), name))
}

/// Whether a column of a row holds a text, or nothing.
pub open spec fn is_texty(v: Value) -> bool {
    v is Str || v is Missing
}

/// Whether a row is a row of a file of which the empty cells of some columns are no values.
pub(in crate::spl) open spec fn is_brought(columns: Seq<Text>, was: Record, row: Record) -> bool {
    &&& is_plain_row(row)
    &&& forall|n: Text| #[trigger]
        cell(row, n) == if names_column(columns, n) {
            full(cell(was, n))
        } else {
            cell(was, n)
        }
}

/// The tables that the command starts with.
pub(in crate::spl) open spec fn file_flows(name: Text, columns: Seq<Text>) -> spec_fn(
    Ground,
    Flow,
) -> bool {
    |g: Ground, f: Flow|
        {
            let rows = (g.env.references)(name);
            &&& as_splunk(g)
            &&& f.cols == file_cols()
            &&& f.rows.len() == rows.len()
            &&& forall|i: int|
                0 <= i < rows.len() ==> is_brought(columns, rows[i], #[trigger] f.rows[i])
        }
}

/// Whether these terms are worth the cells of these columns, without the empty ones.
pub(in crate::spl) open spec fn fills(
    columns: Seq<Text>,
    terms: Seq<Term>,
    set: Seq<(Text, formal::Json)>,
) -> bool {
    &&& terms.len() == set.len()
    &&& forall|i: int| 0 <= i < set.len() ==> (#[trigger] set[i]).1 == terms[i].formal()
    &&& forall|i: int, j: int|
        0 <= i < j < set.len() ==> (#[trigger] set[i]).0 != (#[trigger] set[j]).0
    &&& forall|c: Text| #[trigger]
        names_column(columns, c) <==> exists|i: int|
            0 <= i < set.len() && (#[trigger] set[i]).0 == c
    &&& forall|i: int, w: World, here: Scope|
        0 <= i < set.len() && is_texty(held_at(here.row, set[i].0)) ==> #[trigger] worth(
            w,
            terms[i],
            here,
            full(held_at(here.row, set[i].0)),
        )
}

} // verus!

// ---- The code
/// Whether an order is among some terms.
#[verus_spec(r =>
    ensures
        r == has_order(*of),
    decreases *of,
)]
fn asks_order(of: &Asked) -> bool {
    match &of.asks {
        Asks::All(items) | Asks::Any(items) => {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= items@.len(),
                    of.asks == Asks::All(*items) || of.asks == Asks::Any(*items),
                    forall|k: int| 0 <= k < i ==> !has_order(#[trigger] items@[k]),
                decreases items@.len() - i,
            ))]
            while i < items.len() {
                proof! { super::asked::lemma_smaller(*of, i as int); }
                if asks_order(&items[i]) {
                    return true;
                }
                i += 1;
            }
            false
        }
        Asks::Not(inner) => asks_order(inner),
        Asks::Compare(c) => match &c.sign {
            Some(sign) => !matches!(sign, super::plain::Sign::Eq | super::plain::Sign::Ne),
            None => false,
        },
        _ => false,
    }
}

/// Whether the terms after `where` are comparisons and lists of values, put together.
#[verus_spec(r =>
    ensures
        r == are_said(*of),
    decreases *of,
)]
fn are_tests(of: &Asked) -> bool {
    match &of.asks {
        Asks::All(items) | Asks::Any(items) => {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= items@.len(),
                    of.asks == Asks::All(*items) || of.asks == Asks::Any(*items),
                    forall|k: int| 0 <= k < i ==> are_said(#[trigger] items@[k]),
                decreases items@.len() - i,
            ))]
            while i < items.len() {
                proof! { super::asked::lemma_smaller(*of, i as int); }
                if !are_tests(&items[i]) {
                    proof! { assert(!are_said(items@[i as int])); }
                    return false;
                }
                i += 1;
            }
            true
        }
        Asks::Not(inner) => are_tests(inner) && !asks_order(inner),
        Asks::Compare(c) => {
            !c.is_time
                && c.field.is_some()
                && c.sign.is_some()
                && matches!(&c.value, Some(Given::Written(_)))
        }
        Asks::Among(a) => a.field.is_some() && a.values.is_some(),
        _ => false,
    }
}

/// Whether the `where` is one that is said, where there is one.
#[verus_spec(r =>
    ensures
        r == match of {
            Some(search) => is_said(Some(*search)),
            None => true,
        },
)]
pub(super) fn is_where(of: Option<&Search>) -> bool {
    match of {
        None => true,
        Some(search) => {
            search.times.is_empty()
                && match &search.terms {
                    Some(terms) => are_tests(terms),
                    None => false,
                }
        }
    }
}

/// Whether a name is that of a lookup file.
#[verus_spec(r => ensures r == is_file(name@))]
pub(super) fn names_file(name: &str) -> bool {
    let all = super::time::characters(name);
    let n = all.len();
    proof! {
        reveal_strlit(".csv");
        if n > 4 {
            let end = name@.skip(name@.len() - 4);
            assert(end.len() == 4);
            if end =~= ".csv"@ {
                assert(end[0] == '.' && end[1] == 'c' && end[2] == 's' && end[3] == 'v');
            }
            if end[0] == '.' && end[1] == 'c' && end[2] == 's' && end[3] == 'v' {
                assert(end =~= ".csv"@);
            }
        }
    }
    n > 4 && all[n - 4] == '.' && all[n - 3] == 'c' && all[n - 2] == 's' && all[n - 1] == 'v'
}

/// A column of a file, whose empty cells are no values.
#[verus_spec(r =>
    ensures
        forall|w: World, here: Scope| is_texty(held_at(here.row, name@)) ==> #[trigger] worth(w, r, here, full(held_at(here.row, name@))),
)]
pub(super) fn full_cell(name: &str) -> Term {
    let read = super::table::read_column(name);
    let again = read.again();
    let empty = Term::text("");
    proof_decl! { let ghost (of, tested_of, none) = (read, again, empty); }
    let how = How {
        all: false,
        every: None,
        converted: None,
        negated: true,
        missing: Truth::False,
    };
    let there = tested(again, Op::Eq(None), vec![empty], how);
    proof_decl! { let ghost test = there; }
    let r = only_where(there, read);
    proof! {
        reveal_strlit("");
        assert(""@ =~= Seq::<char>::empty());
        assert forall|w: World, here: Scope| is_texty(held_at(here.row, name@))
            implies #[trigger] worth(w, r, here, full(held_at(here.row, name@))) by {
            let v = held_at(here.row, name@);
            let some = v is Str && v != no_text();
            assert(worth(w, of, here, v));
            assert(worth(w, tested_of, here, v));
            lemma_text_worth(w, none, here, ""@);
            assert(true_when(w, test, here, some)) by {
                assert forall|p: means::Predicate| #[trigger] says(test.formal(), p)
                    implies tells(w, p, here, some) by {
                    lemma_made_so_tells(
                        w, p, tested_of, Op::Eq(None), seq![none], how, here, v, seq![no_text()],
                    );
                    lemma_full_passes(w, how, v);
                }
            }
            assert(one_case(w, test, of, here, some, v));
        }
    }
    r
}

/// The columns that the search names, each once, without their empty cells.
#[verus_spec(r =>
    ensures
        fills(texts_of(columns@), r@.map_values(|one: (String, Term)| one.1), sets(r@)),
)]
fn full_cells(columns: &[String]) -> Vec<(String, Term)> {
    let mut set: Vec<(String, Term)> = Vec::new();
    let mut i = 0;
    proof_decl! { let ghost all = texts_of(columns@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            all == texts_of(columns@),
            fills(all.take(i as int), set@.map_values(|one: (String, Term)| one.1), sets(set@)),
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        let name = own(columns[i].as_str());
        proof_decl! { let ghost before = set@; }
        proof! { assert(all[i as int] == columns@[i as int]@); }
        let skipped =
            super::time::characters(&name).is_empty() || super::filled::is_set(&set, &name);
        if !skipped {
            let term = full_cell(&name);
            proof_decl! { let ghost made = term; }
            set.push((name, term));
            proof! {
                assert(set@.drop_last() =~= before);
                lemma_one_filled(all, i as int, before, set@, made);
            }
        }
        proof! {
            if skipped {
                lemma_filled_already(all, i as int, before);
            }
        }
        i += 1;
    }
    proof! { assert(all.take(all.len() as int) =~= all); }
    set
}

/// The names of the columns that are written.
#[verus_spec(r =>
    ensures
        r@.len() == set@.len(),
        forall|i: int| 0 <= i < set@.len() ==> (#[trigger] r@[i])@ == set@[i].0@,
)]
fn names_of(set: &[(String, Term)]) -> Vec<String> {
    let mut names: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= set@.len(),
            names@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] names@[k])@ == set@[k].0@,
        decreases set@.len() - i,
    ))]
    while i < set.len() {
        names.push(set[i].0.clone());
        i += 1;
    }
    names
}

/// An `inputlookup` at the start of a search.
#[verus_spec(r =>
    ensures
        match r {
            Ok(to) => of.does == Does::Inputlookup(Some(*asks)) ==> stage_said(*old(me), table, *final(me), to, *of, true) && filed_so(*old(me), *final(me), to, *of, *asks),
            Err(from) => from == table && *final(me) == *old(me) && !told_file(*of, *asks),
        },
)]
pub(super) fn of_file(
    me: &mut Lowering<'_>,
    of: &Stage,
    asks: &Inputlookup,
    table: Table,
) -> Result<Table, Table> {
    if !of.options.is_empty() || !names_file(&asks.name) || !is_where(asks.terms.as_ref()) {
        return Err(table);
    }
    proof_decl! { let ghost (was, from, columns) = (*me, table, texts_of(asks.columns@)); }
    let set = full_cells(&asks.columns);
    proof_decl! { let ghost made = set@; }
    let raw = Table::unknown(Plan::reference(&asks.name, names_of(&set)));
    proof_decl! { let ghost bare = raw; }
    let whole = if set.is_empty() {
        raw
    } else {
        Table {
            plan: raw.plan.map(set),
            columns: raw.columns,
            closed: raw.closed,
            clock: raw.clock,
            arrival: raw.arrival,
            order: raw.order,
            listed: raw.listed,
        }
    };
    proof_decl! { let ghost base = whole; }
    proof! {
        assert(cols_of(bare) =~= file_cols());
        assert(cols_of(base) == file_cols());
        if made.len() > 0 {
            lemma_maps(base.plan.formal(), bare.plan.formal(), made);
        }
        if was.elements() == Map::<Text, Text>::empty() {
            lemma_raw_flow(was, bare, asks.name@);
            lemma_base_flow(was, bare, base, asks.name@, columns, made);
        }
    }
    let r = match &asks.terms {
        Some(search) => searched(me, search, whole),
        None => whole,
    };
    proof! {
        if of.does == Does::Inputlookup(Some(*asks)) {
            lemma_where_said(asks.terms);
            let by = Stage { does: Does::Search(asks.terms), ..*of };
            lemma_of_file(was, from, *me, base, r, *of, *asks, by);
        }
    }
    Ok(r)
}

verus! {

/// The test for the empty text.
proof fn lemma_full_passes(w: World, how: How, v: Value)
    requires
        !how.all,
        how.every is None,
        how.converted is None,
        how.negated,
        how.missing is False,
        is_texty(v),
    ensures
        passes(w.env, w.module.tokenizers, means::Op::Eq, Case::Exact, how, v, seq![no_text()]) == (
        v is Str && v != no_text()),
{
    let none = no_text();
    opentide_semantics::test::lemma_compared_alone(none);
    let given = crate::tested::against(seq![none]);
    assert(given =~= seq![none]);
    let of = listed(one(v));
    assert(of =~= seq![v]);
    let test = crate::tested::asking(means::Op::Eq, Case::Exact, None);
    assert(compare(w.env, w.module.tokenizers, test, v, none) == if v is Missing {
        Truth::Unknown
    } else if v == none {
        Truth::True
    } else {
        Truth::False
    });
    assert(given[0] == none && of[0] == v);
}

/// One column more.
proof fn lemma_one_filled(
    all: Seq<Text>,
    i: int,
    before: Seq<(String, Term)>,
    after: Seq<(String, Term)>,
    made: Term,
)
    requires
        0 <= i < all.len(),
        fills(all.take(i), before.map_values(|one: (String, Term)| one.1), sets(before)),
        after.len() == before.len() + 1,
        after.drop_last() == before,
        after.last().0@ == column_of(all[i]),
        after.last().0@.len() > 0,
        after.last().1 == made,
        forall|k: int|
            0 <= k < sets(before).len() ==> (#[trigger] sets(before)[k]).0 != column_of(all[i]),
        forall|w: World, here: Scope|
            is_texty(held_at(here.row, column_of(all[i]))) ==> #[trigger] worth(
                w,
                made,
                here,
                full(held_at(here.row, column_of(all[i]))),
            ),
    ensures
        fills(all.take(i + 1), after.map_values(|one: (String, Term)| one.1), sets(after)),
{
    let (terms, set) = (after.map_values(|one: (String, Term)| one.1), sets(after));
    let (less, old) = (before.map_values(|one: (String, Term)| one.1), sets(before));
    let n = old.len();
    assert forall|k: int| 0 <= k < n implies #[trigger] set[k] == old[k] && terms[k] == less[k] by {
        assert(after.drop_last()[k] == after[k]);
    }
    assert(set[n as int].0 == column_of(all[i]) && terms[n as int] == made);
    assert forall|c: Text| #[trigger]
        names_column(all.take(i + 1), c) <==> exists|k: int|
            0 <= k < set.len() && (#[trigger] set[k]).0 == c by {
        lemma_names_more(all, i, c);
        if exists|k: int| 0 <= k < old.len() && (#[trigger] old[k]).0 == c {
            let k = choose|k: int| 0 <= k < old.len() && (#[trigger] old[k]).0 == c;
            assert(set[k].0 == c);
        }
        if exists|k: int| 0 <= k < set.len() && (#[trigger] set[k]).0 == c {
            let k = choose|k: int| 0 <= k < set.len() && (#[trigger] set[k]).0 == c;
            if k < n {
                assert(old[k].0 == c);
            }
        }
        if c == column_of(all[i]) {
            assert(set[n as int].0 == c);
        }
    }
    assert forall|k: int, w: World, here: Scope|
        0 <= k < set.len() && is_texty(held_at(here.row, set[k].0)) implies #[trigger] worth(
        w,
        terms[k],
        here,
        full(held_at(here.row, set[k].0)),
    ) by {
        if k < n {
            assert(worth(w, less[k], here, full(held_at(here.row, old[k].0))));
        }
    }
}

proof fn lemma_names_more(all: Seq<Text>, i: int, c: Text)
    requires
        0 <= i < all.len(),
    ensures
        names_column(all.take(i + 1), c) <==> names_column(all.take(i), c) || (c.len() > 0 && c
            == column_of(all[i])),
{
    let (x, y) = (all.take(i), all.take(i + 1));
    assert(y =~= x.push(all[i]));
    if names_column(x, c) {
        let k = choose|k: int| 0 <= k < x.len() && column_of(#[trigger] x[k]) == c;
        assert(y[k] == x[k]);
    }
    if names_column(y, c) {
        let k = choose|k: int| 0 <= k < y.len() && column_of(#[trigger] y[k]) == c;
        if k < i {
            assert(x[k] == y[k]);
        }
    }
    assert(y[i] == all[i]);
}

/// A column without a name, or one that is named again, is none more.
proof fn lemma_filled_already(all: Seq<Text>, i: int, set: Seq<(String, Term)>)
    requires
        0 <= i < all.len(),
        fills(all.take(i), set.map_values(|one: (String, Term)| one.1), sets(set)),
        column_of(all[i]).len() == 0 || exists|k: int|
            0 <= k < sets(set).len() && (#[trigger] sets(set)[k]).0 == column_of(all[i]),
    ensures
        fills(all.take(i + 1), set.map_values(|one: (String, Term)| one.1), sets(set)),
{
    assert forall|c: Text| #[trigger]
        names_column(all.take(i + 1), c) <==> exists|k: int|
            0 <= k < sets(set).len() && (#[trigger] sets(set)[k]).0 == c by {
        lemma_names_more(all, i, c);
        assert(names_column(all.take(i), c) <==> exists|k: int|
            0 <= k < sets(set).len() && (#[trigger] sets(set)[k]).0 == c);
    }
}

// ---- The terms after `where`
/// They are what the meaning says, and hold no subsearch.
proof fn lemma_terms_said(of: Asked)
    requires
        are_said(of),
    ensures
        terms_said(of),
        no_rows(of),
    decreases of,
{
    match of.asks {
        Asks::All(items) => {
            assert forall|i: int| 0 <= i < items@.len() implies terms_said(#[trigger] items@[i])
                && no_rows(items@[i]) by {
                super::asked::lemma_smaller(of, i);
                lemma_terms_said(items@[i]);
            }
        },
        Asks::Any(items) => {
            assert forall|i: int| 0 <= i < items@.len() implies terms_said(#[trigger] items@[i])
                && no_rows(items@[i]) by {
                super::asked::lemma_smaller(of, i);
                lemma_terms_said(items@[i]);
            }
        },
        Asks::Not(inner) => {
            lemma_terms_said(*inner);
        },
        _ => {},
    }
}

/// The same of the `where` as a whole.
proof fn lemma_where_said(of: Option<Search>)
    requires
        is_said(of),
    ensures
        where_said(of),
        of matches Some(search) ==> told_search(search),
{
    if let Some(search) = of {
        if let Some(terms) = search.terms {
            lemma_terms_said(terms);
        }
    }
}

// ---- The rows of a file
/// What a row of a file has under a name.
pub(in crate::spl) proof fn lemma_text_cells(row: Record)
    requires
        is_text_row(row),
    ensures
        is_plain_row(row),
        forall|n: Text| is_texty(#[trigger] cell(row, n)),
        stored(row) == row,
{
    assert forall|n: Text| #[trigger] as_map(row).contains_key(n) implies as_map(row)[n] is Str by {
        lemma_under(row, n);
    }
    lemma_stays_all(row, |c: (Text, Value)| !(c.1 is Missing));
}

proof fn lemma_under(row: Record, n: Text)
    requires
        forall|i: int| 0 <= i < row.len() ==> (#[trigger] row[i]).1 is Str,
        as_map(row).contains_key(n),
    ensures
        as_map(row)[n] is Str,
    decreases row.len(),
{
    if row.len() > 0 {
        let rest = row.drop_last();
        assert(row.last() == row[row.len() - 1]);
        if row.last().0 != n {
            assert forall|i: int| 0 <= i < rest.len() implies (#[trigger] rest[i]).1 is Str by {
                assert(rest[i] == row[i]);
            }
            lemma_under(rest, n);
        }
    }
}

/// Where each passes, a filter leaves all.
proof fn lemma_stays_all<T>(of: Seq<T>, passes: spec_fn(T) -> bool)
    requires
        forall|i: int| 0 <= i < of.len() ==> passes(#[trigger] of[i]),
    ensures
        of.filter(passes) == of,
{
    crate::told::lemma_all_stay(of, passes);
}

/// A row of a file without its empty cells.
pub(in crate::spl) proof fn lemma_file_row(row: Record)
    requires
        is_text_row(row),
    ensures
        is_plain_row(file_row(row)),
        forall|n: Text| #[trigger] cell(file_row(row), n) == full(cell(row, n)),
{
    lemma_text_cells(row);
    let keep = |c: (Text, Value)| c.1 != no_text();
    assert(file_row(row) == row.filter(keep));
    lemma_kept_cell(row, keep);
}

/// A row that holds texts alone is one that an expression may be asked of.
pub(in crate::spl) proof fn lemma_text_is_row(g: Ground, of: Whole, row: Record)
    requires
        is_plain_row(row),
        forall|n: Text| is_texty(#[trigger] cell(row, n)),
    ensures
        is_row(g, of, file_cols(), row),
{
    let on = on_row(asks_of(g, of), file_cols(), row);
    assert forall|n: Text| is_texty(#[trigger] read(on, n)) by {
        lemma_reads_itself(row, n);
    }
}

/// The plan that reads the file.
#[verifier::spinoff_prover]
proof fn lemma_raw_flow(me: Lowering, table: Table, name: Text)
    requires
        me.elements() == Map::<Text, Text>::empty(),
        is_file(name),
        cols_of(table) == file_cols(),
        table.order is Unknown,
        exists|columns: Seq<String>|
            is_node(
                table.plan.formal(),
                "reference"@,
                seq![("name"@, formal::Json::Str(name)), ("columns"@, #[trigger] each(columns))],
            ),
    ensures
        flows(me, table, raw_flows(name)),
{
    reveal(flows);
    let columns = choose|columns: Seq<String>|
        is_node(
            table.plan.formal(),
            "reference"@,
            seq![("name"@, formal::Json::Str(name)), ("columns"@, #[trigger] each(columns))],
        );
    let j = table.plan.formal();
    let members = seq![("name"@, formal::Json::Str(name)), ("columns"@, each(columns))];
    let values = |g: Ground, row: Record| Seq::<Value>::empty();
    let told = as_told(me.whole(), cols_of(table), table.order, values, raw_flows(name));
    assert(order_known(names(me), table.order, values));
    assert(table_of(j, names(me), told)) by {
        reveal(table_of);
        reveal_strlit("name");
        reveal_strlit("node");
        reveal_strlit("columns");
        assert("name"@[1] == 'a' && "node"@[1] == 'o' && "columns"@.len() == 7);
        lemma_node(j, "reference"@, members);
        assert(members[0].0 == "name"@);
        assert(get(j, "name"@) == Some(formal::Json::Str(name)));
        assert forall|w: World, p: means::Plan, at: Scope|
            has_plans(w, names(me)) && #[trigger] says_plan(j, p) implies (#[trigger] gives_table(
            w,
            p,
            at,
        ) matches Ok(rows) && told(ground(w), rows)) by {
            let g = ground(w);
            lemma_declared(me, w);
            lemma_reference_says(j, p);
            reference_is(w, p, at);
            let from = (w.env.references)(name);
            let rows = unbacked(from.map_values(|row: Record| stored(row)));
            assert forall|i: int| 0 <= i < rows.len() implies (#[trigger] rows[i]).row == from[i]
                && is_row(g, me.whole(), file_cols(), rows[i].row) by {
                lemma_text_cells(from[i]);
                lemma_text_is_row(g, me.whole(), from[i]);
            }
            let found = crate::told::folded::every(rows.len());
            assert(is_order(found, rows.len()));
            assert(flow_in(file_cols(), rows, found).rows =~= from);
            assert(may_run(g, table.order, values, rows, found));
            assert(flowing(
                g,
                me.whole(),
                cols_of(table),
                table.order,
                values,
                raw_flows(name),
                rows,
            ));
        }
    }
}

/// The rows of the file as they are.
pub(in crate::spl) open spec fn raw_flows(name: Text) -> spec_fn(Ground, Flow) -> bool {
    |g: Ground, f: Flow| as_splunk(g) && f.cols == file_cols() && f.rows == (g.env.references)(name)
}

/// The values that are written.
spec fn full_values(set: Seq<(Text, formal::Json)>) -> spec_fn(Ground, Record) -> Seq<Value> {
    |g: Ground, row: Record| Seq::new(set.len(), |i: int| full(held_at(row, set[i].0)))
}

/// The table without the empty cells of the columns that the search names.
#[verifier::spinoff_prover]
proof fn lemma_base_flow(
    me: Lowering,
    raw: Table,
    base: Table,
    name: Text,
    columns: Seq<Text>,
    written: Seq<(String, Term)>,
)
    requires
        flows(me, raw, raw_flows(name)),
        is_file(name),
        cols_of(raw) == file_cols(),
        raw.order is Unknown,
        fills(columns, written.map_values(|one: (String, Term)| one.1), sets(written)),
        written.len() == 0 ==> base == raw,
        written.len() > 0 ==> cols_of(base) == file_cols() && base.order == raw.order && maps(
            base.plan.formal(),
            raw.plan.formal(),
            sets(written),
            None,
            no_names(),
        ),
    ensures
        flows(me, base, file_flows(name, columns)),
{
    let (may, more) = (raw_flows(name), file_flows(name, columns));
    let set = sets(written);
    let terms = written.map_values(|one: (String, Term)| one.1);
    if written.len() == 0 {
        assert forall|g: Ground, f: Flow| #[trigger]
            may(g, f) && f.cols == cols_of(raw) && rows_in(g, me.whole(), f) implies more(g, f) by {
            assert forall|i: int| 0 <= i < f.rows.len() implies is_brought(
                columns,
                (g.env.references)(name)[i],
                #[trigger] f.rows[i],
            ) by {
                lemma_text_cells((g.env.references)(name)[i]);
            }
        }
        lemma_wider_flow(me, raw, may, more);
    } else {
        let values = full_values(set);
        let made = |g: Ground, row: Record| made_row(row, set, None, no_names(), values(g, row));
        assert forall|w: World, here: Scope, i: int|
            has_plans(w, names(me)) && is_row(ground(w), me.whole(), cols_of(raw), here.row)
                && is_among(may, ground(w), cols_of(raw), here.row) && 0 <= i
                < terms.len() implies #[trigger] worth(
            w,
            terms[i],
            here,
            values(ground(w), here.row)[i],
        ) by {
            let g = ground(w);
            let f = choose|f: Flow| #[trigger]
                may(g, f) && f.cols == cols_of(raw) && f.rows.contains(here.row);
            let k = choose|k: int| 0 <= k < f.rows.len() && f.rows[k] == here.row;
            lemma_text_cells((g.env.references)(name)[k]);
            lemma_reads_itself(here.row, set[i].0);
        }
        lemma_maps_made(me, raw, base, may, terms, set, None, no_names(), values, made);
        assert forall|g: Ground, row: Record| is_given(me, raw, may, g, row) implies is_row(
            g,
            me.whole(),
            cols_of(base),
            #[trigger] made(g, row),
        ) by {
            let f = choose|f: Flow| #[trigger]
                may(g, f) && f.cols == cols_of(raw) && f.rows.contains(row);
            let k = choose|k: int| 0 <= k < f.rows.len() && f.rows[k] == row;
            assert(row == (g.env.references)(name)[k]);
            lemma_made_brought(columns, set, row, made(g, row), terms);
            lemma_text_cells(row);
            lemma_text_is_row(g, me.whole(), made(g, row));
        }
        assert forall|g: Ground, f: Flow| #[trigger]
            may(g, f) && f.cols == cols_of(raw) && is_run(me, g) && rows_in(
                g,
                me.whole(),
                f,
            ) implies more(g, made_flow(g, made, cols_of(base), f)) by {
            let after = made_flow(g, made, cols_of(base), f);
            assert forall|i: int| 0 <= i < f.rows.len() implies is_brought(
                columns,
                (g.env.references)(name)[i],
                #[trigger] after.rows[i],
            ) by {
                let row = (g.env.references)(name)[i];
                assert(after.rows[i] == made(g, row));
                lemma_made_brought(columns, set, row, made(g, row), terms);
            }
        }
        lemma_mapped_flow(me, raw, base, made, may, more);
    }
}

/// One row of it.
proof fn lemma_made_brought(
    columns: Seq<Text>,
    set: Seq<(Text, formal::Json)>,
    was: Record,
    row: Record,
    terms: Seq<Term>,
)
    requires
        is_text_row(was),
        fills(columns, terms, set),
        row == made_row(
            was,
            set,
            None,
            no_names(),
            Seq::new(set.len(), |i: int| full(held_at(was, set[i].0))),
        ),
    ensures
        is_brought(columns, was, row),
{
    let values = Seq::new(set.len(), |i: int| full(held_at(was, set[i].0)));
    lemma_text_cells(was);
    assert forall|i: int| 0 <= i < set.len() implies #[trigger] values[i] == full(
        cell(was, set[i].0),
    ) && is_flat(one(values[i])) by {
        lemma_reads_itself(was, set[i].0);
        assert(is_texty(cell(was, set[i].0)));
    }
    lemma_made_row(was, set, None, no_names(), values);
    lemma_all_stay();
    assert forall|n: Text| #[trigger]
        cell(row, n) == if names_column(columns, n) {
            full(cell(was, n))
        } else {
            cell(was, n)
        } by {
        if names_column(columns, n) {
            let i = choose|i: int| 0 <= i < set.len() && (#[trigger] set[i]).0 == n;
            assert(cell(row, set[i].0) == values[i]);
        } else {
            assert(forall|i: int| 0 <= i < set.len() ==> (#[trigger] set[i]).0 != n);
        }
    }
}

// ---- Rows that are the same to the terms
/// Whether two rows hold the same under each name.
pub open spec fn holds_same(a: Record, b: Record) -> bool {
    &&& is_plain_row(a)
    &&& is_plain_row(b)
    &&& forall|n: Text| #[trigger] cell(a, n) == cell(b, n)
}

/// Two such rows are one to the terms after `where`.
#[verifier::spinoff_prover]
proof fn lemma_same_terms(s: Searched, a: Record, b: Record, of: Asked)
    requires
        holds_same(a, b),
        are_said(of),
    ensures
        truth_of(on_row(s, file_cols(), a), of, false) == truth_of(
            on_row(s, file_cols(), b),
            of,
            false,
        ),
    decreases of,
{
    hide(super::meaning::terms::comparison);
    hide(super::meaning::terms::among);
    let (x, y) = (on_row(s, file_cols(), a), on_row(s, file_cols(), b));
    match of.asks {
        Asks::All(items) => {
            assert forall|i: int| 0 <= i < items@.len() implies truth_of(
                x,
                #[trigger] items@[i],
                false,
            ) == truth_of(y, items@[i], false) by {
                super::asked::lemma_smaller(of, i);
                lemma_same_terms(s, a, b, items@[i]);
            }
        },
        Asks::Any(items) => {
            assert forall|i: int| 0 <= i < items@.len() implies truth_of(
                x,
                #[trigger] items@[i],
                false,
            ) == truth_of(y, items@[i], false) by {
                super::asked::lemma_smaller(of, i);
                lemma_same_terms(s, a, b, items@[i]);
            }
        },
        Asks::Not(inner) => {
            lemma_same_terms(s, a, b, *inner);
        },
        Asks::Compare(c) => {
            lemma_same_comparison(s, a, b, c);
        },
        Asks::Among(among) => {
            lemma_same_among(s, a, b, among);
        },
        _ => {},
    }
}

proof fn lemma_same_field(s: Searched, a: Record, b: Record, name: Text)
    requires
        holds_same(a, b),
    ensures
        field(on_row(s, file_cols(), a), name) == field(on_row(s, file_cols(), b), name),
{
    lemma_reads_itself(a, column_of(name));
    lemma_reads_itself(b, column_of(name));
    assert(cell(a, column_of(name)) == cell(b, column_of(name)));
}

#[verifier::spinoff_prover]
proof fn lemma_same_comparison(s: Searched, a: Record, b: Record, of: super::plain::Compare)
    requires
        holds_same(a, b),
    ensures
        comparison(on_row(s, file_cols(), a), of) == comparison(on_row(s, file_cols(), b), of),
{
    hide(super::meaning::terms::equals);
    hide(super::meaning::terms::ordered);
    lemma_same_visible(a, b);
    let (x, y) = (on_row(s, file_cols(), a), on_row(s, file_cols(), b));
    assert(whole_row(x) == whole_row(y));
    if let Some(name) = of.field {
        lemma_same_field(s, a, b, name@);
        assert forall|t: Text, q: bool| #[trigger]
            super::meaning::terms::equals(x, name@, t, q) == super::meaning::terms::equals(
                y,
                name@,
                t,
                q,
            ) by {
            reveal(super::meaning::terms::equals);
        }
        assert forall|sign: super::plain::Sign, t: Text, q: bool| #[trigger]
            super::meaning::terms::ordered(x, name@, sign, t, q) == super::meaning::terms::ordered(
                y,
                name@,
                sign,
                t,
                q,
            ) by {
            reveal(super::meaning::terms::ordered);
        }
    }
}

proof fn lemma_same_among(s: Searched, a: Record, b: Record, of: super::plain::Among)
    requires
        holds_same(a, b),
    ensures
        super::meaning::terms::among(on_row(s, file_cols(), a), of) == super::meaning::terms::among(
            on_row(s, file_cols(), b),
            of,
        ),
{
    let (x, y) = (on_row(s, file_cols(), a), on_row(s, file_cols(), b));
    lemma_same_visible(a, b);
    if let (Some(name), Some(values)) = (of.field, of.values) {
        lemma_same_field(s, a, b, name@);
        assert forall|i: int| 0 <= i < values@.len() implies super::meaning::terms::listed_is(
            x,
            of,
            name@,
            (#[trigger] values@[i]).0,
        ) == super::meaning::terms::listed_is(y, of, name@, values@[i].0) by {}
    }
}

/// A row that has been brought is the row of the file without its empty cells, where a column
/// that the search does not name has none.
proof fn lemma_brought_same(columns: Seq<Text>, was: Record, row: Record)
    requires
        is_text_row(was),
        is_brought(columns, was, row),
        forall|n: Text| #[trigger] cell(was, n) == no_text() ==> names_column(columns, n),
    ensures
        holds_same(row, file_row(was)),
{
    lemma_file_row(was);
    assert forall|n: Text| #[trigger] cell(row, n) == cell(file_row(was), n) by {
        assert(cell(file_row(was), n) == full(cell(was, n)));
    }
}

/// Two rows of which one is the same to a search as a row of the file.
proof fn lemma_from_file(names: Seq<String>, was: Record, row: Record, other: Record)
    requires
        is_plain_row(other),
        shown(other) == shown(row),
        holds_same(row, file_row(was)),
    ensures
        from_file(names, was, other),
{
    let whole = file_row(was);
    super::cells::lemma_same_row(file_cols(), row, whole);
    assert forall|i: int| 0 <= i < shown(other).len() implies shown(whole).contains(
        #[trigger] shown(other)[i],
    ) by {
        assert(shown(whole)[i] == shown(other)[i]);
    }
    lemma_shown(other);
    lemma_shown(whole);
    assert forall|i: int| 0 <= i < names.len() implies at(other, column_of(#[trigger] names[i]@))
        == at(whole, column_of(names[i]@)) by {
        let c = column_of(names[i]@);
        lemma_column_of(names[i]@, names[i]@);
        lemma_reads_itself(other, c);
        lemma_reads_itself(whole, c);
        assert(as_map(shown(other)).contains_key(c) == as_map(shown(whole)).contains_key(c));
    }
}

// ---- The rows that stay
/// Filters of two lists that go together keep what goes together.
pub(in crate::spl) proof fn lemma_filters_beside<A, B>(
    a: Seq<A>,
    b: Seq<B>,
    p: spec_fn(A) -> bool,
    q: spec_fn(B) -> bool,
    so: spec_fn(A, B) -> bool,
)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> so(#[trigger] a[i], b[i]) && p(a[i]) == q(b[i]),
    ensures
        a.filter(p).len() == b.filter(q).len(),
        forall|i: int| 0 <= i < a.filter(p).len() ==> so(#[trigger] a.filter(p)[i], b.filter(q)[i]),
    decreases a.len(),
{
    reveal(Seq::filter);
    if a.len() > 0 {
        let (x, y) = (a.drop_last(), b.drop_last());
        assert forall|i: int| 0 <= i < x.len() implies so(#[trigger] x[i], y[i]) && p(x[i]) == q(
            y[i],
        ) by {
            assert(x[i] == a[i] && y[i] == b[i]);
        }
        lemma_filters_beside(x, y, p, q, so);
        assert(so(a[a.len() - 1], b[b.len() - 1]));
        assert(a.last() == a[a.len() - 1] && b.last() == b[b.len() - 1]);
    }
}

/// What the command gives, where the rows that its table starts with are these.
#[verifier::spinoff_prover]
proof fn lemma_file_command(
    s: Searched,
    of: Stage,
    asks: Inputlookup,
    before: Flow,
    start: Seq<Record>,
    keep: spec_fn(Record) -> bool,
    after: Flow,
)
    requires
        of.does == Does::Inputlookup(Some(asks)),
        told_file(of, asks),
        files_hold_texts(s.env),
        file_in_reach(s, asks),
        start.len() == (s.env.references)(asks.name@).len(),
        forall|i: int|
            0 <= i < start.len() ==> is_brought(
                texts_of(asks.columns@),
                (s.env.references)(asks.name@)[i],
                #[trigger] start[i],
            ),
        forall|row: Record| #[trigger] keep(row) == file_keeps(s, asks, row),
        after.cols == file_cols(),
        same_rows(after.cols, after.rows, start.filter(keep)),
        forall|i: int| 0 <= i < after.rows.len() ==> is_plain_row(#[trigger] after.rows[i]),
    ensures
        command(s, of, true, before, after),
{
    lemma_where_said(asks.terms);
    let rows = (s.env.references)(asks.name@);
    let stays = |row: Record| file_keeps(s, asks, file_row(row));
    let so = |row: Record, was: Record| holds_same(row, file_row(was));
    assert forall|i: int| 0 <= i < start.len() implies so(#[trigger] start[i], rows[i]) && keep(
        start[i],
    ) == stays(rows[i]) by {
        assert(is_text_row(rows[i]));
        assert forall|n: Text| #[trigger] cell(rows[i], n) == no_text() implies names_column(
            texts_of(asks.columns@),
            n,
        ) by {}
        lemma_brought_same(texts_of(asks.columns@), rows[i], start[i]);
        if let Some(search) = asks.terms {
            lemma_same_terms(s, start[i], file_row(rows[i]), search.terms->0);
        }
    }
    lemma_filters_beside(start, rows, keep, stays, so);
    let (some, kept) = (start.filter(keep), rows.filter(stays));
    assert forall|i: int| 0 <= i < kept.len() implies from_file(
        asks.columns@,
        #[trigger] kept[i],
        after.rows[i],
    ) by {
        assert(so(some[i], kept[i]));
        assert(same_rows(after.cols, after.rows, some));
        lemma_from_file(asks.columns@, kept[i], some[i], after.rows[i]);
    }
    assert(after.cols =~= (Layout { known: after.cols.known, ..file_cols() }));
}

/// The command as a stage. `by` is the later `search` of its terms.
#[verifier::spinoff_prover]
proof fn lemma_of_file(
    was: Lowering,
    from: Table,
    me: Lowering,
    base: Table,
    to: Table,
    of: Stage,
    asks: Inputlookup,
    by: Stage,
)
    requires
        of.does == Does::Inputlookup(Some(asks)),
        told_file(of, asks),
        cols_of(base) == file_cols(),
        was.elements() == Map::<Text, Text>::empty() ==> flows(
            was,
            base,
            file_flows(asks.name@, texts_of(asks.columns@)),
        ),
        by.does == Does::Search(asks.terms),
        asks.terms matches Some(search) ==> told_search(search) && stage_said(
            was,
            base,
            me,
            to,
            by,
            false,
        ),
        asks.terms is None ==> me == was && to == base,
    ensures
        stage_said(was, from, me, to, of, true),
        filed_so(was, me, to, of, asks),
{
    let (whole, start) = (was.whole(), file_flows(asks.name@, texts_of(asks.columns@)));
    if asks.terms is None {
        lemma_goes_on_itself(was);
    }
    if cut_free(me, was) {
        assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
            flows(was, from, may) && reached(whole, cols_of(from), of, may) implies flows(
            me,
            to,
            given(whole, of, true, may),
        ) by {
            assert(was.elements() == Map::<Text, Text>::empty()) by {
                reveal(flows);
            }
            assert(file_reached(whole, asks, may));
            lemma_file_gives(was, me, base, to, of, asks, by, may);
        }
    }
    if cut_free(me, was) && was.elements() == Map::<Text, Text>::empty() {
        assert(cols_of(to) == file_cols());
        if forall|g: Ground| #[trigger] (whole.runs)(g) ==> file_in_reach(asks_of(g, whole), asks) {
            let may = |g: Ground, b: Flow| b == nothing();
            assert(file_reached(whole, asks, may)) by {
                assert forall|g: Ground| #[trigger] as_splunk(g) && (whole.runs)(g) implies (exists|
                    f: Flow,
                | #[trigger]
                    may(g, f)) && file_in_reach(asks_of(g, whole), asks) by {
                    assert(may(g, nothing()));
                }
            }
            lemma_file_gives(was, me, base, to, of, asks, by, may);
        }
    }
}

/// The tables it may give after those that are allowed before it.
#[verifier::spinoff_prover]
proof fn lemma_file_gives(
    was: Lowering,
    me: Lowering,
    base: Table,
    to: Table,
    of: Stage,
    asks: Inputlookup,
    by: Stage,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        of.does == Does::Inputlookup(Some(asks)),
        told_file(of, asks),
        cols_of(base) == file_cols(),
        was.elements() == Map::<Text, Text>::empty(),
        flows(was, base, file_flows(asks.name@, texts_of(asks.columns@))),
        by.does == Does::Search(asks.terms),
        asks.terms matches Some(search) ==> told_search(search) && stage_said(
            was,
            base,
            me,
            to,
            by,
            false,
        ),
        asks.terms is None ==> me == was && to == base,
        goes_on(me, was),
        cut_free(me, was),
        file_reached(was.whole(), asks, may),
    ensures
        flows(me, to, given(was.whole(), of, true, may)),
{
    let (whole, start) = (was.whole(), file_flows(asks.name@, texts_of(asks.columns@)));
    lemma_goes_on_same(me, was);
    if asks.terms is Some {
        lemma_where_said(asks.terms);
    }
    let more = given(whole, of, true, may);
    let running = file_runs(whole, asks.name@, texts_of(asks.columns@));
    let mid = if asks.terms is None {
        start
    } else {
        given(whole, by, false, running)
    };
    if asks.terms is Some {
        lemma_file_reached(whole, asks, by, may);
        lemma_known_runs(was, base, start, running);
    }
    assert(flows(me, to, mid));
    assert(cols_of(to) == file_cols() || asks.terms is Some);
    assert forall|g: Ground, f: Flow| #[trigger]
        mid(g, f) && f.cols == cols_of(to) && rows_in(g, me.whole(), f) && (me.whole().runs)(
            g,
        ) implies more(g, f) by {
        let s = asks_of(g, whole);
        let f0 = if asks.terms is None {
            f
        } else {
            choose|b: Flow| #[trigger] running(g, b) && command(s, by, false, b, f)
        };
        assert(start(g, f0));
        let before = choose|b: Flow| #[trigger] may(g, b);
        let keep = |row: Record| file_keeps(s, asks, row);
        if let Some(search) = asks.terms {
            let found = |row: Record| finds(s, f0.cols, search, false, row);
            super::cells::lemma_same_filter(f0.rows, found, keep);
        } else {
            lemma_stays_all(f0.rows, keep);
        }
        assert(same_rows(f.cols, f.rows, f0.rows.filter(keep)));
        assert forall|i: int| 0 <= i < f.rows.len() implies is_plain_row(#[trigger] f.rows[i]) by {
            assert(is_row(g, me.whole(), f.cols, f.rows[i]));
        }
        lemma_file_command(s, of, asks, before, f0.rows, keep, f);
        assert(may(g, before) && command(s, of, true, before, f));
    }
    lemma_known_runs(me, to, mid, more);
}

/// Each row that the terms are asked of is in reach.
proof fn lemma_file_reached(
    whole: Whole,
    asks: Inputlookup,
    by: Stage,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        file_reached(whole, asks, may),
        is_file(asks.name@),
        by.does == Does::Search(asks.terms),
        asks.terms is Some,
    ensures
        reached(whole, file_cols(), by, file_runs(whole, asks.name@, texts_of(asks.columns@))),
{
    let columns = texts_of(asks.columns@);
    let start = file_runs(whole, asks.name@, columns);
    assert forall|g: Ground, f: Flow, i: int|
        #![trigger start(g, f), f.rows[i]]
        start(g, f) && f.cols == file_cols() && 0 <= i < f.rows.len() implies in_reach(
        asks_of(g, whole),
        file_cols(),
        by,
        f.rows[i],
    ) by {
        let s = asks_of(g, whole);
        let rows = (g.env.references)(asks.name@);
        assert(as_splunk(g));
        assert(file_in_reach(s, asks));
        assert(is_text_row(rows[i]));
        assert(is_brought(columns, rows[i], f.rows[i]));
        assert forall|n: Text| #[trigger] cell(rows[i], n) == no_text() implies names_column(
            columns,
            n,
        ) by {}
        lemma_brought_same(columns, rows[i], f.rows[i]);
        lemma_from_file(asks.columns@, rows[i], f.rows[i], f.rows[i]);
        assert(from_file(asks.columns@, rows[i], f.rows[i]));
    }
}

} // verus!
