//! `STATS` as one node: a `group` with the query's keys and aggregates under the names that
//! the query gives them, and a `map` after it where a `MIN` or `MAX` is of a type that
//! only the mapping says (`wide`).
//!
//! Verus: proved in #5242
//!
//! [`Lower::one_stats`] is proved in the frame of `staged` against
//! [`stages::stats_command`](super::stages::stats_command) (`stats_step`: a null is a column
//! that holds nothing), for the `STATS` that `stats_proof::stats_ready` names, where no
//! aggregate names a key that is computed ([`quiet_keys`]), and for the rows that
//! [`covers_stats`] asks for. Any other is [`Lower::stats_otherwise`]'s, of which nothing is
//! claimed.
#[cfg(verus_keep_ghost)]
pub(super) mod wide;
mod window;

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_esql::reading::Call;
use opentide_esql::reading::{Expr, Field, Kind, Says, Stats};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, member};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::Json as Written;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::columns_proof::tidy;
#[cfg(verus_keep_ghost)]
use super::evaluated_proof::{lemma_gives_dressed, lemma_gives_more, lemma_gives_named, plain};
use super::expr::{Aggs, Column, Columns, Env, Lower, Rank, Stands, is_bare};
#[cfg(verus_keep_ghost)]
use super::expr_proof::lemma_same_state;
#[cfg(verus_keep_ghost)]
use super::fits::{
    cols_of, column_in, const_of, extends, gives_expr, keeps, known_of, lemma_extends_refl, proved,
    truth_of, typed, written_only,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, type_of};
#[cfg(verus_keep_ghost)]
use super::staged::{How, gives, gives_so, is_read, singles, then};
#[cfg(verus_keep_ghost)]
use super::stages::{Flow, Told, closed, given_columns, is_aggregate_call, key_columns, title};
#[cfg(verus_keep_ghost)]
use super::stats_fixed::{fixes, lemma_fixed_type, lemma_reads_apart};
#[cfg(verus_keep_ghost)]
use super::stats_made::{
    adds_wide, aggs_grow, is_list, is_open, is_ready, lemma_call_reads, lemma_reads_value,
    lemma_written_reads, lemma_written_renamed, names_apart, of_rows, open_id, takes_all,
    takes_name, written_call, written_list,
};
#[cfg(verus_keep_ghost)]
use super::stats_proof::ends::{ends, gives_one, lemma_ends_apart, stamped};
#[cfg(verus_keep_ghost)]
use super::stats_proof::tidied::lemma_stats_tidy;
#[cfg(verus_keep_ghost)]
use super::stats_proof::{
    agg_proved, call_in, counts_rows, estimates_ok, field_ready, flags, given_type, has_keys,
    is_stats_node, key_ready, lemma_stats_table, name_of, only_stands, plain_gives, presence,
    reads_one, rows_cols, stats_cols, stats_ready, stats_row_ok, stats_step,
};
#[cfg(verus_keep_ghost)]
use super::value::doubled;
use super::value::{Ty, Val, stored};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Aggregate, Argument, Boxed, Choice, Keys, Plan, Predicate, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::dressed;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{is_node, lemma_group_says, lemma_set};
#[cfg(verus_keep_ghost)]
use crate::made::{each, each_pair, put_in, says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::session::refers;
use crate::words::{ListKey, MissingKey, OnEmpty};

verus! {

broadcast use {super::fits::lemma_extends_refl, super::fits::lemma_extends_trans};
// What is asked ----------------------------------------------------------------------

/// What [`finds`] says: whether a field names a column, or may read one that it does not
/// name.
pub(super) uninterp spec fn scan_finds(of: Field, name: Text) -> bool;

/// Whether a key is the column of its own name.
pub(super) open spec fn own_column(t: Told, cols: meaning::Columns, f: Field) -> bool {
    name_of(f.value) matches Some(n) && title(t, f) == Some(n) && meaning::stored(cols, n)
        == doubled(n)
}

/// Whether no aggregate names a key that is computed: such a key would be a column of the
/// rows first.
pub(super) open spec fn quiet_keys(t: Told, cols: meaning::Columns, of: Stats) -> bool {
    forall|k: int, i: int|
        #![trigger of.by@[k], of.gives@[i]]
        0 <= k < of.by@.len() && 0 <= i < of.gives@.len() ==> own_column(t, cols, of.by@[k])
            || !scan_finds(of.gives@[i], title(t, of.by@[k])->Some_0)
}

/// Whether the rows of a table are those that the proof of a `STATS` asks for.
pub(super) open spec fn rows_ok(t: Told, cols: meaning::Columns, of: Stats, rows: Table) -> bool {
    &&& forall|k: int|
        0 <= k < rows.len() ==> stats_row_ok(t, cols, of, rows, (#[trigger] rows[k]).row)
    &&& estimates_ok(t, cols, of, rows)
}

/// The same of each table that a plan, written as `j`, gives wherever it is read.
#[verifier::opaque]
pub(super) open spec fn covers_stats(
    j: Written,
    h: How,
    cols: meaning::Columns,
    of: Stats,
) -> bool {
    forall|p: means::Plan, w: World, at: Scope|
        #![trigger table(w, p, at)]
        says_plan(j, p) && is_read(h, w) ==> (table(w, p, at) matches Ok(rows) ==> rows_ok(
            h.t,
            cols,
            of,
            rows,
        ))
}

// The keys ---------------------------------------------------------------------------
/// Whether a value is that of a key.
pub(super) open spec fn key_worth(l: Lower<'_>, v: Val, term: Term, lists: bool, f: Field) -> bool {
    &&& v.term == term
    &&& !lists ==> v.one
    &&& proved(f.value) ==> gives_expr(l, v, f.value, plain())
}

/// Whether a key is that of a field: under its name, and worth its value.
pub(super) open spec fn key_made(l: Lower<'_>, one: (String, Term), lists: bool, f: Field) -> bool {
    &&& forall|t: Told|
        t.text == l.text@ ==> (#[trigger] title(t, f) matches Some(name) && one.0@ == doubled(name))
    &&& exists|v: Val| #[trigger] key_worth(l, v, one.1, lists, f)
}

/// Whether the values of some keys are proved.
pub(super) open spec fn keys_proved(cols: meaning::Columns, by: Seq<Field>) -> bool {
    forall|k: int|
        0 <= k < by.len() ==> proved((#[trigger] by[k]).value) && typed(cols, by[k].value)
            && !written_only(by[k].value)
}

/// Whether each key is a column that is said to hold no list, which the lowering always knows.
/// Of an expression it may know less than the meaning says.
pub(super) open spec fn known_single(cols: meaning::Columns, by: Seq<Field>) -> bool {
    forall|k: int|
        0 <= k < by.len() ==> ((#[trigger] by[k]).value.says matches Says::Name(Some(_)))
            && meaning::single(cols, by[k].value)
}

// The aggregates ---------------------------------------------------------------------
/// Whether a field is one that is proved, over these rows.
pub(super) open spec fn made_ready(l: Lower<'_>, f: Field) -> bool {
    &&& agg_proved(f.value)
    &&& l.aggs matches Some(a) && (is_ready(*a, call_in(f.value)) || is_open(*a, call_in(f.value)))
    &&& f.only matches Some(c) ==> proved(c)
    &&& l.aggs matches Some(a) && (stamped(call_in(f.value)) || presence(call_in(f.value))
        && !a.is_grouped ==> f.only is None)
}

/// The same of each of some fields.
pub(super) open spec fn all_ready(l: Lower<'_>, gives: Seq<Field>) -> bool {
    forall|i: int| 0 <= i < gives.len() ==> made_ready(l, #[trigger] gives[i])
}

/// Whether a predicate is that of a field's condition.
pub(super) open spec fn only_made(l: Lower<'_>, only: Option<Predicate>, f: Field) -> bool {
    &&& only is None <==> f.only is None
    &&& only matches Some(p) ==> exists|under: Lower<'_>| #[trigger]
        of_rows(l, under) && truth_of(under, p, f.only->Some_0, only_stands(f.is_filter))
}

/// Whether an aggregate is written as that of a field, under a name.
pub(super) open spec fn field_made(l: Lower<'_>, of: Written, name: Text, f: Field) -> bool {
    exists|only: Option<Predicate>|
        only_made(l, only, f) && #[trigger] written_call(
            l,
            of,
            name,
            only,
            call_in(f.value),
            plain(),
        )
}

/// Whether an aggregate is that of a field, under some name.
pub(super) open spec fn is_made(l: Lower<'_>, a: Aggregate, f: Field) -> bool {
    exists|name: Text| #[trigger] field_made(l, a.formal(), name, f)
}

/// Whether the first of some aggregates are those of the first of some fields.
#[verifier::opaque]
pub(super) open spec fn made_so(
    l: Lower<'_>,
    made: Seq<Aggregate>,
    gives: Seq<Field>,
    n: int,
) -> bool {
    forall|i: int| 0 <= i < n ==> is_made(l, #[trigger] made[i], gives[i])
}

/// One more of them.
proof fn lemma_made_more(
    l: Lower<'_>,
    held: Seq<Aggregate>,
    made: Seq<Aggregate>,
    gives: Seq<Field>,
    n: int,
    name: Text,
)
    requires
        0 <= n == held.len(),
        made.len() == n + 1,
        made.drop_last() == held,
        n < gives.len(),
        made_so(l, held, gives, n),
        field_made(l, made.last().formal(), name, gives[n]),
    ensures
        made_so(l, made, gives, n + 1),
{
    hide(field_made);
    reveal(made_so);
    assert forall|i: int| 0 <= i < n + 1 implies is_made(l, #[trigger] made[i], gives[i]) by {
        if i < n {
            assert(made[i] == made.drop_last()[i]);
            assert(made[i] == held[i]);
        } else {
            assert(made[i] == made.last());
        }
    }
}

/// Whether an aggregate collects the values that a field reads, for the engine.
pub(super) open spec fn list_made(l: Lower<'_>, of: Written, f: Field) -> bool {
    exists|only: Option<Predicate>|
        only_made(l, only, f) && #[trigger] written_list(l, of, only, call_in(f.value), plain())
}

/// Whether a term takes the column of the aggregate of a field.
pub(super) open spec fn at_place(l: Lower<'_>, of: Written, term: Written, f: Field) -> bool {
    exists|name: Text| #[trigger]
        field_made(l, of, name, f) && takes_name(
            term,
            call_in(f.value),
            name,
            open_id(*l.aggs->Some_0, call_in(f.value)),
        )
}

/// Whether each of some aggregates is of the field at `owner`: its own, or the values for the
/// engine; and each term takes the column of its field's, which is at `place`.
pub(super) open spec fn wide_so(
    l: Lower<'_>,
    made: Seq<Aggregate>,
    terms: Seq<Written>,
    gives: Seq<Field>,
    place: Seq<int>,
    owner: Seq<int>,
) -> bool {
    &&& place.len() == terms.len() && terms.len() <= gives.len()
    &&& owner.len() == made.len()
    &&& names_apart(made)
    &&& forall|i: int|
        0 <= i < place.len() ==> 0 <= #[trigger] place[i] < made.len() && owner[place[i]] == i
            && at_place(l, made[place[i]].formal(), terms[i], gives[i])
    &&& forall|k: int|
        0 <= k < made.len() ==> 0 <= #[trigger] owner[k] < terms.len() && (is_made(
            l,
            made[k],
            gives[owner[k]],
        ) || is_open(*l.aggs->Some_0, call_in(gives[owner[k]].value)) && list_made(
            l,
            made[k].formal(),
            gives[owner[k]],
        ))
}

/// Whether some aggregates are those of the first of some fields, with what the engine is
/// asked of beside them.
#[verifier::opaque]
pub(super) open spec fn made_wide(
    l: Lower<'_>,
    made: Seq<Aggregate>,
    terms: Seq<Written>,
    gives: Seq<Field>,
) -> bool {
    exists|place: Seq<int>, owner: Seq<int>| #[trigger] wide_so(l, made, terms, gives, place, owner)
}

/// What the terms of some columns are written as.
pub(super) open spec fn terms_of(outputs: Seq<(String, Val)>) -> Seq<Written> {
    outputs.map_values(|o: (String, Val)| o.1.term.formal())
}

/// One more field of them.
#[verifier::spinoff_prover]
proof fn lemma_wide_more(
    l: Lower<'_>,
    held: Seq<Aggregate>,
    made: Seq<Aggregate>,
    terms: Seq<Written>,
    term: Written,
    gives: Seq<Field>,
)
    requires
        made_wide(l, held, terms, gives),
        terms.len() < gives.len(),
        ({
            let f = gives[terms.len() as int];
            let n = held.len() as int;
            let open = is_open(*l.aggs->Some_0, call_in(f.value));
            &&& made.len() == n + if open {
                2int
            } else {
                1int
            }
            &&& made.take(n) == held
            &&& names_apart(held) ==> names_apart(made)
            &&& at_place(l, made[n].formal(), term, f)
            &&& open ==> list_made(l, made[n + 1].formal(), f)
        }),
    ensures
        made_wide(l, made, terms.push(term), gives),
{
    hide(field_made);
    hide(takes_name);
    hide(list_made);
    hide(is_open);
    hide(names_apart);
    reveal(made_wide);
    let (place, owner) = choose|place: Seq<int>, owner: Seq<int>| #[trigger]
        wide_so(l, held, terms, gives, place, owner);
    let n = held.len() as int;
    let i = terms.len() as int;
    let f = gives[i];
    let open = is_open(*l.aggs->Some_0, call_in(f.value));
    let places = place.push(n);
    let owners = if open {
        owner.push(i).push(i)
    } else {
        owner.push(i)
    };
    let more = terms.push(term);
    assert forall|k: int| 0 <= k < n implies made[k] == #[trigger] held[k] by {
        assert(made.take(n)[k] == made[k]);
    }
    assert forall|j: int| 0 <= j < places.len() implies 0 <= #[trigger] places[j] < made.len()
        && owners[places[j]] == j && at_place(l, made[places[j]].formal(), more[j], gives[j]) by {
        if j < i {
            assert(places[j] == place[j]);
            assert(made[place[j]] == held[place[j]]);
        }
    }
    assert forall|k: int| 0 <= k < made.len() implies 0 <= #[trigger] owners[k] < more.len() && (
    is_made(l, made[k], gives[owners[k]]) || is_open(
        *l.aggs->Some_0,
        call_in(gives[owners[k]].value),
    ) && list_made(l, made[k].formal(), gives[owners[k]])) by {
        if k < n {
            assert(owners[k] == owner[k]);
            assert(made[k] == held[k]);
        } else if k == n {
            let name = choose|name: Text| #[trigger]
                field_made(l, made[n].formal(), name, f) && takes_name(
                    term,
                    call_in(f.value),
                    name,
                    open_id(*l.aggs->Some_0, call_in(f.value)),
                );
            assert(is_made(l, made[n], f));
        }
    }
    assert(wide_so(l, made, more, gives, places, owners));
}

/// Whether the column that an aggregate reads has the same type beside the keys, and that of
/// a `FIRST` holds lists where it did.
pub(super) open spec fn kept_beside(
    cols: meaning::Columns,
    beside: meaning::Columns,
    c: Call,
) -> bool {
    &&& type_of(beside, c.args@[0]) == type_of(cols, c.args@[0])
    &&& ends(c) ==> meaning::single(beside, c.args@[0]) == meaning::single(cols, c.args@[0])
}

/// Whether the columns that the aggregates read have the same types beside the keys.
pub(super) open spec fn types_kept(
    cols: meaning::Columns,
    beside: meaning::Columns,
    gives: Seq<Field>,
) -> bool {
    forall|i: int|
        0 <= i < gives.len() && reads_one(call_in((#[trigger] gives[i]).value)) ==> kept_beside(
            cols,
            beside,
            call_in(gives[i].value),
        )
}

/// The rows of a lowering are those of another with the same columns.
proof fn lemma_same_rows(a: Lower<'_>, b: Lower<'_>)
    requires
        a.text@ == b.text@,
        a.aggs is Some,
        b.aggs is Some,
        a.aggs->Some_0.env == b.aggs->Some_0.env,
    ensures
        forall|rows: Lower<'_>| #[trigger] of_rows(a, rows) == of_rows(b, rows),
        forall|of: Written, name: Text, only: Option<Predicate>, c: Call, stands: Stands|
         #[trigger]
            written_call(a, of, name, only, c, stands) ==> written_call(
                b,
                of,
                name,
                only,
                c,
                stands,
            ),
{
    assert forall|rows: Lower<'_>| #[trigger] of_rows(a, rows) == of_rows(b, rows) by {}
    assert forall|of: Written, name: Text, only: Option<Predicate>, c: Call, stands: Stands|
     #[trigger]
        written_call(a, of, name, only, c, stands) implies written_call(
        b,
        of,
        name,
        only,
        c,
        stands,
    ) by {
        if !counts_rows(c) {
            let (rows, v) = choose|rows: Lower<'_>, v: Val|
                of_rows(a, rows) && #[trigger] super::stats_made::is_plain(
                    of,
                    name,
                    c.name@,
                    Some(v.term.formal()),
                ) && #[trigger] gives_expr(rows, v, c.args@[0], stands);
            assert(of_rows(a, rows) == of_rows(b, rows));
        }
        if ends(c) {
            super::stats_made::lemma_end_rows(a, b, of, c, stands);
        }
    }
}

/// What the aggregates of one more field are, and that those before them stay.
#[verifier::spinoff_prover]
proof fn lemma_one_more(
    start: Lower<'_>,
    l0: Lower<'_>,
    l1: Lower<'_>,
    l2: Lower<'_>,
    l3: Lower<'_>,
    only: Option<Predicate>,
    r: Val,
    f: Field,
    c: Call,
)
    requires
        start.aggs is Some,
        l0.aggs is Some,
        l0.text@ == start.text@,
        l0.aggs->Some_0.env == start.aggs->Some_0.env,
        l0.aggs->Some_0.is_grouped == start.aggs->Some_0.is_grouped,
        made_ready(start, f),
        f.value.says == Says::Call(c),
        only is None <==> f.only is None,
        only matches Some(p) ==> exists|under: Lower<'_>| #[trigger]
            of_rows(l0, under) && (proved(f.only->Some_0) ==> truth_of(
                under,
                p,
                f.only->Some_0,
                only_stands(f.is_filter),
            )),
        l1.aggs is Some,
        l1.text@ == l0.text@,
        l1.aggs->Some_0.env == l0.aggs->Some_0.env,
        l1.aggs->Some_0.is_grouped == l0.aggs->Some_0.is_grouped,
        l1.aggs->Some_0.made@ == l0.aggs->Some_0.made@,
        l2.aggs matches Some(a) && a.env == l1.aggs->Some_0.env && a.only == only && a.made@
            == l1.aggs->Some_0.made@ && a.is_grouped == l1.aggs->Some_0.is_grouped,
        l2.text@ == l1.text@,
        (is_ready(*l2.aggs->Some_0, c) || is_open(*l2.aggs->Some_0, c)) && takes_all(
            *l2.aggs->Some_0,
            c,
        ) ==> adds_wide(l2, l3, r, c, plain()),
    ensures
        l3.aggs is Some,
        l3.aggs->Some_0.env == start.aggs->Some_0.env,
        l3.aggs->Some_0.is_grouped == start.aggs->Some_0.is_grouped,
        ({
            let (held, made) = (l0.aggs->Some_0.made@, l3.aggs->Some_0.made@);
            let n = held.len() as int;
            let open = is_open(*start.aggs->Some_0, c);
            &&& made.len() == n + if open {
                2int
            } else {
                1int
            }
            &&& made.take(n) == held
            &&& names_apart(held) ==> names_apart(made)
            &&& at_place(start, made[n].formal(), r.term.formal(), f)
            &&& open ==> list_made(start, made[n + 1].formal(), f)
        }),
        r.one == gives_one(cols_of(start.aggs->Some_0.env), c),
        r.ty == given_type(cols_of(start.aggs->Some_0.env), c),
        flags(c) ==> column_in(r.term) is None,
{
    lemma_same_rows(l2, start);
    lemma_same_rows(l0, start);
    let rows = *l2.aggs->Some_0;
    assert(is_ready(rows, c) || is_open(rows, c));
    let made = l3.aggs->Some_0.made@;
    let n = rows.made@.len() as int;
    let id = open_id(rows, c);
    let name = choose|name: Text| #[trigger]
        written_call(l2, made[n].formal(), name, only, c, plain()) && takes_name(
            r.term.formal(),
            c,
            name,
            id,
        );
    assert(call_in(f.value) == c);
    assert(written_call(start, made[n].formal(), name, only, c, plain()));
    if only is Some {
        let under = choose|under: Lower<'_>| #[trigger]
            of_rows(l0, under) && (proved(f.only->Some_0) ==> truth_of(
                under,
                only->Some_0,
                f.only->Some_0,
                only_stands(f.is_filter),
            ));
        assert(of_rows(start, under));
    }
    assert(only_made(start, only, f));
    assert(field_made(start, made[n].formal(), name, f));
    if is_open(rows, c) {
        let of = made[n + 1].formal();
        let (under, v) = choose|under: Lower<'_>, v: Val|
            of_rows(l2, under) && #[trigger] is_list(of, v.term.formal()) && #[trigger] gives_expr(
                under,
                v,
                c.args@[0],
                plain(),
            );
        assert(of_rows(start, under));
        assert(written_list(start, of, only, c, plain()));
    }
}

/// A term with its place takes the same column.
proof fn lemma_takes_dressed(l: Lower<'_>, of: Written, term: Written, placed: Written, f: Field)
    requires
        at_place(l, of, term, f),
        dressed(placed, term),
    ensures
        at_place(l, of, placed, f),
{
    let id = open_id(*l.aggs->Some_0, call_in(f.value));
    let name = choose|name: Text| #[trigger]
        field_made(l, of, name, f) && takes_name(term, call_in(f.value), name, id);
    assert forall|x: means::Term| #[trigger] says_term(placed, x) implies says_term(term, x) by {
        crate::made::lemma_dressed_term(placed, term, x);
    }
    assert(takes_name(placed, call_in(f.value), name, id));
}

/// What the meaning knows of the column that an aggregate gives.
pub(super) proof fn lemma_over_types(cols: meaning::Columns, beside: meaning::Columns, f: Field)
    requires
        agg_proved(f.value),
        reads_one(call_in(f.value)) ==> kept_beside(cols, beside, call_in(f.value)),
    ensures
        super::stages::over_single(beside, f.value) == gives_one(cols, call_in(f.value)),
        super::stages::over_type(beside, f.value) == given_type(cols, call_in(f.value)),
{
    hide(meaning::single);
    lemma_ends_apart(call_in(f.value));
    if fixes(call_in(f.value)) {
        lemma_fixed_type(call_in(f.value).args@[0], cols, beside);
    }
    letters!["count" "min" "max" "count_distinct" "avg" "median" "percentile" "std_dev" "variance"
        "weighted_avg" "median_absolute_deviation" "sum" "present" "absent" "values" "first" "last"];
    assert("first"@[0] == 'f' && "last"@[0] == 'l' && "median"@[0] == 'm' && "percentile"@[0] == 'p'
        && "std_dev"@[0] == 's' && "variance"@[0] == 'v' && "weighted_avg"@[0] == 'w'
        && "median_absolute_deviation"@[0] == 'm' && "count_distinct"@[0] == 'c' && "count"@[0]
        == 'c' && "present"@[0] == 'p' && "absent"@[0] == 'a');
    assert("values"@[0] == 'v' && "values"@[2] == 'l' && "variance"@[2] == 'r');
    assert("count"@.len() == 5 && "min"@.len() == 3 && "max"@.len() == 3 && "sum"@[0] == 's'
        && "avg"@[0] == 'a' && "min"@[0] == 'm' && "max"@[0] == 'm' && "median"@.len() == 6
        && "present"@.len() == 7 && "absent"@.len() == 6);
}

// The node ---------------------------------------------------------------------------
/// The node of a `STATS`, as it is written.
pub(super) open spec fn stats_node(
    node: Written,
    input: Written,
    keys: Seq<(String, Term)>,
    lists: bool,
    aggs: Seq<Aggregate>,
) -> bool {
    is_node(
        node,
        "group"@,
        seq![("input"@, input), ("keys"@, each_pair(keys))] + (if keys.len() == 0 {
            Seq::empty()
        } else if lists {
            seq![("missing_key"@, MissingKey::Same.formal()), ("list_key"@, ListKey::Each.formal())]
        } else {
            seq![("missing_key"@, MissingKey::Same.formal())]
        }) + seq![("aggs"@, each(aggs))] + (if keys.len() == 0 {
            seq![("on_empty"@, OnEmpty::Row.formal())]
        } else {
            Seq::empty()
        }),
    )
}

/// What is under its names.
#[verifier::rlimit(30)]
proof fn lemma_under_node(
    node: Written,
    input: Written,
    keys: Seq<(String, Term)>,
    lists: bool,
    aggs: Seq<Aggregate>,
)
    requires
        stats_node(node, input, keys, lists, aggs),
    ensures
        get(node, "node"@) == Some(Written::Str("group"@)),
        get(node, "input"@) == Some(input),
        get(node, "keys"@) == Some(each_pair(keys)),
        get(node, "aggs"@) == Some(each(aggs)),
        get(node, "max_groups"@) is None,
        get(node, "missing_key"@) == if keys.len() == 0 {
            None
        } else {
            Some(MissingKey::Same.formal())
        },
        get(node, "list_key"@) == if keys.len() == 0 || !lists {
            None
        } else {
            Some(ListKey::Each.formal())
        },
        get(node, "on_empty"@) == if keys.len() == 0 {
            Some(OnEmpty::Row.formal())
        } else {
            None
        },
{
    letters!["node" "input" "keys" "missing_key" "list_key" "aggs" "on_empty" "max_groups" "group"];
    assert("node"@.len() == 4 && "input"@.len() == 5 && "keys"@.len() == 4 && "missing_key"@.len()
        == 11 && "list_key"@.len() == 8 && "aggs"@.len() == 4 && "on_empty"@.len() == 8
        && "max_groups"@.len() == 10);
    assert("node"@[0] == 'n' && "keys"@[0] == 'k' && "aggs"@[0] == 'a' && "list_key"@[0] == 'l'
        && "on_empty"@[0] == 'o');
    reveal_with_fuel(member, 7);
    let n = ("node"@, Written::Str("group"@));
    let i = ("input"@, input);
    let k = ("keys"@, each_pair(keys));
    let m = ("missing_key"@, MissingKey::Same.formal());
    let l = ("list_key"@, ListKey::Each.formal());
    let a = ("aggs"@, each(aggs));
    let o = ("on_empty"@, OnEmpty::Row.formal());
    let s1 = seq![n];
    let s2 = s1.push(i);
    let s3 = s2.push(k);
    assert(s1.drop_last() =~= Seq::<(Text, Written)>::empty());
    assert(s2.drop_last() =~= s1);
    assert(s3.drop_last() =~= s2);
    let of = seq![n] + (seq![i, k] + (if keys.len() == 0 {
        Seq::empty()
    } else if lists {
        seq![m, l]
    } else {
        seq![m]
    }) + seq![a] + (if keys.len() == 0 {
        seq![o]
    } else {
        Seq::empty()
    }));
    if keys.len() == 0 {
        assert(of =~= s3.push(a).push(o));
        assert(s3.push(a).push(o).drop_last() =~= s3.push(a));
        assert(s3.push(a).drop_last() =~= s3);
    } else if lists {
        assert(of =~= s3.push(m).push(l).push(a));
        assert(s3.push(m).push(l).push(a).drop_last() =~= s3.push(m).push(l));
        assert(s3.push(m).push(l).drop_last() =~= s3.push(m));
        assert(s3.push(m).drop_last() =~= s3);
    } else {
        assert(of =~= s3.push(m).push(a));
        assert(s3.push(m).push(a).drop_last() =~= s3.push(m));
        assert(s3.push(m).drop_last() =~= s3);
    }
    assert(get(node, "node"@) == member(of, "node"@));
    assert(get(node, "input"@) == member(of, "input"@));
    assert(get(node, "keys"@) == member(of, "keys"@));
    assert(get(node, "aggs"@) == member(of, "aggs"@));
    assert(get(node, "max_groups"@) == member(of, "max_groups"@));
    assert(get(node, "missing_key"@) == member(of, "missing_key"@));
    assert(get(node, "list_key"@) == member(of, "list_key"@));
    assert(get(node, "on_empty"@) == member(of, "on_empty"@));
}

/// What such a node is read as.
proof fn lemma_node_reads(
    node: Written,
    input: Written,
    keys: Seq<(String, Term)>,
    lists: bool,
    aggs: Seq<Aggregate>,
    p: means::Plan,
)
    requires
        stats_node(node, input, keys, lists, aggs),
        says_plan(node, p),
    ensures
        p matches means::Plan::Group {
            input: q,
            names,
            keys: read,
            aggs: made,
            max_groups,
            on_empty,
            ..
        } && {
            &&& says_plan(input, *q)
            &&& names.len() == keys.len() && read.terms.len() == keys.len()
            &&& forall|k: int| 0 <= k < keys.len() ==> #[trigger] names[k] == keys[k].0@
            &&& forall|k: int|
                0 <= k < keys.len() ==> says_term(keys[k].1.formal(), #[trigger] read.terms[k])
            &&& made.len() == aggs.len()
            &&& forall|i: int|
                0 <= i < aggs.len() ==> crate::made::nodes::says_aggregate(
                    aggs[i].formal(),
                    #[trigger] made[i],
                )
            &&& max_groups is None
            &&& keys.len() == 0 ==> on_empty == Some(means::Choice::Set(OnEmpty::Row))
                && read.missing is None
            &&& keys.len() > 0 ==> read.missing == Some(means::Choice::Set(MissingKey::Same))
            &&& read.list == means::Choice::Set(
                if keys.len() > 0 && lists {
                    ListKey::Each
                } else {
                    ListKey::Whole
                },
            )
        },
{
    lemma_under_node(node, input, keys, lists, aggs);
    lemma_group_says(node, p);
    if let means::Plan::Group { names, keys: read, aggs: made, on_empty, .. } = p {
        let pairs = names.zip_with(read.terms);
        assert(pairs.len() == names.len());
        let all = each_pair(keys)->List_0;
        assert(each_pair(keys) is List && all.len() == keys.len());
        assert(names.len() == keys.len());
        assert forall|k: int| 0 <= k < keys.len() implies #[trigger] names[k] == keys[k].0@ by {
            assert(all[k] == Written::List(seq![Written::Str(keys[k].0@), keys[k].1.formal()]));
            assert(pairs[k] == (names[k], read.terms[k]));
        }
        assert forall|k: int| 0 <= k < keys.len() implies says_term(
            keys[k].1.formal(),
            #[trigger] read.terms[k],
        ) by {
            assert(all[k] == Written::List(seq![Written::Str(keys[k].0@), keys[k].1.formal()]));
            assert(pairs[k] == (names[k], read.terms[k]));
        }
        assert forall|i: int| 0 <= i < aggs.len() implies crate::made::nodes::says_aggregate(
            aggs[i].formal(),
            #[trigger] made[i],
        ) by {
            assert(each(aggs)->List_0[i] == aggs[i].formal());
        }
        if keys.len() == 0 {
            lemma_set::<OnEmpty>(OnEmpty::Row, on_empty->0);
        } else {
            lemma_set::<MissingKey>(MissingKey::Same, read.missing->0);
            if lists {
                lemma_set::<ListKey>(ListKey::Each, read.list);
            }
        }
        assert(p->max_groups is None);
        assert(keys.len() == 0 ==> on_empty == Some(means::Choice::Set(OnEmpty::Row)));
        assert(keys.len() == 0 ==> read.missing is None);
        assert(keys.len() > 0 ==> read.missing == Some(means::Choice::Set(MissingKey::Same)));
        assert(made.len() == aggs.len());
    }
}

/// What the lowering has of the keys of a `STATS` before it makes the node.
pub(super) open spec fn keys_made(
    before: Lower<'_>,
    of: Stats,
    keys: Seq<(String, Term)>,
    lists: bool,
) -> bool {
    &&& before.aggs is None
    &&& keys.len() == of.by@.len()
    &&& forall|k: int|
        0 <= k < keys.len() ==> key_made(before, #[trigger] keys[k], lists, of.by@[k])
}

/// What the lowering has of a `STATS` before it makes the node: `l` is the lowering beside
/// the aggregates.
pub(super) open spec fn parts_made(
    before: Lower<'_>,
    l: Lower<'_>,
    of: Stats,
    keys: Seq<(String, Term)>,
    lists: bool,
    aggs: Seq<Aggregate>,
) -> bool {
    &&& keys_made(before, of, keys, lists)
    &&& l.aggs matches Some(a) && a.env == before.env && a.is_grouped == (of.by@.len() > 0)
    &&& l.text@ == before.text@
    &&& aggs.len() == of.gives@.len()
    &&& plain_gives(of.gives@)
    &&& forall|i: int|
        0 <= i < aggs.len() ==> forall|t: Told|
            t.text == before.text@ ==> (#[trigger] title(t, of.gives@[i]) matches Some(name)
                && field_made(l, (#[trigger] aggs[i]).formal(), doubled(name), of.gives@[i]))
}

/// A key of the node is worth that of the query.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_key_reads(
    before: Lower<'_>,
    one: (String, Term),
    lists: bool,
    f: Field,
    h: How,
    w: World,
    x: means::Term,
    at: Scope,
    rows: Table,
)
    requires
        is_read(h, w),
        before.aggs is None,
        h.t.text == before.text@,
        key_made(before, one, lists, f),
        key_ready(h.t, cols_of(before.env), f),
        says_term(one.1.formal(), x),
        singles(h.t, cols_of(before.env), rows),
        forall|k: int|
            0 <= k < rows.len() ==> super::fits::covered(
                super::stages::asked(h.t, cols_of(before.env), (#[trigger] rows[k]).row),
                false,
                f.value,
            ) && super::fits::steady(
                super::stages::asked(h.t, cols_of(before.env), rows[k].row),
                plain(),
                f.value,
            ),
    ensures
        forall|here: Scope|
            #![trigger crate::told::rows::within(here, at)]
            crate::told::rows::within(here, at) && super::stats_proof::among(rows)(here.row)
                ==> crate::told::gives(
                w,
                x,
                here,
                super::stages::on(h.t, cols_of(before.env), here.row, f.value),
            ),
        !lists ==> forall|k: int|
            0 <= k < rows.len() ==> !(super::stages::on(
                h.t,
                cols_of(before.env),
                (#[trigger] rows[k]).row,
                f.value,
            ) is List),
{
    hide(super::fits::covered);
    hide(super::fits::steady);
    hide(meaning::value);
    let v = choose|v: Val| #[trigger] key_worth(before, v, one.1, lists, f);
    lemma_reads_value(before, v, f.value, h, w, x, at, rows);
    if !lists {
        assert forall|k: int| 0 <= k < rows.len() implies !(super::stages::on(
            h.t,
            cols_of(before.env),
            (#[trigger] rows[k]).row,
            f.value,
        ) is List) by {
            super::stats_made::lemma_one_here(before, v, f.value, h, w, at.on(0, rows[k].row));
        }
    }
}

/// What the rows are asked for, for one key.
pub(super) proof fn lemma_rows_key(t: Told, cols: meaning::Columns, of: Stats, rows: Table, k: int)
    requires
        rows_ok(t, cols, of, rows),
        0 <= k < of.by@.len(),
    ensures
        forall|n: int|
            0 <= n < rows.len() ==> super::fits::covered(
                super::stages::asked(t, cols, (#[trigger] rows[n]).row),
                false,
                of.by@[k].value,
            ) && super::fits::steady(
                super::stages::asked(t, cols, rows[n].row),
                plain(),
                of.by@[k].value,
            ),
{
    hide(super::fits::covered);
    hide(super::fits::steady);
    assert forall|n: int| 0 <= n < rows.len() implies super::fits::covered(
        super::stages::asked(t, cols, (#[trigger] rows[n]).row),
        false,
        of.by@[k].value,
    ) && super::fits::steady(
        super::stages::asked(t, cols, rows[n].row),
        plain(),
        of.by@[k].value,
    ) by {
        assert(stats_row_ok(t, cols, of, rows, rows[n].row));
    }
}

/// The node has the keys of the `STATS`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(super) proof fn lemma_is_keys(
    before: Lower<'_>,
    of: Stats,
    keys: Seq<(String, Term)>,
    lists: bool,
    aggs: Seq<Aggregate>,
    node: Written,
    input: Written,
    h: How,
    w: World,
    p: means::Plan,
    at: Scope,
    rows: Table,
)
    requires
        keys_made(before, of, keys, lists),
        stats_node(node, input, keys, lists, aggs),
        says_plan(node, p),
        is_read(h, w),
        h.t.text == before.text@,
        stats_ready(h.t, cols_of(before.env), of),
        singles(h.t, cols_of(before.env), rows),
        rows_ok(h.t, cols_of(before.env), of, rows),
    ensures
        has_keys(h.t, cols_of(before.env), of, rows, w, p, at),
        p matches means::Plan::Group { input: q, .. } && says_plan(input, *q),
{
    hide(is_read);
    hide(stats_row_ok);
    hide(gives_expr);
    hide(type_of);
    let (t, cols) = (h.t, cols_of(before.env));
    lemma_node_reads(node, input, keys, lists, aggs, p);
    let (names, read) = (p->Group_names, p->Group_keys);
    assert forall|k: int| 0 <= k < names.len() implies #[trigger] names[k] == doubled(
        title(t, of.by@[k])->Some_0,
    ) by {
        assert(key_made(before, keys[k], lists, of.by@[k]));
    }
    assert forall|here: Scope, k: int|
        crate::told::rows::within(here, at) && super::stats_proof::among(rows)(here.row) && 0 <= k
            < read.terms.len() implies #[trigger] crate::told::gives(
        w,
        read.terms[k],
        here,
        super::stages::on(t, cols, here.row, of.by@[k].value),
    ) by {
        assert(key_made(before, keys[k], lists, of.by@[k]));
        assert(key_ready(t, cols, of.by@[k]));
        lemma_rows_key(t, cols, of, rows, k);
        lemma_key_reads(before, keys[k], lists, of.by@[k], h, w, read.terms[k], at, rows);
    }
    if !lists {
        assert forall|i: int, k: int|
            #![trigger rows[i], of.by@[k]]
            0 <= i < rows.len() && 0 <= k < of.by@.len() implies !(super::stages::on(
            t,
            cols,
            rows[i].row,
            of.by@[k].value,
        ) is List) by {
            assert(key_made(before, keys[k], lists, of.by@[k]));
            assert(key_ready(t, cols, of.by@[k]));
            lemma_rows_key(t, cols, of, rows, k);
            assert(says_term(keys[k].1.formal(), read.terms[k]));
            lemma_key_reads(before, keys[k], lists, of.by@[k], h, w, read.terms[k], at, rows);
        }
    }
}

/// The node is one of the `STATS`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_is_node(
    before: Lower<'_>,
    l: Lower<'_>,
    of: Stats,
    keys: Seq<(String, Term)>,
    lists: bool,
    aggs: Seq<Aggregate>,
    node: Written,
    input: Written,
    h: How,
    w: World,
    p: means::Plan,
    at: Scope,
    rows: Table,
)
    requires
        parts_made(before, l, of, keys, lists, aggs),
        stats_node(node, input, keys, lists, aggs),
        says_plan(node, p),
        is_read(h, w),
        h.t.text == before.text@,
        stats_ready(h.t, cols_of(before.env), of),
        singles(h.t, cols_of(before.env), rows),
        rows_ok(h.t, cols_of(before.env), of, rows),
    ensures
        is_stats_node(h.t, cols_of(before.env), of, rows, w, p, at),
        p matches means::Plan::Group { input: q, .. } && says_plan(input, *q),
{
    hide(is_read);
    hide(stats_row_ok);
    hide(gives_expr);
    hide(type_of);
    let (t, cols) = (h.t, cols_of(before.env));
    lemma_node_reads(node, input, keys, lists, aggs, p);
    lemma_is_keys(before, of, keys, lists, aggs, node, input, h, w, p, at, rows);
    let made = p->Group_aggs;
    assert forall|i: int| 0 <= i < made.len() implies {
        &&& (#[trigger] made[i]).name == doubled(title(t, of.gives@[i])->Some_0)
        &&& super::stats_proof::agg_is(call_in(of.gives@[i].value), made[i])
        &&& super::stats_made::reads_as_of(w, made[i], at, t, cols, of.gives@[i], rows)
    } by {
        let f = of.gives@[i];
        assert(title(t, f) is Some);
        assert(aggs[i].formal() == aggs[i].formal());
        let name = doubled(title(t, f)->Some_0);
        assert(field_made(l, aggs[i].formal(), name, f));
        let only = choose|only: Option<Predicate>|
            only_made(l, only, f) && #[trigger] written_call(
                l,
                aggs[i].formal(),
                name,
                only,
                call_in(f.value),
                plain(),
            );
        lemma_ready_of(t, cols, of, l, i);
        lemma_written_reads(l, aggs[i].formal(), name, only, call_in(f.value), plain());
        lemma_call_reads(l, aggs[i].formal(), name, only, of, i, made[i], h, w, at, rows);
    }
}

/// A field that is proved is one of these rows'.
pub(super) proof fn lemma_ready_of(t: Told, cols: meaning::Columns, of: Stats, l: Lower<'_>, i: int)
    requires
        stats_ready(t, cols, of),
        l.aggs matches Some(a) && cols_of(a.env) == cols && a.is_grouped == (of.by@.len() > 0),
        0 <= i < of.gives@.len(),
    ensures
        made_ready(l, of.gives@[i]),
        reads_one(call_in(of.gives@[i].value)) ==> kept_beside(
            cols,
            rows_cols(t, cols, of),
            call_in(of.gives@[i].value),
        ),
{
    assert(field_ready(t, cols, of, of.gives@[i]));
    let c = call_in(of.gives@[i].value);
    if counts_rows(c) && reads_one(c) {
        lemma_reads_apart(c);
        assert(false);
    }
}

/// What the plan of a `STATS` gives.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_stats_gives(
    before: Lower<'_>,
    l: Lower<'_>,
    of: Stats,
    keys: Seq<(String, Term)>,
    lists: bool,
    aggs: Seq<Aggregate>,
    node: Written,
    input: Written,
    h: How,
    series: bool,
    may: spec_fn(Flow) -> bool,
)
    requires
        parts_made(before, l, of, keys, lists, aggs),
        stats_node(node, input, keys, lists, aggs),
        h.t.text == before.text@,
        stats_ready(h.t, cols_of(before.env), of),
        gives(input, h, cols_of(before.env), series, with_ok(may, h.t, cols_of(before.env), of)),
    ensures
        gives(
            node,
            h,
            stats_cols(h.t, cols_of(before.env), of),
            false,
            then(may, stats_step(h.t, of)),
        ),
{
    hide(stats_ready);
    hide(stats_row_ok);
    hide(is_read);
    hide(is_stats_node);
    hide(super::stats_proof::has_keys);
    hide(estimates_ok);
    hide(keys_made);
    hide(stats_cols);
    hide(parts_made);
    hide(stats_node);
    hide(singles);
    reveal(gives);
    let (t, cols) = (h.t, cols_of(before.env));
    let after = stats_cols(t, cols, of);
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(node, p) && is_read(h, w) implies #[trigger] gives_so(
        p,
        h,
        w,
        at,
        after,
        false,
        then(may, stats_step(t, of)),
    ) by {
        lemma_node_reads_input(node, input, keys, lists, aggs, p);
        let q = *p->Group_input;
        assert(gives_so(q, h, w, at.part(0), cols, series, with_ok(may, t, cols, of)));
        let rows = table(w, q, at.part(0))->Ok_0;
        let first = Flow { cols, rows, series };
        assert(with_ok(may, t, cols, of)(first));
        assert(rows_ok(t, cols, of, rows));
        lemma_is_node(before, l, of, keys, lists, aggs, node, input, h, w, p, at, rows);
        assert(t.env == w.env) by {
            reveal(is_read);
        }
        assert(plain_gives(of.gives@)) by {
            reveal(parts_made);
        }
        lemma_stats_table(t, cols, of, rows, w, p, at, series);
        let out = table(w, p, at)->Ok_0;
        let last = Flow { cols: after, rows: out, series: false };
        assert(may(first) && stats_step(t, of)(first, last));
        assert(then(may, stats_step(t, of))(last));
    }
}

/// The input of the node.
proof fn lemma_node_reads_input(
    node: Written,
    input: Written,
    keys: Seq<(String, Term)>,
    lists: bool,
    aggs: Seq<Aggregate>,
    p: means::Plan,
)
    requires
        stats_node(node, input, keys, lists, aggs),
        says_plan(node, p),
    ensures
        p matches means::Plan::Group { input: q, .. } && says_plan(input, *q),
{
    lemma_node_reads(node, input, keys, lists, aggs, p);
}

/// What may come before, where the rows are those that the proof asks for.
pub(super) open spec fn with_ok(
    may: spec_fn(Flow) -> bool,
    t: Told,
    cols: meaning::Columns,
    of: Stats,
) -> spec_fn(Flow) -> bool {
    |f: Flow| may(f) && rows_ok(t, cols, of, f.rows)
}

/// A plan that gives such tables, of which the rows are asked for.
proof fn lemma_gives_ok(
    j: Written,
    h: How,
    cols: meaning::Columns,
    series: bool,
    may: spec_fn(Flow) -> bool,
    of: Stats,
)
    requires
        gives(j, h, cols, series, may),
        covers_stats(j, h, cols, of),
    ensures
        gives(j, h, cols, series, with_ok(may, h.t, cols, of)),
{
    hide(rows_ok);
    hide(is_read);
    hide(singles);
    reveal(gives);
    reveal(covers_stats);
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(j, p) && is_read(h, w) implies #[trigger] gives_so(
        p,
        h,
        w,
        at,
        cols,
        series,
        with_ok(may, h.t, cols, of),
    ) by {
        assert(gives_so(p, h, w, at, cols, series, may));
        assert(table(w, p, at) is Ok);
    }
}

/// The parts that the lowering makes are those of the `STATS`.
#[verifier::spinoff_prover]
proof fn lemma_parts(
    start: Lower<'_>,
    beside: Lower<'_>,
    of: Stats,
    keys: Seq<(String, Term)>,
    lists: bool,
    made: Seq<Aggregate>,
    named: Seq<Aggregate>,
    outputs: Seq<(String, Val)>,
    t: Told,
)
    requires
        start.aggs is None,
        t.text == start.text@,
        stats_ready(t, cols_of(start.env), of),
        beside.aggs matches Some(a) && a.env == start.env && a.is_grouped == (of.by@.len() > 0),
        beside.text@ == start.text@,
        keys.len() == of.by@.len(),
        forall|k: int|
            0 <= k < of.by@.len() ==> key_made(start, #[trigger] keys[k], lists, of.by@[k]),
        made.len() == of.gives@.len(),
        named.len() == made.len(),
        outputs.len() == made.len(),
        forall|t: Told, i: int|
            t.text == start.text@ && 0 <= i < of.gives@.len() ==> #[trigger] title(t, of.gives@[i])
                == Some(outputs[i].0@),
        all_ready(beside, of.gives@) ==> made_so(beside, made, of.gives@, of.gives@.len() as int),
        all_ready(beside, of.gives@) ==> plain_gives(of.gives@),
        forall|i: int|
            0 <= i < made.len() ==> put_in(
                made[i].formal(),
                "name"@,
                Written::Str(doubled(outputs[i].0@)),
                (#[trigger] named[i]).formal(),
            ),
    ensures
        parts_made(start, beside, of, keys, lists, named),
{
    hide(key_made);
    hide(written_call);
    assert forall|i: int| 0 <= i < of.gives@.len() implies made_ready(
        beside,
        #[trigger] of.gives@[i],
    ) by {
        lemma_ready_of(t, cols_of(start.env), of, beside, i);
    }
    assert(all_ready(beside, of.gives@));
    reveal(made_so);
    assert forall|i: int| 0 <= i < named.len() implies forall|t: Told|
        t.text == start.text@ ==> (#[trigger] title(t, of.gives@[i]) matches Some(name)
            && field_made(beside, (#[trigger] named[i]).formal(), doubled(name), of.gives@[i])) by {
        let f = of.gives@[i];
        let own = doubled(outputs[i].0@);
        assert(field_made(beside, named[i].formal(), own, f)) by {
            assert(put_in(made[i].formal(), "name"@, Written::Str(own), named[i].formal()));
            let name = choose|name: Text| #[trigger] field_made(beside, made[i].formal(), name, f);
            let only = choose|only: Option<Predicate>|
                only_made(beside, only, f) && #[trigger] written_call(
                    beside,
                    made[i].formal(),
                    name,
                    only,
                    call_in(f.value),
                    plain(),
                );
            lemma_written_renamed(
                beside,
                made[i].formal(),
                name,
                only,
                call_in(f.value),
                plain(),
                own,
                named[i].formal(),
            );
        }
    }
}

/// The columns that the lowering keeps are those after the `STATS`.
proof fn lemma_after(start: Lower<'_>, beside: Lower<'_>, of: Stats, keys: Env, after: Env, t: Told)
    requires
        t.text == start.text@,
        stats_ready(t, cols_of(start.env), of),
        beside.aggs matches Some(a) && a.env == start.env && a.is_grouped == (of.by@.len() > 0),
        keys_proved(cols_of(start.env), of.by@) ==> cols_of(keys) == key_columns(
            t,
            cols_of(start.env),
            of.by@,
            true,
            closed(Map::empty()),
        ),
        all_ready(beside, of.gives@) ==> forall|kc: meaning::Columns|
            types_kept(cols_of(start.env), kc, of.gives@) ==> cols_of(after)
                == #[trigger] given_columns(t, kc, of.gives@, true, cols_of(keys)),
    ensures
        cols_of(after) == stats_cols(t, cols_of(start.env), of),
{
    let cols = cols_of(start.env);
    assert(keys_proved(cols, of.by@)) by {
        assert forall|k: int| 0 <= k < of.by@.len() implies proved((#[trigger] of.by@[k]).value)
            && typed(cols, of.by@[k].value) && !written_only(of.by@[k].value) by {
            assert(key_ready(t, cols, of.by@[k]));
        }
    }
    let kc = rows_cols(t, cols, of);
    assert forall|i: int| 0 <= i < of.gives@.len() implies made_ready(
        beside,
        #[trigger] of.gives@[i],
    ) && (reads_one(call_in(of.gives@[i].value)) ==> kept_beside(
        cols,
        kc,
        call_in(of.gives@[i].value),
    )) by {
        lemma_ready_of(t, cols, of, beside, i);
    }
    assert(types_kept(cols, kc, of.gives@));
}

/// From the parts of a `STATS` to what its plan gives.
proof fn lemma_whole(
    start: Lower<'_>,
    beside: Lower<'_>,
    of: Stats,
    keys: Seq<(String, Term)>,
    lists: bool,
    aggs: Seq<Aggregate>,
    input: Written,
    eased: Written,
    node: Written,
    placed: Written,
    mid: Seq<(Text, Written)>,
    last: Seq<(Text, Written)>,
    h: How,
    series: bool,
    may: spec_fn(Flow) -> bool,
)
    requires
        parts_made(start, beside, of, keys, lists, aggs),
        h.t.text == start.text@,
        h.named == start.s.named(),
        start.s.named().is_prefix_of(mid),
        eased == input && last == mid || exists|name: Text|
            last == mid.push((name, input)) && #[trigger] refers(eased, name),
        stats_node(node, eased, keys, lists, aggs),
        dressed(placed, node),
        gives(input, h, cols_of(start.env), series, may),
        stats_ready(h.t, cols_of(start.env), of),
        covers_stats(input, h, cols_of(start.env), of),
    ensures
        gives(
            placed,
            How { t: h.t, named: last },
            stats_cols(h.t, cols_of(start.env), of),
            false,
            then(may, stats_step(h.t, of)),
        ),
{
    hide(parts_made);
    hide(stats_node);
    hide(stats_ready);
    hide(stats_cols);
    let cols = cols_of(start.env);
    let ok = with_ok(may, h.t, cols, of);
    lemma_gives_ok(input, h, cols, series, may, of);
    let h1 = How { t: h.t, named: mid };
    let h2 = How { t: h.t, named: last };
    lemma_gives_more(input, h, h1, cols, series, ok);
    if !(eased == input && last == mid) {
        let name = choose|name: Text|
            last == mid.push((name, input)) && #[trigger] refers(eased, name);
        lemma_gives_named(input, eased, name, h1, cols, series, ok);
    }
    lemma_stats_gives(start, beside, of, keys, lists, aggs, node, eased, h2, series, may);
    lemma_gives_dressed(
        placed,
        node,
        h2,
        stats_cols(h.t, cols, of),
        false,
        then(may, stats_step(h.t, of)),
    );
}

} // verus!

/// The keys of a `STATS`.
#[verus_verify]
struct Keyed {
    /// Each under its name in the module.
    keys: Vec<(String, Term)>,
    /// Whether one may be a list.
    lists: bool,
    /// Their columns, after the `STATS`.
    env: Env,
}

/// The aggregates of a `STATS`.
#[verus_verify]
struct Given {
    /// What reads each, under the name that the query gives it.
    outputs: Vec<(String, Val)>,
    /// Whether each is one aggregate and nothing more.
    direct: bool,
    /// The columns after the `STATS`.
    env: Env,
}

/// No columns.
#[verus_verify]
#[verus_spec(r =>
    ensures
        cols_of(r) == closed(Map::empty()),
        !r.series,
)]
fn no_columns() -> Env {
    let r = Env {
        columns: Columns(Vec::new()),
        open: false,
        ecs: false,
        clock: false,
        series: false,
    };
    proof! { assert(known_of(r.columns.0@) =~= Map::empty()); }
    r
}

/// Whether a name is one of these.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == exists|k: int| 0 <= k < names@.len() && (#[trigger] names@[k])@ == name@,
)]
pub(super) fn has(names: &[String], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] names@[k])@ != name@,
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        if names[i].as_str() == name {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a field of `STATS` names a column, or has a part that may read one that it does
/// not name.
// unproved(no-promise): what it finds is `scan_finds`; the theorem takes the fields in which
// it finds nothing, and the others are lowered with the key as a column first.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == scan_finds(*of, name@),
)]
fn finds(of: &Field, name: &str) -> bool {
    names_it(&of.value, name) || of.only.as_ref().is_some_and(|only| names_it(only, name))
}

/// The same of an expression.
#[cfg_attr(verus_keep_ghost, verifier::external)]
fn names_it(of: &Expr, name: &str) -> bool {
    let any = |of: &[Expr]| of.iter().any(|one| names_it(one, name));
    match &of.says {
        Says::Null
        | Says::Bool(_)
        | Says::Number(_)
        | Says::Text(_)
        | Says::Interval(..)
        | Says::List(_)
        | Says::Star => false,
        Says::Name(Some(own)) => own == name,
        Says::Minus(of) | Says::Cast(of, _) | Says::Not(of) | Says::IsNull(of, _) => {
            names_it(of, name)
        }
        Says::Chain(first, rest) => {
            names_it(first, name) || rest.iter().any(|(_, one)| names_it(one, name))
        }
        Says::Compare(_, left, right) => names_it(left, name) || names_it(right, name),
        Says::All(parts) | Says::Any(parts) => any(parts),
        Says::In(left, _, of) => names_it(left, name) || any(of),
        // They read the event's own columns.
        Says::Call(call) => {
            matches!(call.name.as_str(), "kql" | "qstr" | "tbucket") || any(&call.args)
        }
        _ => true,
    }
}

/// Whether an expression is an aggregate of the rows or of one expression, by itself.
#[verus_verify]
#[verus_spec(r =>
    ensures
        agg_proved(*of) ==> r,
        r ==> is_aggregate_call(*of),
)]
fn is_one_aggregate(of: &Expr) -> bool {
    match &of.says {
        Says::Call(call) => {
            matches!(call.kind, Kind::Aggregate)
                && (call.args.len() <= 1
                    || call.args.len() == 2
                        && (call.name.as_str() == "count_distinct"
                            || call.name.as_str() == "percentile"
                            || call.name.as_str() == "weighted_avg"
                            || call.name.as_str() == "first"
                            || call.name.as_str() == "last")
                    || (call.args.len() == 2 || call.args.len() == 3)
                        && call.name.as_str() == "top")
        }
        _ => false,
    }
}

/// The keys of a node, where a row with a list may be in a group for each of its values.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r is None <==> keys@.len() == 0,
        r.of() == keys@,
        r.options() == if keys@.len() == 0 {
            Seq::empty()
        } else if lists {
            seq![("missing_key"@, MissingKey::Same.formal()), ("list_key"@, ListKey::Each.formal())]
        } else {
            seq![("missing_key"@, MissingKey::Same.formal())]
        },
)]
pub(super) fn keyed(keys: Vec<(String, Term)>, lists: bool) -> Keys<(String, Term)> {
    if keys.is_empty() {
        proof! { assert(keys@ =~= Seq::empty()); }
        Keys::None
    } else if lists {
        Keys::By(
            keys,
            Choice::of(MissingKey::Same),
            Some(Choice::of(ListKey::Each)),
        )
    } else {
        Keys::By(keys, Choice::of(MissingKey::Same), None)
    }
}

#[verus_verify]
impl Lower<'_> {
    /// Whether a `STATS` is one node over the rows as they are: each field has a name of its
    /// own, each of its values is one aggregate, and none of them names a key that is
    /// computed.
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    #[verus_spec(r =>
        ensures
            forall|t: Told| t.text == self.text@ && #[trigger] stats_ready(t, cols_of(self.env), *of)
                && quiet_keys(t, cols_of(self.env), *of) ==> r,
            r ==> forall|k: int| 0 <= k < of.by@.len() ==> !((#[trigger] of.by@[k]).name is Parameter),
            r ==> forall|i: int| 0 <= i < of.gives@.len() ==> !((#[trigger] of.gives@[i]).name is Parameter)
                && is_aggregate_call(of.gives@[i].value),
    )]
    pub(super) fn is_one_node(&self, of: &Stats) -> bool {
        let mut names: Vec<String> = Vec::new();
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= of.by@.len(),
                names@.len() == k,
                forall|n: int| 0 <= n < k ==> !((#[trigger] of.by@[n]).name is Parameter),
                forall|t: Told, n: int| t.text == self.text@ && 0 <= n < k
                    ==> #[trigger] title(t, of.by@[n]) == Some(names@[n]@),
            decreases of.by@.len() - k,
        ))]
        while k < of.by.len() {
            let field = &of.by[k];
            let Some(asked) = self.asked(field) else {
                proof! {
                    assert forall|t: Told| #[trigger] stats_ready(t, cols_of(self.env), *of) implies false by {
                        assert(title(t, of.by@[k as int]) is Some);
                    }
                }
                return false;
            };
            if has(&names, &asked.name) {
                proof! {
                    let n = choose|n: int| 0 <= n < names@.len() && (#[trigger] names@[n])@ == asked.name@;
                    assert forall|t: Told| t.text == self.text@
                        && #[trigger] stats_ready(t, cols_of(self.env), *of) implies false by {
                        assert(title(t, of.by@[n]) == title(t, of.by@[k as int]));
                    }
                }
                return false;
            }
            if matches!(&asked.value.says, Says::Call(call) if matches!(call.kind, Kind::Aggregate))
            {
                proof! {
                    assert forall|t: Told| #[trigger] stats_ready(t, cols_of(self.env), *of) implies false by {
                        assert(key_ready(t, cols_of(self.env), of.by@[k as int]));
                    }
                }
                return false;
            }
            let own = match &asked.value.says {
                Says::Name(Some(name)) => {
                    *name == asked.name && self.env.column(name).stored == stored(name)
                }
                _ => false,
            };
            if !own {
                let mut i = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        i <= of.gives@.len(),
                        k < of.by@.len(),
                        forall|t: Told| t.text == self.text@ ==> #[trigger] title(t, of.by@[k as int])
                            == Some(asked.name@),
                        forall|t: Told| t.text == self.text@
                            ==> !#[trigger] own_column(t, cols_of(self.env), of.by@[k as int]),
                    decreases of.gives@.len() - i,
                ))]
                while i < of.gives.len() {
                    if finds(&of.gives[i], &asked.name) {
                        proof! {
                            assert forall|t: Told| t.text == self.text@
                                && #[trigger] stats_ready(t, cols_of(self.env), *of)
                                && quiet_keys(t, cols_of(self.env), *of) implies false by {
                                assert(title(t, of.by@[k as int]) == Some(asked.name@));
                                assert(!own_column(t, cols_of(self.env), of.by@[k as int]));
                                assert(scan_finds(of.gives@[i as int], asked.name@));
                            }
                        }
                        return false;
                    }
                    i += 1;
                }
            }
            names.push(asked.name);
            k += 1;
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of.gives@.len(),
                names@.len() == of.by@.len() + i,
                forall|n: int| 0 <= n < of.by@.len() ==> !((#[trigger] of.by@[n]).name is Parameter),
                forall|n: int| 0 <= n < i ==> !((#[trigger] of.gives@[n]).name is Parameter)
                    && is_aggregate_call(of.gives@[n].value),
                forall|t: Told, n: int| t.text == self.text@ && 0 <= n < of.by@.len()
                    ==> #[trigger] title(t, of.by@[n]) == Some(names@[n]@),
                forall|t: Told, n: int| t.text == self.text@ && 0 <= n < i
                    ==> #[trigger] title(t, of.gives@[n]) == Some(names@[of.by@.len() + n]@),
            decreases of.gives@.len() - i,
        ))]
        while i < of.gives.len() {
            let field = &of.gives[i];
            let Some(asked) = self.asked(field) else {
                proof! {
                    assert forall|t: Told| #[trigger] stats_ready(t, cols_of(self.env), *of) implies false by {
                        assert(title(t, of.gives@[i as int]) is Some);
                    }
                }
                return false;
            };
            if has(&names, &asked.name) {
                proof! {
                    let n = choose|n: int| 0 <= n < names@.len() && (#[trigger] names@[n])@ == asked.name@;
                    let first = of.by@.len();
                    assert forall|t: Told| t.text == self.text@
                        && #[trigger] stats_ready(t, cols_of(self.env), *of) implies false by {
                        if n < first {
                            assert(title(t, of.by@[n]) == title(t, of.gives@[i as int]));
                        } else {
                            assert(title(t, of.gives@[n - first]) == title(t, of.gives@[i as int]));
                        }
                    }
                }
                return false;
            }
            if !is_one_aggregate(asked.value) {
                proof! {
                    assert forall|t: Told| #[trigger] stats_ready(t, cols_of(self.env), *of) implies false by {
                        assert(field_ready(t, cols_of(self.env), *of, of.gives@[i as int]));
                    }
                }
                return false;
            }
            names.push(asked.name);
            i += 1;
        }
        true
    }

    /// The keys of a `STATS`, each read on the rows.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        requires
            !env.series,
            forall|k: int| 0 <= k < by@.len() ==> !((#[trigger] by@[k]).name is Parameter),
        ensures
            keeps(*old(self), *final(self)),
            r.keys@.len() == by@.len(),
            old(self).aggs is None ==> forall|k: int|
                0 <= k < by@.len() ==> key_made(*old(self), #[trigger] r.keys@[k], r.lists, by@[k]),
            old(self).aggs is None && known_single(cols_of(old(self).env), by@) ==> !r.lists,
            !r.env.series,
            old(self).aggs is None && keys_proved(cols_of(old(self).env), by@) ==> forall|t: Told|
                t.text == old(self).text@ ==> cols_of(r.env) == #[trigger] key_columns(
                    t, cols_of(old(self).env), by@, true, cols_of(env),
                ),
    )]
    fn keys_of(&mut self, by: &[Field], env: Env) -> Keyed {
        proof_decl! {
            let ghost start = *self;
            let ghost cols = cols_of(start.env);
            let ghost first = env;
        }
        let mut keys: Vec<(String, Term)> = Vec::new();
        let mut lists = false;
        let mut env = env;
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= by@.len(),
                start == *old(self),
                cols == cols_of(start.env),
                forall|n: int| 0 <= n < by@.len() ==> !((#[trigger] by@[n]).name is Parameter),
                keeps(start, *self),
                keys@.len() == k,
                !env.series,
                start.aggs is None ==> forall|n: int|
                    0 <= n < k ==> key_made(start, #[trigger] keys@[n], lists, by@[n]),
                start.aggs is None && known_single(cols, by@) ==> !lists,
                start.aggs is None && keys_proved(cols, by@) ==> forall|t: Told| t.text == start.text@
                    ==> cols_of(env) == #[trigger] key_columns(
                        t, cols, by@.take(k as int), true, cols_of(first),
                    ),
            ensures
                k == by@.len(),
            decreases by@.len() - k,
        ))]
        while k < by.len() {
            proof_decl! {
                let ghost before = *self;
                let ghost held = keys@;
                let ghost listed = lists;
                let ghost env_of = env;
            }
            let field = &by[k];
            let Some(asked) = self.asked(field) else {
                proof! { assert(false); }
                break;
            };
            let value = self.value(
                asked.value,
                Stands {
                    choosing: false,
                    several: false,
                    under_not: false,
                },
            );
            proof_decl! { let ghost read = value; }
            let column = Column::made(&asked.name, value.ty, true);
            proof_decl! { let ghost made = column; }
            lists = lists || !value.one;
            keys.push((stored(&asked.name), value.term));
            proof_decl! { let ghost label = asked.name@; }
            env.columns.insert(asked.name, column);
            proof! {
                let f = by@[k as int];
                if start.aggs is None {
                    if proved(f.value) {
                        lemma_same_state(start, before, read, f.value, plain());
                    }
                    assert(key_worth(start, read, keys@[k as int].1, lists, f));
                    assert(key_made(start, keys@[k as int], lists, f));
                    assert forall|n: int| 0 <= n < k + 1 implies key_made(start, #[trigger] keys@[n], lists, by@[n]) by {
                        if n < k {
                            assert(keys@[n] == held[n]);
                            assert(key_made(start, held[n], listed, by@[n]));
                            let v = choose|v: Val| #[trigger] key_worth(start, v, held[n].1, listed, by@[n]);
                            assert(key_worth(start, v, keys@[n].1, lists, by@[n]));
                        }
                    }
                }
                assert forall|t: Told| start.aggs is None && keys_proved(cols, by@) && t.text == start.text@
                    implies cols_of(env) == #[trigger] key_columns(
                    t, cols, by@.take(k + 1), true, cols_of(first),
                ) by {
                    let less = by@.take(k as int);
                    assert(by@.take(k + 1).drop_last() =~= less);
                    assert(by@.take(k + 1).last() == f);
                    assert(cols_of(env_of) == key_columns(t, cols, less, true, cols_of(first)));
                    assert(title(t, f) == Some(label));
                    assert(read.ty == type_of(cols, f.value));
                    assert(cols_of(env).known =~= key_columns(t, cols, by@.take(k + 1), true, cols_of(first)).known);
                }
            }
            k += 1;
        }
        proof! { assert(by@.take(k as int) =~= by@); }
        Keyed { keys, lists, env }
    }

    /// Which rows the next aggregates of a `STATS` read.
    #[verus_spec(
        requires
            old(self).aggs is Some,
        ensures
            final(self).env == old(self).env,
            final(self).text == old(self).text,
            final(self).s == old(self).s,
            final(self).names == old(self).names,
            final(self).aggs matches Some(a) && a.env == old(self).aggs->Some_0.env && a.only == only
                && a.made@ == old(self).aggs->Some_0.made@
                && a.is_grouped == old(self).aggs->Some_0.is_grouped,
    )]
    fn read_only(&mut self, only: Option<Predicate>) {
        if let Some(aggs) = self.aggs.take() {
            let mut aggs = *aggs;
            aggs.only = only;
            self.aggs = Some(Box::new(aggs));
        }
    }

    /// How many aggregates there are so far.
    #[verus_spec(r =>
        requires
            self.aggs is Some,
        ensures
            r == self.aggs->Some_0.made@.len(),
    )]
    fn count_made(&self) -> usize {
        match &self.aggs {
            Some(aggs) => aggs.made.len(),
            None => 0,
        }
    }

    /// [`Lower::unfiltered`], of a field with a condition.
    #[expect(clippy::collapsible_if, reason = "the form the proof reads")]
    #[verus_spec(r =>
        ensures
            final(self).env == old(self).env,
            final(self).text@ == old(self).text@,
            extends(*old(self), *final(self)),
            final(self).aggs == old(self).aggs,
    )]
    fn unfiltered_of(&mut self, value: Val, field: &Field) -> Val {
        let mut value = value;
        let mut only = None;
        if let Some(aggs) = &self.aggs {
            if let Some(kept) = &aggs.only {
                only = Some(kept.again());
            }
        }
        proof! { lemma_extends_refl(*self); }
        if let (Some(only), Some(filter)) = (only, &field.only) {
            self.unfiltered(&mut value, only, field, &field.value, filter);
        }
        value
    }

    /// A field of `STATS` with a condition that no aggregate of it reads. What it gives is
    /// the value as it is, of a call that is a constant and stands by itself; of any other
    /// a type that nothing says, so that nothing after it is read by its type.
    #[verus_spec(
        ensures
            final(self).env == old(self).env,
            final(self).text == old(self).text,
            final(self).aggs == old(self).aggs,
            final(self).s.named() == old(self).s.named(),
            extends(*old(self), *final(self)),
            final(value).one == old(value).one,
            *final(value) == *old(value) || final(value).ty is Unknown,
            of.says is Call && const_of(old(value).term) is Some && of.at.start == of.outer.start
                && of.at.end == of.outer.end ==> *final(value) == *old(value),
            !(of.says is Call) || const_of(old(value).term) is None ==> final(value).ty is Unknown,
    )]
    pub(super) fn unfiltered(
        &mut self,
        value: &mut Val,
        only: Predicate,
        field: &Field,
        of: &Expr,
        filter: &Expr,
    ) {
        // A call that stands by itself.
        if matches!(of.says, Says::Call(_)) && is_bare(of) && value.literal() {
            // Measured: `MAX(5) WHERE n > 1000` is 5 where no row passes.
            self.s.leave_out(
                filter.outer,
                "an aggregate of a constant is worked out before the filter reads a row",
            );
            proof! { assert(extends(*old(self), *self)); }
            return;
        }
        // Elasticsearch has no such thing, and what it would give is not said.
        let args = vec![
            Argument::Of(value.term.again()),
            Argument::Of(Term::bool(only)),
        ];
        let of = Boxed::new("WHERE", Why::Unsupported, args);
        let place = self.s.place(field.at);
        value.term = Term::boxed(of).at(place, self.s.via());
        value.ty = Ty::Unknown;
        proof! { lemma_extends_refl(*self); }
    }

    /// An aggregate by the values' own order, or, where the field may be an
    /// address or a version, a box.
    #[verus_spec(r =>
        ensures
            rank is Own ==> r == plain && *final(self) == *old(self),
            keeps(*old(self), *final(self)),
    )]
    pub(super) fn or_by_rank(
        &mut self,
        plain: Term,
        rank: &Rank,
        function: &str,
        args: &[Expr],
        stands: Stands,
    ) -> Term {
        proof! { lemma_extends_refl(*self); }
        if matches!(rank, Rank::Own) {
            return plain;
        }
        let boxed = self.asked_whole(function, args, stands);
        ranked(rank, plain, boxed)
    }

    /// The box that stands for an aggregate the engine computes ([`Lower::collected`],
    /// pending #5242).
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
    )]
    fn asked_whole(&mut self, function: &str, args: &[Expr], stands: Stands) -> Term {
        self.collected(function, args, stands).term
    }

    /// The aggregates of a `STATS`, one for each field that is one.
    #[expect(
        clippy::too_many_lines,
        clippy::manual_map,
        reason = "much of it is the proof, and Verus takes no closure here"
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_verify(spinoff_prover, rlimit(60))]
    #[verus_spec(r =>
        requires
            old(self).aggs matches Some(a) && a.made@.len() == 0,
            forall|i: int| 0 <= i < gives@.len() ==> !((#[trigger] gives@[i]).name is Parameter)
                && is_aggregate_call(gives@[i].value),
            !env.series,
        ensures
            final(self).env == old(self).env,
            final(self).text@ == old(self).text@,
            extends(*old(self), *final(self)),
            final(self).aggs is Some,
            r.outputs@.len() == gives@.len(),
            !r.env.series,
            forall|t: Told, i: int| t.text == old(self).text@ && 0 <= i < gives@.len()
                ==> #[trigger] title(t, gives@[i]) == Some(r.outputs@[i].0@),
            r.direct ==> final(self).aggs->Some_0.made@.len() == gives@.len(),
            all_ready(*old(self), gives@) && r.direct ==> made_so(
                *old(self), final(self).aggs->Some_0.made@, gives@, gives@.len() as int,
            ),
            all_ready(*old(self), gives@) && r.direct ==> plain_gives(gives@),
            all_ready(*old(self), gives@) ==> final(self).aggs->Some_0.env == old(self).aggs->Some_0.env
                && made_wide(*old(self), final(self).aggs->Some_0.made@, terms_of(r.outputs@), gives@),
            all_ready(*old(self), gives@) ==> forall|t: Told, kc: meaning::Columns|
                t.text == old(self).text@ && types_kept(cols_of(old(self).aggs->Some_0.env), kc, gives@)
                    ==> cols_of(r.env) == #[trigger] given_columns(t, kc, gives@, true, cols_of(env)),
    )]
    fn aggregates_of(&mut self, gives: &[Field], env: Env) -> Given {
        proof_decl! {
            let ghost start = *self;
            let ghost first = env;
            let ghost cols = cols_of(start.aggs->Some_0.env);
        }
        proof! { reveal(made_so); }
        let mut env = env;
        let mut outputs: Vec<(String, Val)> = Vec::new();
        proof! {
            reveal(made_wide);
            let none: Seq<int> = Seq::empty();
            assert(wide_so(start, start.aggs->Some_0.made@, terms_of(outputs@), gives@, none, none));
        }
        let mut direct = true;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= gives@.len(),
                start == *old(self),
                start.aggs is Some,
                cols == cols_of(start.aggs->Some_0.env),
                forall|n: int| 0 <= n < gives@.len() ==> !((#[trigger] gives@[n]).name is Parameter)
                    && is_aggregate_call(gives@[n].value),
                self.env == start.env,
                self.text@ == start.text@,
                extends(start, *self),
                self.aggs is Some,
                all_ready(start, gives@) ==> self.aggs->Some_0.env == start.aggs->Some_0.env,
                all_ready(start, gives@) ==> self.aggs->Some_0.is_grouped == start.aggs->Some_0.is_grouped,
                outputs@.len() == i,
                !env.series,
                forall|t: Told, n: int| t.text == start.text@ && 0 <= n < i
                    ==> #[trigger] title(t, gives@[n]) == Some(outputs@[n].0@),
                direct ==> self.aggs->Some_0.made@.len() == i,
                all_ready(start, gives@) && direct ==> made_so(
                    start, self.aggs->Some_0.made@, gives@, i as int,
                ),
                all_ready(start, gives@) && direct ==> forall|n: int| 0 <= n < i
                    ==> !flags(call_in((#[trigger] gives@[n]).value)),
                all_ready(start, gives@) ==> made_wide(
                    start, self.aggs->Some_0.made@, terms_of(outputs@), gives@,
                ),
                all_ready(start, gives@) ==> forall|t: Told, kc: meaning::Columns|
                    t.text == start.text@ && types_kept(cols, kc, gives@)
                        ==> cols_of(env) == #[trigger] given_columns(t, kc, gives@.take(i as int), true, cols_of(first)),
            ensures
                i == gives@.len(),
            decreases gives@.len() - i,
        ))]
        while i < gives.len() {
            proof_decl! {
                let ghost l0 = *self;
                let ghost env_of = env;
                let ghost held_terms = terms_of(outputs@);
                let ghost was_direct = direct;
            }
            let field = &gives[i];
            let (Some(asked), Says::Call(call)) = (self.asked(field), &field.value.says) else {
                proof! { assert(false); }
                break;
            };
            let only = match asked.only {
                Some(only) => Some(self.condition_of_rows(
                    only,
                    Stands {
                        choosing: field.is_filter,
                        several: false,
                        under_not: false,
                    },
                )),
                None => None,
            };
            proof_decl! {
                let ghost l1 = *self;
                let ghost only_of = only;
            }
            let filtered = only.is_some();
            self.read_only(only);
            proof_decl! { let ghost l2 = *self; }
            let before = self.count_made();
            let value = self.aggregated(
                &call.name,
                &call.args,
                field.value.at,
                Stands {
                    choosing: false,
                    several: false,
                    under_not: false,
                },
            );
            proof_decl! {
                let ghost l3 = *self;
                let ghost read = value;
            }
            let after = self.count_made();
            let term = value.term.at(self.s.place(field.value.at), self.s.via());
            let mut value = Val {
                term,
                ty: value.ty,
                one: value.one,
            };
            if filtered && before == after {
                value = self.unfiltered_of(value, field);
            }
            direct = direct && before == i && after == i + 1 && value.column().is_some();
            let column = Column::made(&asked.name, value.ty, value.one);
            proof_decl! {
                let ghost made = column;
                let ghost label = asked.name@;
            }
            env.columns.insert(asked.name.clone(), column);
            outputs.push((asked.name, value));
            proof! {
                let f = gives@[i as int];
                assert(gives@.take(i + 1).drop_last() =~= gives@.take(i as int));
                assert(gives@.take(i + 1).last() == f);
                if all_ready(start, gives@) {
                    lemma_one_more(start, l0, l1, l2, l3, only_of, read, f, *call);
                    let a = self.aggs->Some_0.made@;
                    let held = l0.aggs->Some_0.made@;
                    assert(self.aggs == l3.aggs);
                    assert(a.len() > held.len());
                    let placed = outputs@[i as int].1.term.formal();
                    lemma_takes_dressed(start, a[held.len() as int].formal(), read.term.formal(), placed, f);
                    lemma_wide_more(start, held, a, held_terms, placed, gives@);
                    assert(terms_of(outputs@) =~= held_terms.push(placed));
                    if direct {
                        assert(was_direct && a.len() == held.len() + 1);
                        assert(a.drop_last() =~= a.take(held.len() as int));
                        let name = choose|name: Text| #[trigger] field_made(start, a.last().formal(), name, f)
                            && takes_name(placed, call_in(f.value), name, open_id(*start.aggs->Some_0, call_in(f.value)));
                        lemma_made_more(start, held, a, gives@, i as int, name);
                    }
                    assert forall|t: Told, kc: meaning::Columns|
                        t.text == start.text@ && types_kept(cols, kc, gives@)
                            implies cols_of(env) == #[trigger] given_columns(
                        t, kc, gives@.take(i + 1), true, cols_of(first),
                    ) by {
                        assert(cols_of(env_of) == given_columns(t, kc, gives@.take(i as int), true, cols_of(first)));
                        assert(title(t, f) == Some(label));
                        lemma_over_types(cols, kc, f);
                        assert(cols_of(env).known =~= given_columns(t, kc, gives@.take(i + 1), true, cols_of(first)).known);
                    }
                }
            }
            i += 1;
        }
        proof! { assert(gives@.take(i as int) =~= gives@); }
        Given {
            outputs,
            direct,
            env,
        }
    }

    /// The aggregates, each under the name that the query gives it.
    #[verus_spec(r =>
        requires
            aggs@.len() == outputs@.len(),
        ensures
            r@.len() == aggs@.len(),
            forall|i: int| 0 <= i < aggs@.len() ==> put_in(
                aggs@[i].formal(), "name"@, Written::Str(doubled(outputs@[i].0@)), (#[trigger] r@[i]).formal(),
            ),
    )]
    fn renamed(aggs: &[Aggregate], outputs: &[(String, Val)]) -> Vec<Aggregate> {
        let mut of: Vec<Aggregate> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= aggs@.len(),
                aggs@.len() == outputs@.len(),
                of@.len() == i,
                forall|n: int| 0 <= n < i ==> put_in(
                    aggs@[n].formal(), "name"@, Written::Str(doubled(outputs@[n].0@)), (#[trigger] of@[n]).formal(),
                ),
            decreases aggs@.len() - i,
        ))]
        while i < aggs.len() {
            let name = stored(&outputs[i].0);
            of.push(aggs[i].again().with("name", name.as_str()));
            i += 1;
        }
        of
    }

    /// A `STATS` of aggregates alone.
    ///
    /// For every table that its input may give, it gives the groups of its rows and the
    /// aggregates of each: [`stages::stats_command`](super::stages::stats_command).
    #[expect(
        clippy::question_mark,
        clippy::too_many_lines,
        reason = "the form the proof reads, and much of it is the proof"
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_verify(spinoff_prover)]
    #[verus_spec(r =>
        ensures
            final(self).text@ == old(self).text@,
            extends(*old(self), *final(self)),
            old(self).aggs is None ==> final(self).aggs is None,
            old(self).aggs is None && !old(self).env.series ==> forall|t: Told|
                t.text == old(self).text@ && #[trigger] stats_ready(t, cols_of(old(self).env), *stats)
                    && quiet_keys(t, cols_of(old(self).env), *stats)
                    ==> cols_of(final(self).env) == stats_cols(t, cols_of(old(self).env), *stats),
            forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                #![trigger gives(plan.formal(), h, cols_of(old(self).env), series, may)]
                old(self).aggs is None && !old(self).env.series
                    && h.t.text == old(self).text@ && h.named == old(self).s.named()
                    && gives(plan.formal(), h, cols_of(old(self).env), series, may)
                    && stats_ready(h.t, cols_of(old(self).env), *stats)
                    && quiet_keys(h.t, cols_of(old(self).env), *stats)
                    && covers_stats(plan.formal(), h, cols_of(old(self).env), *stats)
                    ==> !final(self).env.series && r is Some && gives(
                        r->Some_0.formal(),
                        How { t: h.t, named: final(self).s.named() },
                        cols_of(final(self).env),
                        false,
                        then(may, stats_step(h.t, *stats)),
                    ) && tidy(
                        r->Some_0.formal(),
                        How { t: h.t, named: final(self).s.named() },
                        cols_of(final(self).env),
                    ),
    )]
    pub(super) fn one_stats(&mut self, plan: Plan, stats: &Stats, at: ByteSpan) -> Option<Plan> {
        if self.env.series {
            return None;
        }
        if self.aggs.is_some() || !self.is_one_node(stats) {
            return self.stats_otherwise(plan, stats, at);
        }
        proof_decl! {
            let ghost start = *self;
            let ghost input = plan.formal();
        }
        let keys = self.keys_of(&stats.by, no_columns());
        proof_decl! { let ghost read = keys; }
        let mut env = no_columns();
        std::mem::swap(&mut self.env, &mut env);
        self.aggs = Some(Box::new(Aggs {
            made: Vec::new(),
            env,
            only: None,
            keys: Vec::new(),
            is_grouped: !stats.by.is_empty(),
        }));
        proof_decl! { let ghost beside = *self; }
        let given = self.aggregates_of(&stats.gives, keys.env);
        let Some(aggs) = self.aggs.take() else {
            return None;
        };
        self.env = given.env;
        let aggs = aggs.made;
        proof_decl! { let ghost made = aggs@; }
        proof_decl! { let ghost outputs = given.outputs@; }
        let place = self.s.place(at);
        proof_decl! { let ghost held = keys.keys@; }
        proof_decl! { let ghost mid = self.s.named(); }
        if !given.direct {
            let names = stats_names(&keys.keys);
            let eased = self.s.eased(plan);
            proof_decl! { let ghost next = eased.formal(); }
            let lists = keys.lists;
            let r = self.projected(eased, (keys.keys, lists), aggs, given.outputs, names, at);
            proof! {
                assert forall|t: Told| t.text == start.text@
                    && #[trigger] stats_ready(t, cols_of(start.env), *stats)
                    implies cols_of(self.env) == stats_cols(t, cols_of(start.env), *stats) by {
                    lemma_after(start, beside, *stats, read.env, self.env, t);
                }
                let cols = cols_of(start.env);
                assert forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                    #![trigger gives(input, h, cols, series, may)]
                    h.t.text == start.text@ && h.named == start.s.named()
                        && gives(input, h, cols, series, may)
                        && stats_ready(h.t, cols, *stats)
                        && covers_stats(input, h, cols, *stats) implies gives(
                    r.formal(),
                    How { t: h.t, named: self.s.named() },
                    cols_of(self.env),
                    false,
                    then(may, stats_step(h.t, *stats)),
                ) && tidy(r.formal(), How { t: h.t, named: self.s.named() }, cols_of(self.env)) by {
                    lemma_after(start, beside, *stats, read.env, self.env, h.t);
                    assert forall|i: int| 0 <= i < stats.gives@.len() implies made_ready(
                        beside, #[trigger] stats.gives@[i],
                    ) by {
                        lemma_ready_of(h.t, cols, *stats, beside, i);
                    }
                    assert(all_ready(beside, stats.gives@));
                    wide::lemma_wide_whole(
                        start, beside, *stats, held, lists, made, outputs, input, next, r.formal(),
                        mid, self.s.named(), h, series, may,
                    );
                    lemma_stats_tidy(
                        r.formal(), How { t: h.t, named: self.s.named() }, cols, *stats, may,
                    );
                }
            }
            return Some(r);
        }
        let aggs = Self::renamed(&aggs, &given.outputs);
        proof_decl! { let ghost named = aggs@; }
        let of = keyed(keys.keys, keys.lists);
        let eased = self.s.eased(plan);
        proof_decl! { let ghost next = eased.formal(); }
        let node = eased.group(of, aggs, OnEmpty::Row);
        proof_decl! { let ghost node_of = node.formal(); }
        let r = node.at(place, self.s.via());
        proof! {
            assert forall|t: Told| t.text == start.text@
                && #[trigger] stats_ready(t, cols_of(start.env), *stats)
                implies cols_of(self.env) == stats_cols(t, cols_of(start.env), *stats) by {
                lemma_after(start, beside, *stats, read.env, self.env, t);
            }
            let cols = cols_of(start.env);
            assert forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                #![trigger gives(input, h, cols, series, may)]
                h.t.text == start.text@ && h.named == start.s.named()
                    && gives(input, h, cols, series, may)
                    && stats_ready(h.t, cols, *stats)
                    && covers_stats(input, h, cols, *stats) implies gives(
                r.formal(),
                How { t: h.t, named: self.s.named() },
                cols_of(self.env),
                false,
                then(may, stats_step(h.t, *stats)),
            ) && tidy(r.formal(), How { t: h.t, named: self.s.named() }, cols_of(self.env)) by {
                lemma_parts(start, beside, *stats, held, read.lists, made, named, outputs, h.t);
                lemma_after(start, beside, *stats, read.env, self.env, h.t);
                assert(stats_node(node_of, next, held, read.lists, named));
                lemma_whole(
                    start, beside, *stats, held, read.lists, named, input, next, node_of, r.formal(),
                    mid, self.s.named(), h, series, may,
                );
                lemma_stats_tidy(
                    r.formal(), How { t: h.t, named: self.s.named() }, cols, *stats, may,
                );
            }
        }
        Some(r)
    }

    /// The same where a column that is given takes one of the aggregates or asks of another.
    #[verus_spec(r =>
        requires
            names@.len() == keys.0@.len(),
            forall|k: int| 0 <= k < names@.len() ==> (#[trigger] names@[k])@ == keys.0@[k].0@,
        ensures
            wide::wide_node(r.formal(), input.formal(), keys.0@, keys.1, aggs@, outputs@),
    )]
    fn projected(
        &self,
        input: Plan,
        keys: (Vec<(String, Term)>, bool),
        aggs: Vec<Aggregate>,
        outputs: Vec<(String, Val)>,
        names: Vec<String>,
        at: ByteSpan,
    ) -> Plan {
        proof_decl! {
            let ghost (below, all) = (input.formal(), aggs@);
            let ghost (held, lists) = (keys.0@, keys.1);
        }
        let place = self.s.place(at);
        let mut set: Vec<(String, Term)> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= outputs@.len(),
                set@.len() == i,
                forall|n: int| 0 <= n < i ==> (#[trigger] set@[n]).0@ == doubled(outputs@[n].0@)
                    && set@[n].1.formal() == outputs@[n].1.term.formal(),
            decreases outputs@.len() - i,
        ))]
        while i < outputs.len() {
            set.push((stored(&outputs[i].0), outputs[i].1.term.again()));
            i += 1;
        }
        proof_decl! { let ghost (sets, stay) = (set@, names@); }
        let grouped = input.group(keyed(keys.0, keys.1), aggs, OnEmpty::Row);
        proof_decl! { let ghost one = grouped.formal(); }
        let node = grouped.at(place, self.s.via());
        proof_decl! { let ghost two = node.formal(); }
        let mapped = node.project(set, names);
        proof_decl! { let ghost three = mapped.formal(); }
        let r = mapped.at(place, self.s.via());
        proof! {
            assert(stats_node(one, below, held, lists, all));
            assert(wide::wide_map(three, two, sets, stay, held, outputs@));
            assert(dressed(r.formal(), three) && dressed(two, one));
        }
        r
    }

    /// A `STATS` that is not one node over the rows as they are.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            final(self).text@ == old(self).text@,
            extends(*old(self), *final(self)),
            old(self).aggs is None ==> final(self).aggs is None,
    )]
    fn stats_otherwise(&mut self, plan: Plan, stats: &Stats, at: ByteSpan) -> Option<Plan> {
        self.stats_so(plan, stats, at)
    }
}

/// The names of some keys.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r@.len() == keys@.len(),
        forall|k: int| 0 <= k < keys@.len() ==> (#[trigger] r@[k])@ == keys@[k].0@,
)]
fn stats_names(keys: &[(String, Term)]) -> Vec<String> {
    let mut names: Vec<String> = Vec::new();
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= keys@.len(),
            names@.len() == k,
            forall|n: int| 0 <= n < k ==> (#[trigger] names@[n])@ == keys@[n].0@,
        decreases keys@.len() - k,
    ))]
    while k < keys.len() {
        names.push(keys[k].0.clone());
        k += 1;
    }
    names
}

/// [`Rank::choose`].
#[verus_verify(external_body)]
#[verus_spec]
fn ranked(rank: &Rank, own: Term, boxed: Term) -> Term {
    rank.choose(own, boxed)
}
