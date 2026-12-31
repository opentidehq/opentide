//! What the rows of a `SELECT` have of the rows that they are made of, for a later stage
//! to read what the `SELECT` left out: a column `before_name` for each field that such a
//! stage reads.
//!
//! Only ghost code: a normal build has none of it.
use opentide_exabeam::statements::{Selected, Shows, Stage, Statement};
use opentide_semantics::demand::lemma_place;
use opentide_semantics::env::{Scope, as_map};
use opentide_semantics::meaning::{World, visible};
use opentide_semantics::value::{
    Record, Text, Value, below, column, in_order, lemma_one_is_settled, one, over,
};
use vstd::prelude::*;

use super::column::{Column, lemma_raw, raw};
use super::given::{How, is_read, knows, place_of, row_alone, setting, sorts};
use super::later::reads_later;
use super::meaning::{self, Asked, Named, value_of};
use super::place::Lower;
use super::results::{self, Known, Row, Setting, asked, asked_names};
use super::select::{Listed, Wants, is_set, projected, read_want};
use crate::form::Term;
use crate::told::applied::{
    lemma_column_there, lemma_keys, lemma_less_over, lemma_over_in_order, lemma_over_map,
};
use crate::told::worth;

use super::select_asked_told::*;
use super::select_each_told::{kept_of, made_rel};
use super::select_node_told::*;
use super::select_rows_told::*;
use super::select_sort_told::*;
use super::select_told::*;

use super::extracted_told::lemma_each_set;

verus! {

/// A column of the row that was read.
pub open spec fn want_column(name: Text) -> spec_fn(Asked) -> Value {
    |q: Asked| one(column(Value::Map(q.row), name))
}

/// What the columns that hand on these have.
pub open spec fn before_wants(cols: Seq<Text>) -> Wants {
    cols.map_values(|name: Text| want_column(name))
}

/// Whether `full` sets what `set` does and then a column for each of these of the row
/// that was read.
pub open spec fn with_before(
    cols: Seq<Text>,
    set: Seq<(String, Term)>,
    full: Seq<(String, Term)>,
) -> bool {
    &&& full.len() == set.len() + cols.len()
    &&& full.take(set.len() as int) == set
    &&& forall|i: int|
        0 <= i < cols.len() ==> (#[trigger] full[set.len() + i]).0@ == meaning::before_name(cols[i])
}

/// What the columns of `full` have.
pub open spec fn full_wants(cols: Seq<Text>, wants: Wants) -> Wants {
    wants + before_wants(cols)
}

/// Whether these are all the columns of the rows before that a stage behind reads and
/// that the result does not name. `had` says how the rows before name their columns and
/// `left` how the result does.
pub open spec fn handed_on(cols: Seq<Text>, had: Known, left: Known, later: Seq<Stage>) -> bool {
    forall|name: Text| #[trigger]
        reads_later(later, name) && meaning::last_named(left.shown, meaning::lower(name)) is None
            ==> cols.contains(meaning::field_among(had.shown, name).name)
}

/// Whether `full` sets what `set` does and then, for these columns of the row that is
/// read, what a stage behind (`later`) reads and the result, whose names are `after`,
/// does not name.
pub open spec fn hands_on(
    of: Lower<'_, '_>,
    after: Seq<(Text, Named)>,
    later: Seq<Stage>,
    cols: Seq<Text>,
    set: Seq<(String, Term)>,
    full: Seq<(String, Term)>,
) -> bool {
    &&& cols.no_duplicates()
    &&& with_before(cols, set, full)
    &&& forall|i: int|
        0 <= i < cols.len() ==> is_set(of, (#[trigger] full[set.len() + i]).1, want_column(cols[i]))
    &&& forall|k: Known, left: Known|
        #![trigger knows(*of.shown, k), handed_on(cols, k, left, later)]
        knows(*of.shown, k) && left.shown == after ==> handed_on(cols, k, left, later)
}

/// A read of a column of the row that is read is set as that column.
pub proof fn lemma_column_set(of: Lower<'_, '_>, read: Term, from: Column)
    requires
        from.unsaid is None,
        from.other is None,
        forall|w: World, at: Scope| #[trigger] worth(w, read, at, raw(w.env, from.means(), at.row)),
    ensures
        is_set(of, read, want_column(from.name@)),
{
    assert forall|q: Asked, w: World, s: Scope| #[trigger] of.on_row(q, w, s) implies exists|
        x: Value,
    | #[trigger]
        worth(w, read, s, x) && one(x) == (want_column(from.name@))(q) by {
        lemma_raw(q, from.means());
        lemma_one_is_settled(column(Value::Map(q.row), from.name@));
        assert(worth(w, read, s, raw(w.env, from.means(), s.row)));
    }
}

/// One more column that hands on, behind those that there are.
pub proof fn lemma_handed_more(
    of: Lower<'_, '_>,
    set: Seq<(String, Term)>,
    then_set: Seq<(String, Term)>,
    full: Seq<(String, Term)>,
    cols: Seq<Text>,
    one: Text,
)
    requires
        cols.no_duplicates(),
        !cols.contains(one),
        with_before(cols, set, then_set),
        forall|i: int|
            0 <= i < cols.len() ==> is_set(
                of,
                (#[trigger] then_set[set.len() + i]).1,
                want_column(cols[i]),
            ),
        full.len() == then_set.len() + 1,
        full.drop_last() == then_set,
        full.last().0@ == meaning::before_name(one),
        is_set(of, full.last().1, want_column(one)),
    ensures
        cols.push(one).no_duplicates(),
        with_before(cols.push(one), set, full),
        forall|i: int|
            0 <= i < cols.len() + 1 ==> is_set(
                of,
                (#[trigger] full[set.len() + i]).1,
                want_column(cols.push(one)[i]),
            ),
{
    let more = cols.push(one);
    assert forall|i: int, j: int|
        0 <= i < more.len() && 0 <= j < more.len() && i != j implies more[i] != more[j] by {
        if i < cols.len() && j == cols.len() {
            assert(cols.contains(cols[i]));
        } else if j < cols.len() && i == cols.len() {
            assert(cols.contains(cols[j]));
        }
    }
    assert(full.take(set.len() as int) =~= set) by {
        assert forall|i: int| 0 <= i < set.len() implies #[trigger] full[i] == set[i] by {
            assert(full.drop_last()[i] == full[i]);
            assert(then_set.take(set.len() as int)[i] == then_set[i]);
        }
    }
    assert forall|i: int| 0 <= i < more.len() implies (#[trigger] full[set.len() + i]).0@
        == meaning::before_name(more[i]) && is_set(
        of,
        full[set.len() + i].1,
        want_column(more[i]),
    ) by {
        if i < cols.len() {
            assert(full.drop_last()[set.len() + i] == full[set.len() + i]);
        }
    }
}

/// Every column of `full` has what is wanted of it.
pub proof fn lemma_full_set(
    of: Lower<'_, '_>,
    cols: Seq<Text>,
    set: Seq<(String, Term)>,
    wants: Wants,
    full: Seq<(String, Term)>,
)
    requires
        wants.len() == set.len(),
        forall|p: int| 0 <= p < set.len() ==> is_set(of, (#[trigger] set[p]).1, wants[p]),
        with_before(cols, set, full),
        forall|i: int|
            0 <= i < cols.len() ==> is_set(
                of,
                (#[trigger] full[set.len() + i]).1,
                want_column(cols[i]),
            ),
    ensures
        full_wants(cols, wants).len() == full.len(),
        forall|p: int|
            0 <= p < full.len() ==> is_set(of, (#[trigger] full[p]).1, full_wants(cols, wants)[p]),
{
    assert forall|p: int| 0 <= p < full.len() implies is_set(
        of,
        (#[trigger] full[p]).1,
        full_wants(cols, wants)[p],
    ) by {
        if p < set.len() {
            assert(full.take(set.len() as int)[p] == full[p]);
            assert(full[p] == set[p]);
            assert(full_wants(cols, wants)[p] == wants[p]);
        } else {
            let i = p - set.len();
            assert(full[set.len() + i] == full[p]);
            assert(full_wants(cols, wants)[p] == want_column(cols[i]));
        }
    }
}

/// Two records that agree on every name that does not begin with `with` have the same
/// under each prefix of such a name.
proof fn lemma_same_below(a: Record, b: Record, name: Text, with: Text, most: nat)
    requires
        !meaning::starts(name, with),
        forall|key: Text| !meaning::starts(key, with) ==> #[trigger] results::same_at(a, b, key),
    ensures
        below(Value::Map(a), name, most) == below(Value::Map(b), name, most),
    decreases most,
{
    if most > 1 && most <= name.len() {
        let at = most - 1;
        let key = name.take(at);
        lemma_prefix_apart(name, with, at);
        assert(results::same_at(a, b, key));
        lemma_keys(a, key);
        lemma_keys(b, key);
        lemma_place(a, key);
        lemma_place(b, key);
        lemma_same_below(a, b, name, with, at as nat);
    }
}

/// A prefix of a name that does not begin with `with` does not either.
proof fn lemma_prefix_apart(name: Text, with: Text, n: int)
    requires
        !meaning::starts(name, with),
        0 < n <= name.len(),
    ensures
        !meaning::starts(name.take(n), with),
{
    if meaning::starts(name.take(n), with) {
        assert(name.take(n).take(with.len() as int) =~= name.take(with.len() as int));
    }
}

/// Such records read the same under a name that does not begin with `with`.
pub proof fn lemma_same_column(a: Record, b: Record, name: Text, with: Text)
    requires
        !meaning::starts(name, with),
        forall|key: Text| !meaning::starts(key, with) ==> #[trigger] results::same_at(a, b, key),
    ensures
        column(Value::Map(a), name) == column(Value::Map(b), name),
{
    reveal(column);
    assert(results::same_at(a, b, name));
    lemma_keys(a, name);
    lemma_keys(b, name);
    lemma_same_below(a, b, name, with, name.len());
}

/// The name of a column that hands on begins with `$before`, and is no hidden one.
pub proof fn lemma_before_named(name: Text)
    ensures
        ({
            let of = meaning::before_name(name);
            &&& meaning::starts(of, "$"@)
            &&& of.len() >= 2
            &&& of[1] == 'b'
            &&& results::is_before(of)
            &&& !results::hidden(of)
        }),
{
    reveal_strlit("$");
    reveal_strlit("$before");
    reveal_strlit("$before.");
    let of = meaning::before_name(name);
    if meaning::starts(name, "$"@) {
        assert(of.take(7) =~= "$before"@);
    } else {
        assert(of.take(7) =~= "$before"@);
    }
    assert(of.take(1) =~= "$"@);
}

/// Two fields are handed on under two names.
pub proof fn lemma_before_apart(a: Text, b: Text)
    requires
        meaning::before_name(a) == meaning::before_name(b),
    ensures
        a == b,
{
    reveal_strlit("$");
    reveal_strlit("$before");
    reveal_strlit("$before.");
    let of = meaning::before_name(a);
    let dollar_a = meaning::starts(a, "$"@);
    let dollar_b = meaning::starts(b, "$"@);
    if dollar_a && dollar_b {
        assert(a =~= of.skip(7));
        assert(b =~= of.skip(7));
    } else if !dollar_a && !dollar_b {
        assert(a =~= of.skip(8));
        assert(b =~= of.skip(8));
    } else if dollar_a {
        assert(a.take(1)[0] == '$');
        assert(of[7] == '$');
        assert(of[7] == '.');
    } else {
        assert(b.take(1)[0] == '$');
        assert(of[7] == '$');
        assert(of[7] == '.');
    }
}

/// A name that begins with `$before` begins with `$`.
proof fn lemma_before_is_own(name: Text)
    requires
        results::is_before(name),
    ensures
        meaning::starts(name, "$"@),
{
    reveal_strlit("$");
    reveal_strlit("$before");
    assert(name.take(1) =~= name.take(7).take(1));
    assert(name.take(1) =~= "$"@);
}

/// No column that sorting sets has the name of one that hands on.
proof fn lemma_names_before(
    of: Lower<'_, '_>,
    out: Seq<Listed>,
    set0: Seq<(String, Term)>,
    first: Wants,
    n: int,
    set: Seq<(String, Term)>,
    wants: Wants,
)
    requires
        sorting(of, out, set0, first, n, set, wants),
        plain_names(out),
    ensures
        forall|p: int| 0 <= p < set.len() ==> !results::is_before((#[trigger] set[p]).0@),
{
    assert forall|p: int| 0 <= p < set.len() implies !results::is_before(
        (#[trigger] set[p]).0@,
    ) by {
        if results::is_before(set[p].0@) {
            lemma_before_is_own(set[p].0@);
            if p < set0.len() {
                assert(set[p] == set0[p]);
                assert(is_listed(out, set[p].0@));
                let k = choose|k: int| 0 <= k < out.len() && set[p].0@ == (#[trigger] out[k]).name@;
                assert(is_plain_read(out[k].name@));
                lemma_plain_read(out[k].name@);
            } else {
                assert(is_sort_name(set[p].0@, n));
                let m = choose|m: nat|
                    m < n && set[p].0@ == seq!['$', 's']
                        + #[trigger] opentide_semantics::text::decimal(m);
                reveal_strlit("$before");
                assert(set[p].0@.take(7)[1] == 'b');
                assert(set[p].0@[1] == 's');
            }
        }
    }
}

/// What a column that sorts reads is a name of the query, or one of the module's own
/// for a column that no page names or that only the sort reads.
pub proof fn lemma_by_apart(
    of: Lower<'_, '_>,
    out: Seq<Listed>,
    name: Text,
    by: Named,
    set: Seq<(String, Term)>,
    wants: Wants,
)
    requires
        sorts_by(of, out, name, by, set, wants),
        plain_names(out),
        forall|p: int| 0 <= p < set.len() ==> is_plain_read((#[trigger] set[p]).0@),
    ensures
        by.unsaid is Some || by.other is None && is_plain_read(by.name),
{
    if exists|k: int|
        0 <= k < out.len() && meaning::lower((#[trigger] out[k]).name@) == meaning::lower(name)
            && by == (Named {
            name: out[k].name@,
            holds: out[k].from.holds,
            unsaid: None,
            other: None,
        }) {
        let k = choose|k: int|
            0 <= k < out.len() && meaning::lower((#[trigger] out[k]).name@) == meaning::lower(name)
                && by == (Named {
                name: out[k].name@,
                holds: out[k].from.holds,
                unsaid: None,
                other: None,
            });
        assert(is_plain_read(out[k].name@));
    } else {
        let from = choose|from: Named| #[trigger]
            is_read_of(of, from, name) && carries(of, out, from, by, set, wants);
        if from.unsaid is None && from.other is None && exists|k: int|
            0 <= k < out.len() && (#[trigger] out[k]).from.unsaid is None
                && out[k].from.other is None && out[k].from.name@ == from.name && by == (Named {
                name: out[k].name@,
                holds: from.holds,
                unsaid: None,
                other: None,
            }) {
            let k = choose|k: int|
                0 <= k < out.len() && (#[trigger] out[k]).from.unsaid is None
                    && out[k].from.other is None && out[k].from.name@ == from.name && by == (Named {
                    name: out[k].name@,
                    holds: from.holds,
                    unsaid: None,
                    other: None,
                });
            assert(is_plain_read(out[k].name@));
        } else if from.unsaid is None {
            let p = choose|p: int|
                0 <= p < set.len() && (#[trigger] set[p]).0@ == by.name && wants[p] == read_want(
                    from,
                );
            assert(is_plain_read(set[p].0@));
        }
    }
}

/// A row that has what another one has, and what is handed on of the row that was read,
/// is what the statement makes of it where stages come behind and the other one is where
/// none does.
proof fn lemma_made_carried(
    s: Setting,
    k: Known,
    stmt: Statement,
    columns: Seq<Selected>,
    later: Seq<Stage>,
    cols: Seq<Text>,
    row: Record,
    after0: Record,
    after: Record,
    place: Seq<Value>,
)
    requires
        !results::shows_all(columns),
        !results::has_own_name(asked_names(k), columns),
        !results::clash(asked_names(k), columns),
        forall|i: int| 0 <= i < columns.len() ==> !((#[trigger] columns[i]).shows is Aggregate),
        results::is_made_of(s, k, stmt, columns, Seq::empty(), row, Row { row: after0, place }),
        handed_on(cols, k, results::selected(k, columns, true), later),
        forall|i: int|
            0 <= i < cols.len() ==> results::has(
                after,
                meaning::before_name(#[trigger] cols[i]),
                one(column(Value::Map(row), cols[i])),
            ),
        forall|key: Text|
            !results::is_before(key) ==> #[trigger] results::same_at(after, after0, key),
    ensures
        results::is_made_of(s, k, stmt, columns, later, row, Row { row: after, place }),
{
    let left = results::selected(k, columns, true);
    assert(results::has_before(after, row, k, left, later)) by {
        assert forall|name: Text| #[trigger]
            reads_later(later, name) && meaning::last_named(
                left.shown,
                meaning::lower(name),
            ) is None implies {
            let of = meaning::field_among(k.shown, name);
            results::has(
                after,
                meaning::before_name(of.name),
                one(column(Value::Map(row), of.name)),
            )
        } by {
            let of = meaning::field_among(k.shown, name);
            assert(cols.contains(of.name));
            let i = choose|i: int| 0 <= i < cols.len() && cols[i] == of.name;
            assert(results::has(
                after,
                meaning::before_name(cols[i]),
                one(column(Value::Map(row), cols[i])),
            ));
        }
    }
    let q = asked(s, k, row);
    let names = results::names_of(q, columns);
    let fields = results::order_fields(stmt);
    let values = choose|values: Seq<Value>|
        #![trigger values.len()]
        {
            &&& values.len() == columns.len()
            &&& forall|i: int|
                0 <= i < columns.len() && !((#[trigger] columns[i]).shows is Star) ==> values[i]
                    == results::value_shown(q, columns, i)
            &&& results::has_only(after0, names, values)
            &&& place.len() == fields.len()
            &&& forall|n: int|
                0 <= n < fields.len() ==> results::is_sorted_by(
                    q,
                    columns,
                    values,
                    (#[trigger] fields[n]).0@,
                    |field: Named, v: Value| v == value_of(q, field),
                    place[n],
                )
        };
    super::given::lemma_same_names(asked_names(k), q, columns);
    assert forall|key: Text| !meaning::starts(key, "$before"@) implies #[trigger] results::same_at(
        after,
        after0,
        key,
    ) by {
        assert(!results::is_before(key));
    }
    assert forall|i: int| 0 <= i < names.len() && !results::is_again(names, i) implies ((
    #[trigger] names[i]) matches Some(name) ==> results::has(after, name, values[i])) by {
        if let Some(name) = names[i] {
            assert(results::name_of(asked_names(k), columns, i) == names[i]);
            assert(!meaning::starts(name, "$"@));
            lemma_plain_read(name);
            lemma_same_column(after, after0, name, "$before"@);
            assert(results::has(after0, name, values[i]));
        }
    }
    assert forall|i: int|
        0 <= i < columns.len() && results::is_made(#[trigger] columns[i])
            && names[i] is None implies exists|name: Text| #[trigger]
        results::hidden(name) && results::has(after, name, values[i]) by {
        assert(!(columns[i].shows is Star));
        assert(values[i] == results::value_shown(q, columns, i));
        lemma_hidden_absent(after);
    }
    assert forall|name: Text| #[trigger] as_map(after).contains_key(name) implies results::hidden(
        name,
    ) || results::is_before(name) || results::is_named(names, name) by {
        if !results::is_before(name) {
            assert(results::same_at(after, after0, name));
            assert(as_map(after0).contains_key(name));
        }
    }
    assert(results::has_only(after, names, values));
}

/// A row of a `map` that hands on columns of the row that was read is made as one of a
/// `map` that does not, and has those.
proof fn lemma_row_carried(
    row: Record,
    keep: Option<Seq<Text>>,
    set: Seq<(String, Term)>,
    wants: Wants,
    cols: Seq<Text>,
    full: Seq<(String, Term)>,
    q: Asked,
    after: Record,
) -> (after0: Record)
    requires
        in_order(row),
        q.row == row,
        wants.len() == set.len(),
        cols.no_duplicates(),
        with_before(cols, set, full),
        mapped_row(row, keep, full, full_wants(cols, wants), q, after),
        forall|p: int, r: int|
            0 <= p < r < set.len() ==> (#[trigger] set[p]).0@ != (#[trigger] set[r]).0@,
        forall|p: int| 0 <= p < set.len() ==> !results::is_before((#[trigger] set[p]).0@),
    ensures
        mapped_row(row, keep, set, wants, q, after0),
        forall|i: int|
            0 <= i < cols.len() ==> results::has(
                after,
                meaning::before_name(#[trigger] cols[i]),
                one(column(Value::Map(row), cols[i])),
            ),
        forall|key: Text|
            !results::is_before(key) ==> #[trigger] results::same_at(after, after0, key),
        forall|p: int|
            0 <= p < set.len() ==> as_map(after).contains_key((#[trigger] set[p]).0@) && as_map(
                after0,
            ).contains_key(set[p].0@),
        in_order(after),
        in_order(after0),
{
    let n = set.len() as int;
    let all = full_wants(cols, wants);
    let base = base_of(row, keep);
    let pairs = choose|pairs: Record|
        {
            &&& pairs.len() == full.len()
            &&& forall|p: int|
                0 <= p < pairs.len() ==> (#[trigger] pairs[p]).0 == full[p].0@ && one(pairs[p].1)
                    == (all[p])(q)
            &&& after == #[trigger] over(base, pairs)
        };
    let first = pairs.take(n);
    let after0 = over(base, first);
    assert forall|p: int| 0 <= p < n implies #[trigger] full[p] == set[p] by {
        assert(full.take(n)[p] == full[p]);
    }
    assert forall|p: int| 0 <= p < first.len() implies (#[trigger] first[p]).0 == set[p].0@ && one(
        first[p].1,
    ) == (wants[p])(q) by {
        assert(first[p] == pairs[p]);
        assert(full[p] == set[p]);
        assert(all[p] == wants[p]);
    }
    assert(mapped_row(row, keep, set, wants, q, after0));
    lemma_row_before(cols, set, full);
    assert forall|p: int, r: int| 0 <= p < r < full.len() implies (#[trigger] full[p]).0@ != (
    #[trigger] full[r]).0@ by {}
    lemma_row_has(row, keep, full, all, q, after);
    assert forall|i: int| 0 <= i < cols.len() implies results::has(
        after,
        meaning::before_name(#[trigger] cols[i]),
        one(column(Value::Map(row), cols[i])),
    ) by {
        assert(full[n + i].0@ == meaning::before_name(cols[i]));
        assert(results::has(after, full[n + i].0@, (all[n + i])(q)));
        assert(all[n + i] == want_column(cols[i]));
    }
    if let Some(names) = keep {
        lemma_less_over(row, Seq::empty(), not_kept(names));
    }
    lemma_over_in_order(base, pairs);
    lemma_over_in_order(base, first);
    lemma_over_map(base, pairs);
    lemma_over_map(base, first);
    assert forall|p: int, r: int| 0 <= p < r < pairs.len() implies (#[trigger] pairs[p]).0 != (
    #[trigger] pairs[r]).0 by {
        assert(pairs[p].0 == full[p].0@);
        assert(pairs[r].0 == full[r].0@);
    }
    assert forall|p: int, r: int| 0 <= p < r < first.len() implies (#[trigger] first[p]).0 != (
    #[trigger] first[r]).0 by {
        assert(first[p] == pairs[p] && first[r] == pairs[r]);
    }
    lemma_each_set(pairs);
    lemma_each_set(first);
    assert forall|key: Text| !results::is_before(key) implies #[trigger] results::same_at(
        after,
        after0,
        key,
    ) by {
        if as_map(pairs).contains_key(key) {
            let p = choose|p: int| 0 <= p < pairs.len() && (#[trigger] pairs[p]).0 == key;
            if p >= n {
                let i = p - n;
                assert(full[n + i].0@ == meaning::before_name(cols[i]));
                lemma_before_named(cols[i]);
            }
            assert(first[p] == pairs[p]);
            assert(as_map(first).contains_key(first[p].0));
        } else if as_map(first).contains_key(key) {
            let p = choose|p: int| 0 <= p < first.len() && (#[trigger] first[p]).0 == key;
            assert(first[p] == pairs[p]);
            assert(as_map(pairs).contains_key(pairs[p].0));
        }
    }
    assert forall|p: int| 0 <= p < set.len() implies as_map(after).contains_key(
        (#[trigger] set[p]).0@,
    ) && as_map(after0).contains_key(set[p].0@) by {
        assert(first[p].0 == set[p].0@);
        assert(first[p] == pairs[p]);
        assert(as_map(first).contains_key(first[p].0));
        assert(as_map(pairs).contains_key(pairs[p].0));
    }
    after0
}

/// The names that a `keep` of these does not list.
pub open spec fn not_kept(names: Seq<Text>) -> spec_fn(Text) -> bool {
    crate::told::applied::not_listed(
        opentide_semantics::module::Naming { names, like: Seq::empty() },
    )
}

/// The columns of `full` have names of their own.
proof fn lemma_row_before(cols: Seq<Text>, set: Seq<(String, Term)>, full: Seq<(String, Term)>)
    requires
        cols.no_duplicates(),
        with_before(cols, set, full),
        forall|p: int, r: int|
            0 <= p < r < set.len() ==> (#[trigger] set[p]).0@ != (#[trigger] set[r]).0@,
        forall|p: int| 0 <= p < set.len() ==> !results::is_before((#[trigger] set[p]).0@),
    ensures
        forall|p: int, r: int|
            0 <= p < r < full.len() ==> (#[trigger] full[p]).0@ != (#[trigger] full[r]).0@,
{
    let n = set.len() as int;
    assert forall|p: int, r: int| 0 <= p < r < full.len() implies (#[trigger] full[p]).0@ != (
    #[trigger] full[r]).0@ by {
        if p < n {
            assert(full.take(n)[p] == full[p]);
        }
        if r < n {
            assert(full.take(n)[r] == full[r]);
        } else {
            let j = r - n;
            assert(full[n + j].0@ == meaning::before_name(cols[j]));
            lemma_before_named(cols[j]);
            if p >= n {
                let i = p - n;
                assert(full[n + i].0@ == meaning::before_name(cols[i]));
                assert(cols[i] != cols[j]);
                if full[p].0@ == full[r].0@ {
                    lemma_before_apart(cols[i], cols[j]);
                }
            } else {
                assert(!results::is_before(set[p].0@));
            }
        }
    }
}

/// One such row of the `map` with what a later stage reads is made of the row that was read.
#[verifier::spinoff_prover]
proof fn lemma_row_carried_made(
    of: Lower<'_, '_>,
    k: Known,
    stmt: Statement,
    columns: Seq<Selected>,
    order: Seq<(String, Option<bool>)>,
    out: Seq<Listed>,
    aliased: Seq<bool>,
    src: Seq<int>,
    set0: Seq<(String, Term)>,
    first: Wants,
    kept: Seq<String>,
    set: Seq<(String, Term)>,
    wants: Wants,
    by: Seq<Column>,
    how: How,
    into: Seq<Named>,
    later: Seq<Stage>,
    cols: Seq<Text>,
    full: Seq<(String, Term)>,
    w: World,
    at: Scope,
    row: Record,
    after: Record,
)
    requires
        knows(*of.shown, k),
        cols.no_duplicates(),
        handed_on(cols, k, results::selected(k, columns, true), later),
        !results::shows_all(columns),
        !results::has_own_name(asked_names(k), columns),
        !results::clash(asked_names(k), columns),
        forall|i: int| 0 <= i < columns.len() ==> !((#[trigger] columns[i]).shows is Aggregate),
        read(of, columns, out, aliased, src, columns.len() as int),
        sorting(of, out, set0, first, order.len() as int, set, wants),
        by.len() == order.len(),
        forall|m: int|
            0 <= m < order.len() ==> sorts_by(
                of,
                out,
                order[m].0@,
                (#[trigger] by[m]).means(),
                set,
                wants,
            ),
        into == sorts(by),
        with_before(cols, set, full),
        is_read(how, w, at),
        in_order(row),
        mapped_row(
            row,
            kept_names(kept_of(columns, kept)),
            full,
            full_wants(cols, wants),
            asked(setting(how, w, at), k, row),
            after,
        ),
        forall|left: Record| #[trigger]
            mapped_row(
                row,
                kept_names(kept_of(columns, kept)),
                set,
                wants,
                asked(setting(how, w, at), k, row),
                left,
            ) ==> made_rel(k, stmt, columns, Seq::empty())(
                setting(how, w, at),
                row,
                Row { row: left, place: place_of(w.env, into, left) },
            ),
    ensures
        made_rel(k, stmt, columns, later)(
            setting(how, w, at),
            row,
            Row { row: after, place: place_of(w.env, into, after) },
        ),
{
    hide(mapped_row);
    hide(read);
    hide(sorts_by);
    hide(handed_on);
    hide(with_before);
    hide(results::is_made_of);
    let keep = kept_names(kept_of(columns, kept));
    let s = setting(how, w, at);
    let q = asked(s, k, row);
    lemma_names_plain(of, k, columns, out, aliased, src);
    lemma_names_before(of, out, set0, first, order.len() as int, set, wants);
    lemma_set_plain(of, out, set0, first, order.len() as int, set, wants);
    lemma_all_set(of, out, set0, first, order.len() as int, set, wants);
    let after0 = lemma_row_carried(row, keep, set, wants, cols, full, q, after);
    assert(made_rel(k, stmt, columns, Seq::empty())(
        s,
        row,
        Row { row: after0, place: place_of(w.env, into, after0) },
    ));
    lemma_same_places(of, out, order, by, set, wants, w, after, after0);
    lemma_made_carried(
        s,
        k,
        stmt,
        columns,
        later,
        cols,
        row,
        after0,
        after,
        place_of(w.env, into, after0),
    );
}

/// What each row of a `map` without the columns that hand on is where no stage comes
/// behind, each row of the one with them is where these do.
pub proof fn lemma_rows_carried(
    of: Lower<'_, '_>,
    k: Known,
    stmt: Statement,
    columns: Seq<Selected>,
    order: Seq<(String, Option<bool>)>,
    out: Seq<Listed>,
    aliased: Seq<bool>,
    src: Seq<int>,
    set0: Seq<(String, Term)>,
    first: Wants,
    kept: Seq<String>,
    set: Seq<(String, Term)>,
    wants: Wants,
    by: Seq<Column>,
    how: How,
    into: Seq<Named>,
    later: Seq<Stage>,
    cols: Seq<Text>,
    full: Seq<(String, Term)>,
)
    requires
        knows(*of.shown, k),
        cols.no_duplicates(),
        handed_on(cols, k, results::selected(k, columns, true), later),
        !results::shows_all(columns),
        !results::has_own_name(asked_names(k), columns),
        !results::clash(asked_names(k), columns),
        forall|i: int| 0 <= i < columns.len() ==> !((#[trigger] columns[i]).shows is Aggregate),
        read(of, columns, out, aliased, src, columns.len() as int),
        sorting(of, out, set0, first, order.len() as int, set, wants),
        by.len() == order.len(),
        forall|m: int|
            0 <= m < order.len() ==> sorts_by(
                of,
                out,
                order[m].0@,
                (#[trigger] by[m]).means(),
                set,
                wants,
            ),
        into == sorts(by),
        with_before(cols, set, full),
        forall|w: World, at: Scope, row: Record, after: Record|
            is_read(how, w, at) && in_order(row) && #[trigger] mapped_row(
                row,
                kept_names(kept_of(columns, kept)),
                set,
                wants,
                asked(setting(how, w, at), k, row),
                after,
            ) ==> made_rel(k, stmt, columns, Seq::empty())(
                setting(how, w, at),
                row,
                Row { row: after, place: place_of(w.env, into, after) },
            ),
    ensures
        forall|w: World, at: Scope, row: Record, after: Record|
            is_read(how, w, at) && in_order(row) && #[trigger] mapped_row(
                row,
                kept_names(kept_of(columns, kept)),
                full,
                full_wants(cols, wants),
                asked(setting(how, w, at), k, row),
                after,
            ) ==> made_rel(k, stmt, columns, later)(
                setting(how, w, at),
                row,
                Row { row: after, place: place_of(w.env, into, after) },
            ),
{
    let keep = kept_names(kept_of(columns, kept));
    assert forall|w: World, at: Scope, row: Record, after: Record|
        is_read(how, w, at) && in_order(row) && #[trigger] mapped_row(
            row,
            keep,
            full,
            full_wants(cols, wants),
            asked(setting(how, w, at), k, row),
            after,
        ) implies made_rel(k, stmt, columns, later)(
        setting(how, w, at),
        row,
        Row { row: after, place: place_of(w.env, into, after) },
    ) by {
        lemma_row_carried_made(
            of,
            k,
            stmt,
            columns,
            order,
            out,
            aliased,
            src,
            set0,
            first,
            kept,
            set,
            wants,
            by,
            how,
            into,
            later,
            cols,
            full,
            w,
            at,
            row,
            after,
        );
    }
}

/// Two such rows of a `map` are sorted the same.
proof fn lemma_same_places(
    of: Lower<'_, '_>,
    out: Seq<Listed>,
    order: Seq<(String, Option<bool>)>,
    by: Seq<Column>,
    set: Seq<(String, Term)>,
    wants: Wants,
    w: World,
    after: Record,
    after0: Record,
)
    requires
        plain_names(out),
        by.len() == order.len(),
        forall|m: int|
            0 <= m < order.len() ==> sorts_by(
                of,
                out,
                order[m].0@,
                (#[trigger] by[m]).means(),
                set,
                wants,
            ),
        in_order(after),
        in_order(after0),
        forall|key: Text|
            !results::is_before(key) ==> #[trigger] results::same_at(after, after0, key),
        forall|p: int|
            0 <= p < set.len() ==> as_map(after).contains_key((#[trigger] set[p]).0@) && as_map(
                after0,
            ).contains_key(set[p].0@),
        forall|p: int| 0 <= p < set.len() ==> !results::is_before((#[trigger] set[p]).0@),
        forall|p: int| 0 <= p < set.len() ==> is_plain_read((#[trigger] set[p]).0@),
    ensures
        place_of(w.env, sorts(by), after) == place_of(w.env, sorts(by), after0),
{
    let a = place_of(w.env, sorts(by), after);
    let b = place_of(w.env, sorts(by), after0);
    assert forall|key: Text| !meaning::starts(key, "$before"@) implies #[trigger] results::same_at(
        after,
        after0,
        key,
    ) by {
        assert(!results::is_before(key));
    }
    assert forall|m: int| 0 <= m < by.len() implies #[trigger] a[m] == b[m] by {
        let one_of = by[m].means();
        assert(sorts_by(of, out, order[m].0@, one_of, set, wants));
        lemma_by_apart(of, out, order[m].0@, one_of, set, wants);
        assert(sorts(by)[m] == one_of);
        if one_of.unsaid is None {
            lemma_plain_read(one_of.name);
            lemma_same_column(after, after0, one_of.name, "$before"@);
        }
    }
    assert(a =~= b);
}

} // verus!
