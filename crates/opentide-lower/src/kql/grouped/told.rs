//! What a module's `group` gives is what KQL's `summarize` allows (#5243).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Scope, Stop, Table as Tuples, taken};
use opentide_semantics::keys::{Group, with_ints};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means_as;
use opentide_semantics::value::{Record, Text, Value, key, one, over};
use opentide_semantics::words::{ListKey, MissingKey, OnEmpty};
use vstd::prelude::*;

use super::super::Kql;
use super::super::extended::{
    all_mean, always_there, covers_items, item_value, lemma_all_mean, values_in,
};
use super::super::frame::{covered, goes_on, had_room, known, walks_terms};
use super::super::meaning::tables::grouped::{
    aggregates_of, keys_of, of_group, rows_at, summaries, summary_row,
};
use super::super::meaning::tables::on_row;
use super::super::meaning::tables::rows::{Rows, in_any_order, then};
use super::super::meaning::values::asks;
use super::super::meaning::{self, Asked, Tabled, type_of, value};
use super::super::scalar::Row;
use super::super::sorted::lemma_blends_itself;
use super::super::staged::{
    after_stage, all_fit, bare, bare_rows, fits_row, gives, gives_so, lemma_fits, reads_table,
    sees, stood,
};
use super::super::tree::{Expr, Item, Stage};
use super::super::types::Type;
use super::rows::*;
use super::*;
use crate::form::{Agg, Term, Value as _};
use crate::made::nodes::{aggregate_json, says_aggregate};
use crate::made::{dressed, says_term};
use crate::told::groups::{
    counted, is_given, is_grouped, is_row_given, keys_by, lemma_group_given, lemma_one_key_in,
    read_given,
};
use crate::told::outcomes::{comes, worth_any};
use crate::told::rows::within;
use crate::told::windowed::ones;
use crate::told::{alike, gives as term_gives, tells};

#[cfg(verus_keep_ghost)]
use super::super::frame::goes_with;
#[cfg(verus_keep_ghost)]
use super::super::meaning::tables::unbound;
verus! {

// ------------------------------------------------------------------ what a module says
/// What a key comes to at a row.
pub(in crate::kql) open spec fn key_value(q: Asked, t: Tabled, e: Expr, row: Record) -> Value {
    choose|v: Value| #[trigger] only(value(on_row(q, t, row), e), v)
}

/// The same of all of them.
pub(in crate::kql) open spec fn key_values(q: Asked, t: Tabled, keys: Seq<Item>) -> spec_fn(
    Record,
) -> Seq<Value> {
    |row: Record| Seq::new(keys.len(), |k: int| key_value(q, t, item_value(keys[k]), row))
}

/// Whether a row is one whose keys are covered.
pub(in crate::kql) open spec fn is_good(q: Asked, t: Tabled, keys: Seq<Item>) -> spec_fn(
    Record,
) -> bool {
    |row: Record|
        fits_row(q, t, row) && covers_keys(on_row(q, t, row), on_row(q, t, Seq::empty()), keys)
}

/// What is known of a key's value.
pub(in crate::kql) proof fn lemma_key_value(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    row: Record,
    k: int,
)
    requires
        is_good(q, t, keys)(row),
        0 <= k < keys.len(),
    ensures
        ({
            let v = key_values(q, t, keys)(row)[k];
            let e = item_value(keys[k]);
            &&& only(value(on_row(q, t, row), e), v)
            &&& type_of(on_row(q, t, Seq::empty()), e) == Type::Str ==> !(v is Missing) || forall|
                f: Fate<Value>,
            |
                !#[trigger] value(on_row(q, t, row), e)(f)
        }),
{
    let e = item_value(keys[k]);
    let may = value(on_row(q, t, row), e);
    assert(covers_key(on_row(q, t, row), on_row(q, t, Seq::empty()), e));
    let v = choose|v: Value| #[trigger]
        only(may, v) && (type_of(on_row(q, t, Seq::empty()), e) == Type::Str ==> !(v is Missing));
    assert(only(may, v));
    let u = key_values(q, t, keys)(row)[k];
    assert(u == key_value(q, t, e, row));
    assert forall|f: Fate<Value>| #[trigger] may(f) implies u == v by {
        assert(f == Ok::<Value, Stop>(v) && f == Ok::<Value, Stop>(u));
    }
}

/// A walk of covered keys at such a row.
pub(in crate::kql) proof fn lemma_keys_mean(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    keys: Seq<Item>,
    made: Seq<(Term, Type)>,
    q: Asked,
    t: Tabled,
    row: Record,
    w: World,
    here: Scope,
)
    requires
        walks_terms(k, row0, after, row1, values_in(keys), made),
        reads_table(k, row0, q, t),
        is_good(q, t, keys)(row),
        sees(q, w),
        bare(here),
        here.row == row,
    ensures
        goes_with(unbound(q), k, after),
        row1 == row0,
        had_room(k, after) && crate::kql::frame::plans_said(after.s.named(), w) ==> all_mean(
            made,
            on_row(q, t, row),
            w,
            here,
            keys,
        ),
{
    let one = on_row(q, t, row);
    let shape = on_row(q, t, Seq::empty());
    lemma_fits(q, t, row);
    crate::kql::frame::lemma_given_here(k.given@, t.given, q, row, k.s.named());
    assert(crate::kql::frame::asked(k, row0, one));
    assert(asks(one, w, here));
    assert(covers_items(one, shape, keys)) by {
        assert forall|n: int| 0 <= n < keys.len() implies {
            let e = item_value(#[trigger] keys[n]);
            &&& covered(one, e)
            &&& type_of(one, e) == type_of(shape, e)
            &&& type_of(shape, e) == Type::Str ==> always_there(value(one, e))
        } by {
            assert(covers_key(one, shape, item_value(keys[n])));
        }
    }
    lemma_all_mean(k, row0, after, row1, keys, made, one, shape, w, here);
}

/// The term of a key gives its value.
pub(in crate::kql) proof fn lemma_key_given(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    made: Seq<(Term, Type)>,
    w: World,
    here: Scope,
    x: means_as::Term,
    k: int,
)
    requires
        is_good(q, t, keys)(here.row),
        all_mean(made, on_row(q, t, here.row), w, here, keys),
        made.len() == keys.len(),
        0 <= k < keys.len(),
        says_term(made[k].0.formal(), x),
    ensures
        term_gives(w, x, here, key_values(q, t, keys)(here.row)[k]),
        value(on_row(q, t, here.row), item_value(keys[k]))(Ok(key_values(q, t, keys)(here.row)[k])),
{
    let one = on_row(q, t, here.row);
    let e = item_value(keys[k]);
    let v = key_values(q, t, keys)(here.row)[k];
    let may = value(one, e);
    lemma_key_value(q, t, keys, here.row, k);
    assert(crate::kql::frame::means_term(made[k], one, w, here, e));
    assert(worth_any(w, made[k].0, here, may));
    assert(comes(w, x, here, may));
    reveal(comes);
    reveal(term_gives);
    assert forall|there: Scope| #[trigger] alike(there, here) implies (
    opentide_semantics::meaning::term(w, x, there) matches Ok(u) && u == v) by {
        assert(may(opentide_semantics::meaning::term(w, x, there)));
    }
    assert(alike(here, here));
    assert(may(opentide_semantics::meaning::term(w, x, here)));
}

/// The parts of such a `group`: its keys, in a module, are those of the walk.
pub(in crate::kql) open spec fn is_told(
    p: means_as::Plan,
    names: Seq<Text>,
    made: Seq<(Term, Type)>,
    aggs: Seq<formal::Json>,
) -> bool {
    p matches means_as::Plan::Group { names: said, keys: by, aggs: of, max_groups, on_empty, .. }
        && {
        &&& said == names.take(made.len() as int)
        &&& by.terms.len() == made.len()
        &&& forall|k: int|
            0 <= k < made.len() ==> says_term(made[k].0.formal(), #[trigger] by.terms[k])
        &&& of.len() == aggs.len()
        &&& forall|k: int| 0 <= k < aggs.len() ==> says_aggregate(aggs[k], #[trigger] of[k])
        &&& max_groups is None
        &&& by.missing is None || by.missing == Some(means_as::Choice::Set(MissingKey::Same))
        &&& by.list == means_as::Choice::Set(ListKey::Whole)
        &&& made.len() == 0 ==> on_empty == Some(means_as::Choice::Set(OnEmpty::Row))
    }
}

/// Each row of a table has its keys' values as its one key.
pub(super) proof fn lemma_one_key(
    w: World,
    by: means_as::Keyed,
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    rows: Tuples,
)
    requires
        by.terms.len() == keys.len(),
        by.missing is None || by.missing == Some(means_as::Choice::Set(MissingKey::Same)),
        by.list == means_as::Choice::Set(ListKey::Whole),
        forall|i: int| 0 <= i < rows.len() ==> is_good(q, t, keys)(#[trigger] rows[i].row),
    ensures
        keys_one(
            keys_by(w.env, by, key_values(q, t, keys)),
            rows,
            rows.map_values(|one: opentide_semantics::env::Tuple| key_values(q, t, keys)(one.row)),
        ),
{
    let values = key_values(q, t, keys);
    let of = keys_by(w.env, by, values);
    assert forall|i: int| 0 <= i < rows.len() implies of((#[trigger] rows[i]).row) == seq![
        values(rows[i].row),
    ] by {
        let row = rows[i].row;
        let mine = values(row);
        assert forall|k: int| 0 <= k < mine.len() implies one(#[trigger] mine[k]) == mine[k] by {
            lemma_key_value(q, t, keys, row, k);
        }
        assert(ones(mine) =~= mine);
        lemma_one_key_in(mine);
    }
}

/// The rows that such a `group` gives of some rows are what the stage gives of them.
pub(super) proof fn lemma_told_rows(
    q: Asked,
    t: Tabled,
    s: Stage,
    u: Tabled,
    w: World,
    by: spec_fn(Record) -> Seq<Seq<Value>>,
    own: Seq<means_as::Aggregate>,
    rows: Tuples,
    groups: Seq<Group>,
    said: Seq<Seq<Value>>,
    out: Tuples,
)
    requires
        s.is is Summarize,
        u.stored == Map::<Text, Text>::empty(),
        u.columns == group_columns(q, t, keys_of(s), aggregates_of(s)),
        covers_groups(q, t, keys_of(s), aggregates_of(s)),
        own.len() == aggregates_of(s).len(),
        forall|k: int|
            0 <= k < own.len() ==> (#[trigger] own[k]).name == all_names(
                keys_of(s),
                aggregates_of(s),
            )[keys_of(s).len() + k],
        forall|i: int| 0 <= i < rows.len() ==> is_good(q, t, keys_of(s))(#[trigger] rows[i].row),
        forall|i: int, k: int|
            0 <= i < rows.len() && 0 <= k < keys_of(s).len() ==> value(
                on_row(q, t, rows[i].row),
                item_value(keys_of(s)[k]),
            )(Ok(#[trigger] key_values(q, t, keys_of(s))(rows[i].row)[k])),
        keys_one(
            by,
            rows,
            rows.map_values(
                |one: opentide_semantics::env::Tuple| key_values(q, t, keys_of(s))(one.row),
            ),
        ),
        if rows.len() == 0 && keys_of(s).len() == 0 {
            groups == seq![Group { values: Seq::empty(), rows: Seq::empty() }]
        } else {
            is_grouped(rows, by, groups)
        },
        out.len() == groups.len(),
        said.len() == groups.len(),
        forall|g: int| 0 <= g < groups.len() ==> (#[trigger] said[g]).len() == own.len(),
        forall|g: int, k: int|
            0 <= g < groups.len() && 0 <= k < own.len() ==> may_say(
                q,
                t,
                aggregates_of(s)[k],
                rows_at(bare_rows(rows), groups[g].rows),
                #[trigger] said[g][k],
            ),
        forall|g: int, k: int|
            0 <= g < groups.len() && 0 <= k < own.len() && item_type(
                on_row(q, t, Seq::empty()),
                aggregates_of(s)[k],
            ) == Type::Str ==> !(one(#[trigger] said[g][k]) is Missing),
        forall|g: int|
            0 <= g < groups.len() ==> (#[trigger] out[g]).row == told_row(
                all_names(keys_of(s), aggregates_of(s)).take(keys_of(s).len() as int),
                own,
                groups[g],
                said[g],
            ),
    ensures
        summaries(q, t, s, all_names(keys_of(s), aggregates_of(s)))(bare_rows(rows))(
            Ok(bare_rows(out)),
        ),
        all_fit(q, u, bare_rows(out)),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let names = all_names(keys, aggs);
    let values = key_values(q, t, keys);
    let keyed = rows.map_values(|one: opentide_semantics::env::Tuple| values(one.row));
    let all = bare_rows(rows);
    let members = members_of(groups);
    if keys.len() > 0 {
        lemma_grouping(by, rows, keyed, keys.len(), groups);
    } else {
        lemma_one_group(by, rows, keyed, groups);
    }
    assert forall|i: int, k: int| 0 <= i < all.len() && 0 <= k < keys.len() implies value(
        on_row(q, t, all[i]),
        item_value(keys[k]),
    )(Ok(#[trigger] keyed[i][k])) by {
        assert(all[i] == rows[i].row);
        assert(keyed[i][k] == values(rows[i].row)[k]);
    }
    assert forall|g: int, k: int| 0 <= g < members.len() && 0 <= k < aggs.len() implies may_say(
        q,
        t,
        aggs[k],
        rows_at(all, members[g]),
        #[trigger] said[g][k],
    ) by {
        assert(members[g] == groups[g].rows);
    }
    assert forall|g: int| 0 <= g < members.len() implies #[trigger] bare_rows(out)[g]
        == summary_row(names, row_values(keyed, members[g], said[g]), names.len()) && fits_row(
        q,
        u,
        bare_rows(out)[g],
    ) by {
        if groups[g].rows.len() > 0 {
            lemma_members(by, rows, keyed, groups, g);
        } else {
            lemma_no_member(
                keyed.map_values(|of: Seq<Value>| as_fates(of)),
                keys.len() > 0,
                members,
                g,
            );
        }
        lemma_told_row(q, t, s, u, own, rows, keyed, groups[g], said[g], out[g].row);
    }
    lemma_sums_up(q, t, s, all, keyed, members, said, bare_rows(out));
}

/// The row of a group: its key under these names, and what the aggregates say of it under each of
/// the others.
pub(super) open spec fn told_row(
    names: Seq<Text>,
    own: Seq<means_as::Aggregate>,
    of: Group,
    said: Seq<Value>,
) -> Record {
    over(
        over(Seq::empty(), Seq::new(names.len(), |c: int| (names[c], with_ints(of.values[c])))),
        Seq::new(own.len(), |k: int| (own[k].name, said[k])),
    )
}

/// It is the row that the stage gives the group.
pub(super) proof fn lemma_told_row(
    q: Asked,
    t: Tabled,
    s: Stage,
    u: Tabled,
    own: Seq<means_as::Aggregate>,
    rows: Tuples,
    keyed: Seq<Seq<Value>>,
    of: Group,
    said: Seq<Value>,
    row: Record,
)
    requires
        s.is is Summarize,
        u.stored == Map::<Text, Text>::empty(),
        u.columns == group_columns(q, t, keys_of(s), aggregates_of(s)),
        covers_groups(q, t, keys_of(s), aggregates_of(s)),
        own.len() == aggregates_of(s).len(),
        forall|k: int|
            0 <= k < own.len() ==> (#[trigger] own[k]).name == all_names(
                keys_of(s),
                aggregates_of(s),
            )[keys_of(s).len() + k],
        said.len() == own.len(),
        forall|k: int|
            0 <= k < own.len() && item_type(on_row(q, t, Seq::empty()), aggregates_of(s)[k])
                == Type::Str ==> !(one(#[trigger] said[k]) is Missing),
        keyed.len() == rows.len(),
        forall|i: int| 0 <= i < rows.len() ==> is_good(q, t, keys_of(s))(#[trigger] rows[i].row),
        forall|i: int|
            0 <= i < rows.len() ==> #[trigger] keyed[i] == key_values(q, t, keys_of(s))(
                rows[i].row,
            ),
        forall|i: int, k: int|
            0 <= i < rows.len() && 0 <= k < keys_of(s).len() ==> value(
                on_row(q, t, rows[i].row),
                item_value(keys_of(s)[k]),
            )(Ok(#[trigger] key_values(q, t, keys_of(s))(rows[i].row)[k])),
        if of.rows.len() > 0 {
            0 <= of.rows[0] < rows.len() && of.values == keyed[of.rows[0]]
        } else {
            keys_of(s).len() == 0
        },
        row == told_row(
            all_names(keys_of(s), aggregates_of(s)).take(keys_of(s).len() as int),
            own,
            of,
            said,
        ),
    ensures
        ({
            let names = all_names(keys_of(s), aggregates_of(s));
            &&& row == summary_row(names, row_values(keyed, of.rows, said), names.len())
            &&& fits_row(q, u, row)
        }),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let names = all_names(keys, aggs);
    let few = names.take(keys.len() as int);
    let mine = if of.rows.len() > 0 {
        keyed[of.rows[0]]
    } else {
        Seq::empty()
    };
    let others = Seq::new(own.len(), |k: int| own[k].name);
    assert(mine.len() == keys.len());
    let a = Seq::new(few.len(), |c: int| (few[c], with_ints(of.values[c])));
    let b = Seq::new(own.len(), |k: int| (own[k].name, said[k]));
    assert(a =~= Seq::new(mine.len(), |c: int| (names[c], with_ints(mine[c]))));
    assert(b =~= Seq::new(said.len(), |k: int| (others[k], said[k])));
    assert forall|c: int| 0 <= c < mine.len() implies one(#[trigger] mine[c]) == mine[c]
        && with_ints(mine[c]) == mine[c] && (type_of(
        on_row(q, t, Seq::empty()),
        item_value(keys[c]),
    ) == Type::Str ==> !(mine[c] is Missing)) by {
        let i = of.rows[0];
        lemma_key_value(q, t, keys, rows[i].row, c);
        assert(mine[c] == key_values(q, t, keys)(rows[i].row)[c]);
        assert(value(on_row(q, t, rows[i].row), item_value(keys[c]))(Ok(mine[c])));
    }
    lemma_row_made(names, mine, said, others, row);
    assert(row_values(keyed, of.rows, said) == mine + said);
    assert forall|c: int|
        0 <= c < names.len() && (#[trigger] u.columns[c]).1 == Type::Str implies !(one(
        (mine + said)[c],
    ) is Missing) by {
        if c >= keys.len() {
            let k = c - keys.len();
            assert(u.columns[c].1 == item_type(on_row(q, t, Seq::empty()), aggs[k]));
            assert((mine + said)[c] == said[k]);
        }
    }
    lemma_row_fits(q, u, names, mine + said);
}

/// An aggregate is given values of a type that suits it, and gives a text only of texts.
proof fn lemma_suited(q: Asked, t: Tabled, s: Stage, n: int)
    requires
        covers_groups(q, t, keys_of(s), aggregates_of(s)),
        0 <= n < aggregates_of(s).len(),
    ensures
        item_type(on_row(q, t, Seq::empty()), aggregates_of(s)[n]) == Type::Str ==> reads_ty(
            q,
            t,
            item_value(aggregates_of(s)[n]),
        ) == Type::Str && gives_read(said(item_value(aggregates_of(s)[n]))->0.which),
        has_values(on_row(q, t, Seq::empty()), keys_of(s), item_value(aggregates_of(s)[n])),
        fits_type(
            said(item_value(aggregates_of(s)[n]))->0.which,
            read_type(on_row(q, t, Seq::empty()), item_value(aggregates_of(s)[n])),
        ),
{
    let items = aggregates_of(s);
    let shape = on_row(q, t, Seq::empty());
    let e = item_value(items[n]);
    let row = choose|row: Record|
        fits_row(q, t, row) && #[trigger] covers_row(on_row(q, t, row), shape, keys_of(s), items);
    assert(values_in(items)[n] == e);
    assert(covers_call(on_row(q, t, row), shape, values_in(items)[n]));
    assert(aggregate_name(items[n]) is Some);
    lemma_covered_said(items[n]);
    if let Some(x) = read_of(e) {
        assert(covers_read(on_row(q, t, row), shape, said(e)->0.which, x));
    }
}

/// What the aggregates of the module read, each of a row that is covered.
proof fn lemma_calls_read(
    k0: Kql,
    row0: Row,
    mid: Kql,
    row1: Row,
    rowb: Row,
    after: Kql,
    row2: Row,
    q: Asked,
    t: Tabled,
    s: Stage,
    made: Seq<(Term, Type)>,
    calls: Seq<Made>,
    aggs: Seq<formal::Json>,
    w: World,
    own: Seq<means_as::Aggregate>,
    at: Scope,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    whole: Seq<Option<spec_fn(Record) -> bool>>,
)
    requires
        walks_terms(k0, row0, mid, row1, values_in(keys_of(s)), made),
        walks_calls(mid, rowb, after, row2, values_in(aggregates_of(s)), calls),
        reads_table(k0, row0, q, t),
        same_table(row0, rowb),
        had_room(k0, after),
        made.len() == keys_of(s).len(),
        are_aggs(
            aggs,
            all_names(keys_of(s), aggregates_of(s)).skip(made.len() as int),
            values_in(aggregates_of(s)),
            calls,
        ),
        crate::kql::frame::plans_said(after.s.named(), w),
        sees(q, w),
        bare(at),
        own.len() == aggs.len(),
        forall|k: int| 0 <= k < aggs.len() ==> says_aggregate(aggs[k], #[trigger] own[k]),
        tells_groups(keys_of(s), aggregates_of(s)),
        read.len() == own.len(),
        forall|k: int|
            0 <= k < own.len() ==> #[trigger] read[k] == reads_what(
                q,
                t,
                item_value(aggregates_of(s)[k]),
            ),
        whole.len() == own.len(),
        forall|k: int|
            0 <= k < own.len() ==> #[trigger] whole[k] == reads_where(
                q,
                t,
                item_value(aggregates_of(s)[k]),
            ),
    ensures
        read_given(w, own, at, read, whole, is_covered(q, t, keys_of(s), aggregates_of(s))),
        forall|k: int|
            0 <= k < own.len() ==> (#[trigger] own[k]).name == all_names(
                keys_of(s),
                aggregates_of(s),
            )[keys_of(s).len() + k] && is_read(own[k], item_value(aggregates_of(s)[k]), calls[k]),
{
    let (keys, items) = (keys_of(s), aggregates_of(s));
    let names = all_names(keys, items);
    let good = is_covered(q, t, keys, items);
    let kept = is_good(q, t, keys);
    let rest = names.skip(made.len() as int);
    assert forall|k: int| 0 <= k < own.len() implies (#[trigger] own[k]).name == names[keys.len()
        + k] && is_read(own[k], item_value(items[k]), calls[k]) && is_whole(
        calls[k],
        item_value(items[k]),
    ) by {
        assert(says_aggregate(aggs[k], own[k]));
        assert(values_in(items)[k] == item_value(items[k]));
        assert(is_whole(calls[k], values_in(items)[k]));
        assert(is_agg(aggs[k], rest[k], values_in(items)[k], calls[k]));
        assert(aggregate_name(items[k]) is Some);
        lemma_covered_said(items[k]);
        lemma_agg_read(aggs[k], rest[k], item_value(items[k]), calls[k], own[k]);
    }
    assert forall|k: int| 0 <= k < own.len() implies crate::told::groups::is_bare(#[trigger] own[k])
        && (own[k].condition is None <==> whole[k] is None) && (own[k].of is None
        <==> read[k] is None) && (own[k].of is None ==> own[k].agg is Count) by {
        assert(aggregate_name(items[k]) is Some);
        lemma_covered_said(items[k]);
        assert(is_read(own[k], item_value(items[k]), calls[k]));
    }
    assert forall|here: Scope, k: int|
        #![trigger within(here, at), own[k]]
        within(here, at) && good(here.row) && 0 <= k < own.len() implies (
    own[k].condition matches Some(c) ==> tells(w, c, here, (whole[k]->Some_0)(here.row))) && (
    own[k].of matches Some(x) ==> term_gives(w, x, here, (read[k]->Some_0)(here.row))) by {
        let e = item_value(items[k]);
        assert(is_read(own[k], e, calls[k]));
        assert(kept(here.row));
        lemma_keys_mean(k0, row0, mid, row1, keys, made, q, t, here.row, w, here);
        crate::kql::staged::lemma_reads_on(k0, mid, row0, rowb, q, t);
        lemma_calls_mean(mid, rowb, after, row2, items, calls, q, t, here.row, w, here);
        crate::kql::frame::lemma_fewer_plans(mid.s.named(), after.s.named(), w);
        assert(values_in(items)[k] == e);
        assert(covers_call(
            on_row(q, t, here.row),
            on_row(q, t, Seq::empty()),
            values_in(items)[k],
        ));
        assert(means_call(calls[k], on_row(q, t, here.row), w, here, values_in(items)[k]));
        if let Some(c) = own[k].condition {
            lemma_test_tells(q, t, e, calls[k], w, here, c);
        }
        if let Some(x) = own[k].of {
            lemma_value_given(q, t, e, calls[k], w, here, x);
        }
    }
}

/// What the query means by the keys and the aggregates at each row that comes.
proof fn lemma_rows_read(
    k0: Kql,
    row0: Row,
    mid: Kql,
    row1: Row,
    rowb: Row,
    after: Kql,
    row2: Row,
    q: Asked,
    t: Tabled,
    s: Stage,
    made: Seq<(Term, Type)>,
    calls: Seq<Made>,
    w: World,
    by: means_as::Keyed,
    own: Seq<means_as::Aggregate>,
    at: Scope,
    rows: Tuples,
)
    requires
        walks_terms(k0, row0, mid, row1, values_in(keys_of(s)), made),
        walks_calls(mid, rowb, after, row2, values_in(aggregates_of(s)), calls),
        reads_table(k0, row0, q, t),
        same_table(row0, rowb),
        had_room(k0, after),
        made.len() == keys_of(s).len(),
        crate::kql::frame::plans_said(after.s.named(), w),
        sees(q, w),
        bare(at),
        by.terms.len() == made.len(),
        forall|k: int|
            0 <= k < made.len() ==> says_term(made[k].0.formal(), #[trigger] by.terms[k]),
        own.len() == aggregates_of(s).len(),
        forall|k: int|
            0 <= k < own.len() ==> is_read(
                #[trigger] own[k],
                item_value(aggregates_of(s)[k]),
                calls[k],
            ),
        forall|i: int|
            0 <= i < rows.len() ==> is_covered(q, t, keys_of(s), aggregates_of(s))(
                #[trigger] rows[i].row,
            ),
    ensures
        forall|i: int, n: int|
            0 <= i < rows.len() && 0 <= n < keys_of(s).len() ==> value(
                on_row(q, t, rows[i].row),
                item_value(keys_of(s)[n]),
            )(Ok(#[trigger] key_values(q, t, keys_of(s))(rows[i].row)[n])),
        forall|i: int, n: int|
            #![trigger rows[i], aggregates_of(s)[n]]
            0 <= i < rows.len() && 0 <= n < aggregates_of(s).len() ==> has_its_own(
                q,
                t,
                item_value(aggregates_of(s)[n]),
                rows[i].row,
            ),
{
    let (keys, items) = (keys_of(s), aggregates_of(s));
    let shape = on_row(q, t, Seq::empty());
    assert forall|i: int, n: int| 0 <= i < rows.len() && 0 <= n < keys.len() implies value(
        on_row(q, t, rows[i].row),
        item_value(keys[n]),
    )(Ok(#[trigger] key_values(q, t, keys)(rows[i].row)[n])) by {
        let here = at.on(i as nat, rows[i].row);
        assert(is_good(q, t, keys)(rows[i].row));
        lemma_keys_mean(k0, row0, mid, row1, keys, made, q, t, here.row, w, here);
        crate::kql::staged::lemma_reads_on(k0, mid, row0, rowb, q, t);
        lemma_calls_mean(mid, rowb, after, row2, items, calls, q, t, here.row, w, here);
        crate::kql::frame::lemma_fewer_plans(mid.s.named(), after.s.named(), w);
        lemma_key_given(q, t, keys, made, w, here, by.terms[n], n);
    }
    assert forall|i: int, n: int|
        #![trigger rows[i], items[n]]
        0 <= i < rows.len() && 0 <= n < items.len() implies has_its_own(
        q,
        t,
        item_value(items[n]),
        rows[i].row,
    ) by {
        let here = at.on(i as nat, rows[i].row);
        let e = item_value(items[n]);
        assert(is_good(q, t, keys)(rows[i].row));
        lemma_keys_mean(k0, row0, mid, row1, keys, made, q, t, here.row, w, here);
        crate::kql::staged::lemma_reads_on(k0, mid, row0, rowb, q, t);
        lemma_calls_mean(mid, rowb, after, row2, items, calls, q, t, here.row, w, here);
        crate::kql::frame::lemma_fewer_plans(mid.s.named(), after.s.named(), w);
        assert(values_in(items)[n] == e);
        assert(covers_call(on_row(q, t, here.row), shape, values_in(items)[n]));
        assert(is_whole(calls[n], values_in(items)[n]));
        assert(means_call(calls[n], on_row(q, t, here.row), w, here, values_in(items)[n]));
        assert(is_read(own[n], e, calls[n]));
        if let Some(c) = own[n].condition {
            lemma_test_tells(q, t, e, calls[n], w, here, c);
        }
        if let Some(x) = own[n].of {
            lemma_value_given(q, t, e, calls[n], w, here, x);
        }
    }
}

/// What is so of each row and aggregate is so of each row for one of them.
proof fn lemma_own_of(q: Asked, t: Tabled, rows: Tuples, items: Seq<Item>, n: int)
    requires
        0 <= n < items.len(),
        forall|i: int, n: int|
            #![trigger rows[i], items[n]]
            0 <= i < rows.len() && 0 <= n < items.len() ==> has_its_own(
                q,
                t,
                item_value(items[n]),
                rows[i].row,
            ),
    ensures
        forall|i: int|
            0 <= i < rows.len() ==> has_its_own(
                q,
                t,
                item_value(items[n]),
                (#[trigger] rows[i]).row,
            ),
{
    let it = items[n];
}

/// Whether the stage may say of some rows what is made of this value after the group, and the
/// value is one that it can be made of.
spec fn says_well(q: Asked, t: Tabled, s: Stage, n: int, rows: Seq<Record>, v: Value) -> bool {
    let it = aggregates_of(s)[n];
    let e = item_value(it);
    &&& may_say(q, t, it, rows, finish_of(q, t, e, v))
    &&& item_type(on_row(q, t, Seq::empty()), it) == Type::Str ==> !(one(
        finish_of(q, t, e, v),
    ) is Missing)
    &&& is_ready(said(e)->0.which, reads_ty(q, t, e), v)
}

/// What one aggregate gives of a group is what the stage may say of it.
proof fn lemma_one_given(
    q: Asked,
    t: Tabled,
    s: Stage,
    made: Made,
    w: World,
    few: Seq<Text>,
    own: Seq<means_as::Aggregate>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    whole: Seq<Option<spec_fn(Record) -> bool>>,
    rows: Tuples,
    of: Group,
    out: opentide_semantics::env::Tuple,
    n: int,
)
    requires
        covers_groups(q, t, keys_of(s), aggregates_of(s)),
        sees(q, w),
        0 <= n < own.len(),
        own.len() == aggregates_of(s).len(),
        read[n] == reads_what(q, t, item_value(aggregates_of(s)[n])),
        whole[n] == reads_where(q, t, item_value(aggregates_of(s)[n])),
        is_read(own[n], item_value(aggregates_of(s)[n]), made),
        made_ty(made) == reads_ty(q, t, item_value(aggregates_of(s)[n])),
        is_whole(made, item_value(aggregates_of(s)[n])),
        forall|i: int|
            0 <= i < rows.len() ==> has_its_own(
                q,
                t,
                item_value(aggregates_of(s)[n]),
                (#[trigger] rows[i]).row,
            ),
        forall|i: int| 0 <= i < of.rows.len() ==> 0 <= #[trigger] of.rows[i] < rows.len(),
        keys_of(s).len() > 0 ==> of.rows.len() > 0,
        is_row_given(w.env, rows, few, own, read, whole, of, out),
    ensures
        says_well(
            q,
            t,
            s,
            n,
            rows_at(bare_rows(rows), of.rows),
            values_told(w, rows, few, own, read, whole, of, out)[n],
        ),
{
    lemma_values_told(w, rows, few, own, read, whole, of, out);
    let v = values_told(w, rows, few, own, read, whole, of, out)[n];
    lemma_groups_said(q, t, s, w, rows, own[n], made, n, of.rows, v);
}

/// The rows of the groups with what is set after them are what the stage gives.
proof fn lemma_last_rows(
    q: Asked,
    t: Tabled,
    s: Stage,
    w: World,
    by: spec_fn(Record) -> Seq<Seq<Value>>,
    own: Seq<means_as::Aggregate>,
    rows: Tuples,
    groups: Seq<Group>,
    told: Seq<Seq<Value>>,
    out: Tuples,
    from: Seq<int>,
)
    requires
        s.is is Summarize,
        picks_ends(q, t, s, from),
        covers_groups(q, t, keys_of(s), aggregates_of(s)),
        own.len() == aggregates_of(s).len(),
        forall|k: int| 0 <= k < own.len() ==> (#[trigger] own[k]).name == own_at(s, k),
        forall|i: int| 0 <= i < rows.len() ==> is_good(q, t, keys_of(s))(#[trigger] rows[i].row),
        forall|i: int, k: int|
            0 <= i < rows.len() && 0 <= k < keys_of(s).len() ==> value(
                on_row(q, t, rows[i].row),
                item_value(keys_of(s)[k]),
            )(Ok(#[trigger] key_values(q, t, keys_of(s))(rows[i].row)[k])),
        keys_one(
            by,
            rows,
            rows.map_values(
                |one: opentide_semantics::env::Tuple| key_values(q, t, keys_of(s))(one.row),
            ),
        ),
        if rows.len() == 0 && keys_of(s).len() == 0 {
            groups == seq![Group { values: Seq::empty(), rows: Seq::empty() }]
        } else {
            is_grouped(rows, by, groups)
        },
        out.len() == groups.len(),
        told.len() == groups.len(),
        forall|g: int| 0 <= g < groups.len() ==> (#[trigger] told[g]).len() == own.len(),
        forall|g: int, n: int|
            0 <= g < groups.len() && 0 <= n < own.len() ==> says_well(
                q,
                t,
                s,
                n,
                rows_at(bare_rows(rows), groups[g].rows),
                #[trigger] told[g][n],
            ),
        forall|g: int|
            0 <= g < groups.len() ==> (#[trigger] out[g]).row == told_row(
                all_names(keys_of(s), aggregates_of(s)).take(keys_of(s).len() as int),
                own,
                groups[g],
                told[g],
            ),
    ensures
        forall|g: int| 0 <= g < out.len() ==> can_end(q, t, s, from)((#[trigger] out[g]).row),
        forall|last: Tuples| #[trigger]
            is_ended(q, t, s, from, out, last) ==> summaries(
                q,
                t,
                s,
                all_names(keys_of(s), aggregates_of(s)),
            )(bare_rows(rows))(Ok(bare_rows(last))) && all_fit(
                q,
                after_stage(q, t, s),
                bare_rows(last),
            ),
{
    let (keys, items) = (keys_of(s), aggregates_of(s));
    let few = all_names(keys, items).take(keys.len() as int);
    assert forall|g: int| 0 <= g < groups.len() implies can_end(q, t, s, from)(
        (#[trigger] out[g]).row,
    ) && over(out[g].row, ends_of(q, t, s, from, out[g].row)) == told_row(
        few,
        own,
        groups[g],
        ended(q, t, s, told[g]),
    ) by {
        assert forall|k: int| 0 <= k < own.len() implies is_ready(
            said(item_value(items[k]))->0.which,
            reads_ty(q, t, item_value(items[k])),
            #[trigger] told[g][k],
        ) by {
            assert(says_well(q, t, s, k, rows_at(bare_rows(rows), groups[g].rows), told[g][k]));
        }
        lemma_ended_row(q, t, s, own, from, groups[g], told[g], out[g].row);
    }
    assert forall|last: Tuples| #[trigger] is_ended(q, t, s, from, out, last) implies summaries(
        q,
        t,
        s,
        all_names(keys, items),
    )(bare_rows(rows))(Ok(bare_rows(last))) && all_fit(
        q,
        after_stage(q, t, s),
        bare_rows(last),
    ) by {
        lemma_last_row(q, t, s, w, by, own, rows, groups, told, out, from, last);
    }
}

/// What each group's aggregates end with is what their calls may say.
proof fn lemma_ends_say(
    q: Asked,
    t: Tabled,
    s: Stage,
    own: Seq<means_as::Aggregate>,
    rows: Tuples,
    groups: Seq<Group>,
    told: Seq<Seq<Value>>,
    after: Seq<Seq<Value>>,
)
    requires
        own.len() == aggregates_of(s).len(),
        told.len() == groups.len(),
        after == Seq::new(groups.len(), |g: int| ended(q, t, s, told[g])),
        forall|g: int| 0 <= g < groups.len() ==> (#[trigger] told[g]).len() == own.len(),
        forall|g: int, n: int|
            0 <= g < groups.len() && 0 <= n < own.len() ==> says_well(
                q,
                t,
                s,
                n,
                rows_at(bare_rows(rows), groups[g].rows),
                #[trigger] told[g][n],
            ),
    ensures
        forall|g: int, n: int|
            0 <= g < groups.len() && 0 <= n < own.len() ==> may_say(
                q,
                t,
                aggregates_of(s)[n],
                rows_at(bare_rows(rows), groups[g].rows),
                #[trigger] after[g][n],
            ) && (item_type(on_row(q, t, Seq::empty()), aggregates_of(s)[n]) == Type::Str ==> !(one(
                after[g][n],
            ) is Missing)),
{
    let items = aggregates_of(s);
    assert forall|g: int, n: int| 0 <= g < groups.len() && 0 <= n < own.len() implies may_say(
        q,
        t,
        items[n],
        rows_at(bare_rows(rows), groups[g].rows),
        #[trigger] after[g][n],
    ) && (item_type(on_row(q, t, Seq::empty()), items[n]) == Type::Str ==> !(one(
        after[g][n],
    ) is Missing)) by {
        assert(says_well(q, t, s, n, rows_at(bare_rows(rows), groups[g].rows), told[g][n]));
    }
}

/// The same of some rows.
proof fn lemma_last_row(
    q: Asked,
    t: Tabled,
    s: Stage,
    w: World,
    by: spec_fn(Record) -> Seq<Seq<Value>>,
    own: Seq<means_as::Aggregate>,
    rows: Tuples,
    groups: Seq<Group>,
    told: Seq<Seq<Value>>,
    out: Tuples,
    from: Seq<int>,
    last: Tuples,
)
    requires
        s.is is Summarize,
        picks_ends(q, t, s, from),
        covers_groups(q, t, keys_of(s), aggregates_of(s)),
        own.len() == aggregates_of(s).len(),
        forall|k: int| 0 <= k < own.len() ==> (#[trigger] own[k]).name == own_at(s, k),
        forall|i: int| 0 <= i < rows.len() ==> is_good(q, t, keys_of(s))(#[trigger] rows[i].row),
        forall|i: int, k: int|
            0 <= i < rows.len() && 0 <= k < keys_of(s).len() ==> value(
                on_row(q, t, rows[i].row),
                item_value(keys_of(s)[k]),
            )(Ok(#[trigger] key_values(q, t, keys_of(s))(rows[i].row)[k])),
        keys_one(
            by,
            rows,
            rows.map_values(
                |one: opentide_semantics::env::Tuple| key_values(q, t, keys_of(s))(one.row),
            ),
        ),
        if rows.len() == 0 && keys_of(s).len() == 0 {
            groups == seq![Group { values: Seq::empty(), rows: Seq::empty() }]
        } else {
            is_grouped(rows, by, groups)
        },
        out.len() == groups.len(),
        told.len() == groups.len(),
        forall|g: int| 0 <= g < groups.len() ==> (#[trigger] told[g]).len() == own.len(),
        forall|g: int, n: int|
            0 <= g < groups.len() && 0 <= n < own.len() ==> says_well(
                q,
                t,
                s,
                n,
                rows_at(bare_rows(rows), groups[g].rows),
                #[trigger] told[g][n],
            ),
        is_ended(q, t, s, from, out, last),
        forall|g: int|
            0 <= g < groups.len() ==> over(
                (#[trigger] out[g]).row,
                ends_of(q, t, s, from, out[g].row),
            ) == told_row(
                all_names(keys_of(s), aggregates_of(s)).take(keys_of(s).len() as int),
                own,
                groups[g],
                ended(q, t, s, told[g]),
            ),
    ensures
        summaries(q, t, s, all_names(keys_of(s), aggregates_of(s)))(bare_rows(rows))(
            Ok(bare_rows(last)),
        ),
        all_fit(q, after_stage(q, t, s), bare_rows(last)),
{
    let (keys, items) = (keys_of(s), aggregates_of(s));
    let few = all_names(keys, items).take(keys.len() as int);
    let after = Seq::new(groups.len(), |g: int| ended(q, t, s, told[g]));
    lemma_after(q, t, s);
    assert forall|g: int| 0 <= g < groups.len() implies (#[trigger] last[g]).row == told_row(
        few,
        own,
        groups[g],
        after[g],
    ) by {
        assert(out[g].row == out[g].row);
    }
    lemma_ends_say(q, t, s, own, rows, groups, told, after);
    lemma_told_rows(q, t, s, after_stage(q, t, s), w, by, own, rows, groups, after, last);
}

/// The row of one group is its key and what its aggregates give, each as the stage may say.
proof fn lemma_group_told(
    q: Asked,
    t: Tabled,
    s: Stage,
    calls: Seq<Made>,
    w: World,
    few: Seq<Text>,
    own: Seq<means_as::Aggregate>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    whole: Seq<Option<spec_fn(Record) -> bool>>,
    rows: Tuples,
    of: Group,
    out: opentide_semantics::env::Tuple,
)
    requires
        covers_groups(q, t, keys_of(s), aggregates_of(s)),
        sees(q, w),
        own.len() == aggregates_of(s).len(),
        calls.len() == own.len(),
        forall|k: int|
            0 <= k < calls.len() ==> made_ty(#[trigger] calls[k]) == reads_ty(
                q,
                t,
                item_value(aggregates_of(s)[k]),
            ),
        read == Seq::new(own.len(), |k: int| reads_what(q, t, item_value(aggregates_of(s)[k]))),
        whole == Seq::new(own.len(), |k: int| reads_where(q, t, item_value(aggregates_of(s)[k]))),
        forall|k: int|
            0 <= k < own.len() ==> is_read(
                #[trigger] own[k],
                item_value(aggregates_of(s)[k]),
                calls[k],
            ),
        forall|k: int|
            0 <= k < own.len() ==> is_whole(#[trigger] calls[k], item_value(aggregates_of(s)[k])),
        forall|i: int, n: int|
            #![trigger rows[i], aggregates_of(s)[n]]
            0 <= i < rows.len() && 0 <= n < aggregates_of(s).len() ==> has_its_own(
                q,
                t,
                item_value(aggregates_of(s)[n]),
                rows[i].row,
            ),
        forall|i: int| 0 <= i < of.rows.len() ==> 0 <= #[trigger] of.rows[i] < rows.len(),
        keys_of(s).len() > 0 ==> of.rows.len() > 0,
        is_row_given(w.env, rows, few, own, read, whole, of, out),
    ensures
        ({
            let told = values_told(w, rows, few, own, read, whole, of, out);
            &&& told.len() == own.len()
            &&& out.row == told_row(few, own, of, told)
            &&& forall|n: int|
                0 <= n < own.len() ==> says_well(
                    q,
                    t,
                    s,
                    n,
                    rows_at(bare_rows(rows), of.rows),
                    #[trigger] told[n],
                )
        }),
{
    lemma_values_told(w, rows, few, own, read, whole, of, out);
    let told = values_told(w, rows, few, own, read, whole, of, out);
    assert forall|n: int| 0 <= n < own.len() implies says_well(
        q,
        t,
        s,
        n,
        rows_at(bare_rows(rows), of.rows),
        #[trigger] told[n],
    ) by {
        lemma_own_of(q, t, rows, aggregates_of(s), n);
        assert(is_read(own[n], item_value(aggregates_of(s)[n]), calls[n]));
        assert(is_whole(calls[n], item_value(aggregates_of(s)[n])));
        lemma_one_given(q, t, s, calls[n], w, few, own, read, whole, rows, of, out, n);
    }
}

/// The rows that a `group` makes of such rows are what the stage gives of them.
#[verifier::spinoff_prover]
proof fn lemma_rows_given(
    q: Asked,
    t: Tabled,
    s: Stage,
    calls: Seq<Made>,
    w: World,
    by: means_as::Keyed,
    own: Seq<means_as::Aggregate>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    whole: Seq<Option<spec_fn(Record) -> bool>>,
    rows: Tuples,
    groups: Seq<Group>,
    out: Tuples,
    from: Seq<int>,
)
    requires
        s.is is Summarize,
        picks_ends(q, t, s, from),
        covers_groups(q, t, keys_of(s), aggregates_of(s)),
        sees(q, w),
        own.len() == aggregates_of(s).len(),
        calls.len() == own.len(),
        forall|k: int|
            0 <= k < calls.len() ==> made_ty(#[trigger] calls[k]) == reads_ty(
                q,
                t,
                item_value(aggregates_of(s)[k]),
            ),
        read == Seq::new(own.len(), |k: int| reads_what(q, t, item_value(aggregates_of(s)[k]))),
        whole == Seq::new(own.len(), |k: int| reads_where(q, t, item_value(aggregates_of(s)[k]))),
        forall|k: int|
            0 <= k < own.len() ==> (#[trigger] own[k]).name == all_names(
                keys_of(s),
                aggregates_of(s),
            )[keys_of(s).len() + k] && is_read(own[k], item_value(aggregates_of(s)[k]), calls[k]),
        forall|k: int|
            0 <= k < own.len() ==> is_whole(#[trigger] calls[k], item_value(aggregates_of(s)[k])),
        forall|i: int| 0 <= i < rows.len() ==> is_good(q, t, keys_of(s))(#[trigger] rows[i].row),
        forall|i: int, n: int|
            0 <= i < rows.len() && 0 <= n < keys_of(s).len() ==> value(
                on_row(q, t, rows[i].row),
                item_value(keys_of(s)[n]),
            )(Ok(#[trigger] key_values(q, t, keys_of(s))(rows[i].row)[n])),
        forall|i: int, n: int|
            #![trigger rows[i], aggregates_of(s)[n]]
            0 <= i < rows.len() && 0 <= n < aggregates_of(s).len() ==> has_its_own(
                q,
                t,
                item_value(aggregates_of(s)[n]),
                rows[i].row,
            ),
        keys_one(
            keys_by(w.env, by, key_values(q, t, keys_of(s))),
            rows,
            rows.map_values(
                |one: opentide_semantics::env::Tuple| key_values(q, t, keys_of(s))(one.row),
            ),
        ),
        if rows.len() == 0 && keys_of(s).len() == 0 {
            groups == seq![Group { values: Seq::empty(), rows: Seq::empty() }]
        } else {
            is_grouped(rows, keys_by(w.env, by, key_values(q, t, keys_of(s))), groups)
        },
        out.len() == groups.len(),
        forall|g: int|
            0 <= g < groups.len() ==> is_row_given(
                w.env,
                rows,
                all_names(keys_of(s), aggregates_of(s)).take(keys_of(s).len() as int),
                own,
                read,
                whole,
                groups[g],
                #[trigger] out[g],
            ),
    ensures
        forall|g: int| 0 <= g < out.len() ==> can_end(q, t, s, from)((#[trigger] out[g]).row),
        forall|last: Tuples| #[trigger]
            is_ended(q, t, s, from, out, last) ==> summaries(
                q,
                t,
                s,
                all_names(keys_of(s), aggregates_of(s)),
            )(bare_rows(rows))(Ok(bare_rows(last))) && all_fit(
                q,
                after_stage(q, t, s),
                bare_rows(last),
            ),
{
    let (keys, items) = (keys_of(s), aggregates_of(s));
    let few = all_names(keys, items).take(keys.len() as int);
    let values = key_values(q, t, keys);
    let told = Seq::new(
        groups.len(),
        |g: int| values_told(w, rows, few, own, read, whole, groups[g], out[g]),
    );
    assert forall|g: int| 0 <= g < groups.len() implies (#[trigger] out[g]).row == told_row(
        few,
        own,
        groups[g],
        told[g],
    ) && told[g].len() == own.len() && (forall|n: int|
        0 <= n < own.len() ==> says_well(
            q,
            t,
            s,
            n,
            rows_at(bare_rows(rows), groups[g].rows),
            #[trigger] told[g][n],
        )) by {
        lemma_members_are(w, by, values, rows, groups, g);
        lemma_group_told(q, t, s, calls, w, few, own, read, whole, rows, groups[g], out[g]);
    }
    assert forall|g: int| 0 <= g < groups.len() implies (#[trigger] told[g]).len() == own.len() by {
        assert(out[g].row == out[g].row);
    }
    assert forall|g: int, n: int| 0 <= g < groups.len() && 0 <= n < own.len() implies says_well(
        q,
        t,
        s,
        n,
        rows_at(bare_rows(rows), groups[g].rows),
        #[trigger] told[g][n],
    ) by {
        assert(out[g].row == out[g].row);
    }
    lemma_last_rows(q, t, s, w, keys_by(w.env, by, values), own, rows, groups, told, out, from);
}

/// The rows that the walk's `group` gives of some rows are what the stage gives of them.
proof fn lemma_out_given(
    k0: Kql,
    row0: Row,
    mid: Kql,
    row1: Row,
    rowb: Row,
    after: Kql,
    row2: Row,
    q: Asked,
    t: Tabled,
    s: Stage,
    made: Seq<(Term, Type)>,
    calls: Seq<Made>,
    w: World,
    by: means_as::Keyed,
    own: Seq<means_as::Aggregate>,
    at: Scope,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    whole: Seq<Option<spec_fn(Record) -> bool>>,
    rows: Tuples,
    groups: Seq<Group>,
    out: Tuples,
    from: Seq<int>,
)
    requires
        picks_ends(q, t, s, from),
        walks_terms(k0, row0, mid, row1, values_in(keys_of(s)), made),
        walks_calls(mid, rowb, after, row2, values_in(aggregates_of(s)), calls),
        reads_table(k0, row0, q, t),
        same_table(row0, rowb),
        had_room(k0, after),
        made.len() == keys_of(s).len(),
        forall|k: int|
            0 <= k < calls.len() ==> made_ty(#[trigger] calls[k]) == reads_ty(
                q,
                t,
                item_value(aggregates_of(s)[k]),
            ),
        crate::kql::frame::plans_said(after.s.named(), w),
        sees(q, w),
        bare(at),
        by.terms.len() == made.len(),
        forall|k: int|
            0 <= k < made.len() ==> says_term(made[k].0.formal(), #[trigger] by.terms[k]),
        own.len() == aggregates_of(s).len(),
        forall|k: int|
            0 <= k < own.len() ==> is_read(
                #[trigger] own[k],
                item_value(aggregates_of(s)[k]),
                calls[k],
            ),
        forall|i: int|
            0 <= i < rows.len() ==> is_covered(q, t, keys_of(s), aggregates_of(s))(
                #[trigger] rows[i].row,
            ),
        by.missing is None || by.missing == Some(means_as::Choice::Set(MissingKey::Same)),
        by.list == means_as::Choice::Set(ListKey::Whole),
        s.is is Summarize,
        covers_groups(q, t, keys_of(s), aggregates_of(s)),
        own.len() == aggregates_of(s).len(),
        calls.len() == own.len(),
        read == Seq::new(own.len(), |k: int| reads_what(q, t, item_value(aggregates_of(s)[k]))),
        whole == Seq::new(own.len(), |k: int| reads_where(q, t, item_value(aggregates_of(s)[k]))),
        forall|k: int|
            0 <= k < own.len() ==> (#[trigger] own[k]).name == all_names(
                keys_of(s),
                aggregates_of(s),
            )[keys_of(s).len() + k] && is_read(own[k], item_value(aggregates_of(s)[k]), calls[k]),
        forall|k: int|
            0 <= k < own.len() ==> is_whole(#[trigger] calls[k], item_value(aggregates_of(s)[k])),
        forall|i: int| 0 <= i < rows.len() ==> is_good(q, t, keys_of(s))(#[trigger] rows[i].row),
        if rows.len() == 0 && keys_of(s).len() == 0 {
            groups == seq![Group { values: Seq::empty(), rows: Seq::empty() }]
        } else {
            is_grouped(rows, keys_by(w.env, by, key_values(q, t, keys_of(s))), groups)
        },
        out.len() == groups.len(),
        forall|g: int|
            0 <= g < groups.len() ==> is_row_given(
                w.env,
                rows,
                all_names(keys_of(s), aggregates_of(s)).take(keys_of(s).len() as int),
                own,
                read,
                whole,
                groups[g],
                #[trigger] out[g],
            ),
    ensures
        forall|g: int| 0 <= g < out.len() ==> can_end(q, t, s, from)((#[trigger] out[g]).row),
        forall|last: Tuples| #[trigger]
            is_ended(q, t, s, from, out, last) ==> summaries(
                q,
                t,
                s,
                all_names(keys_of(s), aggregates_of(s)),
            )(bare_rows(rows))(Ok(bare_rows(last))) && all_fit(
                q,
                after_stage(q, t, s),
                bare_rows(last),
            ),
{
    lemma_one_key(w, by, q, t, keys_of(s), rows);
    lemma_rows_read(
        k0,
        row0,
        mid,
        row1,
        rowb,
        after,
        row2,
        q,
        t,
        s,
        made,
        calls,
        w,
        by,
        own,
        at,
        rows,
    );
    lemma_rows_given(q, t, s, calls, w, by, own, read, whole, rows, groups, out, from);
}

/// The walk knows which aggregates read texts, whatever rows there are.
pub(super) proof fn lemma_texts_known(
    k0: Kql,
    row0: Row,
    mid: Kql,
    row1: Row,
    rowb: Row,
    after: Kql,
    row2: Row,
    q: Asked,
    t: Tabled,
    s: Stage,
    made: Seq<(Term, Type)>,
    calls: Seq<Made>,
    w: World,
)
    requires
        covers_groups(q, t, keys_of(s), aggregates_of(s)),
        walks_terms(k0, row0, mid, row1, values_in(keys_of(s)), made),
        walks_calls(mid, rowb, after, row2, values_in(aggregates_of(s)), calls),
        same_table(row0, rowb),
        reads_table(k0, row0, q, t),
        had_room(k0, after),
        crate::kql::frame::plans_said(after.s.named(), w),
        sees(q, w),
    ensures
        forall|k: int|
            0 <= k < calls.len() ==> made_ty(#[trigger] calls[k]) == reads_ty(
                q,
                t,
                item_value(aggregates_of(s)[k]),
            ),
{
    let (keys, items) = (keys_of(s), aggregates_of(s));
    let shape = on_row(q, t, Seq::empty());
    let row = choose|row: Record|
        fits_row(q, t, row) && #[trigger] covers_row(on_row(q, t, row), shape, keys, items);
    let here = Scope {
        row,
        of: Map::empty(),
        params: Map::empty(),
        elements: Map::empty(),
        site: opentide_semantics::env::Site { run: arbitrary(), way: Seq::empty() },
    };
    lemma_keys_mean(k0, row0, mid, row1, keys, made, q, t, row, w, here);
    crate::kql::staged::lemma_reads_on(k0, mid, row0, rowb, q, t);
    lemma_calls_mean(mid, rowb, after, row2, items, calls, q, t, row, w, here);
    crate::kql::frame::lemma_fewer_plans(mid.s.named(), after.s.named(), w);
    assert forall|k: int| 0 <= k < calls.len() implies made_ty(#[trigger] calls[k]) == reads_ty(
        q,
        t,
        item_value(items[k]),
    ) by {
        let e = item_value(items[k]);
        assert(values_in(items)[k] == e);
        assert(is_whole(calls[k], values_in(items)[k]));
        assert(means_call(calls[k], on_row(q, t, row), w, here, values_in(items)[k]));
        assert(covers_call(on_row(q, t, row), shape, values_in(items)[k]));
        if let Some(x) = read_of(e) {
            assert(covers_read(on_row(q, t, row), shape, said(e)->0.which, x));
            assert(crate::kql::frame::means_term(calls[k].value->0, on_row(q, t, row), w, here, x));
        }
    }
}

/// Such a `group` gives what the stage allows, at one place, once the columns after it are made.
pub(super) proof fn lemma_groups_here(
    k0: Kql,
    row0: Row,
    mid: Kql,
    row1: Row,
    rowb: Row,
    after: Kql,
    row2: Row,
    q: Asked,
    t: Tabled,
    s: Stage,
    made: Seq<(Term, Type)>,
    calls: Seq<Made>,
    aggs: Seq<formal::Json>,
    w: World,
    p: means_as::Plan,
    at: Scope,
    from: Seq<int>,
)
    requires
        s.is is Summarize,
        picks_ends(q, t, s, from),
        covers_groups(q, t, keys_of(s), aggregates_of(s)),
        walks_terms(k0, row0, mid, row1, values_in(keys_of(s)), made),
        walks_calls(mid, rowb, after, row2, values_in(aggregates_of(s)), calls),
        same_table(row0, rowb),
        reads_table(k0, row0, q, t),
        had_room(k0, after),
        made.len() == keys_of(s).len(),
        are_aggs(
            aggs,
            all_names(keys_of(s), aggregates_of(s)).skip(made.len() as int),
            values_in(aggregates_of(s)),
            calls,
        ),
        crate::kql::frame::plans_said(after.s.named(), w),
        sees(q, w),
        stood(t, at),
        is_told(p, all_names(keys_of(s), aggregates_of(s)), made, aggs),
        p matches means_as::Plan::Group { input, .. } && gives_so(q, t, w, *input, at.part(0)),
    ensures
        ends_allowed(q, t, s, from, table(w, p, at)),
{
    let (keys, items) = (keys_of(s), aggregates_of(s));
    let names = all_names(keys, items);
    let shape = on_row(q, t, Seq::empty());
    let values = key_values(q, t, keys);
    let good = is_covered(q, t, keys, items);
    let kept = is_good(q, t, keys);
    lemma_after(q, t, s);
    if let means_as::Plan::Group { input, names: said, keys: by, aggs: own, on_empty, .. } = p {
        let read = Seq::new(own.len(), |k: int| reads_what(q, t, item_value(items[k])));
        let whole = Seq::new(own.len(), |k: int| reads_where(q, t, item_value(items[k])));
        lemma_texts_known(k0, row0, mid, row1, rowb, after, row2, q, t, s, made, calls, w);
        lemma_calls_read(
            k0,
            row0,
            mid,
            row1,
            rowb,
            after,
            row2,
            q,
            t,
            s,
            made,
            calls,
            aggs,
            w,
            own,
            at,
            read,
            whole,
        );
        assert forall|here: Scope, n: int|
            within(here, at) && good(here.row) && 0 <= n
                < by.terms.len() implies #[trigger] term_gives(
            w,
            by.terms[n],
            here,
            values(here.row)[n],
        ) by {
            assert(kept(here.row));
            lemma_keys_mean(k0, row0, mid, row1, keys, made, q, t, here.row, w, here);
            crate::kql::staged::lemma_reads_on(k0, mid, row0, rowb, q, t);
            lemma_calls_mean(mid, rowb, after, row2, items, calls, q, t, here.row, w, here);
            crate::kql::frame::lemma_fewer_plans(mid.s.named(), after.s.named(), w);
            lemma_key_given(q, t, keys, made, w, here, by.terms[n], n);
        }
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let all = bare_rows(rows);
            assert forall|i: int| 0 <= i < rows.len() implies good(#[trigger] rows[i].row) by {
                assert(all[i] == rows[i].row);
                assert(fits_row(q, t, all[i]));
                assert(covers_row(on_row(q, t, all[i]), shape, keys, items));
            }
        }
        lemma_group_given(w, p, at, values, read, whole, good);
        match table(w, *input, at.part(0)) {
            Err(stop) => {
                lemma_stops(q, t, s, stop);
            },
            Ok(rows) => {
                let out = table(w, p, at)->Ok_0;
                let of = keys_by(w.env, by, values);
                let groups = choose|groups: Seq<Group>|
                    #![trigger groups.len()]
                    {
                        &&& out.len() == groups.len()
                        &&& if rows.len() == 0 && said.len() == 0 && on_empty is Some && taken(
                            w.env,
                            on_empty->Some_0,
                        ) is Row {
                            groups == seq![Group { values: Seq::empty(), rows: Seq::empty() }]
                        } else {
                            is_grouped(rows, of, groups)
                        }
                        &&& forall|g: int|
                            0 <= g < groups.len() ==> is_row_given(
                                w.env,
                                rows,
                                said,
                                own,
                                read,
                                whole,
                                groups[g],
                                #[trigger] out[g],
                            )
                    };
                assert forall|i: int| 0 <= i < rows.len() implies kept(#[trigger] rows[i].row) by {
                    assert(good(rows[i].row));
                }
                lemma_out_given(
                    k0,
                    row0,
                    mid,
                    row1,
                    rowb,
                    after,
                    row2,
                    q,
                    t,
                    s,
                    made,
                    calls,
                    w,
                    by,
                    own,
                    at,
                    read,
                    whole,
                    rows,
                    groups,
                    out,
                    from,
                );
                assert forall|last: Tuples| #[trigger] is_ended(q, t, s, from, out, last) implies (
                after_stage(q, t, s).may)(Ok(bare_rows(last))) && all_fit(
                    q,
                    after_stage(q, t, s),
                    bare_rows(last),
                ) by {
                    lemma_given(t.may, summaries(q, t, s, names), bare_rows(rows), bare_rows(last));
                }
            },
        }
    }
}

/// What the aggregates give of a group.
#[verifier::opaque]
pub(super) open spec fn values_told(
    w: World,
    rows: Tuples,
    names: Seq<Text>,
    own: Seq<means_as::Aggregate>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    whole: Seq<Option<spec_fn(Record) -> bool>>,
    of: Group,
    out: opentide_semantics::env::Tuple,
) -> Seq<Value> {
    choose|said: Seq<Value>|
        #![trigger said.len()]
        said.len() == own.len() && (forall|k: int|
            0 <= k < own.len() ==> is_given(
                w.env,
                own[k],
                rows,
                counted(rows, of.rows, whole[k]),
                read[k],
                #[trigger] said[k],
            )) && out.row == told_row(names, own, of, said)
}

/// One aggregate of a covered stage gives what the query's may.
proof fn lemma_groups_said(
    q: Asked,
    t: Tabled,
    s: Stage,
    w: World,
    rows: Tuples,
    a: means_as::Aggregate,
    made: Made,
    n: int,
    members: Seq<int>,
    v: Value,
)
    requires
        covers_groups(q, t, keys_of(s), aggregates_of(s)),
        0 <= n < aggregates_of(s).len(),
        sees(q, w),
        is_read(a, item_value(aggregates_of(s)[n]), made),
        made_ty(made) == reads_ty(q, t, item_value(aggregates_of(s)[n])),
        is_whole(made, item_value(aggregates_of(s)[n])),
        forall|i: int| 0 <= i < members.len() ==> 0 <= #[trigger] members[i] < rows.len(),
        forall|i: int|
            0 <= i < rows.len() ==> has_its_own(
                q,
                t,
                item_value(aggregates_of(s)[n]),
                (#[trigger] rows[i]).row,
            ),
        is_given(
            w.env,
            a,
            rows,
            counted(rows, members, reads_where(q, t, item_value(aggregates_of(s)[n]))),
            reads_what(q, t, item_value(aggregates_of(s)[n])),
            v,
        ),
        keys_of(s).len() > 0 ==> members.len() > 0,
    ensures
        says_well(q, t, s, n, rows_at(bare_rows(rows), members), v),
{
    let items = aggregates_of(s);
    lemma_suited(q, t, s, n);
    assert(aggregate_name(items[n]) is Some);
    lemma_covered_said(items[n]);
    lemma_said_of(q, t, items[n], a, made, rows, members, v);
}

/// The rows of a group are rows of the table.
proof fn lemma_members_are(
    w: World,
    by: means_as::Keyed,
    values: spec_fn(Record) -> Seq<Value>,
    rows: Tuples,
    groups: Seq<Group>,
    g: int,
)
    requires
        0 <= g < groups.len(),
        is_grouped(rows, keys_by(w.env, by, values), groups) || groups == seq![
            Group { values: Seq::empty(), rows: Seq::<int>::empty() },
        ],
    ensures
        forall|i: int|
            0 <= i < groups[g].rows.len() ==> 0 <= #[trigger] groups[g].rows[i] < rows.len(),
        is_grouped(rows, keys_by(w.env, by, values), groups) ==> groups[g].rows.len() > 0,
{
    if is_grouped(rows, keys_by(w.env, by, values), groups) {
        assert forall|i: int| 0 <= i < groups[g].rows.len() implies 0
            <= #[trigger] groups[g].rows[i] < rows.len() by {
            assert(groups[g].rows.contains(groups[g].rows[i]));
        }
    }
}

/// The row of a group is its key and what its aggregates give.
pub(super) proof fn lemma_values_told(
    w: World,
    rows: Tuples,
    names: Seq<Text>,
    own: Seq<means_as::Aggregate>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    whole: Seq<Option<spec_fn(Record) -> bool>>,
    of: Group,
    out: opentide_semantics::env::Tuple,
)
    requires
        is_row_given(w.env, rows, names, own, read, whole, of, out),
    ensures
        ({
            let told = values_told(w, rows, names, own, read, whole, of, out);
            &&& told.len() == own.len()
            &&& forall|k: int|
                0 <= k < own.len() ==> is_given(
                    w.env,
                    own[k],
                    rows,
                    counted(rows, of.rows, whole[k]),
                    read[k],
                    #[trigger] told[k],
                )
            &&& out.row == told_row(names, own, of, told)
        }),
{
    reveal(values_told);
    let said = choose|said: Seq<Value>|
        #![trigger said.len()]
        said.len() == own.len() && (forall|k: int|
            0 <= k < own.len() ==> is_given(
                w.env,
                own[k],
                rows,
                counted(rows, of.rows, whole[k]),
                read[k],
                #[trigger] said[k],
            )) && out.row == over(
            over(Seq::empty(), Seq::new(names.len(), |c: int| (names[c], with_ints(of.values[c])))),
            Seq::new(own.len(), |k: int| (own[k].name, said[k])),
        );
    assert(said.len() == own.len() && out.row == told_row(names, own, of, said));
}

/// What stops the rows before the stage stops it.
pub(super) proof fn lemma_stops(q: Asked, t: Tabled, s: Stage, stop: Stop)
    requires
        s.is is Summarize,
        tells_groups(keys_of(s), aggregates_of(s)),
        (t.may)(Err(stop)),
    ensures
        (after_stage(q, t, s).may)(Err(stop)),
{
    lemma_after(q, t, s);
    let may = then(t.may, summaries(q, t, s, all_names(keys_of(s), aggregates_of(s))));
    let g = Err::<Seq<Record>, Stop>(stop);
    assert((t.may)(g));
    assert(may(g));
    crate::kql::sorted::lemma_stop_orders(may, stop);
}

/// The rows that a step makes of ones that may come, among those in every order.
pub(in crate::kql) proof fn lemma_given(
    may: Rows,
    make: spec_fn(Seq<Record>) -> Rows,
    rows: Seq<Record>,
    out: Seq<Record>,
)
    requires
        may(Ok(rows)),
        make(rows)(Ok(out)),
    ensures
        in_any_order(then(may, make))(Ok(out)),
{
    let (was, f) = (Ok::<Seq<Record>, Stop>(rows), Ok::<Seq<Record>, Stop>(out));
    assert(may(was) && make(rows)(f));
    assert(then(may, make)(f));
    lemma_blends_itself(then(may, make));
}

} // verus!
