//! `join` (#5243): the plan that the lowering makes of one that keeps the rows of one side
//! that have a match on the other, or have none, gives those rows.
//!
//! Covered here are `leftsemi`, `leftanti`, `rightsemi` and `rightanti` ([`keeps_one`]); the
//! other kinds, with the columns of both sides, are [`super::abreast`]'s. Of every kind each
//! part of the `on` compares two columns of one type ([`compares`]). A `string` that the query
//! does not name may be absent in a module where KQL has `""`, so each `string` that is
//! compared is one that it names. Where both sides may stop, a module stops as one of them
//! does and the meaning as the left does, so the two have to stop alike ([`stop_alike`]).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::canonical::{get, member};
use opentide_semantics::env::{Fate, Scope, Stop, Table as Tuples, Tuple, as_map, is_order};
use opentide_semantics::json as formal;
use opentide_semantics::keys::as_keys;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means_as;
use opentide_semantics::value::{Record, Text, Value, column, key, one};
use opentide_semantics::words::ListKey;
use vstd::prelude::*;

use super::Kql;
use super::abreast::{abreast, is_abreast, lemma_abreast};
use super::distinct::{is_field, lemma_field_here};
use super::frame::{had_room, known, reads_alike};
use super::meaning::tables::joined::{
    Kind, every, join_columns, join_gives, join_of, join_open, join_rows, join_stored, keeps_one,
    key_value, kind_of, left_alone, matches, pair_of, pairs_of, pairs_of_all, right_alone,
};
use super::meaning::tables::rows::{in_any_order, in_order_of, reorders};
use super::meaning::tables::shapes::{shape_source, shape_step};
use super::meaning::tables::{after, source, step};
use super::meaning::{Asked, Tabled, found, kept_as, loose, outside};
use super::naming::{gone_names, lemma_names_beside, named_until, new_names, texts_of};
use super::paired::covers_beside;
use super::sourced::{
    covers_source, knows, lemma_gives_outside, lemma_knows_on, makes, same_columns, walks_source,
};
use super::staged::{
    after_stage, all_apart, all_fit, at_work, bare, bare_rows, carries, covers_stage, fits_row,
    gives, gives_so, lemma_more_named, moves_on, runs, sees, stands, stood, walks_stage, works,
};
use super::tree::{Does, Expr, Join, Says, Source, Stage};
use super::types::{Table, Type};
use super::united::lemma_knows_outside;
use crate::esql::value::doubled;
use crate::form::{Term, Value as _};
use crate::made::nodes::{each_equal, equal, is_node, lemma_join_says, lemma_set};
use crate::made::{Reads as _, lemma_absent, lemma_there, says_plan, says_term};
use crate::told::joined::{is_pair, lemma_join_exists};
use crate::told::rows::within;
use crate::told::{gives as term_gives, kept};
use crate::words::{JoinKind, MissingKey};

verus! {

// ------------------------------------------------------------------ what is covered
/// Whether a kind that keeps the rows of one side keeps those of the right.
pub(in crate::kql) open spec fn keeps_right(kind: Kind) -> bool {
    kind is RightSemi || kind is RightAnti
}

/// The kind of the module's `join`.
pub(in crate::kql) open spec fn word_of_kind(kind: Kind) -> JoinKind {
    if kind is LeftSemi || kind is RightSemi {
        JoinKind::Semi
    } else {
        JoinKind::Anti
    }
}

/// Whether two columns, one of each side, are of one type, whose values are compared as they
/// are.
pub(in crate::kql) open spec fn compares(
    left: Seq<(Text, Type)>,
    right: Seq<(Text, Type)>,
    pair: (Text, Text),
) -> bool {
    found(left, pair.0) matches Some(ty) && found(right, pair.1) == Some(ty) && !loose(ty)
}

/// Whether each of some pairs does.
pub(in crate::kql) open spec fn each_compares(
    left: Seq<(Text, Type)>,
    right: Seq<(Text, Type)>,
    of: Seq<(Text, Text)>,
) -> bool {
    forall|k: int| 0 <= k < of.len() ==> compares(left, right, #[trigger] of[k])
}

/// Whether each pair of an `on` does, where it has only pairs.
pub(in crate::kql) open spec fn all_compare(
    left: Seq<(Text, Type)>,
    right: Seq<(Text, Type)>,
    pairs: Option<Seq<(Text, Text)>>,
) -> bool {
    match pairs {
        Some(of) => each_compares(left, right, of),
        None => false,
    }
}

/// Whether the proof covers a pair: neither name begins with `$`, and a
/// `string` that the query does not name may be absent there.
pub(in crate::kql) open spec fn covers_pair(
    q: Asked,
    left: Seq<(Text, Type)>,
    pair: (Text, Text),
) -> bool {
    &&& doubled(pair.0) == pair.0
    &&& doubled(pair.1) == pair.1
    &&& found(left, pair.0) == Some(Type::Str) ==> q.names.contains(pair.0) && q.names.contains(
        pair.1,
    )
}

/// Whether two tables have no two different ways to stop.
pub(in crate::kql) open spec fn stop_alike(a: Tabled, b: Tabled) -> bool {
    forall|x: Stop, y: Stop|
        #![trigger (a.may)(Err::<Seq<Record>, Stop>(x)), (b.may)(Err::<Seq<Record>, Stop>(y))]
        (a.may)(Err::<Seq<Record>, Stop>(x)) && (b.may)(Err::<Seq<Record>, Stop>(y)) ==> x == y
}

/// Whether it covers the pairs by which a table is joined with another.
pub(in crate::kql) open spec fn covers_keys(
    q: Asked,
    t: Tabled,
    u: Tabled,
    pairs: Option<Seq<(Text, Text)>>,
) -> bool {
    &&& t.stored == Map::<Text, Text>::empty()
    &&& u.stored == Map::<Text, Text>::empty()
    &&& all_compare(t.columns, u.columns, pairs)
    &&& pairs matches Some(of) && of.len() > 0 && forall|k: int|
        0 <= k < of.len() ==> covers_pair(q, t.columns, #[trigger] of[k])
}

/// Whether it covers a `join` by them that keeps the rows of one side.
pub(in crate::kql) open spec fn covers_sides(
    q: Asked,
    t: Tabled,
    u: Tabled,
    pairs: Option<Seq<(Text, Text)>>,
) -> bool {
    covers_keys(q, t, u, pairs) && stop_alike(t, u)
}

/// Whether it covers a `join` after this table.
pub(in crate::kql) open spec fn covers_join(q: Asked, t: Tabled, of: Join) -> bool
    decreases of,
{
    match (of.right, of.on, kind_of(of)) {
        (Some(right), Some(on), Some(kind)) => {
            &&& covers_source(q, right)
            &&& if keeps_one(kind) {
                covers_sides(q, t, source(q, right), pairs_of(on@))
            } else {
                covers_beside(q, t, source(q, right), pairs_of(on@))
            }
        },
        _ => false,
    }
}

/// What such a `join` makes of two tables.
pub(in crate::kql) open spec fn matched(
    q: Asked,
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    kind: Kind,
) -> Tabled {
    Tabled {
        columns: join_columns(t, u, pairs, false, kind),
        open: join_open(t, u, kind),
        stored: join_stored(t, u, kind),
        may: in_any_order(join_rows(q.names, t, u, pairs, false, kind)),
        given: u.given,
        untold: t.untold || u.untold,
        sorted: false,
        beside: t.beside,
    }
}

/// The same of a `join` as it is written.
pub(in crate::kql) open spec fn matched_as(q: Asked, t: Tabled, of: Join) -> Tabled {
    abreast(q, t, source(q, of.right->0), pairs_of(of.on->0@)->0, of.looks_up, kind_of(of)->0)
}

/// What the walk of a `join` promises.
pub(in crate::kql) open spec fn walks_join(
    before: Kql,
    from: Table,
    after: Kql,
    to: Table,
    of: Join,
) -> bool {
    forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(before, from, q, t), sees(q, w)]
        at_work(before, from, q, t) && sees(q, w) && t.beside is None && covers_join(q, t, of) ==> carries(
            before,
            from,
            after,
            to,
            q,
            t,
            matched_as(q, t, of),
        )
}

// ------------------------------------------------------------------ the pairs of an `on`
/// The parts of an `and` pair what they do as a list.
pub(in crate::kql) proof fn lemma_pairs_of_all(e: Expr, n: nat)
    requires
        e.says is All,
        n <= every(e).len(),
    ensures
        pairs_of_all(e, n) == pairs_of(every(e).take(n as int)),
    decreases n,
{
    let of = every(e);
    if n > 0 {
        lemma_pairs_of_all(e, (n - 1) as nat);
        assert(of.take(n as int).drop_last() =~= of.take(n - 1));
        assert(of.take(n as int).last() == of[n - 1]);
    } else {
        assert(of.take(0) =~= Seq::<Expr>::empty());
    }
}

/// One part more.
pub(in crate::kql) proof fn lemma_pairs_next(on: Seq<Expr>, i: int)
    requires
        0 <= i < on.len(),
    ensures
        pairs_of(on.take(i + 1)) == match (pairs_of(on.take(i)), pair_of(on[i])) {
            (Some(done), Some(p)) => Some(done + p),
            _ => None,
        },
{
    assert(on.take(i + 1).drop_last() =~= on.take(i));
    assert(on.take(i + 1).last() == on[i]);
}

/// A part that is none of these pairs makes the whole none.
pub(in crate::kql) proof fn lemma_pairs_lost(
    left: Seq<(Text, Type)>,
    right: Seq<(Text, Type)>,
    on: Seq<Expr>,
    i: int,
    n: nat,
)
    requires
        0 <= i < n <= on.len(),
        !all_compare(left, right, pair_of(on[i])),
    ensures
        !all_compare(left, right, pairs_of(on.take(n as int))),
    decreases n,
{
    lemma_pairs_next(on, n - 1);
    if let (Some(done), Some(p)) = (pairs_of(on.take(n - 1)), pair_of(on[n - 1])) {
        if i < n - 1 {
            lemma_pairs_lost(left, right, on, i, (n - 1) as nat);
            assert(!each_compares(left, right, done));
            let k = choose|k: int|
                0 <= k < done.len() && !compares(left, right, #[trigger] done[k]);
            assert((done + p)[k] == done[k]);
            assert(!compares(left, right, (done + p)[k]));
        } else {
            assert(!each_compares(left, right, p));
            let k = choose|k: int| 0 <= k < p.len() && !compares(left, right, #[trigger] p[k]);
            assert((done + p)[done.len() + k] == p[k]);
            assert(!compares(left, right, (done + p)[done.len() + k]));
        }
    }
}

/// A part that pairs no columns makes the whole none.
pub(in crate::kql) proof fn lemma_no_pairs(on: Seq<Expr>, i: int, n: nat)
    requires
        0 <= i < n <= on.len(),
        pair_of(on[i]) is None,
    ensures
        pairs_of(on.take(n as int)) is None,
    decreases n,
{
    lemma_pairs_next(on, n - 1);
    if i < n - 1 {
        lemma_no_pairs(on, i, (n - 1) as nat);
    }
}

/// Whether terms are the columns of some pairs, those of the side that is kept first.
pub(in crate::kql) open spec fn keys_say(
    keys: Seq<(Term, Term)>,
    pairs: Seq<(Text, Text)>,
    right: bool,
) -> bool {
    &&& keys.len() == pairs.len()
    &&& forall|k: int|
        0 <= k < keys.len() ==> is_field(
            (#[trigger] keys[k]).0,
            if right {
                pairs[k].1
            } else {
                pairs[k].0
            },
        ) && is_field(
            keys[k].1,
            if right {
                pairs[k].0
            } else {
                pairs[k].1
            },
        )
}

/// The keys of more pairs.
pub(in crate::kql) proof fn lemma_more_keys(
    left: Seq<(Text, Type)>,
    others: Seq<(Text, Type)>,
    a: Seq<(Term, Term)>,
    b: Seq<(Term, Term)>,
    x: Seq<(Text, Text)>,
    y: Seq<(Text, Text)>,
    right: bool,
)
    requires
        keys_say(a, x, right),
        keys_say(b, y, right),
        all_compare(left, others, Some(x)),
        all_compare(left, others, Some(y)),
    ensures
        keys_say(a + b, x + y, right),
        all_compare(left, others, Some(x + y)),
{
    let (keys, pairs) = (a + b, x + y);
    assert(each_compares(left, others, x) && each_compares(left, others, y));
    assert forall|k: int| 0 <= k < pairs.len() implies compares(
        left,
        others,
        #[trigger] pairs[k],
    ) by {
        if k < x.len() {
            assert(pairs[k] == x[k]);
            assert(compares(left, others, x[k]));
        } else {
            assert(pairs[k] == y[k - x.len()]);
            assert(compares(left, others, y[k - x.len()]));
        }
    }
    assert forall|k: int| 0 <= k < keys.len() implies is_field(
        (#[trigger] keys[k]).0,
        if right {
            pairs[k].1
        } else {
            pairs[k].0
        },
    ) && is_field(
        keys[k].1,
        if right {
            pairs[k].0
        } else {
            pairs[k].1
        },
    ) by {
        if k < a.len() {
            assert(keys[k] == a[k] && pairs[k] == x[k]);
        } else {
            assert(keys[k] == b[k - a.len()] && pairs[k] == y[k - x.len()]);
        }
    }
}

// ------------------------------------------------------------------ the rows
/// The value of each of some columns.
pub(in crate::kql) open spec fn values_of(names: Seq<Text>) -> spec_fn(Record) -> Seq<Value> {
    |row: Record| Seq::new(names.len(), |k: int| one(column(Value::Map(row), names[k])))
}

/// The columns of one side of some pairs.
pub(in crate::kql) open spec fn side_of_pairs(pairs: Seq<(Text, Text)>, right: bool) -> Seq<Text> {
    pairs.map_values(
        |p: (Text, Text)|
            if right {
                p.1
            } else {
                p.0
            },
    )
}

/// What a column of a pair holds is what its row has there.
pub(in crate::kql) proof fn lemma_key_value(q: Asked, t: Tabled, row: Record, name: Text)
    requires
        fits_row(q, t, row),
        t.stored == Map::<Text, Text>::empty(),
        doubled(name) == name,
        found(t.columns, name) == Some(Type::Str) ==> q.names.contains(name),
    ensures
        key_value(t, row, name) == one(column(Value::Map(row), name)),
{
    assert(kept_as(t.stored, name) == name);
    if found(t.columns, name) == Some(Type::Str) {
        crate::told::applied::lemma_column_there(row, name);
    }
}

/// A row of each side match where a module's `join` pairs them.
pub(in crate::kql) proof fn lemma_matches(
    q: Asked,
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    l: Record,
    r: Record,
)
    requires
        covers_keys(q, t, u, Some(pairs)),
        fits_row(q, t, l),
        fits_row(q, u, r),
    ensures
        ({
            let (a, b) = (
                values_of(side_of_pairs(pairs, false))(l),
                values_of(side_of_pairs(pairs, true))(r),
            );
            &&& matches(t, u, pairs, l, r) == is_pair(MissingKey::Same, a, b)
            &&& matches(t, u, pairs, l, r) == is_pair(MissingKey::Same, b, a)
        }),
{
    let a = values_of(side_of_pairs(pairs, false))(l);
    let b = values_of(side_of_pairs(pairs, true))(r);
    let (x, y) = (as_keys(a), as_keys(b));
    assert forall|k: int| 0 <= k < pairs.len() implies x[k] == key(
        key_value(t, l, (#[trigger] pairs[k]).0),
    ) && y[k] == key(key_value(u, r, pairs[k].1)) by {
        assert(compares(t.columns, u.columns, pairs[k]));
        assert(covers_pair(q, t.columns, pairs[k]));
        lemma_key_value(q, t, l, pairs[k].0);
        lemma_key_value(q, u, r, pairs[k].1);
    }
    if matches(t, u, pairs, l, r) {
        assert forall|k: int| 0 <= k < x.len() implies x[k] == y[k] by {
            assert(key(key_value(t, l, pairs[k].0)) == key(key_value(u, r, pairs[k].1)));
        }
        assert(x =~= y);
    }
    if x == y {
        assert forall|k: int| 0 <= k < pairs.len() implies key(
            key_value(t, l, (#[trigger] pairs[k]).0),
        ) == key(key_value(u, r, pairs[k].1)) by {
            assert(x[k] == y[k]);
        }
    }
}

/// The rows that a table keeps are those of its rows, and each fits as it did.
pub(in crate::kql) proof fn lemma_kept_rows(
    q: Asked,
    t: Tabled,
    rows: Tuples,
    keep: spec_fn(Record) -> bool,
    same: spec_fn(Record) -> bool,
)
    requires
        all_fit(q, t, bare_rows(rows)),
        forall|i: int| 0 <= i < rows.len() ==> keep((#[trigger] rows[i]).row) == same(rows[i].row),
    ensures
        bare_rows(kept(rows, keep)) == bare_rows(rows).filter(same),
        all_fit(q, t, bare_rows(kept(rows, keep))),
    decreases rows.len(),
{
    reveal(Seq::filter);
    if rows.len() > 0 {
        let rest = rows.drop_last();
        assert(bare_rows(rest) =~= bare_rows(rows).drop_last());
        assert forall|i: int| 0 <= i < rest.len() implies keep((#[trigger] rest[i]).row) == same(
            rest[i].row,
        ) by {
            assert(rest[i] == rows[i]);
        }
        assert forall|i: int| 0 <= i < bare_rows(rest).len() implies fits_row(
            q,
            t,
            #[trigger] bare_rows(rest)[i],
        ) by {
            assert(bare_rows(rest)[i] == bare_rows(rows)[i]);
        }
        lemma_kept_rows(q, t, rest, keep, same);
        let last = rows.last();
        assert(bare_rows(rows).last() == last.row);
        assert(fits_row(q, t, bare_rows(rows)[rows.len() - 1]));
        assert(keep(rows[rows.len() - 1].row) == same(last.row));
        let done = kept(rest, keep);
        assert(bare_rows(done.push(last)) =~= bare_rows(done).push(last.row));
        assert(kept(rows, keep) == if keep(last.row) {
            done.push(last)
        } else {
            done
        });
    } else {
        assert(bare_rows(rows) =~= Seq::<Record>::empty());
        assert(bare_rows(kept(rows, keep)) =~= Seq::<Record>::empty());
    }
}

// ------------------------------------------------------------------ the plan
/// Whether a plan is a `join` that keeps the rows of one plan by those of another.
pub(in crate::kql) open spec fn is_matched(
    j: formal::Json,
    kind: Kind,
    kept: formal::Json,
    other: formal::Json,
    keys: Seq<(Term, Term)>,
) -> bool {
    is_node(
        j,
        "join"@,
        seq![
            ("kind"@, word_of_kind(kind).formal()),
            ("left"@, kept),
            ("right"@, other),
            ("on"@, each_equal(keys)),
        ] + seq![("missing_key"@, MissingKey::Same.formal())],
    )
}

/// What such a plan is read as.
proof fn lemma_matched_read(
    j: formal::Json,
    kind: Kind,
    kept: formal::Json,
    other: formal::Json,
    keys: Seq<(Term, Term)>,
    p: means_as::Plan,
)
    requires
        is_matched(j, kind, kept, other, keys),
        says_plan(j, p),
    ensures
        p matches means_as::Plan::Join { kind: word, left, right, on, missing, list, condition, .. }
            && {
            &&& word == word_of_kind(kind)
            &&& says_plan(kept, *left)
            &&& says_plan(other, *right)
            &&& on.len() == keys.len()
            &&& forall|k: int|
                0 <= k < on.len() ==> says_term(keys[k].0.formal(), (#[trigger] on[k]).0)
                    && says_term(keys[k].1.formal(), on[k].1)
            &&& missing == Some(means_as::Choice::Set(MissingKey::Same))
            &&& list == means_as::Choice::Set(ListKey::Whole)
            &&& condition is None
        },
{
    letters!["node" "kind" "left" "right" "on" "missing_key" "list_key" "where" "names" "clash" "join"];
    let of = seq![
        ("kind"@, word_of_kind(kind).formal()),
        ("left"@, kept),
        ("right"@, other),
        ("on"@, each_equal(keys)),
    ] + seq![("missing_key"@, MissingKey::Same.formal())];
    let all = seq![("node"@, formal::Json::Str("join"@))] + of;
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    lemma_there(all, 3);
    lemma_there(all, 4);
    lemma_there(all, 5);
    lemma_absent(all);
    assert(get(j, "node"@) == member(all, "node"@));
    assert(get(j, "kind"@) == member(all, "kind"@));
    assert(get(j, "left"@) == member(all, "left"@));
    assert(get(j, "right"@) == member(all, "right"@));
    assert(get(j, "on"@) == member(all, "on"@));
    assert(get(j, "missing_key"@) == member(all, "missing_key"@));
    assert(get(j, "list_key"@) == member(all, "list_key"@));
    assert(get(j, "where"@) == member(all, "where"@));
    lemma_join_says(j, p);
    word_of_kind(kind).lemma_reads();
    let missing = p->Join_missing;
    lemma_set::<MissingKey>(MissingKey::Same, missing->0);
    let on = p->Join_on;
    let written = each_equal(keys)->List_0;
    assert forall|k: int| 0 <= k < on.len() implies says_term(
        keys[k].0.formal(),
        (#[trigger] on[k]).0,
    ) && says_term(keys[k].1.formal(), on[k].1) by {
        assert(written[k] == equal(keys[k]));
        assert(equal(keys[k])->List_0 =~= seq![keys[k].0.formal(), keys[k].1.formal()]);
    }
}

/// Rows in the order they come are ones in some order.
proof fn lemma_as_they_are(
    q: Asked,
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    kind: Kind,
    a: Fate<Seq<Record>>,
    b: Fate<Seq<Record>>,
    f: Fate<Seq<Record>>,
)
    requires
        join_of(q.names, t, u, pairs, false, kind, a, b, f),
    ensures
        (matched(q, t, u, pairs, kind).may)(f),
{
    let may = join_rows(q.names, t, u, pairs, false, kind);
    assert(may(f));
    match f {
        Err(_) => {
            assert(reorders(may, f, Seq::empty(), f));
        },
        Ok(out) => {
            let order = Seq::new(out.len(), |i: int| i);
            assert(is_order(order, out.len()));
            assert(in_order_of(out, order) =~= out);
            assert(reorders(may, f, order, f));
        },
    }
}

/// The rows that the module's `join` gives of one side are those that KQL's does.
proof fn lemma_rows_match(
    q: Asked,
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    kind: Kind,
    ls: Tuples,
    rs: Tuples,
    out: Tuples,
)
    requires
        keeps_one(kind),
        covers_sides(q, t, u, Some(pairs)),
        all_fit(q, t, bare_rows(ls)),
        all_fit(q, u, bare_rows(rs)),
        ({
            let right = keeps_right(kind);
            let (of, other) = if right {
                (rs, ls)
            } else {
                (ls, rs)
            };
            let (x, y) = (
                values_of(side_of_pairs(pairs, right)),
                values_of(side_of_pairs(pairs, !right)),
            );
            out == if word_of_kind(kind) is Semi {
                crate::told::joined::with_pair(MissingKey::Same, of, other, x, y)
            } else {
                crate::told::joined::without_pair(MissingKey::Same, of, other, x, y)
            }
        }),
    ensures
        join_gives(t, u, pairs, false, kind, bare_rows(ls), bare_rows(rs), bare_rows(out)),
        all_fit(q, matched(q, t, u, pairs, kind), bare_rows(out)),
{
    let right = keeps_right(kind);
    let semi = word_of_kind(kind) is Semi;
    let (x, y) = (values_of(side_of_pairs(pairs, right)), values_of(side_of_pairs(pairs, !right)));
    let (a, b) = (bare_rows(ls), bare_rows(rs));
    let has = |row: Record, of: Tuples|
        crate::told::joined::has_pair(MissingKey::Same, x(row), of, y);
    let v = matched(q, t, u, pairs, kind);
    if right {
        let same = |r: Record|
            (exists|i: int| 0 <= i < a.len() && matches(t, u, pairs, #[trigger] a[i], r)) == semi;
        let keep = if semi {
            |row: Record| crate::told::joined::has_pair(MissingKey::Same, x(row), ls, y)
        } else {
            |row: Record|
                !crate::told::joined::is_out(MissingKey::Same, x(row))
                    && !crate::told::joined::has_pair(MissingKey::Same, x(row), ls, y)
        };
        assert forall|j: int| 0 <= j < rs.len() implies keep((#[trigger] rs[j]).row) == same(
            rs[j].row,
        ) by {
            let r = rs[j].row;
            assert(fits_row(q, u, b[j]));
            assert forall|i: int| 0 <= i < ls.len() implies matches(t, u, pairs, a[i], r)
                == is_pair(MissingKey::Same, x(r), #[trigger] y(ls[i].row)) by {
                assert(fits_row(q, t, a[i]));
                lemma_matches(q, t, u, pairs, a[i], r);
            }
            if has(r, ls) {
                let i = choose|i: int|
                    0 <= i < ls.len() && is_pair(MissingKey::Same, x(r), #[trigger] y(ls[i].row));
                assert(matches(t, u, pairs, a[i], r));
            }
            if exists|i: int| 0 <= i < a.len() && matches(t, u, pairs, #[trigger] a[i], r) {
                let i = choose|i: int| 0 <= i < a.len() && matches(t, u, pairs, #[trigger] a[i], r);
                assert(is_pair(MissingKey::Same, x(r), y(ls[i].row)));
            }
        }
        lemma_kept_rows(q, u, rs, keep, same);
        assert(out == kept(rs, keep));
        assert(b.filter(same) == right_alone(t, u, pairs, a, b, semi));
        assert forall|i: int| 0 <= i < bare_rows(out).len() implies fits_row(
            q,
            v,
            #[trigger] bare_rows(out)[i],
        ) by {
            assert(fits_row(q, u, bare_rows(out)[i]));
        }
    } else {
        let same = |l: Record|
            (exists|j: int| 0 <= j < b.len() && matches(t, u, pairs, l, #[trigger] b[j])) == semi;
        let keep = if semi {
            |row: Record| crate::told::joined::has_pair(MissingKey::Same, x(row), rs, y)
        } else {
            |row: Record|
                !crate::told::joined::is_out(MissingKey::Same, x(row))
                    && !crate::told::joined::has_pair(MissingKey::Same, x(row), rs, y)
        };
        assert forall|i: int| 0 <= i < ls.len() implies keep((#[trigger] ls[i]).row) == same(
            ls[i].row,
        ) by {
            let l = ls[i].row;
            assert(fits_row(q, t, a[i]));
            assert forall|j: int| 0 <= j < rs.len() implies matches(t, u, pairs, l, b[j])
                == is_pair(MissingKey::Same, x(l), #[trigger] y(rs[j].row)) by {
                assert(fits_row(q, u, b[j]));
                lemma_matches(q, t, u, pairs, l, b[j]);
            }
            if has(l, rs) {
                let j = choose|j: int|
                    0 <= j < rs.len() && is_pair(MissingKey::Same, x(l), #[trigger] y(rs[j].row));
                assert(matches(t, u, pairs, l, b[j]));
            }
            if exists|j: int| 0 <= j < b.len() && matches(t, u, pairs, l, #[trigger] b[j]) {
                let j = choose|j: int| 0 <= j < b.len() && matches(t, u, pairs, l, #[trigger] b[j]);
                assert(is_pair(MissingKey::Same, x(l), y(rs[j].row)));
            }
        }
        lemma_kept_rows(q, t, ls, keep, same);
        assert(out == kept(ls, keep));
        assert(a.filter(same) == left_alone(t, u, pairs, a, b, semi));
        assert forall|i: int| 0 <= i < bare_rows(out).len() implies fits_row(
            q,
            v,
            #[trigger] bare_rows(out)[i],
        ) by {
            assert(fits_row(q, t, bare_rows(out)[i]));
        }
    }
}

/// Such a plan gives what the meaning allows, at one place.
proof fn lemma_matched_here(
    q: Asked,
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    kind: Kind,
    keys: Seq<(Term, Term)>,
    w: World,
    p: means_as::Plan,
    at: Scope,
)
    requires
        keeps_one(kind),
        covers_sides(q, t, u, Some(pairs)),
        keys_say(keys, pairs, keeps_right(kind)),
        p matches means_as::Plan::Join { kind: word, left, right, on, missing, list, condition, .. }
            && {
            let (a, b) = if keeps_right(kind) {
                (u, t)
            } else {
                (t, u)
            };
            &&& word == word_of_kind(kind)
            &&& gives_so(q, a, w, *left, at.part(0))
            &&& gives_so(q, b, w, *right, at.part(1))
            &&& on.len() == keys.len()
            &&& forall|k: int|
                0 <= k < on.len() ==> says_term(keys[k].0.formal(), (#[trigger] on[k]).0)
                    && says_term(keys[k].1.formal(), on[k].1)
            &&& missing == Some(means_as::Choice::Set(MissingKey::Same))
            &&& list == means_as::Choice::Set(ListKey::Whole)
            &&& condition is None
        },
    ensures
        gives_so(q, matched(q, t, u, pairs, kind), w, p, at),
{
    let right = keeps_right(kind);
    let (m, n) = (side_of_pairs(pairs, right), side_of_pairs(pairs, !right));
    let (x, y) = (values_of(m), values_of(n));
    let any = |row: Record| true;
    if let means_as::Plan::Join { left: first, right: second, on, .. } = p {
        assert forall|here: Scope, k: int|
            within(here, at) && any(here.row) && 0 <= k < on.len() implies #[trigger] term_gives(
            w,
            on[k].0,
            here,
            x(here.row)[k],
        ) by {
            assert(on[k].0 == means_as::Term::Field(m[k], None));
            lemma_field_here(w, m[k], here);
        }
        assert forall|here: Scope, k: int|
            within(here, at) && any(here.row) && 0 <= k < on.len() implies #[trigger] term_gives(
            w,
            on[k].1,
            here,
            y(here.row)[k],
        ) by {
            assert(on[k].1 == means_as::Term::Field(n[k], None));
            lemma_field_here(w, n[k], here);
        }
        lemma_join_exists(w, p, at, MissingKey::Same, x, y, any, any);
        let (one, two) = (table(w, *first, at.part(0)), table(w, *second, at.part(1)));
        let bared = |f: Fate<Tuples>|
            match f {
                Ok(rows) => Ok::<Seq<Record>, Stop>(bare_rows(rows)),
                Err(stop) => Err::<Seq<Record>, Stop>(stop),
            };
        let (a, b) = if right {
            (bared(two), bared(one))
        } else {
            (bared(one), bared(two))
        };
        assert((t.may)(a) && (u.may)(b));
        let f = bared(table(w, p, at));
        if let (Ok(of), Ok(other)) = (one, two) {
            let (ls, rs) = if right {
                (other, of)
            } else {
                (of, other)
            };
            lemma_rows_match(q, t, u, pairs, kind, ls, rs, table(w, p, at)->Ok_0);
        }
        assert(join_of(q.names, t, u, pairs, false, kind, a, b, f));
        lemma_as_they_are(q, t, u, pairs, kind, a, b, f);
    }
}

/// Wherever it stands.
proof fn lemma_matched(
    q: Asked,
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    kind: Kind,
    keys: Seq<(Term, Term)>,
    left: formal::Json,
    right: formal::Json,
    j: formal::Json,
    named: Seq<(Text, formal::Json)>,
)
    requires
        keeps_one(kind),
        covers_sides(q, t, u, Some(pairs)),
        t.beside is None,
        u.beside is None,
        keys_say(keys, pairs, keeps_right(kind)),
        gives(left, named, q, t),
        gives(right, named, q, u),
        if keeps_right(kind) {
            is_matched(j, kind, right, left, keys)
        } else {
            is_matched(j, kind, left, right, keys)
        },
    ensures
        gives(j, named, q, matched(q, t, u, pairs, kind)),
{
    reveal(gives);
    let v = matched(q, t, u, pairs, kind);
    let (a, b) = if keeps_right(kind) {
        (right, left)
    } else {
        (left, right)
    };
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(j, p) && runs(q, w, named) && stood(v, at) implies #[trigger] gives_so(
        q,
        v,
        w,
        p,
        at,
    ) by {
        lemma_matched_read(j, kind, a, b, keys, p);
        if let means_as::Plan::Join { left: first, right: second, .. } = p {
            assert(bare(at.part(0)) && bare(at.part(1)));
            if keeps_right(kind) {
                assert(gives_so(q, u, w, *first, at.part(0)));
                assert(gives_so(q, t, w, *second, at.part(1)));
            } else {
                assert(gives_so(q, t, w, *first, at.part(0)));
                assert(gives_so(q, u, w, *second, at.part(1)));
            }
            lemma_matched_here(q, t, u, pairs, kind, keys, w, p, at);
        }
    }
}

// ------------------------------------------------------------------ the stage
/// One of which nothing is covered, by its words alone.
pub(in crate::kql) proof fn lemma_no_join(k: Kql, from: Table, after: Kql, r: Table, of: Join)
    requires
        of.right is None || of.on is None || kind_of(of) is None,
    ensures
        walks_join(k, from, after, r, of),
{
}

/// Whether the right side was walked with no mark of a part too large, and the earlier marks
/// are back.
pub(in crate::kql) open spec fn right_walked(
    k: Kql,
    clean: Kql,
    done: Kql,
    right: Table,
    now: Kql,
    of: Source,
) -> bool {
    &&& clean.work == k.work
    &&& clean.s.follows() == k.s.follows()
    &&& clean.s.named() == k.s.named()
    &&& clean.s.large().len() == 0
    &&& reads_alike(k, clean)
    &&& walks_source(clean, done, right, of)
    &&& now.work == done.work
    &&& now.s.follows() == done.s.follows()
    &&& now.s.named() == done.s.named()
    &&& now.s.large() == k.s.large() + done.s.large()
    &&& reads_alike(done, now)
}

/// What is known then of the two sides.
proof fn lemma_right_walked(
    k: Kql,
    from: Table,
    clean: Kql,
    done: Kql,
    right: Table,
    now: Kql,
    of: Source,
    q: Asked,
    w: World,
    t: Tabled,
)
    requires
        right_walked(k, clean, done, right, now, of),
        at_work(k, from, q, t),
        sees(q, w),
        covers_source(q, of),
    ensures
        now.s.large().len() >= k.s.large().len(),
        now.s.large().len() == k.s.large().len() ==> {
            &&& moves_on(k, now)
            &&& now.work < super::MOST_WORK ==> {
                &&& at_work(now, from, q, t)
                &&& at_work(now, right, q, source(q, of))
                &&& stands(k, from, q, t) ==> stands(now, from, q, t)
                &&& stands(now, right, q, source(q, of))
            }
        },
{
    lemma_knows_on(k, clean, q);
    let u = source(q, of);
    assert(makes(clean, done, right, q, u));
    if now.s.large().len() == k.s.large().len() && now.work < super::MOST_WORK {
        lemma_knows_on(done, now, q);
        assert(had_room(clean, done));
        assert(super::staged::extends(k.s.named(), now.s.named()));
        super::frame::lemma_given_always_later(k.given@, t.given, q, k.s.named(), now.s.named());
        if stands(k, from, q, t) {
            lemma_more_named(from.plan.formal(), k.s.named(), now.s.named(), q, t);
        }
    }
}

/// One of which too much was made: the query is one box.
pub(in crate::kql) proof fn lemma_join_past(
    k: Kql,
    from: Table,
    clean: Kql,
    done: Kql,
    right: Table,
    now: Kql,
    r: Table,
    of: Join,
)
    requires
        of.right matches Some(source) && right_walked(k, clean, done, right, now, source),
        now.work >= super::MOST_WORK,
    ensures
        walks_join(k, from, now, r, of),
{
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, from, q, t), sees(q, w)]
        at_work(k, from, q, t) && sees(q, w) && t.beside is None && covers_join(q, t, of) implies carries(
        k,
        from,
        now,
        r,
        q,
        t,
        matched_as(q, t, of),
    ) by {
        lemma_right_walked(k, from, clean, done, right, now, of.right->0, q, w, t);
        super::sourced::lemma_source_beside(q, of.right->0);
    }
}

/// Whether an `on` pairs columns of these tables, each two of one type.
pub(in crate::kql) open spec fn has_pairs(
    from: Table,
    right: Table,
    on: Option<Vec<Expr>>,
) -> bool {
    on matches Some(on) && all_compare(known(from.columns@), known(right.columns@), pairs_of(on@))
        && pairs_of(on@)->0.len() > 0
}

/// One whose `on` compares other than columns of one type, by the columns of its sides.
pub(in crate::kql) proof fn lemma_join_open(
    k: Kql,
    from: Table,
    clean: Kql,
    done: Kql,
    right: Table,
    now: Kql,
    after: Kql,
    r: Table,
    of: Join,
)
    requires
        of.right matches Some(source) && right_walked(k, clean, done, right, now, source),
        now.work < super::MOST_WORK,
        after.s.large().len() >= now.s.large().len(),
        from.order@.len() == 0 && from.copies.keeps_none() && right.order@.len() == 0
            && right.copies.keeps_none() ==> !has_pairs(from, right, of.on) || (from.open
            || right.open) && !keeps_one(kind_of(of)->0),
    ensures
        walks_join(k, from, after, r, of),
{
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, from, q, t), sees(q, w)]
        at_work(k, from, q, t) && sees(q, w) && t.beside is None && covers_join(q, t, of) implies carries(
        k,
        from,
        after,
        r,
        q,
        t,
        matched_as(q, t, of),
    ) by {
        lemma_right_walked(k, from, clean, done, right, now, of.right->0, q, w, t);
        super::sourced::lemma_source_beside(q, of.right->0);
        assert(now.s.large().len() > k.s.large().len()) by {
            if now.s.large().len() == k.s.large().len() {
                assert(at_work(now, right, q, source(q, of.right->0)));
                assert(has_pairs(from, right, of.on));
                assert(from.open == t.open && right.open == source(q, of.right->0).open);
            }
        }
    }
}

/// Whether the rows of one side are kept by those of the other.
pub(in crate::kql) open spec fn keeps_by(
    from: Table,
    right: Table,
    r: Table,
    kind: Kind,
    keys: Seq<(Term, Term)>,
) -> bool {
    let (of, other) = if keeps_right(kind) {
        (right, from)
    } else {
        (from, right)
    };
    &&& r == (Table { plan: r.plan, ..of })
    &&& is_matched(r.plan.formal(), kind, of.plan.formal(), other.plan.formal(), keys)
}

/// The `join` that is covered.
pub(in crate::kql) proof fn lemma_joined(
    k: Kql,
    from: Table,
    clean: Kql,
    done: Kql,
    right: Table,
    now: Kql,
    r: Table,
    of: Join,
    kind: Kind,
    keys: Seq<(Term, Term)>,
)
    requires
        of.right matches Some(source) && right_walked(k, clean, done, right, now, source),
        kind_of(of) == Some(kind),
        keeps_one(kind),
        of.on matches Some(on) && pairs_of(on@) matches Some(pairs) && keys_say(
            keys,
            pairs,
            keeps_right(kind),
        ),
        from.order@.len() == 0 && from.copies.keeps_none() && right.order@.len() == 0
            && right.copies.keeps_none() ==> keeps_by(from, right, r, kind, keys),
    ensures
        walks_join(k, from, now, r, of),
{
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, from, q, t), sees(q, w)]
        at_work(k, from, q, t) && sees(q, w) && t.beside is None && covers_join(q, t, of) implies carries(
        k,
        from,
        now,
        r,
        q,
        t,
        matched_as(q, t, of),
    ) by {
        let u = source(q, of.right->0);
        let pairs = pairs_of(of.on->0@)->0;
        lemma_right_walked(k, from, clean, done, right, now, of.right->0, q, w, t);
        super::sourced::lemma_source_beside(q, of.right->0);
        if now.s.large().len() == k.s.large().len() && now.work < super::MOST_WORK {
            assert(keeps_by(from, right, r, kind, keys));
            assert(at_work(now, r, q, matched(q, t, u, pairs, kind)));
            if stands(k, from, q, t) {
                lemma_matched(
                    q,
                    t,
                    u,
                    pairs,
                    kind,
                    keys,
                    from.plan.formal(),
                    right.plan.formal(),
                    r.plan.formal(),
                    now.s.named(),
                );
            }
        }
    }
}

/// Whether a table is two others side by side, with the columns that the meaning gives.
pub(in crate::kql) open spec fn is_both(
    k: Kql,
    from: Table,
    right: Table,
    r: Table,
    looks_up: bool,
    kind: Kind,
    keys: Seq<(Term, Term)>,
    pairs: Seq<(Text, Text)>,
) -> bool {
    let (a, b) = (known(from.columns@), known(right.columns@));
    &&& !r.open
    &&& r.order@.len() == 0
    &&& r.split@.len() == 0
    &&& r.copies.keeps_none()
    &&& known(r.columns@) == a + named_until(a, b, pairs, looks_up, b.len())
    &&& exists|names: Seq<(String, String)>, gone: Seq<String>|
        {
            &&& #[trigger] is_abreast(
                *k.names,
                r.plan.formal(),
                kind,
                from.plan.formal(),
                right.plan.formal(),
                keys,
                names,
                gone,
                known(r.columns@),
            )
            &&& texts_of(names) == new_names(a, b, pairs, looks_up, b.len())
            &&& gone.map_values(|n: String| n@) == gone_names(a, b, pairs, looks_up, b.len())
        }
}

/// The `join` with the columns of both sides.
pub(in crate::kql) proof fn lemma_both_joined(
    k: Kql,
    from: Table,
    clean: Kql,
    done: Kql,
    right: Table,
    now: Kql,
    after: Kql,
    r: Table,
    of: Join,
    kind: Kind,
    keys: Seq<(Term, Term)>,
)
    requires
        of.right matches Some(source) && right_walked(k, clean, done, right, now, source),
        kind_of(of) == Some(kind),
        !keeps_one(kind),
        of.looks_up ==> !(kind is RightOuter) && !(kind is FullOuter),
        of.on matches Some(on) && pairs_of(on@) matches Some(pairs) && keys_say(keys, pairs, false),
        after == (Kql { work: after.work, ..now }),
        after.work >= now.work,
        after.work < super::MOST_WORK && from.order@.len() == 0 && from.copies.keeps_none()
            && right.order@.len() == 0 && right.copies.keeps_none() && !from.open && !right.open
            ==> is_both(now, from, right, r, of.looks_up, kind, keys, pairs_of(of.on->0@)->0),
    ensures
        walks_join(k, from, after, r, of),
{
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, from, q, t), sees(q, w)]
        at_work(k, from, q, t) && sees(q, w) && t.beside is None && covers_join(q, t, of) implies carries(
        k,
        from,
        after,
        r,
        q,
        t,
        matched_as(q, t, of),
    ) by {
        let u = source(q, of.right->0);
        let pairs = pairs_of(of.on->0@)->0;
        lemma_right_walked(k, from, clean, done, right, now, of.right->0, q, w, t);
        super::sourced::lemma_source_beside(q, of.right->0);
        if now.s.large().len() == k.s.large().len() && after.work < super::MOST_WORK {
            lemma_knows_on(now, after, q);
            assert(is_both(now, from, right, r, of.looks_up, kind, keys, pairs));
            let (a, b) = (t.columns, u.columns);
            let (names, gone) = choose|names: Seq<(String, String)>, gone: Seq<String>|
                {
                    &&& #[trigger] is_abreast(
                        *now.names,
                        r.plan.formal(),
                        kind,
                        from.plan.formal(),
                        right.plan.formal(),
                        keys,
                        names,
                        gone,
                        known(r.columns@),
                    )
                    &&& texts_of(names) == new_names(a, b, pairs, of.looks_up, b.len())
                    &&& gone.map_values(|n: String| n@) == gone_names(
                        a,
                        b,
                        pairs,
                        of.looks_up,
                        b.len(),
                    )
                };
            super::naming::lemma_kept_of(t.columns, u, pairs, of.looks_up);
            assert(at_work(after, r, q, matched_as(q, t, of)));
            if stands(k, from, q, t) {
                let texts = gone.map_values(|n: String| n@);
                if names.len() == 0 || super::abreast::names_read(names) {
                    lemma_names_beside(t, u, pairs, of.looks_up, names, texts);
                }
                lemma_abreast(
                    q,
                    *now.names,
                    t,
                    u,
                    pairs,
                    of.looks_up,
                    kind,
                    keys,
                    names,
                    gone,
                    from.plan.formal(),
                    right.plan.formal(),
                    r.plan.formal(),
                    now.s.named(),
                );
            }
        }
    }
}

/// What a stage makes of a table is what the walk of its `join` makes, with the columns of its
/// shape.
pub(in crate::kql) proof fn lemma_join_step(q: Asked, was: Tabled, before: Tabled, s: Stage)
    requires
        s.is matches Does::Join(j) && covers_stage(q, before, s) && same_columns(
            shape_source(outside(q), j.right->0),
            source(outside(q), j.right->0),
        ),
        same_columns(was, before),
    ensures
        same_columns(shape_step(q, was, s), after_stage(q, before, s)),
        s.is matches Does::Join(j) && after_stage(q, before, s) == matched_as(
            outside(q),
            before,
            j,
        ),
{
    if let Does::Join(j) = s.is {
        let o = outside(q);
        assert(after(q, before) == o);
        assert(after(q, was) == o);
        let made = matched_as(o, before, j);
        assert(step(q, before, s) == made);
        assert(same_columns(shape_step(q, before, s), made));
        assert(same_columns(shape_step(q, was, s), made));
    }
}

/// `join` as a stage.
pub(in crate::kql) proof fn lemma_join_stage(k: Kql, from: Table, after: Kql, to: Table, of: Stage)
    requires
        of.is matches Does::Join(j) && walks_join(k, from, after, to, j),
    ensures
        walks_stage(k, from, after, to, of),
{
    if let Does::Join(j) = of.is {
        assert forall|q: Asked, w: World, t: Tabled|
            #![trigger at_work(k, from, q, t), sees(q, w)]
            at_work(k, from, q, t) && sees(q, w) && covers_stage(q, t, of) implies carries(
            k,
            from,
            after,
            to,
            q,
            t,
            after_stage(q, t, of),
        ) by {
            let o = outside(q);
            super::sourced::lemma_right_shape(o, j);
            lemma_join_step(q, t, t, of);
            let r = matched_as(o, t, j);
            lemma_knows_outside(k, q);
            assert(sees(o, w));
            assert(at_work(k, from, o, t));
            lemma_knows_outside(after, q);
            lemma_gives_outside(from.plan.formal(), k.s.named(), q, t, t);
            lemma_gives_outside(to.plan.formal(), after.s.named(), q, r, r);
        }
    }
}

} // verus!
