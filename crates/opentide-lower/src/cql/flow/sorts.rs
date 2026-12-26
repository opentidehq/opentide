//! An order of keys as a node takes it: what its terms read of a row, and what a `keep`
//! of the first rows in it gives.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::as_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, own, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Dir, KeepTies, PastKeep, Place};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::{Choice, Term, Value as Part};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{is_node, lemma_count, lemma_keep_says, lemma_order, lemma_order_key};
#[cfg(verus_keep_ghost)]
use crate::made::{says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans, lemma_node};
#[cfg(verus_keep_ghost)]
use crate::told::rows::{directions, stands};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_plain_gives, worth};

#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, Layout, read};
#[cfg(verus_keep_ghost)]
use super::super::stages::digits;
#[cfg(verus_keep_ghost)]
use super::columns::lemma_reads;
#[cfg(verus_keep_ghost)]
use super::layouts::of_the_event;
#[cfg(verus_keep_ghost)]
use super::sort_terms::picks;
#[cfg(verus_keep_ghost)]
use super::ways::*;
#[cfg(verus_keep_ghost)]
use super::*;

verus! {

/// A key of an order as a node is given it.
pub(in crate::cql) type Key = (Term, Choice<Dir>, Choice<Place>);

/// Whether the choices of some keys are read as these parts.
pub(in crate::cql) open spec fn keys_read(of: Seq<Key>, e: Env, parts: Seq<(Dir, Place)>) -> bool {
    &&& of.len() == parts.len()
    &&& forall|i: int|
        0 <= i < of.len() ==> picks((#[trigger] of[i]).1.formal(), e, parts[i].0) && picks(
            of[i].2.formal(),
            e,
            parts[i].1,
        )
}

/// What each of some says of what it is asked of.
pub(in crate::cql) open spec fn seen(sources: Seq<Says>, q: Asked) -> Seq<Value> {
    sources.map_values(|says: Says| says(q))
}

/// Whether the keys that one value is read for are the parts of one way, over what
/// `says` says of each row that fits the columns.
pub(in crate::cql) open spec fn key_says(
    names: Names,
    query: Text,
    cols: Layout,
    of: Seq<Key>,
    way: Way,
    back: bool,
    says: Says,
) -> bool {
    &&& forall|e: Env| #[trigger] keys_read(of, e, parts(e, way, back))
    &&& forall|w: World, here: Scope, i: int|
        has_plans(w, names) && sound(ground(w), query, cols, here.row) && 0 <= i < of.len()
            ==> #[trigger] worth(
            w,
            of[i].0,
            here,
            values_of(w.env, way, says(asked(ground(w), query, cols, here.row)))[i],
        )
}

/// Whether some keys are those of these ways, over what the sources say of each row
/// that fits the columns and `also`.
pub(in crate::cql) open spec fn order_says(
    names: Names,
    query: Text,
    cols: Layout,
    of: Seq<Key>,
    ways: Seq<Way>,
    back: bool,
    also: spec_fn(Ground, Record) -> bool,
    sources: Seq<Says>,
) -> bool {
    &&& sources.len() == ways.len()
    &&& forall|e: Env| #[trigger] keys_read(of, e, all_parts(e, ways, back))
    &&& forall|w: World, here: Scope, i: int|
        has_plans(w, names) && sound(ground(w), query, cols, here.row) && also(ground(w), here.row)
            && 0 <= i < of.len() ==> #[trigger] worth(
            w,
            of[i].0,
            here,
            all_of(w.env, ways, seen(sources, asked(ground(w), query, cols, here.row)))[i],
        )
}

/// An order of no keys.
pub(in crate::cql) proof fn lemma_no_keys(
    names: Names,
    query: Text,
    cols: Layout,
    back: bool,
    also: spec_fn(Ground, Record) -> bool,
)
    ensures
        order_says(names, query, cols, Seq::empty(), Seq::empty(), back, also, Seq::empty()),
{
    let of = Seq::<Key>::empty();
    let ways = Seq::<Way>::empty();
    assert forall|e: Env| #[trigger] keys_read(of, e, all_parts(e, ways, back)) by {
        assert(all_parts(e, ways, back).len() == 0);
    }
}

/// The keys of one way more.
pub(in crate::cql) proof fn lemma_one_more(
    names: Names,
    query: Text,
    cols: Layout,
    of: Seq<Key>,
    more: Seq<Key>,
    ways: Seq<Way>,
    way: Way,
    back: bool,
    before: spec_fn(Ground, Record) -> bool,
    also: spec_fn(Ground, Record) -> bool,
    sources: Seq<Says>,
    says: Says,
    source: Says,
)
    requires
        order_says(names, query, cols, of, ways, back, before, sources),
        key_says(names, query, cols, more, way, back, says),
        forall|g: Ground, row: Record| #[trigger] also(g, row) ==> before(g, row),
        forall|g: Ground, row: Record|
            sound(g, query, cols, row) && #[trigger] also(g, row) ==> says(
                asked(g, query, cols, row),
            ) == source(asked(g, query, cols, row)),
    ensures
        order_says(names, query, cols, of + more, ways.push(way), back, also, sources.push(source)),
{
    hide(values_of);
    hide(parts);
    let (all, to, from) = (of + more, ways.push(way), sources.push(source));
    assert(to.drop_last() =~= ways);
    assert forall|e: Env, v: Value| #[trigger]
        values_of(e, way, v).len() == parts(e, way, back).len() by {
        lemma_one_as_many(e, way, back, v);
    }
    assert forall|e: Env| #[trigger] keys_read(all, e, all_parts(e, to, back)) by {
        assert(keys_read(of, e, all_parts(e, ways, back)));
        assert(keys_read(more, e, parts(e, way, back)));
        assert(all_parts(e, to, back) == all_parts(e, ways, back) + parts(e, way, back));
        assert forall|i: int| 0 <= i < all.len() implies picks(
            (#[trigger] all[i]).1.formal(),
            e,
            all_parts(e, to, back)[i].0,
        ) && picks(all[i].2.formal(), e, all_parts(e, to, back)[i].1) by {
            if i < of.len() {
                assert(all[i] == of[i]);
            } else {
                assert(all[i] == more[i - of.len()]);
            }
        }
    }
    assert forall|w: World, here: Scope, i: int|
        has_plans(w, names) && sound(ground(w), query, cols, here.row) && also(ground(w), here.row)
            && 0 <= i < all.len() implies #[trigger] worth(
        w,
        all[i].0,
        here,
        all_of(w.env, to, seen(from, asked(ground(w), query, cols, here.row)))[i],
    ) by {
        let g = ground(w);
        let q = asked(g, query, cols, here.row);
        let (old, new) = (seen(sources, q), seen(from, q));
        assert(new.drop_last() =~= old);
        assert(new.last() == source(q));
        assert(says(q) == source(q));
        lemma_as_many(w.env, ways, back, old);
        lemma_as_many(w.env, to, back, new);
        assert(keys_read(of, w.env, all_parts(w.env, ways, back)));
        assert(keys_read(more, w.env, parts(w.env, way, back)));
        assert(keys_read(all, w.env, all_parts(w.env, to, back)));
        let first = all_of(w.env, ways, old);
        assert(all_of(w.env, to, new) == first + values_of(w.env, way, source(q)));
        if i < of.len() {
            assert(all[i] == of[i]);
            assert(worth(w, of[i].0, here, first[i]));
        } else {
            let k = i - of.len();
            assert(all[i] == more[k]);
            assert(worth(w, more[k].0, here, values_of(w.env, way, says(q))[k]));
        }
    }
}

/// The order that the keys put rows in, by what the sources say of them.
pub(in crate::cql) open spec fn by_sources(
    query: Text,
    cols: Layout,
    ways: Seq<Way>,
    back: bool,
    sources: Seq<Says>,
) -> By {
    |g: Ground, a: Record, b: Record|
        {
            let by = all_parts(g.env, ways, back);
            !(stands(
                by,
                as_keys(all_of(g.env, ways, seen(sources, asked(g, query, cols, a)))),
                as_keys(all_of(g.env, ways, seen(sources, asked(g, query, cols, b)))),
                by.len(),
            ) is After)
        }
}

/// Whether a count that a node states is this one.
pub(in crate::cql) open spec fn counts(j: formal::Json, n: nat) -> bool {
    forall|c: means::Choice<nat>| #[trigger]
        form::count(j) == Some(c) ==> c == means::Choice::Set(n)
}

/// A `keep` of the first rows in the order of some keys gives the first events in
/// the order that the stage says, where rows that stand in the one stand in the other.
pub(in crate::cql) proof fn lemma_ordered_keep(
    j: formal::Json,
    input: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    order: crate::form::Order,
    n_of: formal::Json,
    n: nat,
    ways: Seq<Way>,
    back: bool,
    sources: Seq<Says>,
    by: By,
    is: Before,
)
    requires
        flows(input, names, s, may),
        is_node(
            j,
            "keep"@,
            seq![
                ("input"@, input),
                ("n"@, n_of),
                ("per"@, formal::Json::List(Seq::empty())),
                ("order"@, order.formal()),
            ],
        ),
        counts(n_of, n),
        order_says(names, s.query, s.cols, order.0@, ways, back, s.also, sources),
        forall|g: Ground, a: Record, b: Record|
            fit(g, s, a) && fit(g, s, b) && #[trigger] by_sources(
                s.query,
                s.cols,
                ways,
                back,
                sources,
            )(g, a, b) ==> by(g, a, b),
        stands_as(s, by, is),
    ensures
        flows(j, names, Shape { by, ..s }, behind(may, firsts(is, n))),
{
    let values = |g: Ground, row: Record|
        all_of(g.env, ways, seen(sources, asked(g, s.query, s.cols, row)));
    assert forall|w: World, p: means::Plan| #[trigger]
        says_plan(j, p) && #[trigger] has_plans(w, names) implies keeps_by(
        w,
        p,
        input,
        s,
        by,
        n,
        values,
    ) by {
        reveal_strlit("node");
        reveal_strlit("input");
        reveal_strlit("n");
        reveal_strlit("per");
        reveal_strlit("order");
        reveal_strlit("ties");
        reveal_strlit("past");
        reveal_strlit("missing_key");
        reveal_strlit("list_key");
        let members = seq![
            ("input"@, input),
            ("n"@, n_of),
            ("per"@, formal::Json::List(Seq::empty())),
            ("order"@, order.formal()),
        ];
        lemma_node(j, "keep"@, members);
        assert(members[0].0 == "input"@ && members[1].0 == "n"@ && members[2].0 == "per"@
            && members[3].0 == "order"@);
        lemma_keep_says(j, p);
        let g = ground(w);
        if let means::Plan::Keep { input: q, n: count, per, order: said, ties, past } = p {
            assert(taken(w.env, count) == n);
            assert(per.terms.len() == 0);
            lemma_order(order, said);
            let keys = said->Set_0;
            let all = order.0@;
            assert(keys_read(all, w.env, all_parts(w.env, ways, back)));
            assert forall|row: Record| (#[trigger] values(g, row)).len() == keys.len() by {
                lemma_as_many(g.env, ways, back, seen(sources, asked(g, s.query, s.cols, row)));
            }
            assert forall|here: Scope, k: int|
                fit(g, s, here.row) && 0 <= k < keys.len() implies #[trigger] gives(
                w,
                keys[k].by,
                here,
                values(g, here.row)[k],
            ) by {
                lemma_order_key(all[k], keys[k]);
                assert(worth(w, all[k].0, here, values(g, here.row)[k]));
            }
            let parts = all_parts(w.env, ways, back);
            assert(directions(w.env, keys) =~= parts) by {
                assert forall|k: int| 0 <= k < keys.len() implies #[trigger] directions(
                    w.env,
                    keys,
                )[k] == parts[k] by {
                    lemma_order_key(all[k], keys[k]);
                    assert(picks(all[k].1.formal(), w.env, parts[k].0));
                }
            }
            assert forall|a: Record, b: Record| #[trigger]
                fit(g, s, a) && #[trigger] fit(g, s, b) && !(stands(
                    directions(w.env, keys),
                    as_keys(values(g, a)),
                    as_keys(values(g, b)),
                    keys.len(),
                ) is After) implies by(g, a, b) by {
                assert(by_sources(s.query, s.cols, ways, back, sources)(g, a, b));
            }
        }
    }
    lemma_keep_flows(j, input, names, s, may, by, is, n, values);
}

// ---- Keys that read the columns
/// What the columns of some keys give of what is asked.
pub(in crate::cql) open spec fn column_reads(ways: Seq<Way>) -> Seq<Says> {
    ways.map_values(|way: Way| |q: Asked| read(q, way.0))
}

/// A term of a column has what stands in it.
pub(in crate::cql) proof fn lemma_column_worth(
    names: Names,
    query: Text,
    cols: Layout,
    term: Term,
    column: Text,
)
    requires
        forall|x: means::Term| #[trigger]
            says_term(term.formal(), x) ==> x == means::Term::Field(column, None),
    ensures
        worth_there(names, query, cols, term, |q: Asked| read(q, column)),
{
    let says = |q: Asked| read(q, column);
    assert forall|w: World, here: Scope|
        has_plans(w, names) && #[trigger] sound(
            ground(w),
            query,
            cols,
            here.row,
        ) implies #[trigger] worth(
        w,
        term,
        here,
        says(asked(ground(w), query, cols, here.row)),
    ) by {
        let v = says(asked(ground(w), query, cols, here.row));
        assert forall|x: means::Term| #[trigger] says_term(term.formal(), x) implies gives(
            w,
            x,
            here,
            v,
        ) by {
            lemma_plain_gives(w, x, here, v);
        }
    }
}

/// Of a row that fits, the columns of the module's own are read as what stands in
/// them: the keys put two such rows in the order their columns say.
pub(in crate::cql) proof fn lemma_columns_read(
    g: Ground,
    query: Text,
    cols: Layout,
    ways: Seq<Way>,
    row: Record,
)
    requires
        all_own(ways),
        sound(g, query, cols, row),
    ensures
        seen(column_reads(ways), asked(g, query, cols, row)) == in_columns(ways, row),
{
    assert forall|i: int| 0 <= i < ways.len() implies #[trigger] seen(
        column_reads(ways),
        asked(g, query, cols, row),
    )[i] == in_columns(ways, row)[i] by {
        assert(plain_column(ways[i].0));
        lemma_reads(g, query, cols, row, ways[i].0);
    }
    assert(seen(column_reads(ways), asked(g, query, cols, row)) =~= in_columns(ways, row));
}

// ---- The names of the columns
/// The column of the module's own that the key with this number keeps.
pub(in crate::cql) open spec fn order_name(n: nat) -> Text {
    "$order"@ + digits(n)
}

/// Whether each column of an order is the time's, or one that a number up to `upto`
/// names.
pub(in crate::cql) open spec fn numbered(ways: Seq<Way>, upto: nat) -> bool {
    forall|i: int|
        0 <= i < ways.len() ==> (#[trigger] ways[i]).0 == "$time"@ || exists|k: nat|
            k <= upto && ways[i].0 == #[trigger] order_name(k)
}

/// Digits of a number: the last one and those before.
proof fn lemma_digits(n: nat)
    ensures
        digits(n).len() >= 1,
        n >= 10 <==> digits(n).len() >= 2,
        forall|i: int| 0 <= i < digits(n).len() ==> '0' <= #[trigger] digits(n)[i] <= '9',
        digits(n).last() as u32 == '0' as u32 + n % 10,
        n >= 10 ==> digits(n).drop_last() == digits(n / 10),
    decreases n,
{
    if n >= 10 {
        lemma_digits(n / 10);
        assert(digits(n).drop_last() =~= digits(n / 10));
    }
}

/// Two numbers have two texts.
pub proof fn lemma_digits_apart(a: nat, b: nat)
    requires
        digits(a) == digits(b),
    ensures
        a == b,
    decreases a,
{
    lemma_digits(a);
    lemma_digits(b);
    assert(a % 10 == b % 10);
    if a >= 10 {
        assert(b >= 10);
        lemma_digits_apart(a / 10, b / 10);
    } else {
        assert(b < 10);
    }
}

/// The column of a key is one of the module's own that reads what stands in it, and
/// is none of the event's.
pub(in crate::cql) proof fn lemma_order_name(n: nat)
    ensures
        plain_column(order_name(n)),
        !of_the_event(order_name(n)),
        order_name(n) != "$time"@,
{
    reveal_strlit("$order");
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    reveal_strlit("$id");
    lemma_digits(n);
    let c = order_name(n);
    assert(c[0] == '$' && c[1] == 'o');
    assert("$time"@[1] == 't' && "$arrived"@[1] == 'a' && "$id"@[1] == 'i');
    assert forall|i: int| 0 <= i < c.len() implies #[trigger] c[i] != '.' by {
        if i >= 6 {
            assert(c[i] == digits(n)[i - 6]);
        }
    }
}

/// A higher number names a column that no key has.
pub(in crate::cql) proof fn lemma_new_name(ways: Seq<Way>, upto: nat, n: nat)
    requires
        numbered(ways, upto),
        upto < n,
    ensures
        !columns(ways).contains(order_name(n)),
{
    if columns(ways).contains(order_name(n)) {
        let i = choose|i: int| 0 <= i < ways.len() && columns(ways)[i] == order_name(n);
        assert(ways[i].0 == order_name(n));
        lemma_order_name(n);
        let k = choose|k: nat| k <= upto && ways[i].0 == #[trigger] order_name(k);
        reveal_strlit("$order");
        assert(digits(k) =~= order_name(k).skip(6));
        assert(digits(n) =~= order_name(n).skip(6));
        lemma_digits_apart(k, n);
    }
}

} // verus!
