//! `ORDER-BY` and `LIMIT`: the first rows, in the order at hand.
//!
//! What is proved: as many rows as the limit says, first in an order that sorts them by
//! the columns of the last `ORDER-BY`, or in any where there is none.
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, Table, is_order, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::as_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, in_order, key, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Word;
use vstd::prelude::*;

use super::column::{Column, because};
#[cfg(verus_keep_ghost)]
use super::column::{lemma_raw, raw};
#[cfg(verus_keep_ghost)]
use super::given::{
    How, May, all_in_order, given, is_below, is_read, lemma_given_dressed, lemma_given_step,
    lemma_part_is_below, lowers, place_of, row_alone, rows_of, setting, sorts, steps, then,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{Named, open_name, value_of};
use super::place::{Lower, unknown};
#[cfg(verus_keep_ghost)]
use super::results::{self, Known, Row, Setting};
#[cfg(verus_keep_ghost)]
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, From, Keys, Limit, Order, Plan, Unknown};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, each, lemma_there, nodes, says_plan, says_term};
use crate::placed::term;
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_open_option;
#[cfg(verus_keep_ghost)]
use crate::told::rows::{directions, is_sorted, lemma_keep_sorted_tells, stands, within};
#[cfg(verus_keep_ghost)]
use crate::told::{first_in, gives, worth};
use crate::words::{Dir, KeepTies, PastKeep, Place};

/// The order of a result: what the last `ORDER-BY` says, until a clause reads it.
#[verus_verify]
pub struct Sorted {
    /// The columns that have what it sorts by, as they are in the rows at hand.
    pub by: Vec<Column>,
    /// Which way each goes: whether it says `DESC`, where it says one.
    pub ways: Vec<Option<bool>>,
    /// Where it is.
    pub at: ByteSpan,
    /// Whether a `LIMIT` reads it.
    pub read: bool,
}

verus! {

/// The columns that rows are sorted by.
pub open spec fn sorts_of(of: Option<Sorted>) -> Seq<Named> {
    match of {
        Some(of) => sorts(of.by@),
        None => Seq::empty(),
    }
}

/// Which way each goes.
pub open spec fn ways_of(of: Option<Sorted>) -> Option<Seq<Option<bool>>> {
    match of {
        Some(of) => Some(of.ways@),
        None => None,
    }
}

/// Which way a field goes, and where the rows without it stand.
pub open spec fn way_of(e: Env, down: Option<bool>) -> (Dir, Place) {
    (
        if down == Some(true) || (down is None && results::picks_second(e, "order_direction"@)) {
            Dir::Desc
        } else {
            Dir::Asc
        },
        if results::picks_second(e, results::nulls_of(down)) {
            Place::First
        } else {
            Place::Last
        },
    )
}

/// What a `keep` reads of a column to sort a row: where no page says what a read
/// gives, the answer as it is.
pub open spec fn sorted_value(e: Env, of: Named, row: Record) -> Value {
    super::column::raw(e, of, row)
}

/// The same of each column.
pub open spec fn sorted_values(e: Env, by: Seq<Named>, row: Record) -> Seq<Value> {
    by.map_values(|of: Named| sorted_value(e, of, row))
}

/// A list of one value is the same key as that value.
proof fn lemma_key_one(v: Value)
    ensures
        key(one(v)) == key(v),
    decreases v,
{
    if let Value::List(items) = v {
        if items.len() == 1 {
            lemma_key_one(items[0]);
        }
    }
}

/// What a `keep` reads sorts a row as the meaning's place of it does.
proof fn lemma_sorted_keys(e: Env, by: Seq<Named>, row: Record)
    ensures
        as_keys(sorted_values(e, by, row)) == as_keys(place_of(e, by, row)),
{
    assert forall|i: int| 0 <= i < by.len() implies key(#[trigger] sorted_value(e, by[i], row))
        == key(value_of(row_alone(e, row), by[i])) by {
        lemma_raw(row_alone(e, row), by[i]);
        lemma_key_one(raw(e, by[i], row));
    }
    assert(as_keys(sorted_values(e, by, row)) =~= as_keys(place_of(e, by, row)));
}

/// Whether a term has what a `keep` reads of a column.
pub open spec fn reads_column(w: World, x: means::Term, here: Scope, of: Named) -> bool {
    admits(w.module, w.env) ==> gives(w, x, here, sorted_value(w.env, of, here.row))
}

/// Whether a key of an order sorts by a column, this way.
pub open spec fn key_is(
    k: (Term, Choice<Dir>, Choice<Place>),
    of: Named,
    down: Option<bool>,
) -> bool {
    &&& forall|x: means::Term, w: World, here: Scope|
        says_term(k.0.formal(), x) ==> #[trigger] reads_column(w, x, here, of)
    &&& forall|c: means::Choice<Dir>, e: Env|
        form::option::<Dir>(k.1.formal()) == Some(c) ==> #[trigger] taken(e, c) == way_of(e, down).0
    &&& forall|c: means::Choice<Place>, e: Env|
        form::option::<Place>(k.2.formal()) == Some(c) ==> #[trigger] taken(e, c) == way_of(
            e,
            down,
        ).1
}

/// Whether the keys of an order are those of the sort that waits.
pub open spec fn keys_are(
    keys: Seq<(Term, Choice<Dir>, Choice<Place>)>,
    sorted: Option<Sorted>,
) -> bool {
    match sorted {
        Some(of) => keys.len() == of.by@.len() && of.by@.len() == of.ways@.len() && forall|i: int|
            0 <= i < keys.len() ==> key_is(#[trigger] keys[i], of.by@[i].means(), of.ways@[i]),
        None => keys.len() == 0,
    }
}

/// What a `keep` reads of a row, column by column.
pub open spec fn values_of(e: Env, by: Seq<Named>) -> spec_fn(Record) -> Seq<Value> {
    |row: Record| sorted_values(e, by, row)
}

/// The keys of the sort that waits read its columns, each the way that the meaning goes.
proof fn lemma_order_keys(
    w: World,
    keys: Seq<(Term, Choice<Dir>, Choice<Place>)>,
    of: Seq<means::OrderKey>,
    sorted: Option<Sorted>,
)
    requires
        admits(w.module, w.env),
        of.len() == keys.len(),
        forall|i: int|
            0 <= i < keys.len() ==> nodes::says_order_key(
                nodes::order_key(keys[i]),
                #[trigger] of[i],
            ),
        keys_are(keys, sorted),
    ensures
        directions(w.env, of) == results::ways(w.env, ways_of(sorted)),
        forall|here: Scope, i: int|
            0 <= i < of.len() ==> #[trigger] gives(
                w,
                of[i].by,
                here,
                values_of(w.env, sorts_of(sorted))(here.row)[i],
            ),
{
    let by = sorts_of(sorted);
    let ways = results::ways(w.env, ways_of(sorted));
    assert(by.len() == keys.len());
    assert(ways.len() == keys.len());
    assert forall|i: int| 0 <= i < of.len() implies #[trigger] directions(w.env, of)[i] == ways[i]
        && forall|here: Scope| #[trigger]
        gives(w, of[i].by, here, values_of(w.env, by)(here.row)[i]) by {
        let column = sorted->0.by@[i];
        let down = sorted->0.ways@[i];
        nodes::lemma_order_key(keys[i], of[i]);
        assert(key_is(keys[i], column.means(), down));
        assert(by[i] == column.means());
        assert(taken(w.env, of[i].dir) == way_of(w.env, down).0);
        assert(taken(w.env, of[i].missing) == way_of(w.env, down).1);
        assert(ways[i] == way_of(w.env, down));
        assert forall|here: Scope| #[trigger]
            gives(w, of[i].by, here, values_of(w.env, by)(here.row)[i]) by {
            assert(reads_column(w, of[i].by, here, column.means()));
        }
    }
    assert(directions(w.env, of) =~= ways);
    assert forall|here: Scope, i: int| 0 <= i < of.len() implies #[trigger] gives(
        w,
        of[i].by,
        here,
        values_of(w.env, sorts_of(sorted))(here.row)[i],
    ) by {
        assert(directions(w.env, of)[i] == ways[i]);
    }
}

/// Rows sorted by what a `keep` reads are sorted by their places in the meaning.
proof fn lemma_sorted_places(
    by: Seq<Named>,
    t: Table,
    found: Seq<int>,
    s: Setting,
    ways: Seq<(Dir, Place)>,
)
    requires
        is_order(found, t.len()),
        is_sorted(t, found, ways, values_of(s.env, by)),
    ensures
        forall|i: int, j: int|
            #![trigger found[i], found[j]]
            0 <= i < j < found.len() ==> !(stands(
                ways,
                as_keys(rows_of(s.env, by, t)[found[i]].place),
                as_keys(rows_of(s.env, by, t)[found[j]].place),
                ways.len(),
            ) is After),
{
    hide(stands);
    hide(sorted_values);
    hide(place_of);
    let before = rows_of(s.env, by, t);
    assert forall|i: int, j: int| #![trigger found[i], found[j]] 0 <= i < j < found.len() implies !(
    stands(
        ways,
        as_keys(before[found[i]].place),
        as_keys(before[found[j]].place),
        ways.len(),
    ) is After) by {
        let (a, b) = (found[i], found[j]);
        assert(0 <= a < t.len());
        assert(0 <= b < t.len());
        lemma_sorted_keys(s.env, by, t[a].row);
        lemma_sorted_keys(s.env, by, t[b].row);
        assert(values_of(s.env, by)(t[a].row) == sorted_values(s.env, by, t[a].row));
        assert(values_of(s.env, by)(t[b].row) == sorted_values(s.env, by, t[b].row));
        assert(before[a].place == place_of(s.env, by, t[a].row));
        assert(before[b].place == place_of(s.env, by, t[b].row));
    }
}

/// The first rows of a table in a sorted order are the first of the meaning's rows.
proof fn lemma_first_rows(
    by: Seq<Named>,
    t: Table,
    found: Seq<int>,
    rows: u32,
    s: Setting,
    k: Known,
)
    requires
        all_in_order(t),
        is_order(found, t.len()),
        is_sorted(t, found, results::ways(s.env, k.sorted), values_of(s.env, by)),
    ensures
        all_in_order(first_in(t, found, rows as nat)),
        results::is_first(
            s,
            k,
            rows as nat,
            rows_of(s.env, by, t),
            rows_of(s.env, by, first_in(t, found, rows as nat)),
        ),
{
    hide(stands);
    hide(place_of);
    let out = first_in(t, found, rows as nat);
    assert forall|i: int| 0 <= i < out.len() implies in_order((#[trigger] out[i]).row) by {
        assert(0 <= found[i] < t.len());
    }
    let before = rows_of(s.env, by, t);
    let after = rows_of(s.env, by, out);
    lemma_sorted_places(by, t, found, s, results::ways(s.env, k.sorted));
    let n = if (rows as nat) < before.len() {
        rows as nat
    } else {
        before.len()
    };
    let chosen = Seq::new(n, |i: int| before[found[i]]);
    assert(out.len() == n);
    assert forall|i: int| 0 <= i < n implies #[trigger] after[i] == chosen[i] by {
        assert(0 <= found[i] < t.len());
        assert(out[i] == t[found[i]]);
    }
    assert(after =~= chosen);
    assert(is_order(found, before.len()));
}

/// A `keep` with no `per` gives the first rows of its input as the meaning has them.
proof fn lemma_first_step(
    w: World,
    p: means::Plan,
    at: Scope,
    keys: Seq<(Term, Choice<Dir>, Choice<Place>)>,
    sorted: Option<Sorted>,
    rows: u32,
    s: Setting,
    k: Known,
)
    requires
        admits(w.module, w.env),
        p matches means::Plan::Keep { n, per, order, ties, past, .. } && per.terms.len() == 0
            && ties == means::Choice::Set(KeepTies::Pick) && past == means::Choice::Set(
            PastKeep::Cut,
        ) && n == means::Choice::Set(rows as nat) && order is Set && order->Set_0.len()
            == keys.len() && forall|i: int|
            0 <= i < keys.len() ==> nodes::says_order_key(
                nodes::order_key(keys[i]),
                #[trigger] order->Set_0[i],
            ),
        keys_are(keys, sorted),
        k.sorted == ways_of(sorted),
        s.env == w.env,
    ensures
        p matches means::Plan::Keep { input, .. } && steps(
            (p, w, at),
            (*input, w, at.part(0)),
            sorts_of(sorted),
            sorts_of(sorted),
            s,
            |s: Setting, before: Seq<Row>, out: Seq<Row>|
                results::is_first(s, k, rows as nat, before, out),
        ),
{
    let by = sorts_of(sorted);
    let of = p->Keep_order->Set_0;
    let values = values_of(w.env, by);
    lemma_order_keys(w, keys, of, sorted);
    assert forall|here: Scope, i: int|
        within(here, at) && 0 <= i < of.len() implies #[trigger] gives(
        w,
        of[i].by,
        here,
        values(here.row)[i],
    ) by {}
    assert forall|row: Record| #[trigger] values(row).len() == of.len() by {
        assert(by.len() == keys.len());
    }
    lemma_keep_sorted_tells(w, p, at, values);
    let input = *p->Keep_input;
    if let Ok(t) = table(w, input, at.part(0)) {
        if all_in_order(t) {
            let out = table(w, p, at)->Ok_0;
            let found = choose|found: Seq<int>| #[trigger]
                is_order(found, t.len()) && is_sorted(t, found, directions(w.env, of), values)
                    && out == first_in(t, found, rows as nat);
            lemma_first_rows(by, t, found, rows, s, k);
        }
    }
}

/// The node of a `keep` with no `per` is read as that, with its keys.
proof fn lemma_first_node(
    j: formal::Json,
    input: formal::Json,
    limit: formal::Json,
    order: Order,
    rows: u32,
    p: means::Plan,
)
    requires
        says_plan(j, p),
        nodes::is_node(
            j,
            "keep"@,
            seq![
                ("input"@, input),
                ("n"@, limit),
                ("per"@, formal::Json::List(Seq::empty())),
                ("order"@, order.formal()),
                ("past"@, PastKeep::Cut.formal()),
                ("ties"@, KeepTies::Pick.formal()),
            ],
        ),
        forall|c: means::Choice<nat>|
            form::count(limit) == Some(c) ==> c == means::Choice::Set(rows as nat),
    ensures
        p matches means::Plan::Keep { input: q, n, per, order: o, ties, past } && says_plan(
            input,
            *q,
        ) && per.terms.len() == 0 && ties == means::Choice::Set(KeepTies::Pick) && past
            == means::Choice::Set(PastKeep::Cut) && n == means::Choice::Set(rows as nat) && o is Set
            && o->Set_0.len() == order.0@.len() && forall|i: int|
            0 <= i < order.0@.len() ==> nodes::says_order_key(
                nodes::order_key(order.0@[i]),
                #[trigger] o->Set_0[i],
            ),
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("n");
    reveal_strlit("per");
    reveal_strlit("order");
    reveal_strlit("past");
    reveal_strlit("ties");
    reveal_strlit("keep");
    reveal_strlit("missing_key");
    reveal_strlit("list_key");
    let all = seq![
        ("node"@, formal::Json::Str("keep"@)),
        ("input"@, input),
        ("n"@, limit),
        ("per"@, formal::Json::List(Seq::empty())),
        ("order"@, order.formal()),
        ("past"@, PastKeep::Cut.formal()),
        ("ties"@, KeepTies::Pick.formal()),
    ];
    assert(all =~= seq![("node"@, formal::Json::Str("keep"@))] + seq![
        ("input"@, input),
        ("n"@, limit),
        ("per"@, formal::Json::List(Seq::empty())),
        ("order"@, order.formal()),
        ("past"@, PastKeep::Cut.formal()),
        ("ties"@, KeepTies::Pick.formal()),
    ]);
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    lemma_there(all, 3);
    lemma_there(all, 4);
    lemma_there(all, 5);
    lemma_there(all, 6);
    nodes::lemma_keep_says(j, p);
    if let means::Plan::Keep { order: o, ties, past, .. } = p {
        nodes::lemma_order(order, o);
        nodes::lemma_set(KeepTies::Pick, ties);
        nodes::lemma_set(PastKeep::Cut, past);
    }
}

/// The first rows of a plan are those that `ORDER-BY` and `LIMIT` leave.
proof fn lemma_first_given(
    input: formal::Json,
    node: formal::Json,
    r: formal::Json,
    limit: formal::Json,
    order: Order,
    rows: u32,
    sorted: Option<Sorted>,
    how: How,
    may: May,
    k: Known,
)
    requires
        given(input, how, sorts_of(sorted), may),
        k.sorted == ways_of(sorted),
        keys_are(order.0@, sorted),
        nodes::is_node(
            node,
            "keep"@,
            seq![
                ("input"@, input),
                ("n"@, limit),
                ("per"@, formal::Json::List(Seq::empty())),
                ("order"@, order.formal()),
                ("past"@, PastKeep::Cut.formal()),
                ("ties"@, KeepTies::Pick.formal()),
            ],
        ),
        dressed(r, node),
        forall|c: means::Choice<nat>|
            form::count(limit) == Some(c) ==> c == means::Choice::Set(rows as nat),
    ensures
        given(
            r,
            how,
            sorts_of(sorted),
            then(
                may,
                |s: Setting, before: Seq<Row>, out: Seq<Row>|
                    results::is_first(s, k, rows as nat, before, out),
            ),
        ),
{
    let by = sorts_of(sorted);
    let step = |s: Setting, before: Seq<Row>, out: Seq<Row>|
        results::is_first(s, k, rows as nat, before, out);
    assert forall|p: means::Plan, w: World, at: Scope|
        #![trigger says_plan(node, p), is_read(how, w, at)]
        says_plan(node, p) && is_read(how, w, at) implies exists|q: means::Plan, below: Scope|
        says_plan(input, q) && is_below(how, w, at, how, w, below) && #[trigger] steps(
            (p, w, at),
            (q, w, below),
            by,
            by,
            setting(how, w, at),
            step,
        ) by {
        lemma_first_node(node, input, limit, order, rows, p);
        lemma_part_is_below(how, w, at, 0);
        lemma_first_step(w, p, at, order.0@, sorted, rows, setting(how, w, at), k);
        let q = *p->Keep_input;
        assert(steps((p, w, at), (q, w, at.part(0)), by, by, setting(how, w, at), step));
    }
    lemma_given_step(input, node, how, by, by, may, step);
    lemma_given_dressed(r, node, how, by, then(may, step));
}

} // verus!

/// Which way a field of an `ORDER-BY` goes: what it says, else either.
#[verus_spec(r =>
    ensures
        forall|c: means::Choice<Dir>, e: Env|
            form::option::<Dir>(r.formal()) == Some(c) ==> #[trigger] taken(e, c) == way_of(e, way).0,
)]
fn direction(way: Option<bool>) -> Choice<Dir> {
    match way {
        Some(true) => {
            let r = Choice::of(Dir::Desc);
            proof! {
                assert forall|c: means::Choice<Dir>, e: Env|
                    form::option::<Dir>(r.formal()) == Some(c) implies #[trigger] taken(e, c) == way_of(e, way).0 by {
                    nodes::lemma_set(Dir::Desc, c);
                }
            }
            r
        }
        Some(false) => {
            let r = Choice::of(Dir::Asc);
            proof! {
                assert forall|c: means::Choice<Dir>, e: Env|
                    form::option::<Dir>(r.formal()) == Some(c) implies #[trigger] taken(e, c) == way_of(e, way).0 by {
                    nodes::lemma_set(Dir::Asc, c);
                }
            }
            r
        }
        None => {
            let why = unknown("order_direction");
            let r = Choice::open(&why, Dir::Asc, Dir::Desc);
            proof! {
                assert forall|c: means::Choice<Dir>, e: Env|
                    form::option::<Dir>(r.formal()) == Some(c) implies #[trigger] taken(e, c) == way_of(e, way).0 by {
                    lemma_open_option(why, Dir::Asc, Dir::Desc, c);
                }
            }
            r
        }
    }
}

/// Where the rows without a value stand, which no page says: each way of sorting has its
/// own answer.
#[verus_spec(r =>
    ensures
        forall|c: means::Choice<Place>, e: Env|
            form::option::<Place>(r.formal()) == Some(c) ==> #[trigger] taken(e, c) == way_of(e, way).1,
)]
fn nulls(way: Option<bool>) -> Choice<Place> {
    let id = match way {
        None => "exabeam:order_nulls",
        Some(false) => "exabeam:order_nulls:asc",
        Some(true) => "exabeam:order_nulls:desc",
    };
    let why = Unknown::new(id, &because("order_nulls"));
    proof! {
        reveal_strlit("exabeam:");
        reveal_strlit("order_nulls");
        reveal_strlit("order_nulls:asc");
        reveal_strlit("order_nulls:desc");
        reveal_strlit("exabeam:order_nulls");
        reveal_strlit("exabeam:order_nulls:asc");
        reveal_strlit("exabeam:order_nulls:desc");
        assert(why.name() =~= open_name(results::nulls_of(way)));
    }
    let r = Choice::open(&why, Place::Last, Place::First);
    proof! {
        assert forall|c: means::Choice<Place>, e: Env|
            form::option::<Place>(r.formal()) == Some(c) implies #[trigger] taken(e, c) == way_of(e, way).1 by {
            lemma_open_option(why, Place::Last, Place::First, c);
        }
    }
    r
}

#[verus_verify]
impl Lower<'_, '_> {
    /// The first `rows` of a result, `stated` saying whether the query does: else it is
    /// what a search returns.
    #[verus_spec(r =>
        requires
            sorted matches Some(of) ==> of.by@.len() == of.ways@.len(),
        ensures
            forall|how: How, may: May, k: Known|
                #![trigger given(plan.formal(), how, sorts_of(*sorted), may), k.sorted]
                given(plan.formal(), how, sorts_of(*sorted), may) && k.sorted == ways_of(*sorted) && lowers(*self, how)
                    ==> given(r.formal(), how, sorts_of(*sorted), then(may, |s: Setting, before: Seq<Row>, out: Seq<Row>|
                        results::is_first(s, k, rows as nat, before, out))),
    )]
    pub fn first(
        &self,
        plan: Plan,
        sorted: &Option<Sorted>,
        rows: u32,
        stated: bool,
        at: ByteSpan,
    ) -> Plan {
        let mut order = Order(Vec::new());
        if let Some(of) = sorted {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= of.by@.len(),
                    of.by@.len() == of.ways@.len(),
                    order.0@.len() == i,
                    forall|a: int|
                        0 <= a < i ==> key_is(#[trigger] order.0@[a], of.by@[a].means(), of.ways@[a]),
                decreases of.by@.len() - i,
            ))]
            while i < of.by.len() {
                let dir = direction(of.ways[i]);
                let nulls = nulls(of.ways[i]);
                let written = of.by[i].term();
                proof_decl! { let ghost made = written; }
                let by = term(self.s, written, of.at);
                proof! {
                    let column = of.by@[i as int];
                    let down = of.ways@[i as int];
                    assert forall|x: means::Term, w: World, here: Scope|
                        says_term(by.formal(), x) implies #[trigger] reads_column(w, x, here, column.means()) by {
                        assert(says_term(made.formal(), x));
                        if admits(w.module, w.env) {
                            assert(worth(w, made, here, raw(w.env, column.means(), here.row)));
                        }
                    }
                }
                order.0.push((by, dir, nulls));
                i += 1;
            }
        }
        proof_decl! { let ghost count = rows; }
        let rows = if stated {
            Limit::stated(rows)
        } else {
            Limit::by(From::Default, rows)
        };
        proof_decl! {
            let ghost input = plan.formal();
            let ghost ordered = order;
            let ghost limit = rows.formal();
        }
        let first = plan.keep(rows, Keys::None, order);
        proof_decl! { let ghost one = first.formal(); }
        let cut_off = first.past(PastKeep::Cut);
        proof_decl! { let ghost two = cut_off.formal(); }
        let tied = cut_off.ties(KeepTies::Pick);
        proof_decl! { let ghost node = tied.formal(); }
        let r = tied.at(self.s.place(at), self.s.via());
        proof! {
            assert(Keys::<Term>::None.of() =~= Seq::<Term>::empty());
            assert(each(Keys::<Term>::None.of())->List_0 =~= Seq::<formal::Json>::empty());
            assert(Keys::<Term>::None.options() =~= Seq::<(Text, formal::Json)>::empty());
            let head = seq![("input"@, input), ("n"@, limit), ("per"@, each(Keys::<Term>::None.of()))];
            let body = seq![
                ("input"@, input),
                ("n"@, limit),
                ("per"@, formal::Json::List(Seq::empty())),
                ("order"@, ordered.formal()),
            ];
            assert(head + Keys::<Term>::None.options() + seq![("order"@, ordered.formal())] =~= body);
            assert(nodes::is_node(one, "keep"@, body));
            let past = seq![("past"@, PastKeep::Cut.formal())];
            let ties = seq![("ties"@, KeepTies::Pick.formal())];
            assert(nodes::is_node(two, "keep"@, body + past));
            assert(nodes::is_node(node, "keep"@, body + past + ties));
            assert(body + past + ties =~= seq![
                ("input"@, input),
                ("n"@, limit),
                ("per"@, formal::Json::List(Seq::empty())),
                ("order"@, ordered.formal()),
                ("past"@, PastKeep::Cut.formal()),
                ("ties"@, KeepTies::Pick.formal()),
            ]);
            assert(limit == count.formal() || limit == nodes::by_whom(count.formal(), From::Default));
            assert forall|c: means::Choice<nat>| form::count(limit) == Some(c) implies c == means::Choice::Set(count as nat) by {
                nodes::lemma_count(count, c);
            }
            assert forall|how: How, may: May, k: Known|
                #![trigger given(input, how, sorts_of(*sorted), may), k.sorted]
                given(input, how, sorts_of(*sorted), may) && k.sorted == ways_of(*sorted)
                implies given(r.formal(), how, sorts_of(*sorted), then(may, |s: Setting, before: Seq<Row>, out: Seq<Row>|
                    results::is_first(s, k, count as nat, before, out))) by {
                lemma_first_given(input, node, r.formal(), limit, ordered, count, *sorted, how, may, k);
            }
        }
        r
    }
}

#[cfg(test)]
mod tests {
    use serde_json::Value;

    use super::super::tests::{having, module};

    /// The `keep`s of a search that sort by something.
    fn sorted(query: &str) -> Vec<Value> {
        let mut keeps = having(&module(query), "node", "keep");
        keeps.retain(|keep| keep["order"].as_array().is_some_and(|by| !by.is_empty()));
        keeps
    }

    #[test]
    fn each_field_of_an_order_has_its_way_where_one_is_written() {
        let keeps = sorted("SELECT * ORDER-BY user ASC, host DESC, bytes_in LIMIT 5");
        assert_eq!(keeps.len(), 1);
        assert_eq!(keeps[0]["n"], 5);
        let by = keeps[0]["order"].as_array().unwrap();
        let fields: Vec<&Value> = by.iter().map(|key| &key["by"]["field"]).collect();
        assert_eq!(fields, ["user", "host", "bytes_in"]);
        assert_eq!(by[0]["dir"], "asc");
        assert_eq!(by[1]["dir"], "desc");
        assert_eq!(by[2]["dir"]["id"], "exabeam:order_direction");
        assert_eq!(by[0]["missing"]["id"], "exabeam:order_nulls:asc");
        assert_eq!(by[1]["missing"]["id"], "exabeam:order_nulls:desc");
        assert_eq!(by[2]["missing"]["id"], "exabeam:order_nulls");
        for key in by {
            assert_eq!(key["missing"]["reason"], by[2]["missing"]["reason"]);
        }
    }

    /// The default limit of a search reads an order too, and a `SELECT` behind it
    /// has new rows, which it does not sort.
    #[test]
    fn an_order_is_read_by_the_next_limit() {
        let keeps = sorted("ORDER-BY user");
        assert_eq!(keeps.len(), 1);
        assert_eq!(keeps[0]["n"]["value"], 3000);
        assert!(sorted("x | ORDER-BY user | SELECT user LIMIT 1").is_empty());
        assert_eq!(sorted("x | ORDER-BY user | user:\"a\" | LIMIT 1").len(), 1);
    }
}
