//! The columns that a `map` makes after the `group` of a `summarize` (#5243): what an aggregate
//! of no value is in KQL, where a module's aggregate gives something else.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Scope, Stop, Table as Tuples, as_map};
use opentide_semantics::keys::{Group, with_ints};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means_as;
use opentide_semantics::value::{Record, Text, Value, column, in_order, one, over};
use vstd::prelude::*;

use super::super::meaning::{Asked, Tabled};
use super::super::projected::lemma_filled;
use super::super::staged::{all_fit, bare_rows, gives_so};
use super::super::tabular::after::{finishes, has_there};
use super::summed::*;
use super::told::told_row;
use super::*;
use crate::form::{Term, Value as _};
use crate::made::says_term;
use crate::told::applied::{
    lemma_column_there, lemma_over_in_order, lemma_over_map, lemma_same_columns, lemma_staying_less,
};
use crate::told::outcomes::{comes, just, worth_any};
use crate::told::rows::{lemma_map_on, within};
use crate::told::{alike, gives as term_gives};

verus! {

// ------------------------------------------------------------------ what is made after the group
/// What is made after a group: its columns, which aggregate each is of, and the group's node.
pub(in crate::kql) ghost struct Tail {
    pub(in crate::kql) set: Seq<(String, Term)>,
    pub(in crate::kql) from: Seq<int>,
    pub(in crate::kql) group: formal::Json,
}

/// What is made after the group of an aggregate's column, by what the walk made of its value.
pub(in crate::kql) open spec fn rest_made(made: Made, ask: Said) -> Option<Rest> {
    rest_of(ask.which, made_ty(made))
}

/// Whether one column is made after the group for each aggregate that asks for it, under the
/// name that the aggregate has.
pub(in crate::kql) open spec fn ends_so(
    set: Seq<(String, Term)>,
    from: Seq<int>,
    names: Seq<Text>,
    calls: Seq<Made>,
    asks: Seq<Said>,
) -> bool {
    &&& set.len() == from.len()
    &&& forall|j: int|
        0 <= j < from.len() ==> 0 <= #[trigger] from[j] < asks.len() && ends_one(
            set[j],
            names[from[j]],
            calls[from[j]],
            asks[from[j]],
        )
    &&& forall|i: int, j: int| 0 <= i < j < from.len() ==> #[trigger] from[i] < #[trigger] from[j]
    &&& forall|k: int|
        0 <= k < asks.len() && rest_made(#[trigger] calls[k], asks[k]) is Some ==> from.contains(k)
}

/// One such column.
pub(in crate::kql) open spec fn ends_one(
    set: (String, Term),
    name: Text,
    made: Made,
    ask: Said,
) -> bool {
    &&& set.0@ == name
    &&& rest_made(made, ask) matches Some(rest) && finishes(set.1, name, rest)
}

/// One aggregate more, of which no column is made after the group.
pub(in crate::kql) proof fn lemma_ends_without(
    set: Seq<(String, Term)>,
    from: Seq<int>,
    names: Seq<Text>,
    calls: Seq<Made>,
    asks: Seq<Said>,
    n: int,
    made: Made,
)
    requires
        0 <= n < asks.len(),
        calls.len() == n,
        ends_so(set, from, names, calls, asks.take(n)),
        rest_made(made, asks[n]) is None,
    ensures
        ends_so(set, from, names, calls.push(made), asks.take(n + 1)),
{
    let (more, few) = (calls.push(made), asks.take(n + 1));
    assert forall|j: int| 0 <= j < from.len() implies 0 <= #[trigger] from[j] < few.len()
        && ends_one(set[j], names[from[j]], more[from[j]], few[from[j]]) by {
        assert(few[from[j]] == asks.take(n)[from[j]]);
    }
    assert forall|k: int|
        0 <= k < few.len() && rest_made(#[trigger] more[k], few[k]) is Some implies from.contains(
        k,
    ) by {
        if k < n {
            assert(more[k] == calls[k] && few[k] == asks.take(n)[k]);
        }
    }
}

/// One aggregate more, with its column made after the group.
pub(in crate::kql) proof fn lemma_ends_with(
    set: Seq<(String, Term)>,
    from: Seq<int>,
    names: Seq<Text>,
    calls: Seq<Made>,
    asks: Seq<Said>,
    n: int,
    made: Made,
    one: (String, Term),
)
    requires
        0 <= n < asks.len(),
        calls.len() == n,
        ends_so(set, from, names, calls, asks.take(n)),
        ends_one(one, names[n], made, asks[n]),
    ensures
        ends_so(set.push(one), from.push(n), names, calls.push(made), asks.take(n + 1)),
{
    let (more, few) = (calls.push(made), asks.take(n + 1));
    let (ends, all) = (set.push(one), from.push(n));
    assert forall|j: int| 0 <= j < all.len() implies 0 <= #[trigger] all[j] < few.len() && ends_one(
        ends[j],
        names[all[j]],
        more[all[j]],
        few[all[j]],
    ) by {
        if j < from.len() {
            assert(all[j] == from[j]);
            assert(few[from[j]] == asks.take(n)[from[j]]);
        }
    }
    assert forall|k: int|
        0 <= k < few.len() && rest_made(#[trigger] more[k], few[k]) is Some implies all.contains(
        k,
    ) by {
        if k < n {
            assert(more[k] == calls[k] && few[k] == asks.take(n)[k]);
            let j = choose|j: int| 0 <= j < from.len() && from[j] == k;
            assert(all[j] == k);
        } else {
            assert(all[from.len() as int] == k);
        }
    }
}

// ------------------------------------------------------------------ the row of a group
/// The value that the column after the group reads, of an aggregate's.
spec fn there(row: Record, name: Text) -> Value {
    one(column(Value::Map(row), name))
}

/// What is set after the group, at a row of it.
pub(super) open spec fn ends_of(
    q: Asked,
    t: Tabled,
    sg: Summing,
    from: Seq<int>,
    row: Record,
) -> Seq<(Text, Value)> {
    Seq::new(from.len(), |j: int| (own_at(sg, from[j]), end_at(q, t, sg, from[j], row)))
}

/// The name of the column of an aggregate.
pub(super) open spec fn own_at(sg: Summing, k: int) -> Text {
    sum_names(sg)[sg.keys.len() + k]
}

/// What stands in it after.
pub(super) open spec fn end_at(q: Asked, t: Tabled, sg: Summing, k: int, row: Record) -> Value {
    finish_of(q, t, asked_of(sg)[k], one(column(Value::Map(row), own_at(sg, k))))
}

/// Whether rows are those of a group with what is set after it.
pub(super) open spec fn is_ended(
    q: Asked,
    t: Tabled,
    sg: Summing,
    from: Seq<int>,
    out: Tuples,
    last: Tuples,
) -> bool {
    &&& last.len() == out.len()
    &&& forall|g: int|
        0 <= g < out.len() ==> (#[trigger] last[g]).row == over(
            out[g].row,
            ends_of(q, t, sg, from, out[g].row),
        )
}

/// Whether the columns made after the group can read a row of it.
pub(super) open spec fn can_end(q: Asked, t: Tabled, sg: Summing, from: Seq<int>) -> spec_fn(
    Record,
) -> bool {
    |row: Record|
        forall|j: int| 0 <= j < from.len() ==> ends_well(q, t, sg, #[trigger] from[j], row)
}

pub(super) open spec fn ends_well(q: Asked, t: Tabled, sg: Summing, k: int, row: Record) -> bool {
    let e = asked_of(sg)[k];
    is_ready(e.which, reads_ty(q, t, e), one(column(Value::Map(row), own_at(sg, k))))
}

/// Whether what a group gives is what the stage allows once the columns after it are made.
pub(super) open spec fn ends_allowed(
    q: Asked,
    t: Tabled,
    sg: Summing,
    from: Seq<int>,
    of: Fate<Tuples>,
) -> bool {
    match of {
        Err(stop) => (after_sums(q, t, sg).may)(Err(stop)),
        Ok(out) => {
            &&& forall|g: int|
                0 <= g < out.len() ==> can_end(q, t, sg, from)((#[trigger] out[g]).row)
            &&& forall|last: Tuples| #[trigger]
                is_ended(q, t, sg, from, out, last) ==> (after_sums(q, t, sg).may)(
                    Ok(bare_rows(last)),
                ) && all_fit(q, after_sums(q, t, sg), bare_rows(last))
        },
    }
}

/// The aggregates' values, as they are after.
pub(super) open spec fn ended(q: Asked, t: Tabled, sg: Summing, raw: Seq<Value>) -> Seq<Value> {
    Seq::new(raw.len(), |k: int| finish_of(q, t, asked_of(sg)[k], raw[k]))
}

/// The row of a group with what is set after it is that of the values as they are after.
pub(super) proof fn lemma_ended_row(
    q: Asked,
    t: Tabled,
    sg: Summing,
    own: Seq<means_as::Aggregate>,
    from: Seq<int>,
    of: Group,
    raw: Seq<Value>,
    row: Record,
)
    requires
        all_differ(sum_names(sg)),
        own.len() == asked_of(sg).len(),
        raw.len() == own.len(),
        forall|k: int| 0 <= k < own.len() ==> (#[trigger] own[k]).name == own_at(sg, k),
        row == told_row(sum_names(sg).take(sg.keys.len() as int), own, of, raw),
        forall|k: int|
            0 <= k < own.len() ==> is_ready(
                asked_of(sg)[k].which,
                reads_ty(q, t, asked_of(sg)[k]),
                #[trigger] raw[k],
            ),
        picks_ends(q, t, sg, from),
    ensures
        can_end(q, t, sg, from)(row),
        over(row, ends_of(q, t, sg, from, row)) == told_row(
            sum_names(sg).take(sg.keys.len() as int),
            own,
            of,
            ended(q, t, sg, raw),
        ),
{
    let names = sum_names(sg);
    let few = names.take(sg.keys.len() as int);
    let mine = Seq::new(own.len(), |k: int| own[k].name);
    let after = ended(q, t, sg, raw);
    let base = over(Seq::empty(), Seq::new(few.len(), |c: int| (few[c], with_ints(of.values[c]))));
    let (a, b) = (
        Seq::new(own.len(), |k: int| (own[k].name, raw[k])),
        Seq::new(own.len(), |k: int| (own[k].name, after[k])),
    );
    let ends = ends_of(q, t, sg, from, row);
    let titles = Seq::new(from.len(), |j: int| own_at(sg, from[j]));
    assert(in_order(Seq::<(Text, Value)>::empty()));
    lemma_over_in_order(
        Seq::empty(),
        Seq::new(few.len(), |c: int| (few[c], with_ints(of.values[c]))),
    );
    lemma_over_in_order(base, a);
    lemma_over_in_order(base, b);
    lemma_over_in_order(row, ends);
    lemma_over_map(base, a);
    lemma_over_map(base, b);
    lemma_over_map(row, ends);
    assert forall|i: int, j: int| 0 <= i < j < mine.len() implies #[trigger] mine[i]
        != #[trigger] mine[j] by {
        assert(names[sg.keys.len() + i] != names[sg.keys.len() + j]);
    }
    assert forall|i: int, j: int| 0 <= i < j < titles.len() implies #[trigger] titles[i]
        != #[trigger] titles[j] by {
        assert(mine[from[i]] != mine[from[j]]);
    }
    lemma_filled(a, mine);
    lemma_filled(b, mine);
    lemma_filled(ends, titles);
    assert forall|k: int| 0 <= k < own.len() implies column(Value::Map(row), #[trigger] mine[k])
        == raw[k] by {
        assert(as_map(a).contains_key(mine[k]));
        lemma_column_there(row, mine[k]);
    }
    assert forall|j: int| 0 <= j < from.len() implies ends_well(q, t, sg, #[trigger] from[j], row)
        && ends[j].1 == after[from[j]] by {
        assert(mine[from[j]] == own_at(sg, from[j]));
        assert(is_ready(
            asked_of(sg)[from[j]].which,
            reads_ty(q, t, asked_of(sg)[from[j]]),
            raw[from[j]],
        ));
        assert(ends_any(q, t, sg, from[j]));
    }
    let (x, y) = (as_map(over(row, ends)), as_map(over(base, b)));
    assert forall|c: Text|
        #![trigger x.dom().contains(c)]
        #![trigger y.dom().contains(c)]
        x.dom().contains(c) == y.dom().contains(c) && (x.dom().contains(c) ==> x[c] == y[c]) by {
        if as_map(ends).contains_key(c) {
            let j = choose|j: int|
                0 <= j < ends.len() && #[trigger] titles[j] == c && as_map(ends)[c] == ends[j].1;
            assert(mine[from[j]] == c);
            assert(as_map(b).contains_key(mine[from[j]]));
        } else if as_map(b).contains_key(c) {
            let k = choose|k: int|
                0 <= k < b.len() && #[trigger] mine[k] == c && as_map(b)[c] == b[k].1;
            if ends_any(q, t, sg, k) {
                let j = choose|j: int| 0 <= j < from.len() && from[j] == k;
                assert(titles[j] == c);
                assert(as_map(ends).contains_key(titles[j]));
            }
            assert(as_map(a).contains_key(mine[k]));
            assert(raw[k] == after[k]);
        } else if as_map(a).contains_key(c) {
            let k = choose|k: int|
                0 <= k < a.len() && #[trigger] mine[k] == c && as_map(a)[c] == a[k].1;
            assert(as_map(b).contains_key(mine[k]));
        }
    }
    assert(x.dom() =~= y.dom());
    assert(x =~= y);
    lemma_same_columns(over(row, ends), over(base, b));
}

/// Whether these are the aggregates that a column is made for after the group.
pub(super) open spec fn picks_ends(q: Asked, t: Tabled, sg: Summing, from: Seq<int>) -> bool {
    &&& forall|j: int|
        0 <= j < from.len() ==> 0 <= #[trigger] from[j] < asked_of(sg).len() && ends_any(
            q,
            t,
            sg,
            from[j],
        )
    &&& forall|i: int, j: int| 0 <= i < j < from.len() ==> #[trigger] from[i] < #[trigger] from[j]
    &&& forall|k: int|
        0 <= k < asked_of(sg).len() && #[trigger] ends_any(q, t, sg, k) ==> from.contains(k)
}

/// Whether a column is made after the group for an aggregate, by the columns alone.
pub(super) open spec fn ends_any(q: Asked, t: Tabled, sg: Summing, k: int) -> bool {
    let e = asked_of(sg)[k];
    rest_of(e.which, reads_ty(q, t, e)) is Some
}

// ------------------------------------------------------------------ the map after the group
/// The `map` after such a group gives what the stage allows.
pub(super) proof fn lemma_ends_here(
    q: Asked,
    t: Tabled,
    sg: Summing,
    w: World,
    set: Seq<(String, Term)>,
    from: Seq<int>,
    calls: Seq<Made>,
    p: means_as::Plan,
    at: Scope,
)
    requires
        ends_so(set, from, sum_names(sg).skip(sg.keys.len() as int), calls, asked_of(sg)),
        calls.len() == asked_of(sg).len(),
        forall|k: int|
            0 <= k < calls.len() ==> made_ty(#[trigger] calls[k]) == reads_ty(
                q,
                t,
                asked_of(sg)[k],
            ),
        p matches means_as::Plan::Map { input, set: made, keep, drop } && {
            &&& keep is None && drop.names.len() == 0 && drop.like.len() == 0
            &&& made.len() == set.len()
            &&& forall|i: int|
                0 <= i < made.len() ==> (#[trigger] made[i]).0 == set[i].0@ && says_term(
                    set[i].1.formal(),
                    made[i].1,
                )
            &&& ends_allowed(q, t, sg, from, table(w, *input, at.part(0)))
        },
    ensures
        gives_so(q, after_sums(q, t, sg), w, p, at),
{
    let values = |row: Record| Seq::new(from.len(), |j: int| end_at(q, t, sg, from[j], row));
    let good = can_end(q, t, sg, from);
    let others = sum_names(sg).skip(sg.keys.len() as int);
    if let means_as::Plan::Map { input, set: made, keep, drop } = p {
        assert forall|here: Scope, k: int|
            within(here, at) && good(here.row) && 0 <= k < made.len() implies #[trigger] term_gives(
            w,
            made[k].1,
            here,
            values(here.row)[k],
        ) by {
            let m = from[k];
            let name = own_at(sg, m);
            assert(others[m] == name);
            let v = one(column(Value::Map(here.row), name));
            assert(ends_well(q, t, sg, from[k], here.row));
            assert(ends_one(set[k], others[m], calls[m], asked_of(sg)[m]));
            let rest = rest_made(calls[m], asked_of(sg)[m])->0;
            assert(has_there(w, here, name, v) && rest.takes(v));
            lemma_gives_just(w, set[k].1, made[k].1, here, rest.made(v));
        }
        lemma_map_on(w, p, at, values, good);
        if let Ok(out) = table(w, *input, at.part(0)) {
            let last = table(w, p, at)->Ok_0;
            assert(is_ended(q, t, sg, from, out, last)) by {
                assert forall|g: int| 0 <= g < out.len() implies (#[trigger] last[g]).row == over(
                    out[g].row,
                    ends_of(q, t, sg, from, out[g].row),
                ) by {
                    let row = out[g].row;
                    lemma_staying_less(row, drop, drop);
                    assert(Seq::new(made.len(), |k: int| (made[k].0, values(row)[k])) =~= ends_of(
                        q,
                        t,
                        sg,
                        from,
                        row,
                    )) by {
                        assert forall|k: int| 0 <= k < made.len() implies #[trigger] made[k].0
                            == own_at(sg, from[k]) by {
                            assert(others[from[k]] == own_at(sg, from[k]));
                            assert(ends_one(
                                set[k],
                                others[from[k]],
                                calls[from[k]],
                                asked_of(sg)[from[k]],
                            ));
                        }
                    }
                }
            }
        }
    }
}

/// A term that may come to one value alone gives it.
proof fn lemma_gives_just(w: World, r: Term, x: means_as::Term, here: Scope, v: Value)
    requires
        worth_any(w, r, here, just(v)),
        says_term(r.formal(), x),
    ensures
        term_gives(w, x, here, v),
{
    assert(comes(w, x, here, just(v)));
    reveal(comes);
    reveal(term_gives);
    assert forall|there: Scope| #[trigger] alike(there, here) implies (
    opentide_semantics::meaning::term(w, x, there) matches Ok(u) && u == v) by {
        assert(just(v)(opentide_semantics::meaning::term(w, x, there)));
    }
}

/// With nothing made after it, a group gives what the stage allows.
pub(super) proof fn lemma_no_ends(
    q: Asked,
    t: Tabled,
    sg: Summing,
    w: World,
    p: means_as::Plan,
    at: Scope,
)
    requires
        ends_allowed(q, t, sg, Seq::empty(), table(w, p, at)),
    ensures
        gives_so(q, after_sums(q, t, sg), w, p, at),
{
    if let Ok(out) = table(w, p, at) {
        assert(is_ended(q, t, sg, Seq::empty(), out, out)) by {
            assert forall|g: int| 0 <= g < out.len() implies (#[trigger] out[g]).row == over(
                out[g].row,
                ends_of(q, t, sg, Seq::empty(), out[g].row),
            ) by {
                assert(ends_of(q, t, sg, Seq::empty(), out[g].row).len() == 0);
            }
        }
    }
}

} // verus!
