//! `append` where all before it, and all of its subsearch, only stream events: Splunk runs both
//! as one search over the events.
//!
//! What is proved: [`streams_up_to`] is whether that is so, as the meaning's `streamed` and
//! `streams_on` have it, and [`woven`] gives the rows of both tables, as many as there are, the
//! rows of each in the order they had (`append_streams`, by [`lemma_streams`]). Where both run by
//! the time of their events, so do the rows of both, newest first.
//!
//! That the plan of the subsearch gives rows of the subsearch is a premise here, for the theorem
//! of a whole search to supply. Left out by name ([`can_mix`]): what `appended` leaves out, and
//! rows that have the event's own time and another order, which no stage that streams makes.
use opentide_mir::{Json, Kind as Is};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Table as Tuples, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::as_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table as gives_table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Dir, Place};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::Lowering;
use super::appended::{appended, may_stream};
#[cfg(verus_keep_ghost)]
use super::appended::{
    can_mix, is_mix, lemma_in_both, lemma_mixed, lemma_order_behind, lemma_union_node, order_behind,
};
#[cfg(verus_keep_ghost)]
use super::flows::{
    as_told, asks_of, cols_of, flow_in, flowing, flows, is_row, lemma_a_flow, may_run, names,
    order_known, rows_in, ways,
};
#[cfg(verus_keep_ghost)]
use super::held::{Whole, laid_out};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::joined::{append_streams, mixed_cols, same_fields, woven as is_woven};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{at, instant_of, newest_first as is_newest_first};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, all_stream, on_row, streamed, streams_on};
#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, read};
#[cfg(verus_keep_ghost)]
use super::pins::field_json;
use super::plain::{Does, Pipeline, Stage};
#[cfg(verus_keep_ghost)]
use super::table::keys_of;
use super::table::{Running, Table, read_column};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::is_node;
#[cfg(verus_keep_ghost)]
use crate::made::{each, lemma_absent, lemma_json, lemma_there, members_of, says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::arranged::{arranged, lemma_order_has};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_plans, lemma_table_of, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::rows::{is_sorted, stands};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, worth};
#[cfg(verus_keep_ghost)]
use opentide_mir::json;

// ---- Which searches stream
/// Whether a stage only streams events.
#[verus_spec(r =>
    ensures
        r == streams_on(*of),
    decreases *of,
)]
pub(super) fn does_stream(of: &Stage) -> bool {
    if may_stream(of) {
        return true;
    }
    match &of.does {
        Does::Append(Some(p)) => {
            of.options.is_empty() && !p.stages.is_empty() && { streams_up_to(p, p.stages.len()) }
        }
        _ => false,
    }
}

/// Whether the first `n` stages of a search only stream events.
#[verus_spec(r =>
    requires
        n <= of.stages@.len(),
    ensures
        r == streamed(*of, n as int),
        n == of.stages@.len() ==> r == all_stream(*of),
    decreases *of,
)]
pub(super) fn streams_up_to(of: &Pipeline, n: usize) -> bool {
    if n == 0 || !matches!(of.stages[0].does, Does::Search(_) | Does::Multisearch(_)) {
        return false;
    }
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= i <= n <= of.stages@.len(),
            forall|k: int| 0 < k < i ==> streams_on(#[trigger] of.stages@[k]),
        decreases n - i,
    ))]
    while i < n {
        if !does_stream(&of.stages[i]) {
            return false;
        }
        i += 1;
    }
    true
}

verus! {

// ---- The order
/// Whether rows run by the time of their events alone, newest first.
pub(in crate::spl) open spec fn by_time(order: Running) -> bool {
    order matches Running::By(keys) && keys@.len() == 1 && keys@[0].1 && keys@[0].0.formal()
        == field_json("$time"@)
}

} // verus!
/// Whether a term reads this column and nothing else is said of it.
#[verus_spec(r => ensures r ==> json(*of) == field_json(name@))]
fn is_column(of: &Json, name: &str) -> bool {
    proof! { lemma_json(*of); }
    let Is::Object(members) = &of.kind else {
        return false;
    };
    if members.len() != 1 {
        return false;
    }
    let (key, value) = &members[0];
    let Is::Str(field) = &value.kind else {
        return false;
    };
    if key.as_str() != "field" || field.as_str() != name {
        return false;
    }
    proof! {
        lemma_json(*value);
        assert(members_of(members@) =~= seq![("field"@, formal::Json::Str(name@))]);
    }
    true
}

/// Whether rows run by the time of their events alone, newest first.
#[verus_spec(r => ensures r ==> by_time(*order))]
pub(super) fn runs_by_time(order: &Running) -> bool {
    match order {
        Running::By(keys) => keys.len() == 1 && keys[0].1 && is_column(keys[0].0.draft(), "$time"),
        Running::Unknown => false,
    }
}

/// The order by the time of the events, newest first.
#[verus_spec(r =>
    ensures
        r matches Running::By(keys) && keys@.len() == 1 && keys@[0].1 && super::table::reads(keys@[0].0, "$time"@)
            && keys@[0].0.formal() == field_json("$time"@),
)]
pub(super) fn newest_first() -> Running {
    Running::By(vec![(read_column("$time"), true)])
}

/// The rows of two tables that stream, where they can stand in one table as they are.
#[verus_spec(r =>
    ensures
        match r {
            Ok(to) => is_mix(cols_of(a), cols_of(b), cols_of(to))
                && forall|me: Lowering, x: spec_fn(Ground, Flow) -> bool, y: spec_fn(Ground, Flow) -> bool|
                    #![trigger flows(me, a, x), flows(me, b, y)]
                    flows(me, a, x) && flows(me, b, y) && (to.order is By || !(cols_of(a).clock is Own))
                        ==> flows(me, to, woven_from(x, y)),
            Err(of) => *of == (a, b) && !can_mix(cols_of(a), cols_of(b)),
        },
)]
pub(super) fn woven(a: Table, b: Table) -> Result<Table, Box<(Table, Table)>> {
    let timed = runs_by_time(&a.order) && runs_by_time(&b.order);
    proof_decl! { let ghost (one, two) = (a, b); }
    let mut r = appended(a, b)?;
    if timed {
        r.order = newest_first();
    }
    proof! {
        assert forall|me: Lowering, x: spec_fn(Ground, Flow) -> bool, y: spec_fn(Ground, Flow) -> bool|
            #![trigger flows(me, one, x), flows(me, two, y)]
            flows(me, one, x) && flows(me, two, y) && (r.order is By || !(cols_of(one).clock is Own))
                implies flows(me, r, woven_from(x, y)) by {
            lemma_woven(me, one, two, r, x, y);
        }
    }
    Ok(r)
}

verus! {

// ---- What is said of the tables
/// Whether a table has the rows of two, those of each in their order, and newest first while
/// they have the event's own time.
pub(in crate::spl) open spec fn weaves(before: Flow, sub: Flow, after: Flow) -> bool {
    let both = seq![before, sub];
    &&& mixed_cols(seq![before.cols, sub.cols], after)
    &&& after.cols.clock is Own ==> is_newest_first(after.rows)
    &&& exists|whence: Seq<(int, int)>| #[trigger] is_woven(both, after.cols, after.rows, whence)
}

/// The tables that are so of two that are allowed.
pub(in crate::spl) open spec fn woven_from(
    first: spec_fn(Ground, Flow) -> bool,
    then: spec_fn(Ground, Flow) -> bool,
) -> spec_fn(Ground, Flow) -> bool {
    |g: Ground, after: Flow|
        exists|before: Flow, sub: Flow| #[trigger]
            first(g, before) && #[trigger] then(g, sub) && weaves(before, sub, after)
}

/// That is what `append` gives of searches that stream.
pub(in crate::spl) proof fn lemma_streams(timed: bool, before: Flow, sub: Flow, after: Flow)
    requires
        weaves(before, sub, after),
    ensures
        append_streams(timed, sub, before, after),
{
}

// ---- The key
/// A column is read as one.
proof fn lemma_column_read(name: Text)
    requires
        name.len() > 0,
    ensures
        says_term(field_json(name), means::Term::Field(name, None)),
{
    reveal(says_term);
    reveal(form::readers);
    reveal(form::term_form);
    reveal(form::exactly);
    reveal(form::only);
    reveal_strlit("field");
    reveal_strlit("of");
    reveal_strlit("at");
    reveal_strlit("via");
    reveal_strlit("written");
    let of = seq![("field"@, formal::Json::Str(name))];
    let j = formal::Json::Object(of);
    assert("field"@.len() == 5 && "of"@.len() == 2 && "at"@.len() == 2);
    assert("of"@[0] == 'o' && "at"@[0] == 'a' && "via"@.len() == 3 && "written"@.len() == 7);
    lemma_absent(of);
    lemma_there(of, 0);
    let keys = seq!["field"@, "of"@] + seq!["at"@, "via"@, "written"@];
    assert(keys[0] == "field"@);
    assert(opentide_semantics::canonical::get(j, "field"@) == Some(formal::Json::Str(name)));
    assert(form::exactly(j, keys)) by {
        assert forall|i: int| 0 <= i < of.len() implies keys.contains((#[trigger] of[i]).0) by {
            assert(keys.contains(keys[0]));
        }
    }
    assert(opentide_semantics::canonical::get(j, "of"@) is None);
    assert(opentide_semantics::canonical::get(j, "at"@) is None);
    assert(opentide_semantics::canonical::get(j, "via"@) is None);
    assert(opentide_semantics::canonical::get(j, "written"@) is None);
    assert(seq!["field"@, "of"@] + seq!["at"@, "via"@, "written"@] == keys);
    assert(form::exactly(j, seq!["field"@, "of"@] + seq!["at"@, "via"@, "written"@]));
    assert(form::only(j, seq!["field"@, "of"@]));
    assert(form::term_form(form::readers(0), j) == Some(means::Term::Field(name, None)));
    assert((form::readers(1).term)(j) == Some(means::Term::Field(name, None)));
}

/// The value that the rows run by: the time of each.
pub(in crate::spl) open spec fn time_values(g: Ground, row: Record) -> Seq<Value> {
    seq![at(row, "$time"@)]
}

/// The same, as an order takes it.
pub(in crate::spl) open spec fn times() -> spec_fn(Ground, Record) -> Seq<Value> {
    |g: Ground, row: Record| time_values(g, row)
}

/// An order by the time of the events goes by that value.
proof fn lemma_timed_values(
    me: Lowering,
    w: World,
    order: Running,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    row: Record,
)
    requires
        by_time(order),
        order_known(names(me), order, values),
        has_plans(w, names(me)),
        super::cells::is_plain_row(row),
    ensures
        values(ground(w), row) == time_values(ground(w), row),
{
    let key = keys_of(order)[0].0;
    let any = arbitrary::<Scope>();
    let here = Scope { row, ..any };
    reveal_strlit("$time");
    lemma_column_read("$time"@);
    let x = means::Term::Field("$time"@, None);
    let v = values(ground(w), row);
    assert(values(ground(w), here.row)[0] == v[0]);
    assert(keys_of(order)[0].0 == key);
    assert(worth(w, keys_of(order)[0].0, here, values(ground(w), here.row)[0]));
    assert(gives(w, x, here, v[0]));
    let read = at(row, "$time"@);
    crate::told::lemma_plain_gives(w, x, here, read);
    assert(gives(w, x, here, read));
    reveal(gives);
    assert(crate::told::alike(here, here));
    assert(v[0] == read);
    assert(values(ground(w), row).len() == keys_of(order).len());
    assert(v =~= seq![read]);
}

// ---- The rows of one table among those of both
/// The place that a number has among those that a test keeps.
pub(in crate::spl) open spec fn rank(s: Seq<int>, f: spec_fn(int) -> bool, k: int) -> int {
    s.take(k).filter(f).len() as int
}

/// The numbers that a test keeps, by their places.
pub(in crate::spl) proof fn lemma_ranks(s: Seq<int>, f: spec_fn(int) -> bool)
    ensures
        forall|k: int|
            0 <= k < s.len() && f(#[trigger] s[k]) ==> 0 <= rank(s, f, k) < s.filter(f).len()
                && s.filter(f)[rank(s, f, k)] == s[k],
        forall|k: int, l: int|
            0 <= k < l < s.len() && f(#[trigger] s[k]) && f(#[trigger] s[l]) ==> rank(s, f, k)
                < rank(s, f, l),
        forall|r: int| 0 <= r < s.filter(f).len() ==> is_ranked(s, f, #[trigger] s.filter(f)[r], r),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let p = s.drop_last();
        let m = s.len() - 1;
        lemma_ranks(p, f);
        assert(s.take(m) =~= p);
        assert(s.last() == s[m]);
        assert forall|k: int| 0 <= k < m implies #[trigger] rank(s, f, k) == rank(p, f, k) && p[k]
            == s[k] by {
            assert(s.take(k) =~= p.take(k));
        }
        assert(rank(s, f, m) == p.filter(f).len());
        assert forall|k: int| 0 <= k < s.len() && f(#[trigger] s[k]) implies 0 <= rank(s, f, k)
            < s.filter(f).len() && s.filter(f)[rank(s, f, k)] == s[k] by {
            if k < m {
                assert(rank(s, f, k) == rank(p, f, k));
                assert(f(p[k]));
            }
        }
        assert forall|k: int, l: int|
            0 <= k < l < s.len() && f(#[trigger] s[k]) && f(#[trigger] s[l]) implies rank(s, f, k)
            < rank(s, f, l) by {
            assert(rank(s, f, k) == rank(p, f, k));
            assert(f(p[k]));
            if l < m {
                assert(rank(s, f, l) == rank(p, f, l));
                assert(f(p[l]));
            }
        }
        assert forall|r: int| 0 <= r < s.filter(f).len() implies is_ranked(
            s,
            f,
            #[trigger] s.filter(f)[r],
            r,
        ) by {
            if r < p.filter(f).len() {
                assert(s.filter(f)[r] == p.filter(f)[r]);
                assert(is_ranked(p, f, p.filter(f)[r], r));
                let k = choose|k: int|
                    0 <= k < p.len() && #[trigger] p[k] == p.filter(f)[r] && f(p[k]) && rank(
                        p,
                        f,
                        k,
                    ) == r;
                assert(rank(s, f, k) == rank(p, f, k));
                assert(s[k] == p.filter(f)[r]);
            } else {
                assert(s[m] == s.filter(f)[r]);
            }
        }
    }
}

/// Whether a number is the one of this place among those kept.
pub(in crate::spl) open spec fn is_ranked(
    s: Seq<int>,
    f: spec_fn(int) -> bool,
    x: int,
    r: int,
) -> bool {
    exists|k: int| 0 <= k < s.len() && #[trigger] s[k] == x && f(s[k]) && rank(s, f, k) == r
}

/// Whether a number is one of the first table's.
spec fn of_first(n: int) -> spec_fn(int) -> bool {
    |i: int| i < n
}

/// Whether it is one of the second's.
spec fn of_second(n: int) -> spec_fn(int) -> bool {
    |i: int| !(i < n)
}

/// The numbers of one side in an order of both.
spec fn side(s: Seq<int>, n: int, first: bool) -> Seq<int> {
    if first {
        s.filter(of_first(n))
    } else {
        s.filter(of_second(n)).map_values(|i: int| i - n)
    }
}

/// They are an order of that side, and one that its keys allow where that of both is.
#[verifier::spinoff_prover]
proof fn lemma_side(
    a: Tuples,
    b: Tuples,
    found: Seq<int>,
    first: bool,
    by: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
)
    requires
        is_order(found, (a + b).len()),
        is_sorted(a + b, found, by, values),
    ensures
        ({
            let rows = if first {
                a
            } else {
                b
            };
            let own = side(found, a.len() as int, first);
            is_order(own, rows.len()) && is_sorted(rows, own, by, values)
        }),
{
    let n = a.len() as int;
    let rows = if first {
        a
    } else {
        b
    };
    let f = if first {
        of_first(n)
    } else {
        of_second(n)
    };
    let off = if first {
        0
    } else {
        n
    };
    let (kept, own) = (found.filter(f), side(found, n, first));
    assert(own =~= kept.map_values(|i: int| i - off));
    lemma_side_order(found, f, rows.len() as int, off, (a + b).len());
    assert(is_sorted(rows, own, by, values)) by {
        assert forall|r: int, q: int| #![trigger own[r], own[q]] 0 <= r < q < own.len() implies !(
        stands(
            by,
            as_keys(values(rows[own[r]].row)),
            as_keys(values(rows[own[q]].row)),
            by.len(),
        ) is After) by {
            let (k, l) = lemma_two_kept(found, f, r, q);
            assert((a + b)[found[k]] == rows[own[r]] && (a + b)[found[l]] == rows[own[q]]);
        }
    }
}

/// Two numbers that are kept stand in their order.
pub(in crate::spl) proof fn lemma_two_kept(
    found: Seq<int>,
    f: spec_fn(int) -> bool,
    r: int,
    q: int,
) -> (at: (int, int))
    requires
        0 <= r < q < found.filter(f).len(),
    ensures
        0 <= at.0 < at.1 < found.len(),
        found[at.0] == found.filter(f)[r] && f(found[at.0]),
        found[at.1] == found.filter(f)[q] && f(found[at.1]),
{
    lemma_ranks(found, f);
    let kept = found.filter(f);
    assert(is_ranked(found, f, kept[r], r) && is_ranked(found, f, kept[q], q));
    let k = choose|k: int|
        0 <= k < found.len() && #[trigger] found[k] == kept[r] && f(found[k]) && rank(found, f, k)
            == r;
    let l = choose|l: int|
        0 <= l < found.len() && #[trigger] found[l] == kept[q] && f(found[l]) && rank(found, f, l)
            == q;
    if l < k {
        assert(rank(found, f, l) < rank(found, f, k));
    }
    (k, l)
}

/// The numbers that are kept of an order are one of as many as there are, less what stands
/// before them.
pub(in crate::spl) proof fn lemma_side_order(
    found: Seq<int>,
    f: spec_fn(int) -> bool,
    n: int,
    off: int,
    all: nat,
)
    requires
        is_order(found, all),
        0 <= n && 0 <= off && off + n <= all,
        forall|i: int| 0 <= i < all ==> #[trigger] f(i) == (off <= i < off + n),
    ensures
        is_order(found.filter(f).map_values(|i: int| i - off), n as nat),
{
    let kept = found.filter(f);
    let own = kept.map_values(|i: int| i - off);
    lemma_ranks(found, f);
    assert forall|r: int| 0 <= r < own.len() implies 0 <= #[trigger] own[r] < n by {
        assert(is_ranked(found, f, kept[r], r));
        let k = choose|k: int|
            0 <= k < found.len() && #[trigger] found[k] == kept[r] && f(found[k]) && rank(
                found,
                f,
                k,
            ) == r;
        assert(f(found[k]));
    }
    assert forall|r: int, q: int| 0 <= r < q < own.len() implies #[trigger] own[r]
        != #[trigger] own[q] by {
        let (k, l) = lemma_two_kept(found, f, r, q);
        assert(found[k] != found[l]);
    }
    assert(own.no_duplicates());
    own.unique_seq_to_set();
    let range = vstd::set_lib::set_int_range(0, n);
    vstd::set_lib::lemma_int_range(0, n);
    assert(own.to_set() =~= range) by {
        assert forall|i: int| 0 <= i < n implies #[trigger] own.contains(i) by {
            lemma_order_has(found, all, i + off);
            let k = choose|k: int| 0 <= k < found.len() && found[k] == i + off;
            assert(f(found[k]));
            assert(own[rank(found, f, k)] == i);
        }
        assert forall|i: int| #[trigger] own.contains(i) implies range.contains(i) by {
            let r = choose|r: int| 0 <= r < own.len() && own[r] == i;
            assert(own[r] == i);
        }
    }
}

/// Where each row of both comes from.
spec fn whence_of(found: Seq<int>, n: int) -> Seq<(int, int)> {
    Seq::new(
        found.len(),
        |k: int|
            if found[k] < n {
                (0int, rank(found, of_first(n), k))
            } else {
                (1int, rank(found, of_second(n), k))
            },
    )
}

/// The rows of both, in any order, are those of each side in the order they have there.
#[verifier::spinoff_prover]
proof fn lemma_whence(a: Tuples, b: Tuples, ca: Layout, cb: Layout, cols: Layout, found: Seq<int>)
    requires
        is_order(found, (a + b).len()),
        is_order(side(found, a.len() as int, true), a.len()),
        is_order(side(found, a.len() as int, false), b.len()),
        forall|i: int| 0 <= i < a.len() ==> same_fields(ca, (#[trigger] a[i]).row, cols, a[i].row),
        forall|i: int| 0 <= i < b.len() ==> same_fields(cb, (#[trigger] b[i]).row, cols, b[i].row),
    ensures
        is_woven(
            seq![
                flow_in(ca, a, side(found, a.len() as int, true)),
                flow_in(cb, b, side(found, a.len() as int, false)),
            ],
            cols,
            arranged(a + b, found),
            whence_of(found, a.len() as int),
        ),
{
    hide(same_fields);
    let n = a.len() as int;
    let (i, j) = (side(found, n, true), side(found, n, false));
    let subs = seq![flow_in(ca, a, i), flow_in(cb, b, j)];
    assert(subs[0] == flow_in(ca, a, i) && subs[1] == flow_in(cb, b, j) && subs.len() == 2);
    let (rows, whence) = (arranged(a + b, found), whence_of(found, n));
    lemma_ranks(found, of_first(n));
    lemma_ranks(found, of_second(n));
    assert forall|k: int| 0 <= k < whence.len() implies {
        let (s, r) = #[trigger] whence[k];
        &&& 0 <= s < subs.len() && 0 <= r < subs[s].rows.len()
        &&& same_fields(subs[s].cols, subs[s].rows[r], cols, rows[k])
    } by {
        let r = whence[k].1;
        if found[k] < n {
            assert(of_first(n)(found[k]));
            assert(i[r] == found[k]);
            assert(rows[k] == a[found[k]].row);
        } else {
            assert(of_second(n)(found[k]));
            assert(j[r] == found[k] - n);
            assert(rows[k] == b[found[k] - n].row);
        }
    }
    assert forall|k: int, l: int|
        0 <= k < l < whence.len() && (#[trigger] whence[k]).0 == (
        #[trigger] whence[l]).0 implies whence[k].1 < whence[l].1 by {
        if found[k] < n {
            assert(of_first(n)(found[k]) && of_first(n)(found[l]));
        } else {
            assert(of_second(n)(found[k]) && of_second(n)(found[l]));
        }
    }
    assert(whence.no_duplicates());
    assert forall|s: int, r: int|
        0 <= s < subs.len() && 0 <= r < subs[s].rows.len() implies #[trigger] whence.contains(
        (s, r),
    ) by {
        let f = if s == 0 {
            of_first(n)
        } else {
            of_second(n)
        };
        assert(is_ranked(found, f, found.filter(f)[r], r));
        let k = choose|k: int|
            0 <= k < found.len() && #[trigger] found[k] == found.filter(f)[r] && f(found[k])
                && rank(found, f, k) == r;
        assert(whence[k] == (s, r));
    }
}

// ---- The tables
/// Rows that run by the time of their events run newest first.
pub(in crate::spl) proof fn lemma_newest(
    g: Ground,
    of: Whole,
    cols: Layout,
    rows: Tuples,
    found: Seq<int>,
)
    requires
        cols.clock is Own,
        is_order(found, rows.len()),
        forall|i: int| 0 <= i < rows.len() ==> is_row(g, of, cols, (#[trigger] rows[i]).row),
        is_sorted(rows, found, seq![(Dir::Desc, Place::Last)], |row: Record| time_values(g, row)),
    ensures
        is_newest_first(arranged(rows, found)),
{
    let all = arranged(rows, found);
    let by = seq![(Dir::Desc, Place::Last)];
    assert forall|i: int, j: int| 0 <= i < j < all.len() implies instant_of(#[trigger] all[i])
        >= instant_of(#[trigger] all[j]) by {
        let (x, y) = (rows[found[i]].row, rows[found[j]].row);
        assert(all[i] == x && all[j] == y);
        assert(is_row(g, of, cols, x) && is_row(g, of, cols, y));
        let (ox, oy) = (on_row(asks_of(g, of), cols, x), on_row(asks_of(g, of), cols, y));
        assert(laid_out(ox) && laid_out(oy));
        assert(read(ox, "$time"@) == at(x, "$time"@) && read(oy, "$time"@) == at(y, "$time"@));
        let (p, q) = (as_keys(time_values(g, x)), as_keys(time_values(g, y)));
        assert(!(stands(by, p, q, 1) is After));
        reveal_with_fuel(stands, 2);
        assert(p[0] == opentide_semantics::value::key(at(x, "$time"@)));
        assert(q[0] == opentide_semantics::value::key(at(y, "$time"@)));
    }
}

/// The rows of both in an order by the time of their events.
#[verifier::spinoff_prover]
proof fn lemma_timed_run(
    me: Lowering,
    w: World,
    a: Table,
    b: Table,
    to: Table,
    x: spec_fn(Ground, Flow) -> bool,
    y: spec_fn(Ground, Flow) -> bool,
    u: spec_fn(Ground, Record) -> Seq<Value>,
    v: spec_fn(Ground, Record) -> Seq<Value>,
    first: Tuples,
    then: Tuples,
    found: Seq<int>,
)
    requires
        has_plans(w, names(me)),
        is_mix(cols_of(a), cols_of(b), cols_of(to)),
        order_known(names(me), a.order, u),
        order_known(names(me), b.order, v),
        by_time(a.order) && by_time(b.order) && by_time(to.order),
        flowing(ground(w), me.whole(), cols_of(a), a.order, u, x, first),
        flowing(ground(w), me.whole(), cols_of(b), b.order, v, y, then),
        may_run(ground(w), to.order, times(), first + then, found),
        forall|k: int|
            0 <= k < first.len() ==> is_row(
                ground(w),
                me.whole(),
                cols_of(to),
                (#[trigger] first[k]).row,
            ) && same_fields(cols_of(a), first[k].row, cols_of(to), first[k].row),
        forall|k: int|
            0 <= k < then.len() ==> is_row(
                ground(w),
                me.whole(),
                cols_of(to),
                (#[trigger] then[k]).row,
            ) && same_fields(cols_of(b), then[k].row, cols_of(to), then[k].row),
    ensures
        woven_from(x, y)(ground(w), flow_in(cols_of(to), first + then, found)),
{
    hide(is_mix);
    hide(is_row);
    hide(same_fields);
    hide(mixed_cols);
    hide(is_woven);
    hide(is_sorted);
    hide(order_known);
    hide(is_newest_first);
    let (g, of) = (ground(w), me.whole());
    let (ca, cb, cols, all) = (cols_of(a), cols_of(b), cols_of(to), first + then);
    let n = first.len() as int;
    let by = seq![(Dir::Desc, Place::Last)];
    let when = |row: Record| time_values(g, row);
    assert(ways(keys_of(to.order)) =~= by);
    assert(ways(keys_of(a.order)) =~= by && ways(keys_of(b.order)) =~= by);
    assert((|row: Record| times()(g, row)) =~= when);
    assert forall|k: int| 0 <= k < all.len() implies is_row(
        g,
        of,
        cols,
        (#[trigger] all[k]).row,
    ) by {
        if k < n {
            assert(all[k] == first[k]);
        } else {
            assert(all[k] == then[k - n]);
        }
    }
    lemma_side(first, then, found, true, by, when);
    lemma_side(first, then, found, false, by, when);
    let (i, j) = (side(found, n, true), side(found, n, false));
    lemma_side_runs(me, w, a.order, u, ca, first, i);
    lemma_side_runs(me, w, b.order, v, cb, then, j);
    lemma_whence(first, then, ca, cb, cols, found);
    let after = flow_in(cols, all, found);
    lemma_all_rows(g, of, cols, all, found);
    assert(cols.elements == Map::<Text, Text>::empty());
    lemma_mixed(g, of, ca, cb, after);
    if cols.clock is Own {
        lemma_newest(g, of, cols, all, found);
    }
    let (before, sub) = (flow_in(ca, first, i), flow_in(cb, then, j));
    assert(x(g, before) && y(g, sub));
    assert(is_woven(seq![before, sub], after.cols, after.rows, whence_of(found, n)));
    assert(weaves(before, sub, after));
}

/// The rows of both in one run.
#[verifier::spinoff_prover]
proof fn lemma_woven_run(
    me: Lowering,
    w: World,
    a: Table,
    b: Table,
    to: Table,
    x: spec_fn(Ground, Flow) -> bool,
    y: spec_fn(Ground, Flow) -> bool,
    u: spec_fn(Ground, Record) -> Seq<Value>,
    v: spec_fn(Ground, Record) -> Seq<Value>,
    first: Tuples,
    then: Tuples,
)
    requires
        has_plans(w, names(me)),
        is_mix(cols_of(a), cols_of(b), cols_of(to)),
        order_known(names(me), a.order, u),
        order_known(names(me), b.order, v),
        to.order is By ==> by_time(a.order) && by_time(b.order) && by_time(to.order),
        to.order is By || !(cols_of(a).clock is Own),
        flowing(ground(w), me.whole(), cols_of(a), a.order, u, x, first),
        flowing(ground(w), me.whole(), cols_of(b), b.order, v, y, then),
    ensures
        flowing(
            ground(w),
            me.whole(),
            cols_of(to),
            to.order,
            times(),
            woven_from(x, y),
            first + then,
        ),
{
    hide(is_mix);
    hide(is_row);
    hide(same_fields);
    hide(mixed_cols);
    hide(is_woven);
    let (g, of) = (ground(w), me.whole());
    let (ca, cb, cols, all) = (cols_of(a), cols_of(b), cols_of(to), first + then);
    let n = first.len() as int;
    let t = times();
    assert(cols.clock == ca.clock) by {
        reveal(is_mix);
    }
    assert forall|k: int| 0 <= k < first.len() implies is_row(g, of, cols, first[k].row)
        && same_fields(ca, (#[trigger] first[k]).row, cols, first[k].row) by {
        lemma_in_both(g, of, ca, cb, cols, true, first[k].row);
    }
    assert forall|k: int| 0 <= k < then.len() implies is_row(g, of, cols, then[k].row)
        && same_fields(cb, (#[trigger] then[k]).row, cols, then[k].row) by {
        lemma_in_both(g, of, ca, cb, cols, false, then[k].row);
    }
    assert forall|k: int| 0 <= k < all.len() implies is_row(
        g,
        of,
        cols,
        (#[trigger] all[k]).row,
    ) by {
        if k < n {
            assert(all[k] == first[k]);
        } else {
            assert(all[k] == then[k - n]);
        }
    }
    if to.order is By {
        assert forall|found: Seq<int>| #[trigger]
            may_run(g, to.order, t, all, found) implies woven_from(x, y)(
            g,
            flow_in(cols, all, found),
        ) by {
            lemma_timed_run(me, w, a, b, to, x, y, u, v, first, then, found);
        }
    } else {
        let i = lemma_a_flow(g, of, ca, a.order, u, x, first);
        let j = lemma_a_flow(g, of, cb, b.order, v, y, then);
        lemma_order_behind(first, then, i, j);
        let found = order_behind(n, i, j);
        let after = flow_in(cols, all, found);
        let (before, sub) = (flow_in(ca, first, i), flow_in(cb, then, j));
        lemma_all_rows(g, of, cols, all, found);
        lemma_mixed(g, of, ca, cb, after);
        let whence = lemma_behind_woven(first, then, ca, cb, cols, i, j);
        assert(is_woven(seq![before, sub], cols, after.rows, whence));
        assert(x(g, before) && y(g, sub) && weaves(before, sub, after));
        assert(may_run(g, to.order, t, all, found));
    }
}

/// Each row in an order is one of the table.
pub(in crate::spl) proof fn lemma_all_rows(
    g: Ground,
    of: Whole,
    cols: Layout,
    rows: Tuples,
    found: Seq<int>,
)
    requires
        is_order(found, rows.len()),
        forall|k: int| 0 <= k < rows.len() ==> is_row(g, of, cols, (#[trigger] rows[k]).row),
    ensures
        rows_in(g, of, flow_in(cols, rows, found)),
{
    hide(is_row);
    let after = flow_in(cols, rows, found);
    assert forall|k: int| 0 <= k < after.rows.len() implies is_row(
        g,
        of,
        cols,
        #[trigger] after.rows[k],
    ) by {
        assert(after.rows[k] == rows[found[k]].row);
    }
}

/// An order by the time is one that the table may run in.
pub(in crate::spl) proof fn lemma_side_runs(
    me: Lowering,
    w: World,
    order: Running,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    cols: Layout,
    rows: Tuples,
    found: Seq<int>,
)
    requires
        has_plans(w, names(me)),
        by_time(order),
        order_known(names(me), order, values),
        is_order(found, rows.len()),
        is_sorted(
            rows,
            found,
            seq![(Dir::Desc, Place::Last)],
            |row: Record| time_values(ground(w), row),
        ),
        forall|k: int|
            0 <= k < rows.len() ==> is_row(ground(w), me.whole(), cols, (#[trigger] rows[k]).row),
    ensures
        may_run(ground(w), order, values, rows, found),
{
    assert(ways(keys_of(order)) =~= seq![(Dir::Desc, Place::Last)]);
    assert forall|k: int| 0 <= k < rows.len() implies values(ground(w), (#[trigger] rows[k]).row)
        == time_values(ground(w), rows[k].row) by {
        lemma_timed_values(me, w, order, values, rows[k].row);
    }
}

/// The rows of one table behind those of another are woven too.
#[verifier::spinoff_prover]
proof fn lemma_behind_woven(
    a: Tuples,
    b: Tuples,
    ca: Layout,
    cb: Layout,
    cols: Layout,
    i: Seq<int>,
    j: Seq<int>,
) -> (whence: Seq<(int, int)>)
    requires
        is_order(i, a.len()),
        is_order(j, b.len()),
        forall|k: int| 0 <= k < a.len() ==> same_fields(ca, (#[trigger] a[k]).row, cols, a[k].row),
        forall|k: int| 0 <= k < b.len() ==> same_fields(cb, (#[trigger] b[k]).row, cols, b[k].row),
    ensures
        is_woven(
            seq![flow_in(ca, a, i), flow_in(cb, b, j)],
            cols,
            flow_in(cols, a + b, order_behind(a.len() as int, i, j)).rows,
            whence,
        ),
{
    hide(same_fields);
    let n = a.len() as int;
    let subs = seq![flow_in(ca, a, i), flow_in(cb, b, j)];
    assert(subs[0] == flow_in(ca, a, i) && subs[1] == flow_in(cb, b, j) && subs.len() == 2);
    let rows = flow_in(cols, a + b, order_behind(n, i, j)).rows;
    let whence = Seq::new(
        rows.len(),
        |k: int|
            if k < n {
                (0int, k)
            } else {
                (1int, k - n)
            },
    );
    lemma_order_behind(a, b, i, j);
    assert forall|k: int| 0 <= k < whence.len() implies {
        let (s, r) = #[trigger] whence[k];
        &&& 0 <= s < subs.len() && 0 <= r < subs[s].rows.len()
        &&& same_fields(subs[s].cols, subs[s].rows[r], cols, rows[k])
    } by {
        if k < n {
            assert(rows[k] == a[i[k]].row);
        } else {
            assert(rows[k] == b[j[k - n]].row);
        }
    }
    assert forall|s: int, r: int|
        0 <= s < subs.len() && 0 <= r < subs[s].rows.len() implies #[trigger] whence.contains(
        (s, r),
    ) by {
        assert(whence[s * n + r] == (s, r)) by {
            assert(s == 0 || s == 1);
        }
    }
    assert(whence.no_duplicates());
    whence
}

/// The rows run by the value of `$time`.
pub(in crate::spl) proof fn lemma_time_known(me: Lowering, order: Running)
    requires
        order matches Running::By(keys) && keys@.len() == 1 && keys@[0].1 && super::table::reads(
            keys@[0].0,
            "$time"@,
        ) && keys@[0].0.formal() == field_json("$time"@),
    ensures
        order_known(names(me), order, times()),
{
    let t = times();
    let keys = keys_of(order);
    super::pins::lemma_field_json("$time"@);
    assert forall|g: Ground, row: Record, k: int|
        super::cells::is_plain_row(row) && 0 <= k < keys.len() implies super::held::is_flat(
        #[trigger] t(g, row)[k],
    ) && opentide_semantics::value::one(t(g, row)[k]) == t(g, row)[k] by {
        super::cells::lemma_reads_itself(row, "$time"@);
        super::cells::lemma_one_twice(super::cells::cell(row, "$time"@));
    }
    assert(super::flows::names_field(keys[0].0.formal(), "$time"@));
}

/// The table of both.
#[verifier::spinoff_prover]
proof fn lemma_woven(
    me: Lowering,
    a: Table,
    b: Table,
    to: Table,
    x: spec_fn(Ground, Flow) -> bool,
    y: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, a, x),
        flows(me, b, y),
        is_mix(cols_of(a), cols_of(b), cols_of(to)),
        to.order matches Running::By(keys) ==> by_time(a.order) && by_time(b.order) && keys@.len()
            == 1 && keys@[0].1 && super::table::reads(keys@[0].0, "$time"@) && keys@[0].0.formal()
            == field_json("$time"@),
        to.order is By || !(cols_of(a).clock is Own),
        is_node(to.plan.formal(), "union"@, seq![("inputs"@, each(seq![a.plan, b.plan]))]),
    ensures
        flows(me, to, woven_from(x, y)),
{
    hide(is_mix);
    hide(flowing);
    reveal(flows);
    let (all, of) = (names(me), me.whole());
    let u = choose|u: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
        order_known(all, a.order, u) && table_of(
            a.plan.formal(),
            all,
            as_told(of, cols_of(a), a.order, u, x),
        );
    let v = choose|v: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
        order_known(all, b.order, v) && table_of(
            b.plan.formal(),
            all,
            as_told(of, cols_of(b), b.order, v, y),
        );
    let t = times();
    let more = as_told(of, cols_of(to), to.order, t, woven_from(x, y));
    assert(table_of(to.plan.formal(), all, more)) by {
        reveal(table_of);
        assert(each(seq![a.plan, b.plan]) == formal::Json::List(
            seq![a.plan.formal(), b.plan.formal()],
        )) by {
            assert(each(seq![a.plan, b.plan])->List_0 =~= seq![a.plan.formal(), b.plan.formal()]);
        }
        assert forall|w: World, p: means::Plan, at: Scope|
            has_plans(w, all) && #[trigger] says_plan(to.plan.formal(), p) implies (
        #[trigger] gives_table(w, p, at) matches Ok(rows) && more(ground(w), rows)) by {
            lemma_union_node(to.plan.formal(), a.plan.formal(), b.plan.formal(), p);
            crate::told::windows::lemma_union_two(w, p, at);
            if let means::Plan::Union { inputs, .. } = p {
                lemma_table_of(
                    w,
                    a.plan.formal(),
                    inputs[0],
                    at.part(0),
                    all,
                    as_told(of, cols_of(a), a.order, u, x),
                );
                lemma_table_of(
                    w,
                    b.plan.formal(),
                    inputs[1],
                    at.part(1),
                    all,
                    as_told(of, cols_of(b), b.order, v, y),
                );
                let first = gives_table(w, inputs[0], at.part(0))->Ok_0;
                let then = gives_table(w, inputs[1], at.part(1))->Ok_0;
                lemma_woven_run(me, w, a, b, to, x, y, u, v, first, then);
            }
        }
    }
    if to.order is By {
        lemma_time_known(me, to.order);
    }
    assert(order_known(all, to.order, t));
}

} // verus!
