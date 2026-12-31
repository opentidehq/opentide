//! The joins of a query whose events all have to be there: each input put beside the rows so
//! far, with the keys and the tests that it shares with them.
//!
//! What is proved ([`lemma_spine_rows`]): the rows of the joins are, as often, the ways to give
//! each variable one of its rows (`chosen`) that pass the keys and tests of every join, and the
//! row of each is the rows of its variables side by side ([`joint`]). It speaks of joins of any
//! number, in the order in which they are written. That the keys and tests of a join say of its
//! two rows what the lines of the query say of them is its premise ([`link_told`]).
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::algebra::seqs::lemma_filter_permuted;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Stop, Table, Tuple, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::as_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Clash, ListKey};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::beside::{gives_some, lemma_value_in, value_in};
#[cfg(verus_keep_ghost)]
use super::chosen::{
    all_picks, chosen, lemma_chosen_step, lemma_spread_permuted, passes_upto, spread, with_those,
};
#[cfg(verus_keep_ghost)]
use super::matched::{
    along, lemma_along_filter, lemma_along_flatten, lemma_flatten_permuted, matched,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::events::{Bound, Picks};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Keys, Plan, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{each_equal, equal, is_node, lemma_adds_one, lemma_join_says, lemma_set};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, dressed, each_says, lemma_dressed, lemma_dressed_plan, says, says_plan, says_term,
};
#[cfg(verus_keep_ghost)]
use crate::told::joined::is_pair;
#[cfg(verus_keep_ghost)]
use crate::told::met::{as_one, between, lemma_join_met, met, met_as, tells_between};
#[cfg(verus_keep_ghost)]
use crate::told::plans::lemma_node;
#[cfg(verus_keep_ghost)]
use crate::told::rows::within;
#[cfg(verus_keep_ghost)]
use crate::told::{alike, kept, lemma_all_tells, tells, true_when, worth};
use crate::words::{JoinKind, MissingKey};

/// Names, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// The join of what is so far with one input more, on some keys and where some tests hold.
#[verus_spec(r =>
    ensures
        joins(r.formal(), kind, left.formal(), right.formal(), keys@, wheres@),
)]
pub(super) fn join_on(
    kind: JoinKind,
    left: Plan,
    right: Plan,
    keys: Vec<(Term, Term)>,
    wheres: Vec<Predicate>,
    at: ByteSpan,
) -> Plan {
    proof_decl! {
        let ghost (l, r, of, tests) = (left.formal(), right.formal(), keys@, wheres@);
    }
    let on = if keys.is_empty() {
        proof! { assert(of =~= Seq::empty()); }
        Keys::None
    } else {
        Keys::by(keys, MissingKey::Same)
    };
    proof_decl! { let ghost options = on.options(); }
    let joined = Plan::join(kind, left, right, on);
    proof_decl! { let ghost plain = joined.formal(); }
    proof_decl! {
        let ghost members = seq![
            ("kind"@, kind.formal()),
            ("left"@, l),
            ("right"@, r),
            ("on"@, each_equal(of)),
        ] + options;
    }
    proof! {
        assert(is_node(plain, "join"@, members));
        lemma_join_read(plain, kind, l, r, of, tests, None);
    }
    let joined = if wheres.is_empty() {
        joined
    } else {
        let meets = every(wheres, at);
        proof_decl! { let ghost test = meets.formal(); }
        let more = joined.with("where", meets);
        proof! {
            lemma_adds_one(plain, "where"@, test, more.formal());
            assert(is_node(more.formal(), "join"@, members + seq![("where"@, test)]));
            lemma_join_read(more.formal(), kind, l, r, of, tests, Some(test));
        }
        more
    };
    proof_decl! { let ghost bare = joined.formal(); }
    let r = joined.at(at, &[]);
    proof! {
        assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies says_plan(bare, p) by {
            lemma_dressed_plan(r.formal(), bare, p);
        }
    }
    r
}

/// The one test of some, or all of them.
#[verus_spec(r =>
    requires
        wheres@.len() > 0,
    ensures
        is_every(r.formal(), wheres@),
)]
fn every(mut wheres: Vec<Predicate>, at: ByteSpan) -> Predicate {
    if wheres.len() == 1 {
        proof_decl! { let ghost given = wheres@; }
        match wheres.pop() {
            Some(one) => one,
            None => Predicate::all(wheres),
        }
    } else {
        let all = Predicate::all(wheres);
        proof_decl! { let ghost bare = all.formal(); }
        let r = all.at(at, &[]);
        proof! {
            assert forall|q: means::Predicate| #[trigger] says(r.formal(), q) implies says(bare, q) by {
                lemma_dressed(r.formal(), bare, q);
            }
        }
        r
    }
}

verus! {

/// Whether a condition is the one of some tests, or all of them.
pub(super) open spec fn is_every(test: formal::Json, tests: Seq<Predicate>) -> bool {
    forall|q: means::Predicate| #[trigger] says(test, q) ==> every_says(tests, q)
}

/// Whether a condition is read as the one of some tests, or as all of them.
pub(super) open spec fn every_says(tests: Seq<Predicate>, q: means::Predicate) -> bool {
    if tests.len() == 1 {
        says(tests[0].formal(), q)
    } else {
        q matches means::Predicate::All(ps) && each_says(tests, ps)
    }
}

/// Whether a plan is read as a join of two others on some keys, two that have none being
/// equal, and where some tests hold.
pub(super) open spec fn joins(
    j: formal::Json,
    kind: JoinKind,
    left: formal::Json,
    right: formal::Json,
    keys: Seq<(Term, Term)>,
    tests: Seq<Predicate>,
) -> bool {
    forall|p: means::Plan| #[trigger]
        says_plan(j, p) ==> joins_as(p, kind, left, right, keys, tests)
}

/// The same of the plan that is read.
pub(super) open spec fn joins_as(
    p: means::Plan,
    way: JoinKind,
    a: formal::Json,
    b: formal::Json,
    keys: Seq<(Term, Term)>,
    tests: Seq<Predicate>,
) -> bool {
    p matches means::Plan::Join { kind, left, right, on, missing, list, condition, names, clash }
        && {
        &&& kind == way
        &&& says_plan(a, *left)
        &&& says_plan(b, *right)
        &&& on.len() == keys.len()
        &&& forall|k: int|
            0 <= k < keys.len() ==> says_term((#[trigger] keys[k]).0.formal(), on[k].0)
                && says_term(keys[k].1.formal(), on[k].1)
        &&& missing matches Some(c) ==> c == means::Choice::Set(MissingKey::Same)
        &&& list == means::Choice::Set(ListKey::Whole)
        &&& names == Map::<Text, Text>::empty()
        &&& clash == means::Choice::Set(Clash::Left)
        &&& (condition is Some) == (tests.len() > 0)
        &&& condition matches Some(q) ==> every_says(tests, q)
    }
}

/// What a join is read as.
#[verifier::spinoff_prover]
proof fn lemma_join_read(
    j: formal::Json,
    kind: JoinKind,
    a: formal::Json,
    b: formal::Json,
    keys: Seq<(Term, Term)>,
    tests: Seq<Predicate>,
    test: Option<formal::Json>,
)
    requires
        ({
            let options = if keys.len() == 0 {
                Seq::<(Text, formal::Json)>::empty()
            } else {
                seq![("missing_key"@, MissingKey::Same.formal())]
            };
            let more = match test {
                Some(test) => seq![("where"@, test)],
                None => Seq::empty(),
            };
            is_node(
                j,
                "join"@,
                seq![
                    ("kind"@, kind.formal()),
                    ("left"@, a),
                    ("right"@, b),
                    ("on"@, each_equal(keys)),
                ] + options + more,
            )
        }),
        test matches Some(test) ==> is_every(test, tests) && tests.len() > 0,
    ensures
        test is Some || tests.len() == 0 ==> joins(j, kind, a, b, keys, tests),
{
    letters!["node" "kind" "left" "right" "on" "missing_key" "list_key" "where" "names" "clash"];
    let options = if keys.len() == 0 {
        Seq::<(Text, formal::Json)>::empty()
    } else {
        seq![("missing_key"@, MissingKey::Same.formal())]
    };
    let more = match test {
        Some(test) => seq![("where"@, test)],
        None => Seq::empty(),
    };
    let first = seq![
        ("kind"@, kind.formal()),
        ("left"@, a),
        ("right"@, b),
        ("on"@, each_equal(keys)),
    ];
    let of = first + options + more;
    assert forall|i: int| 0 <= i < of.len() implies (#[trigger] of[i]).0 != "node"@ by {}
    lemma_node(j, "join"@, of);
    assert(of[0] == first[0] && of[1] == first[1] && of[2] == first[2] && of[3] == first[3]);
    if keys.len() > 0 {
        assert(of[4] == options[0]);
    }
    if test is Some {
        assert(of[of.len() - 1] == more[0]);
    }
    if test is Some || tests.len() == 0 {
        assert forall|p: means::Plan| #[trigger] says_plan(j, p) implies joins_as(
            p,
            kind,
            a,
            b,
            keys,
            tests,
        ) by {
            lemma_join_says(j, p);
            kind.lemma_reads();
            let on = p->Join_on;
            let all = each_equal(keys)->List_0;
            assert forall|k: int| 0 <= k < keys.len() implies says_term(
                (#[trigger] keys[k]).0.formal(),
                on[k].0,
            ) && says_term(keys[k].1.formal(), on[k].1) by {
                assert(all[k] == equal(keys[k]));
            }
            if keys.len() > 0 {
                lemma_set(MissingKey::Same, p->Join_missing->0);
            }
        }
    }
}

// ---- One join
/// The values of the keys of one side on a row.
pub(super) open spec fn key_values(
    w: World,
    keys: Seq<(Term, Term)>,
    first: bool,
    row: Record,
    at: Scope,
) -> Seq<Value> {
    Seq::new(
        keys.len(),
        |k: int|
            value_in(
                w,
                if first {
                    keys[k].0
                } else {
                    keys[k].1
                },
                Scope { row, ..at },
            ),
    )
}

/// Whether two rows are a pair by some keys, and some tests hold of them.
pub(super) open spec fn pass(
    w: World,
    keys: Seq<(Term, Term)>,
    tests: Seq<Predicate>,
    at: Scope,
    left: Record,
    right: Record,
) -> bool {
    &&& as_keys(key_values(w, keys, true, left, at)) == as_keys(
        key_values(w, keys, false, right, at),
    )
    &&& forall|k: int|
        0 <= k < tests.len() ==> true_when(w, #[trigger] tests[k], between(at, left, right), true)
}

/// Whether the keys and tests of a join are told of the row of some picks and the row of one more
/// variable's event: each key has a value on its side, and each test is true or not.
pub(super) open spec fn link_tells(
    w: World,
    keys: Seq<(Term, Term)>,
    tests: Seq<Predicate>,
    at: Scope,
    is_left: spec_fn(Tuple, Picks) -> bool,
    is_right: spec_fn(Tuple, Bound) -> bool,
) -> bool {
    &&& forall|t: Tuple, p: Picks, k: int|
        #![trigger is_left(t, p), keys[k]]
        is_left(t, p) && 0 <= k < keys.len() ==> gives_some(
            w,
            keys[k].0,
            Scope { row: t.row, ..at },
        )
    &&& forall|u: Tuple, b: Bound, k: int|
        #![trigger is_right(u, b), keys[k]]
        is_right(u, b) && 0 <= k < keys.len() ==> gives_some(
            w,
            keys[k].1,
            Scope { row: u.row, ..at },
        )
    &&& forall|t: Tuple, p: Picks, u: Tuple, b: Bound, k: int|
        #![trigger is_left(t, p), is_right(u, b), tests[k]]
        is_left(t, p) && is_right(u, b) && 0 <= k < tests.len() ==> decided(
            w,
            tests[k],
            between(at, t.row, u.row),
        )
}

/// Whether they tell whether the picks may have the event: they pass where the picks with it
/// do.
pub(super) open spec fn link_told(
    w: World,
    keys: Seq<(Term, Term)>,
    tests: Seq<Predicate>,
    at: Scope,
    is_left: spec_fn(Tuple, Picks) -> bool,
    is_right: spec_fn(Tuple, Bound) -> bool,
    var: Text,
    meets: spec_fn(Picks) -> bool,
) -> bool {
    &&& link_tells(w, keys, tests, at, is_left, is_right)
    &&& forall|t: Tuple, p: Picks, u: Tuple, b: Bound| #[trigger]
        is_left(t, p) && #[trigger] is_right(u, b) ==> pass(w, keys, tests, at, t.row, u.row)
            == meets(p.insert(var, b))
}

/// Whether a test is told true or told not to be.
pub(super) open spec fn decided(w: World, test: Predicate, s: Scope) -> bool {
    exists|h: bool| #[trigger] true_when(w, test, s, h)
}

/// The row of some picks beside that of one more variable's event.
pub(super) open spec fn joined_row(
    is_left: spec_fn(Tuple, Picks) -> bool,
    is_right: spec_fn(Tuple, Bound) -> bool,
    var: Text,
) -> spec_fn(Tuple, Picks) -> bool {
    |t: Tuple, q: Picks|
        exists|a: Tuple, p: Picks, u: Tuple, b: Bound|
            t == #[trigger] as_one(a, u, Clash::Left) && q == #[trigger] p.insert(var, b)
                && is_left(a, p) && is_right(u, b)
}

/// The condition of a join says of two rows whether each of its tests holds.
proof fn lemma_condition_told(w: World, tests: Seq<Predicate>, q: means::Predicate, s: Scope)
    requires
        tests.len() > 0,
        every_says(tests, q),
        forall|k: int| 0 <= k < tests.len() ==> decided(w, #[trigger] tests[k], s),
    ensures
        tells(
            w,
            q,
            s,
            forall|k: int| 0 <= k < tests.len() ==> true_when(w, #[trigger] tests[k], s, true),
        ),
{
    let all = forall|k: int| 0 <= k < tests.len() ==> true_when(w, #[trigger] tests[k], s, true);
    if tests.len() == 1 {
        lemma_decided(w, tests[0], q, s);
        if true_when(w, tests[0], s, true) {
            assert forall|k: int| 0 <= k < tests.len() implies true_when(
                w,
                #[trigger] tests[k],
                s,
                true,
            ) by {
                assert(k == 0);
            }
        }
        assert(all == true_when(w, tests[0], s, true));
    } else {
        let ps = q->All_0;
        let hold = Seq::new(tests.len(), |k: int| true_when(w, tests[k], s, true));
        assert forall|k: int| 0 <= k < ps.len() implies tells(w, #[trigger] ps[k], s, hold[k]) by {
            assert(decided(w, tests[k], s));
            lemma_decided(w, tests[k], ps[k], s);
        }
        lemma_all_tells(w, ps, s, hold);
        let every = forall|k: int| 0 <= k < hold.len() ==> hold[k];
        if every {
            assert forall|k: int| 0 <= k < tests.len() implies true_when(
                w,
                #[trigger] tests[k],
                s,
                true,
            ) by {
                assert(hold[k]);
            }
        }
        if all {
            assert forall|k: int| 0 <= k < hold.len() implies hold[k] by {
                assert(true_when(w, tests[k], s, true));
            }
        }
        assert(every == all);
    }
}

/// A test that is told is so by what it is told to be.
proof fn lemma_decided(w: World, test: Predicate, q: means::Predicate, s: Scope)
    requires
        decided(w, test, s),
        says(test.formal(), q),
    ensures
        tells(w, q, s, true_when(w, test, s, true)),
{
    let h = choose|h: bool| #[trigger] true_when(w, test, s, h);
    assert(tells(w, q, s, h));
    if !h && true_when(w, test, s, true) {
        assert(tells(w, q, s, true));
        reveal(tells);
        assert(alike(s, s));
    }
}

/// What one join gives of its two tables: each left row with each right row with which it
/// passes, and for a left join those that pass with none.
pub(super) proof fn lemma_link_table(
    w: World,
    kind: JoinKind,
    j: formal::Json,
    left: formal::Json,
    right: formal::Json,
    keys: Seq<(Term, Term)>,
    tests: Seq<Predicate>,
    p: means::Plan,
    at: Scope,
    s: Scope,
    is_left: spec_fn(Tuple, Picks) -> bool,
    is_right: spec_fn(Tuple, Bound) -> bool,
    a: Table,
    b: Table,
    ys: Seq<Picks>,
    zs: Seq<Bound>,
)
    requires
        kind is Inner || kind is Left,
        joins(j, kind, left, right, keys, tests),
        says_plan(j, p),
        within(at, s),
        link_tells(w, keys, tests, s, is_left, is_right),
        table(w, *p->Join_left, at.part(0)) == Ok::<Table, Stop>(a),
        table(w, *p->Join_right, at.part(1)) == Ok::<Table, Stop>(b),
        along(a, ys, is_left),
        along(b, zs, is_right),
    ensures
        table(w, p, at) == Ok::<Table, Stop>(
            met_as(kind, a, b, |l: Record, r: Record| pass(w, keys, tests, s, l, r), Clash::Left),
        ),
{
    assert(joins_as(p, kind, left, right, keys, tests));
    let on = p->Join_on;
    let condition = p->Join_condition;
    let left_values = |row: Record| key_values(w, keys, true, row, s);
    let right_values = |row: Record| key_values(w, keys, false, row, s);
    let holds = |a: Record, b: Record|
        forall|k: int|
            0 <= k < tests.len() ==> true_when(w, #[trigger] tests[k], between(s, a, b), true);
    // Only rows that stand for something.
    let good_left = |row: Record|
        exists|t: Tuple, q: Picks| #[trigger] is_left(t, q) && t.row == row;
    let good_right = |row: Record|
        exists|u: Tuple, b: Bound| #[trigger] is_right(u, b) && u.row == row;
    assert forall|i: int| 0 <= i < a.len() implies good_left(#[trigger] a[i].row) by {
        assert(is_left(a[i], ys[i]));
    }
    assert forall|i: int| 0 <= i < b.len() implies good_right(#[trigger] b[i].row) by {
        assert(is_right(b[i], zs[i]));
    }
    assert forall|here: Scope, k: int|
        within(here, at) && good_left(here.row) && 0 <= k
            < on.len() implies #[trigger] crate::told::gives(
        w,
        on[k].0,
        here,
        left_values(here.row)[k],
    ) by {
        let (t, q) = choose|t: Tuple, q: Picks| #[trigger] is_left(t, q) && t.row == here.row;
        let there = Scope { row: here.row, ..s };
        assert(says_term(keys[k].0.formal(), on[k].0));
        assert(gives_some(w, keys[k].0, there));
        let v = choose|v: Value| #[trigger] worth(w, keys[k].0, there, v);
        lemma_value_in(w, keys[k].0, on[k].0, there, here, v);
    }
    assert forall|here: Scope, k: int|
        within(here, at) && good_right(here.row) && 0 <= k
            < on.len() implies #[trigger] crate::told::gives(
        w,
        on[k].1,
        here,
        right_values(here.row)[k],
    ) by {
        let (u, c) = choose|u: Tuple, c: Bound| #[trigger] is_right(u, c) && u.row == here.row;
        let there = Scope { row: here.row, ..s };
        assert(says_term(keys[k].0.formal(), on[k].0) && says_term(keys[k].1.formal(), on[k].1));
        assert(gives_some(w, keys[k].1, there));
        let v = choose|v: Value| #[trigger] worth(w, keys[k].1, there, v);
        lemma_value_in(w, keys[k].1, on[k].1, there, here, v);
    }
    assert forall|x: Record, y: Record|
        good_left(x) && good_right(y) implies #[trigger] tells_between(
        w,
        condition,
        at,
        x,
        y,
        holds(x, y),
    ) by {
        let (t, q) = choose|t: Tuple, q: Picks| #[trigger] is_left(t, q) && t.row == x;
        let (u, c) = choose|u: Tuple, c: Bound| #[trigger] is_right(u, c) && u.row == y;
        if let Some(test) = condition {
            lemma_condition_told(w, tests, test, between(s, x, y));
            reveal(tells);
            assert forall|here: Scope| #[trigger] alike(here, between(at, x, y)) implies alike(
                here,
                between(s, x, y),
            ) by {}
        }
    }
    lemma_join_met(
        w,
        p,
        at,
        MissingKey::Same,
        left_values,
        right_values,
        holds,
        good_left,
        good_right,
    );
    let both = |l: Record, r: Record|
        is_pair(MissingKey::Same, left_values(l), right_values(r)) && holds(l, r);
    let passes = |l: Record, r: Record| pass(w, keys, tests, s, l, r);
    assert(taken(w.env, p->Join_clash) == Clash::Left);
    assert(both =~= passes);
}

/// The rows that some left rows give with the right rows that they pass with are rows of the
/// picks with one variable more.
pub(super) proof fn lemma_met_matched(
    a: Table,
    b: Table,
    passes: spec_fn(Record, Record) -> bool,
    is_left: spec_fn(Tuple, Picks) -> bool,
    is_right: spec_fn(Tuple, Bound) -> bool,
    ys: Seq<Picks>,
    zs: Seq<Bound>,
    before: Seq<Picks>,
    var: Text,
    of: Seq<Bound>,
    meets: spec_fn(Picks) -> bool,
)
    requires
        along(a, ys, is_left),
        ys.to_multiset() == before.to_multiset(),
        along(b, zs, is_right),
        zs.to_multiset() == of.to_multiset(),
        forall|t: Tuple, p: Picks, u: Tuple, c: Bound| #[trigger]
            is_left(t, p) && #[trigger] is_right(u, c) ==> passes(t.row, u.row) == meets(
                p.insert(var, c),
            ),
    ensures
        matched(
            met(a, b, passes, Clash::Left),
            spread(before, with_those(var, of, meets)),
            joined_row(is_left, is_right, var),
        ),
{
    let is = joined_row(is_left, is_right, var);
    let each = with_those(var, of, meets);
    lemma_spread_permuted(ys, before, each);
    let rows = met(a, b, passes, Clash::Left);
    let xs = Seq::new(
        a.len(),
        |i: int|
            kept(b, |row: Record| passes(a[i].row, row)).map_values(
                |r: Tuple| as_one(a[i], r, Clash::Left),
            ),
    );
    assert(rows == xs.flatten());
    let own = with_those(var, zs, meets);
    let ps = ys.map_values(own);
    let want = ys.map_values(each);
    assert forall|i: int| 0 <= i < xs.len() implies along(#[trigger] xs[i], ps[i], is) by {
        let (t, q) = (a[i], ys[i]);
        assert(is_left(t, q));
        let f = |u: Tuple| passes(t.row, u.row);
        let g = |c: Bound| meets(q.insert(var, c));
        assert forall|n: int| 0 <= n < b.len() implies f(#[trigger] b[n]) == g(zs[n]) by {
            assert(is_right(b[n], zs[n]));
        }
        lemma_along_filter(b, zs, is_right, f, g);
        let (left_of, right_of) = (b.filter(f), zs.filter(g));
        let of_row = |row: Record| passes(a[i].row, row);
        super::chosen::lemma_filter_same(b, |one: Tuple| of_row(one.row), f);
        assert(kept(b, of_row) == left_of);
        assert(ps[i] == right_of.map_values(|c: Bound| q.insert(var, c)));
        assert forall|n: int| 0 <= n < left_of.len() implies is(#[trigger] xs[i][n], ps[i][n]) by {
            assert(is_right(left_of[n], right_of[n]));
            assert(xs[i][n] == as_one(t, left_of[n], Clash::Left));
            assert(ps[i][n] == q.insert(var, right_of[n]));
        }
    }
    lemma_along_flatten(xs, ps, is);
    assert forall|i: int| 0 <= i < ps.len() implies (#[trigger] ps[i]).to_multiset()
        == want[i].to_multiset() by {
        let g = |c: Bound| meets(ys[i].insert(var, c));
        lemma_filter_permuted(zs, of, g);
        crate::told::pending::order::lemma_map_multiset(
            zs.filter(g),
            of.filter(g),
            |c: Bound| ys[i].insert(var, c),
        );
    }
    lemma_flatten_permuted(ps, want);
    assert(along(rows, ps.flatten(), is));
    assert(ps.flatten().to_multiset() == spread(before, each).to_multiset());
}

/// The rows of one join: each row of some picks beside each row of one variable more that they
/// may have. They are rows of the picks with it, as often.
pub(super) proof fn lemma_link_rows(
    w: World,
    j: formal::Json,
    left: formal::Json,
    right: formal::Json,
    keys: Seq<(Term, Term)>,
    tests: Seq<Predicate>,
    p: means::Plan,
    at: Scope,
    s: Scope,
    is_left: spec_fn(Tuple, Picks) -> bool,
    is_right: spec_fn(Tuple, Bound) -> bool,
    before: Seq<Picks>,
    var: Text,
    of: Seq<Bound>,
    meets: spec_fn(Picks) -> bool,
)
    requires
        joins(j, JoinKind::Inner, left, right, keys, tests),
        says_plan(j, p),
        within(at, s),
        link_told(w, keys, tests, s, is_left, is_right, var, meets),
        table(w, *p->Join_left, at.part(0)) matches Ok(rows) ==> matched(rows, before, is_left),
        table(w, *p->Join_right, at.part(1)) matches Ok(rows) ==> matched(rows, of, is_right),
    ensures
        p is Join,
        says_plan(left, *p->Join_left),
        says_plan(right, *p->Join_right),
        table(w, p, at) matches Ok(rows) ==> matched(
            rows,
            spread(before, with_those(var, of, meets)),
            joined_row(is_left, is_right, var),
        ),
{
    assert(joins_as(p, JoinKind::Inner, left, right, keys, tests));
    if let (Ok(a), Ok(b)) = (
        table(w, *p->Join_left, at.part(0)),
        table(w, *p->Join_right, at.part(1)),
    ) {
        let ys = choose|ys: Seq<Picks>| #[trigger]
            along(a, ys, is_left) && ys.to_multiset() == before.to_multiset();
        let zs = choose|zs: Seq<Bound>| #[trigger]
            along(b, zs, is_right) && zs.to_multiset() == of.to_multiset();
        lemma_link_table(
            w,
            JoinKind::Inner,
            j,
            left,
            right,
            keys,
            tests,
            p,
            at,
            s,
            is_left,
            is_right,
            a,
            b,
            ys,
            zs,
        );
        let passes = |l: Record, r: Record| pass(w, keys, tests, s, l, r);
        lemma_met_matched(a, b, passes, is_left, is_right, ys, zs, before, var, of, meets);
    } else {
        opentide_semantics::equation::join_is(w, p, at);
    }
}

// ---- One join after another
/// One input of the joins: its variable, its plan, and the keys and tests of its join with
/// those before it. The first has none.
#[cfg(verus_keep_ghost)]
pub(super) ghost struct Link {
    pub var: Text,
    pub plan: formal::Json,
    pub keys: Seq<(Term, Term)>,
    pub tests: Seq<Predicate>,
}

/// Whether a plan is the joins of the first `n` inputs, one after another.
pub(super) open spec fn spine(j: formal::Json, links: Seq<Link>, n: int) -> bool
    decreases n,
{
    if n <= 1 {
        n == 1 && links.len() > 0 && j == links[0].plan
    } else {
        n <= links.len() && exists|m: formal::Json| #[trigger]
            joins(j, JoinKind::Inner, m, links[n - 1].plan, links[n - 1].keys, links[n - 1].tests)
                && spine(m, links, n - 1)
    }
}

/// Whether a row is that of some picks of the first `n` variables: the row of each one's event,
/// the next beside those before it. `own` says which rows are those of an event of a variable.
pub(super) open spec fn joint(
    vars: Seq<Text>,
    own: spec_fn(int, Tuple, Bound) -> bool,
    n: int,
) -> spec_fn(Tuple, Picks) -> bool
    decreases n,
{
    if n <= 1 {
        |t: Tuple, p: Picks|
            exists|b: Bound| #[trigger]
                own(0, t, b) && p == Map::<Text, Bound>::empty().insert(vars[0], b)
    } else {
        joined_row(joint(vars, own, n - 1), |u: Tuple, b: Bound| own(n - 1, u, b), vars[n - 1])
    }
}

/// The variables of the joins, in their order.
pub(super) open spec fn vars_of(links: Seq<Link>) -> Seq<Text> {
    links.map_values(|l: Link| l.var)
}

/// Whether each input has the rows of its variable's events wherever its plan stands.
pub(super) open spec fn inputs_told(
    w: World,
    links: Seq<Link>,
    s: Scope,
    of: spec_fn(Text) -> Seq<Bound>,
    own: spec_fn(int, Tuple, Bound) -> bool,
) -> bool {
    forall|i: int, p: means::Plan, at: Scope|
        #![trigger links[i], table(w, p, at)]
        0 <= i < links.len() && says_plan(links[i].plan, p) && within(at, s) ==> (table(
            w,
            p,
            at,
        ) matches Ok(rows) ==> matched(rows, of(links[i].var), |u: Tuple, b: Bound| own(i, u, b)))
}

/// Whether the keys and tests of each join are told ([`link_told`]).
pub(super) open spec fn links_told(
    w: World,
    links: Seq<Link>,
    s: Scope,
    own: spec_fn(int, Tuple, Bound) -> bool,
    meets: spec_fn(int, Picks) -> bool,
) -> bool {
    forall|i: int|
        0 < i < links.len() ==> link_told(
            w,
            (#[trigger] links[i]).keys,
            links[i].tests,
            s,
            joint(vars_of(links), own, i),
            |u: Tuple, b: Bound| own(i, u, b),
            links[i].var,
            |p: Picks| meets(i, p),
        )
}

/// The rows of joins of events that all have to be there. For each way to give every variable
/// one of its rows that passes the keys and tests of each join there is one row, as often, with
/// the rows of the variables side by side; and there is no other.
pub(super) proof fn lemma_spine_rows(
    w: World,
    links: Seq<Link>,
    n: int,
    j: formal::Json,
    p: means::Plan,
    at: Scope,
    s: Scope,
    of: spec_fn(Text) -> Seq<Bound>,
    own: spec_fn(int, Tuple, Bound) -> bool,
    meets: spec_fn(int, Picks) -> bool,
)
    requires
        spine(j, links, n),
        1 <= n <= links.len(),
        says_plan(j, p),
        within(at, s),
        vars_of(links).no_duplicates(),
        inputs_told(w, links, s, of, own),
        links_told(w, links, s, own, meets),
        forall|q: Picks| #[trigger] meets(0, q),
    ensures
        table(w, p, at) matches Ok(rows) ==> matched(
            rows,
            chosen(vars_of(links), of, meets, n),
            joint(vars_of(links), own, n),
        ),
    decreases n,
{
    let vars = vars_of(links);
    if n == 1 {
        if let Ok(rows) = table(w, p, at) {
            assert(links[0].var == vars[0]);
            lemma_first_rows(vars, of, own, meets, rows);
        }
    } else {
        let link = links[n - 1];
        let m = choose|m: formal::Json| #[trigger]
            joins(j, JoinKind::Inner, m, link.plan, link.keys, link.tests) && spine(
                m,
                links,
                n - 1,
            );
        assert(joins_as(p, JoinKind::Inner, m, link.plan, link.keys, link.tests));
        lemma_spine_rows(w, links, n - 1, m, *p->Join_left, at.part(0), s, of, own, meets);
        let last = |q: Picks| meets(n - 1, q);
        let ones = |u: Tuple, b: Bound| own(n - 1, u, b);
        assert(vars[n - 1] == link.var);
        assert(link_told(
            w,
            links[n - 1].keys,
            link.tests,
            s,
            joint(vars, own, n - 1),
            ones,
            link.var,
            last,
        ));
        assert(table(w, *p->Join_right, at.part(1)) matches Ok(rows) ==> matched(
            rows,
            of(link.var),
            ones,
        )) by {
            assert(says_plan(links[n - 1].plan, *p->Join_right));
        }
        lemma_link_rows(
            w,
            j,
            m,
            link.plan,
            link.keys,
            link.tests,
            p,
            at,
            s,
            joint(vars, own, n - 1),
            ones,
            chosen(vars, of, meets, n - 1),
            link.var,
            of(link.var),
            last,
        );
        lemma_chosen_step(vars, of, meets, n - 1);
    }
}

/// The rows of the first variable are those of the picks of it.
pub(super) proof fn lemma_first_rows(
    vars: Seq<Text>,
    of: spec_fn(Text) -> Seq<Bound>,
    own: spec_fn(int, Tuple, Bound) -> bool,
    meets: spec_fn(int, Picks) -> bool,
    rows: Table,
)
    requires
        vars.len() > 0,
        matched(rows, of(vars[0]), |u: Tuple, b: Bound| own(0, u, b)),
        forall|q: Picks| #[trigger] meets(0, q),
    ensures
        matched(rows, chosen(vars, of, meets, 1), joint(vars, own, 1)),
{
    let var = vars[0];
    let is = joint(vars, own, 1);
    let ones = |u: Tuple, b: Bound| own(0, u, b);
    let zs = choose|zs: Seq<Bound>| #[trigger]
        along(rows, zs, ones) && zs.to_multiset() == of(var).to_multiset();
    let put = |b: Bound| Map::<Text, Bound>::empty().insert(var, b);
    let ps = zs.map_values(put);
    assert forall|i: int| 0 <= i < rows.len() implies is(#[trigger] rows[i], ps[i]) by {
        assert(ones(rows[i], zs[i]));
        assert(own(0, rows[i], zs[i]));
    }
    assert(along(rows, ps, is));
    crate::told::pending::order::lemma_map_multiset(zs, of(var), put);
    lemma_first_chosen(vars, of, meets);
}

/// Of one variable all its rows are chosen.
proof fn lemma_first_chosen(
    vars: Seq<Text>,
    of: spec_fn(Text) -> Seq<Bound>,
    meets: spec_fn(int, Picks) -> bool,
)
    requires
        vars.len() > 0,
        forall|q: Picks| #[trigger] meets(0, q),
    ensures
        chosen(vars, of, meets, 1) == of(vars[0]).map_values(
            |b: Bound| Map::<Text, Bound>::empty().insert(vars[0], b),
        ),
{
    let v = vars[0];
    let none = Seq::<Text>::empty();
    assert(none.push(v) =~= vars.take(1));
    super::chosen::lemma_picks_push(none, v, of);
    let before = all_picks(none, of);
    let empty = Map::<Text, Bound>::empty();
    assert(before == seq![empty]);
    let each = super::chosen::with_each(v, of(v));
    assert(before.map_values(each) =~= seq![each(empty)]);
    seq![each(empty)].lemma_flatten_one_element();
    let all = all_picks(vars.take(1), of);
    opentide_semantics::algebra::seqs::lemma_filter_all(all, passes_upto(vars, meets, 1));
}

} // verus!
