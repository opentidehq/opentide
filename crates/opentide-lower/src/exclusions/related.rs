//! What naming the exclusions makes of a plan: other notes on its parts, and two filters
//! of one that asks a test of the query and one of an exclusion. Read as the definition
//! reads them, the two give the same rows where the plan comes apart.
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{canonical, canonical_items, get, member};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::form::{self, is_plain, predicate_form, readers};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::Json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::{Module, Plan, Predicate};
#[cfg(verus_keep_ghost)]
use opentide_semantics::quiet::comes_apart;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::noted::{lemma_get_says, members_say};
#[cfg(verus_keep_ghost)]
use super::rows::{asks, parted, same_tests, shares, theorem_parted};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::lemma_filter_says;
#[cfg(verus_keep_ghost)]
use crate::made::{
    lemma_known_as, lemma_one_form, lemma_one_form_plan, lemma_read, lemma_read_plan, module_says,
    says, says_plan,
};
#[cfg(verus_keep_ghost)]
use crate::told::rows::within;

/// The names of keys, letter by letter.
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// Whether a value is a node of this kind.
pub open spec fn is_a(j: Json, kind: Seq<char>) -> bool {
    get(j, "node"@) == Some(Json::Str(kind))
}

/// Whether a value is another one but for its notes.
pub open spec fn same_said(a: Json, b: Json) -> bool {
    &&& canonical(a) == canonical(b)
    &&& a matches Json::Object(x) ==> (b matches Json::Object(y) && members_say(x, y))
}

/// Whether a test asks all of these: the one there is, or `all` of them.
pub open spec fn gathers(test: Json, of: Seq<Json>) -> bool {
    ||| of.len() == 1 && canonical(test) == canonical(of[0])
    ||| get(test, "all"@) matches Some(Json::List(all)) && all.len() == of.len() && forall|i: int|
        0 <= i < of.len() ==> canonical(#[trigger] all[i]) == canonical(of[i])
}

/// Whether the values of one list are those of two others.
pub open spec fn divides(all: Seq<Json>, a: Seq<Json>, b: Seq<Json>) -> bool {
    forall|j: Json| #[trigger] all.contains(j) <==> a.contains(j) || b.contains(j)
}

/// Nothing is divided into nothing.
pub proof fn lemma_divides_none()
    ensures
        divides(Seq::empty(), Seq::empty(), Seq::empty()),
{
}

/// One more value, in one of the two.
pub proof fn lemma_divides_one(all: Seq<Json>, a: Seq<Json>, b: Seq<Json>, one: Json)
    requires
        divides(all, a, b),
    ensures
        divides(all.push(one), a.push(one), b),
        divides(all.push(one), a, b.push(one)),
{
    assert forall|j: Json| #[trigger]
        all.push(one).contains(j) <==> all.contains(j) || j == one by {
        lemma_pushed(all, one, j);
    }
    assert forall|j: Json| #[trigger] a.push(one).contains(j) <==> a.contains(j) || j == one by {
        lemma_pushed(a, one, j);
    }
    assert forall|j: Json| #[trigger] b.push(one).contains(j) <==> b.contains(j) || j == one by {
        lemma_pushed(b, one, j);
    }
}

/// What a list has with one more.
proof fn lemma_pushed(of: Seq<Json>, one: Json, j: Json)
    ensures
        of.push(one).contains(j) <==> of.contains(j) || j == one,
{
    let more = of.push(one);
    if of.contains(j) {
        let i = choose|i: int| 0 <= i < of.len() && of[i] == j;
        assert(more[i] == j);
    }
    assert(more[of.len() as int] == one);
    if more.contains(j) && j != one {
        let i = choose|i: int| 0 <= i < more.len() && more[i] == j;
        assert(of[i] == j);
    }
}

/// A test that says what another says gathers what it gathers.
pub proof fn lemma_gathers_said(a: Json, b: Json, of: Seq<Json>)
    requires
        gathers(a, of),
        same_said(a, b),
    ensures
        gathers(b, of),
{
    letters!["all" "at" "via" "written" "reason" "plans" "tokenizers" "names" "const" "example" "empty"];
    if !(of.len() == 1 && canonical(a) == canonical(of[0])) {
        lemma_get_says(a->Object_0, b->Object_0, "all"@);
        let (x, y) = (get(a, "all"@)->0, get(b, "all"@)->0);
        reveal_with_fuel(canonical, 1);
        reveal_with_fuel(canonical_items, 1);
        assert(canonical(x) == canonical(y));
        assert(y is List);
        let (all, more) = (x->List_0, y->List_0);
        assert(canonical(x)->List_0.len() == all.len());
        assert(canonical(y)->List_0.len() == more.len());
        assert forall|i: int| 0 <= i < of.len() implies canonical(#[trigger] more[i]) == canonical(
            of[i],
        ) by {
            assert(canonical(x)->List_0[i] == canonical(all[i]));
            assert(canonical(y)->List_0[i] == canonical(more[i]));
        }
    }
}

/// Whether two tests share out what a third asks.
pub open spec fn shared(whole: Json, one: Json, other: Json) -> bool {
    exists|all: Seq<Json>, a: Seq<Json>, b: Seq<Json>|
        {
            &&& get(whole, "all"@) == Some(Json::List(all))
            &&& #[trigger] gathers(one, a)
            &&& #[trigger] gathers(other, b)
            &&& #[trigger] divides(all, a, b)
        }
}

/// Whether a plan is another one with other notes, and with some of its filters made
/// into two. Of a node that is none of these three it says nothing.
pub open spec fn related(a: Json, b: Json) -> bool
    decreases a,
    via related_decreases
{
    if is_a(a, "filter"@) {
        match (get(a, "input"@), get(a, "where"@)) {
            (Some(x), Some(c)) => is_a(b, "filter"@) && match (get(b, "input"@), get(b, "where"@)) {
                (Some(y), Some(d)) => {
                    ||| canonical(c) == canonical(d) && related(x, y)
                    ||| is_a(y, "filter"@) && match (get(y, "input"@), get(y, "where"@)) {
                        (Some(z), Some(e)) => related(x, z) && shared(c, e, d),
                        _ => false,
                    }
                },
                _ => false,
            },
            _ => true,
        }
    } else {
        is_a(a, "source"@) || is_a(a, "reference"@) ==> canonical(a) == canonical(b)
    }
}

#[via_fn]
proof fn related_decreases(a: Json, b: Json) {
    if get(a, "input"@) is Some {
        lemma_inside(a, "input"@);
    }
}

/// What is under a name is a part, and plain in what is.
pub proof fn lemma_inside(j: Json, name: Seq<char>)
    requires
        get(j, name) is Some,
    ensures
        is_smaller_than_lexicographic((get(j, name)->0,), (j,)),
        is_plain(j) ==> is_plain(get(j, name)->0),
{
    let of = j->Object_0;
    lemma_known_as(of, name);
    let i = choose|i: int| 0 <= i < of.len() && #[trigger] of[i] == (name, member(of, name)->0);
    assert(is_smaller_than_lexicographic((of[i].1,), (j,)));
    reveal_with_fuel(is_plain, 1);
}

/// `all` of some parts, wherever it stands, is read as all of what they say.
proof fn lemma_all_says(j: Json, of: Seq<Json>, p: Predicate)
    requires
        says(j, p),
        get(j, "all"@) == Some(Json::List(of)),
    ensures
        p matches Predicate::All(ps) && ps.len() == of.len() && forall|i: int|
            0 <= i < of.len() ==> says(#[trigger] of[i], ps[i]),
{
    let deep = lemma_read(j, p);
    reveal(form::predicate_form);
    reveal(says);
}

/// A list in a plain value has plain items.
proof fn lemma_plain_items(j: Json, of: Seq<Json>)
    requires
        is_plain(j),
        get(j, "all"@) == Some(Json::List(of)),
    ensures
        forall|i: int| 0 <= i < of.len() ==> is_plain(#[trigger] of[i]),
{
    lemma_inside(j, "all"@);
    let list = Json::List(of);
    assert(is_plain(list));
    assert forall|i: int| 0 <= i < of.len() implies is_plain(#[trigger] of[i]) by {
        reveal_with_fuel(is_plain, 2);
        assert(list->List_0[i] == of[i]);
    }
}

/// A test that gathers some of the tests of a list asks what those are read as.
proof fn lemma_gathers(
    test: Json,
    q: Predicate,
    of: Seq<Json>,
    all: Seq<Json>,
    ps: Seq<Predicate>,
) -> (r: Seq<Predicate>)
    requires
        gathers(test, of),
        says(test, q),
        is_plain(test),
        ps.len() == all.len(),
        forall|i: int| 0 <= i < all.len() ==> says(#[trigger] all[i], ps[i]) && is_plain(all[i]),
        forall|j: Json| #[trigger] of.contains(j) ==> all.contains(j),
    ensures
        asks(q, r),
        r.len() == of.len(),
        forall|i: int, k: int|
            0 <= i < of.len() && 0 <= k < all.len() && #[trigger] of[i] == #[trigger] all[k]
                ==> r[i] == ps[k],
{
    let r = Seq::new(of.len(), |i: int| ps[all.index_of(of[i])]);
    assert forall|i: int| 0 <= i < of.len() implies all.contains(#[trigger] of[i]) by {
        assert(of.contains(of[i]));
    }
    assert forall|i: int, k: int|
        0 <= i < of.len() && 0 <= k < all.len() && #[trigger] of[i]
            == #[trigger] all[k] implies r[i] == ps[k] by {
        let n = all.index_of(of[i]);
        assert(all[n] == of[i]);
        lemma_one_form(all[n], all[k], ps[n], ps[k]);
    }
    if of.len() == 1 && canonical(test) == canonical(of[0]) {
        let n = all.index_of(of[0]);
        assert(all[n] == of[0]);
        lemma_one_form(all[n], test, ps[n], q);
    } else {
        let items = get(test, "all"@)->0->List_0;
        lemma_all_says(test, items, q);
        lemma_plain_items(test, items);
        let qs = q->All_0;
        assert forall|i: int| 0 <= i < of.len() implies #[trigger] qs[i] == r[i] by {
            let n = all.index_of(of[i]);
            assert(all[n] == of[i]);
            assert(says(items[i], qs[i]));
            lemma_one_form(all[n], items[i], ps[n], qs[i]);
        }
        assert(qs =~= r);
    }
    r
}

/// Tests that are shared out are read as such.
proof fn lemma_shared(whole: Json, one: Json, other: Json, c: Predicate, e: Predicate, d: Predicate)
    requires
        shared(whole, one, other),
        says(whole, c),
        says(one, e),
        says(other, d),
        is_plain(whole),
        is_plain(one),
        is_plain(other),
    ensures
        shares(c, e, d),
{
    let (all, a, b) = choose|all: Seq<Json>, a: Seq<Json>, b: Seq<Json>|
        {
            &&& get(whole, "all"@) == Some(Json::List(all))
            &&& #[trigger] gathers(one, a)
            &&& #[trigger] gathers(other, b)
            &&& #[trigger] divides(all, a, b)
        };
    lemma_all_says(whole, all, c);
    lemma_plain_items(whole, all);
    let ps = c->All_0;
    let x = lemma_gathers(one, e, a, all, ps);
    let y = lemma_gathers(other, d, b, all, ps);
    assert(same_tests(ps, x, y)) by {
        assert forall|p: Predicate| #[trigger]
            ps.contains(p) <==> x.contains(p) || y.contains(p) by {
            if ps.contains(p) {
                let k = choose|k: int| 0 <= k < ps.len() && ps[k] == p;
                assert(all.contains(all[k]));
                if a.contains(all[k]) {
                    let i = choose|i: int| 0 <= i < a.len() && a[i] == all[k];
                    assert(x[i] == p);
                } else {
                    assert(b.contains(all[k]));
                    let i = choose|i: int| 0 <= i < b.len() && b[i] == all[k];
                    assert(y[i] == p);
                }
            }
            if x.contains(p) {
                let i = choose|i: int| 0 <= i < x.len() && x[i] == p;
                assert(a.contains(a[i]));
                assert(all.contains(a[i]));
                let k = choose|k: int| 0 <= k < all.len() && all[k] == a[i];
                assert(ps[k] == p);
            }
            if y.contains(p) {
                let i = choose|i: int| 0 <= i < y.len() && y[i] == p;
                assert(b.contains(b[i]));
                assert(all.contains(b[i]));
                let k = choose|k: int| 0 <= k < all.len() && all[k] == b[i];
                assert(ps[k] == p);
            }
        }
    }
    assert(asks(e, x) && asks(d, y));
}

/// The three nodes that can be taken apart are written as such.
#[verifier::rlimit(60)]
pub(super) proof fn lemma_node(j: Json, p: Plan)
    requires
        says_plan(j, p),
    ensures
        p is Filter ==> is_a(j, "filter"@),
        p is Source ==> is_a(j, "source"@),
        p is Reference ==> is_a(j, "reference"@),
{
    let deep = lemma_read_plan(j, p);
    reveal(form::plan_form);
    reveal(form::source_form);
    reveal(form::reference_form);
    reveal(form::alerts_form);
    reveal(form::values_form);
    reveal(form::ref_form);
    reveal(form::filter_form);
    reveal(form::map_form);
    reveal(form::expand_form);
    reveal(form::hop_form);
    reveal(form::union_form);
    reveal(form::group_form);
    reveal(form::window_form);
    reveal(form::session_form);
    reveal(form::scan_form);
    reveal(form::fill_form);
    reveal(form::keep_form);
    reveal(form::join_form);
    reveal(form::sequence_form);
    reveal(form::path_form);
    reveal(form::apply_form);
    reveal(form::box_form);
    reveal(form::write_form);
}

/// A plan that comes apart is read, after its exclusions are named, as itself with some
/// filters made into two.
pub proof fn lemma_related(a: Json, b: Json, p: Plan, q: Plan)
    requires
        related(a, b),
        says_plan(a, p),
        says_plan(b, q),
        is_plain(a),
        is_plain(b),
        comes_apart(p),
    ensures
        parted(p, q),
    decreases p,
{
    lemma_node(a, p);
    letters!["filter" "source" "reference"];
    if let Plan::Filter { input, condition } = p {
        lemma_filter_says(a, p);
        lemma_filter_says(b, q);
        lemma_inside(a, "input"@);
        lemma_inside(a, "where"@);
        lemma_inside(b, "input"@);
        lemma_inside(b, "where"@);
        let (x, c) = (get(a, "input"@)->0, get(a, "where"@)->0);
        let (y, d) = (get(b, "input"@)->0, get(b, "where"@)->0);
        let (j, asked) = (*q->Filter_input, q->Filter_condition);
        if canonical(c) == canonical(d) && related(x, y) {
            lemma_one_form(c, d, condition, asked);
            lemma_related(x, y, *input, j);
        } else {
            lemma_filter_says(y, j);
            lemma_inside(y, "input"@);
            lemma_inside(y, "where"@);
            let (z, e) = (get(y, "input"@)->0, get(y, "where"@)->0);
            lemma_related(x, z, *input, *j->Filter_input);
            lemma_shared(c, e, d, condition, j->Filter_condition, asked);
        }
    } else {
        lemma_one_form_plan(a, b, p, q);
    }
}

/// Whether two modules give the same rows for each of their plans, in every admitted
/// world. Besides its plans a module has nothing that they read but its tokenizers. What
/// its bounds and its alert say is not told here.
pub open spec fn same_rows(m: Module, n: Module) -> bool {
    &&& n == Module { plans: n.plans, bounds: n.bounds, alert: n.alert, ..m }
    &&& n.plans.dom() == m.plans.dom()
    &&& forall|w: World, name: Seq<char>, a: Scope, b: Scope|
        admits(w.module, w.env) && m.plans.dom().contains(name) && #[trigger] within(a, b)
            ==> #[trigger] table(w, m.plans[name], a) == table(w, n.plans[name], b)
}

/// Whether some plans by their names are others, one for one.
pub open spec fn plans_say(a: Json, b: Json) -> bool {
    a matches Json::Object(x) ==> (b matches Json::Object(y) && x.len() == y.len() && forall|i: int|

        0 <= i < x.len() ==> (#[trigger] x[i]).0 == y[i].0 && related(x[i].1, y[i].1))
}

/// Whether the plans of one module are those of another, by name.
pub open spec fn plans_related(a: Json, b: Json) -> bool {
    match (get(a, "plans"@), get(b, "plans"@)) {
        (Some(x), Some(y)) => plans_say(x, y),
        (None, None) => true,
        _ => false,
    }
}

/// Whether a module's member of this name has no place and names no exclusion, so that it
/// stays as it is.
pub open spec fn stays(name: Seq<char>) -> bool {
    name == "language"@ || name == "profile"@ || name == "once"@ || name == "tokenizers"@ || name
        == "context"@
}

/// Whether those members of one module are the other's.
pub open spec fn rest_stays(a: Json, b: Json) -> bool {
    forall|name: Seq<char>| #[trigger] stays(name) ==> get(a, name) == get(b, name)
}

/// What a name stands for in both.
proof fn lemma_plan_related(x: Seq<(Seq<char>, Json)>, y: Seq<(Seq<char>, Json)>, name: Seq<char>)
    requires
        x.len() == y.len(),
        forall|i: int|
            0 <= i < x.len() ==> (#[trigger] x[i]).0 == y[i].0 && related(x[i].1, y[i].1),
    ensures
        member(x, name) is Some <==> member(y, name) is Some,
        member(x, name) is Some ==> related(member(x, name)->0, member(y, name)->0),
    decreases x.len(),
{
    if x.len() > 0 {
        assert(x.last() == x[x.len() - 1] && y.last() == y[x.len() - 1]);
        assert forall|i: int| 0 <= i < x.len() - 1 implies (#[trigger] x.drop_last()[i]).0
            == y.drop_last()[i].0 && related(x.drop_last()[i].1, y.drop_last()[i].1) by {
            assert(x.drop_last()[i] == x[i]);
        }
        lemma_plan_related(x.drop_last(), y.drop_last(), name);
    }
}

/// **A module whose plans come apart gives the same rows once its exclusions are
/// named.**
pub proof fn theorem_related(a: Json, b: Json, m: Module, n: Module)
    requires
        plans_related(a, b),
        n == (Module { plans: n.plans, bounds: n.bounds, alert: n.alert, ..m }),
        is_plain(a),
        is_plain(b),
        get(a, "plans"@) matches Some(Json::Object(x)) && module_says(m, x),
        get(b, "plans"@) matches Some(Json::Object(y)) && module_says(n, y),
        forall|name: Seq<char>| #[trigger]
            m.plans.dom().contains(name) ==> comes_apart(m.plans[name]),
    ensures
        same_rows(m, n),
{
    let (x, y) = (get(a, "plans"@)->0->Object_0, get(b, "plans"@)->0->Object_0);
    lemma_inside(a, "plans"@);
    lemma_inside(b, "plans"@);
    assert forall|name: Seq<char>|
        m.plans.dom().contains(name) <==> #[trigger] n.plans.dom().contains(name) by {
        lemma_plan_related(x, y, name);
    }
    assert(n.plans.dom() =~= m.plans.dom());
    assert forall|w: World, name: Seq<char>, at: Scope, there: Scope|
        admits(w.module, w.env) && m.plans.dom().contains(name) && #[trigger] within(
            at,
            there,
        ) implies #[trigger] table(w, m.plans[name], at) == table(w, n.plans[name], there) by {
        lemma_plan_related(x, y, name);
        assert(n.plans.dom().contains(name));
        lemma_inside(Json::Object(x), name);
        lemma_inside(Json::Object(y), name);
        lemma_related(member(x, name)->0, member(y, name)->0, m.plans[name], n.plans[name]);
        theorem_parted(w, m.plans[name], n.plans[name], at, there);
    }
}

} // verus!
