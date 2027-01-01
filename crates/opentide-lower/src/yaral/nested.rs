//! A test of each value that a path of fields leads to from an element of a list:
//! `some` over each repeated field on the way, one in the other.

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fold;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, lemma_one_is_settled, listed, one};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::Sign;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

use super::Lowering;
use super::coded::or_else;
use super::compare::{Compare, test_of};
#[cfg(verus_keep_ghost)]
use super::compare::{compared, lemma_compared_tells, made_as, single};
#[cfg(verus_keep_ghost)]
use super::expr::{lemma_placed_true, lemma_placed_worth};
use super::fields::{self, Step as Typed, Zero, or_empty};
#[cfg(verus_keep_ghost)]
use super::kinds::{case_in, case_taken, folded_alike, goes_by};
#[cfg(verus_keep_ghost)]
use super::meaning::asked::{Asked, Step, Typing};
#[cfg(verus_keep_ghost)]
use super::meaning::equal;
#[cfg(verus_keep_ghost)]
use super::meaning::fields::{elements, looked, or_zero, reached, stepped, typed_after, zero};
#[cfg(verus_keep_ghost)]
use super::meaning::functions::letter_case;
#[cfg(verus_keep_ghost)]
use super::own::{
    all_fields, dotted_all, lemma_reached_one, lemma_repeated_behind, names_only, nothing_unnested,
    or_none, repeated_at, zero_is, zero_value,
};
#[cfg(verus_keep_ghost)]
use super::spelled::unique::then;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::kuery::meaning::under_keys;
#[cfg(verus_keep_ghost)]
use crate::made::{says, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::{
    alike, gives, lemma_plain_gives, lemma_some_tells, lemma_text_worth, tells, true_when, worth,
};

/// What is looked for: a text, and how the path that it is looked for in ends.
#[verus_verify]
pub(super) struct Sought<'a> {
    /// The text.
    pub text: &'a str,
    /// Whether the query writes `nocase`.
    pub nocase: bool,
    /// The zero value of the path's type.
    pub zero: &'a Zero,
    /// Whether the path reads the seconds of a time.
    pub timed: bool,
    /// Where the test stands.
    pub at: ByteSpan,
}

verus! {

/// The first repeated field at or behind a place, or the length of the path.
pub(super) open spec fn first_from(of: Typing, under: Seq<Step>, i: int) -> int
    decreases under.len() - i,
{
    if i >= under.len() || i < 0 {
        under.len() as int
    } else if repeated_at(of, under, i) {
        i
    } else {
        first_from(of, under, i + 1)
    }
}

/// None before it is repeated, and it is.
pub(super) proof fn lemma_first_from(of: Typing, under: Seq<Step>, i: int)
    requires
        0 <= i <= under.len(),
    ensures
        i <= first_from(of, under, i) <= under.len(),
        forall|k: int| i <= k < first_from(of, under, i) ==> !#[trigger] repeated_at(of, under, k),
        first_from(of, under, i) < under.len() ==> repeated_at(of, under, first_from(of, under, i)),
    decreases under.len() - i,
{
    if i < under.len() && !repeated_at(of, under, i) {
        lemma_first_from(of, under, i + 1);
    }
}

/// It is the one that has those two.
pub(super) proof fn lemma_is_first(of: Typing, under: Seq<Step>, k: int)
    requires
        0 <= k <= under.len(),
        forall|j: int| 0 <= j < k ==> !#[trigger] repeated_at(of, under, j),
        k < under.len() ==> repeated_at(of, under, k),
    ensures
        first_from(of, under, 0) == k,
{
    lemma_first_from(of, under, 0);
}

/// The names of some steps.
pub(super) open spec fn names_of_steps(under: Seq<Step>) -> Seq<Text> {
    under.map_values(
        |step: Step|
            match step {
                Step::Name(name) => name,
                _ => Seq::empty(),
            },
    )
}

/// The names of some typed steps.
pub(super) open spec fn names_typed(steps: Seq<Typed>) -> Seq<Text> {
    steps.map_values(
        |step: Typed|
            match step {
                Typed::Field { name, .. } => name@,
                _ => Seq::empty(),
            },
    )
}

/// Whether typed steps are these names, each repeated where the schema says so.
pub(super) open spec fn tracks(steps: Seq<Typed>, of: Typing, under: Seq<Step>) -> bool {
    &&& steps.len() == under.len()
    &&& names_only(under)
    &&& forall|k: int|
        0 <= k < steps.len() ==> (#[trigger] steps[k] matches Typed::Field { name, repeated }
            && under[k] == Step::Name(name@) && repeated == repeated_at(of, under, k))
}

/// Whether an element has at some steps what the schema says, however it is read: the same
/// under a name with dots as key by key; one value at the end, and none that is a list or
/// not there where a list has an element.
pub(super) open spec fn fair(of: Typing, x: Value, under: Seq<Step>) -> bool
    decreases under.len(),
{
    let k = first_from(of, under, 0);
    if k < 0 || k >= under.len() {
        let v = looked(x, dotted_all(Seq::empty(), under));
        &&& under_keys(x, names_of_steps(under)) == v
        &&& single(v)
        &&& under.len() == 0 ==> !(x is Missing)
    } else {
        let list = under.take(k + 1);
        let items = elements(looked(x, dotted_all(Seq::empty(), list)));
        &&& listed(or_none(under_keys(x, names_of_steps(list)))) == items
        &&& forall|i: int|
            0 <= i < items.len() ==> fair(
                typed_after(of, list),
                #[trigger] items[i],
                under.skip(k + 1),
            )
    }
}

/// Whether one of some values is so.
pub(super) open spec fn some_hit(xs: Seq<Value>, hold: spec_fn(Value) -> bool) -> bool {
    exists|i: int| 0 <= i < xs.len() && hold(#[trigger] xs[i])
}

/// Whether a value, or its zero value where it is not there, is a text.
pub(super) open spec fn is_the_text(q: Asked, of: Typing, text: Text, nocase: bool) -> spec_fn(
    Value,
) -> bool {
    |v: Value| equal(or_zero(q, of, v), Value::Str(text), letter_case(q, nocase))
}

/// Whether one of the values that steps lead to is a text.
pub(super) open spec fn hit(
    q: Asked,
    of: Typing,
    x: Value,
    under: Seq<Step>,
    text: Text,
    nocase: bool,
) -> bool {
    some_hit(
        reached(of, x, Seq::empty(), under),
        is_the_text(q, typed_after(of, under), text, nocase),
    )
}

/// The same at each element of a list.
pub(super) open spec fn hit_at(
    q: Asked,
    of: Typing,
    under: Seq<Step>,
    text: Text,
    nocase: bool,
) -> spec_fn(Value) -> bool {
    |x: Value| hit(q, of, x, under, text, nocase)
}

/// Whether a test tells of each element of a name whether what is sought is under it.
pub(super) open spec fn tells_under(
    search: bool,
    r: Predicate,
    name: Text,
    steps: Seq<Typed>,
    sought: Sought,
) -> bool {
    forall|q: Asked, w: World, s: Scope, of: Typing, under: Seq<Step>, x: Value|
        #![trigger true_when(w, r, s, hit(q, of, x, under, sought.text@, sought.nocase))]
        q.env == w.env && q.search == search && !q.grouped && tracks(steps, of, under) && zero_is(
            *sought.zero,
            typed_after(of, under),
        ) && typed_after(of, under) is Text && s.elements.contains_pair(name, x) && fair(
            of,
            x,
            under,
        ) ==> true_when(w, r, s, hit(q, of, x, under, sought.text@, sought.nocase))
}

/// The type behind some steps is that behind the rest of them, from where the first lead.
pub(super) proof fn lemma_type_on(of: Typing, under: Seq<Step>, n: int)
    requires
        0 <= n <= under.len(),
    ensures
        typed_after(of, under) == typed_after(typed_after(of, under.take(n)), under.skip(n)),
    decreases n,
{
    if n == 0 {
        assert(under.skip(0) =~= under);
        assert(under.take(0) =~= Seq::<Step>::empty());
    } else {
        let next = stepped(of, under[0]).0;
        let rest = under.skip(1);
        lemma_type_on(next, rest, n - 1);
        assert(under.take(n).skip(1) =~= rest.take(n - 1));
        assert(rest.skip(n - 1) =~= under.skip(n));
        assert(under.take(n)[0] == under[0]);
    }
}

/// Which of the rest are repeated.
pub(super) proof fn lemma_repeated_on(of: Typing, under: Seq<Step>, n: int, k: int)
    requires
        0 <= n <= under.len(),
        0 <= k < under.len() - n,
    ensures
        repeated_at(typed_after(of, under.take(n)), under.skip(n), k) == repeated_at(
            of,
            under,
            n + k,
        ),
{
    lemma_type_on(of, under.take(n + k), n);
    assert(under.take(n + k).take(n) =~= under.take(n));
    assert(under.take(n + k).skip(n) =~= under.skip(n).take(k));
    assert(under.skip(n)[k] == under[n + k]);
}

/// The rest of typed steps are the rest of the names.
pub(super) proof fn lemma_tracks_on(steps: Seq<Typed>, of: Typing, under: Seq<Step>, n: int)
    requires
        tracks(steps, of, under),
        0 <= n <= under.len(),
    ensures
        tracks(
            steps.subrange(n, steps.len() as int),
            typed_after(of, under.take(n)),
            under.skip(n),
        ),
        names_typed(steps.subrange(0, n)) == names_of_steps(under.take(n)),
        all_fields(steps),
        all_fields(steps.subrange(0, n)),
{
    let rest = steps.subrange(n, steps.len() as int);
    assert forall|k: int| 0 <= k < rest.len() implies (#[trigger] rest[k] matches Typed::Field {
        name,
        repeated,
    } && under.skip(n)[k] == Step::Name(name@) && repeated == repeated_at(
        typed_after(of, under.take(n)),
        under.skip(n),
        k,
    )) by {
        assert(rest[k] == steps[n + k]);
        lemma_repeated_on(of, under, n, k);
    }
    assert forall|k: int| 0 <= k < under.skip(n).len() implies (#[trigger] under.skip(
        n,
    )[k]) is Name by {
        assert(under[n + k] is Name);
    }
    assert forall|k: int| 0 <= k < n implies #[trigger] names_typed(steps.subrange(0, n))[k]
        == names_of_steps(under.take(n))[k] by {
        assert(steps[k] is Field);
    }
    assert(names_typed(steps.subrange(0, n)) =~= names_of_steps(under.take(n)));
    assert forall|k: int| 0 <= k < n implies (#[trigger] steps.subrange(0, n)[k]) is Field by {
        assert(steps[k] is Field);
    }
}

/// Lists of one value each, one behind the other, are those values.
proof fn lemma_flat_alone(items: Seq<Value>)
    ensures
        items.map_values(|x: Value| seq![x]).flatten() == items,
    decreases items.len(),
{
    let lists = items.map_values(|x: Value| seq![x]);
    if items.len() == 0 {
        assert(lists =~= Seq::<Seq<Value>>::empty());
        assert(lists.flatten() =~= items);
    } else {
        let rest = items.skip(1);
        lemma_flat_alone(rest);
        assert(lists.drop_first() =~= rest.map_values(|x: Value| seq![x]));
        assert(lists.first() =~= seq![items[0]]);
        assert(lists.flatten() == lists.first() + lists.drop_first().flatten());
        assert(lists.flatten() =~= items);
    }
}

/// One of all values of some lists is so where one of one list is.
pub(super) proof fn lemma_flat_hit(lists: Seq<Seq<Value>>, hold: spec_fn(Value) -> bool)
    ensures
        some_hit(lists.flatten(), hold) == exists|i: int|
            0 <= i < lists.len() && some_hit(#[trigger] lists[i], hold),
    decreases lists.len(),
{
    if lists.len() == 0 {
        assert(lists.flatten() =~= Seq::<Value>::empty());
    } else {
        let (first, rest) = (lists.first(), lists.drop_first());
        lemma_flat_hit(rest, hold);
        let all = lists.flatten();
        assert(all == first + rest.flatten());
        if some_hit(all, hold) {
            let i = choose|i: int| 0 <= i < all.len() && hold(#[trigger] all[i]);
            if i < first.len() {
                assert(hold(first[i]));
                assert(some_hit(lists[0], hold));
            } else {
                assert(hold(rest.flatten()[i - first.len()]));
                let j = choose|j: int| 0 <= j < rest.len() && some_hit(#[trigger] rest[j], hold);
                assert(some_hit(lists[j + 1], hold));
            }
        }
        if exists|i: int| 0 <= i < lists.len() && some_hit(#[trigger] lists[i], hold) {
            let i = choose|i: int| 0 <= i < lists.len() && some_hit(#[trigger] lists[i], hold);
            if i == 0 {
                let j = choose|j: int| 0 <= j < first.len() && hold(#[trigger] first[j]);
                assert(hold(all[j]));
            } else {
                assert(some_hit(rest[i - 1], hold));
                let j = choose|j: int|
                    0 <= j < rest.flatten().len() && hold(#[trigger] rest.flatten()[j]);
                assert(hold(all[first.len() + j]));
            }
        }
    }
}

/// What steps lead to from each of some values.
pub(super) open spec fn from_each(of: Typing, items: Seq<Value>, under: Seq<Step>) -> Seq<
    Seq<Value>,
> {
    Seq::new(items.len(), |i: int| reached(of, items[i], Seq::empty(), under))
}

/// What names lead to through their first repeated field is what the rest lead to from each
/// of its elements.
pub(super) proof fn lemma_reached_through(
    of: Typing,
    value: Value,
    before: Text,
    under: Seq<Step>,
    k: int,
)
    requires
        names_only(under),
        0 <= k < under.len(),
        forall|j: int| 0 <= j < k ==> !#[trigger] repeated_at(of, under, j),
        repeated_at(of, under, k),
    ensures
        reached(of, value, before, under) == from_each(
            typed_after(of, under.take(k + 1)),
            elements(looked(value, dotted_all(before, under.take(k + 1)))),
            under.skip(k + 1),
        ).flatten(),
    decreases k,
{
    let (next, repeated) = stepped(of, under[0]);
    let rest = under.skip(1);
    let name = under[0]->Name_0;
    assert(under[0] is Name);
    let full = super::meaning::fields::dotted(before, name);
    assert(full =~= then(before, under[0]));
    assert(under.take(0) =~= Seq::<Step>::empty());
    assert(repeated_at(of, under, 0) == repeated);
    let list = under.take(k + 1);
    assert(list[0] == under[0]);
    assert(list.skip(1) =~= rest.take(k));
    assert(typed_after(of, list) == typed_after(next, rest.take(k)));
    assert(dotted_all(before, list) == dotted_all(full, rest.take(k)));
    if k == 0 {
        assert(rest.take(0) =~= Seq::<Step>::empty());
        let items = elements(looked(value, full));
        assert(under.skip(1) == rest);
        let under_each = from_each(next, items, rest);
        if rest.len() == 0 {
            lemma_flat_alone(items);
            reveal_with_fuel(reached, 2);
            assert(under_each =~= items.map_values(|x: Value| seq![x]));
            assert(reached(of, value, before, under) == items);
            assert(under_each.flatten() == items);
        } else {
            assert(rest[0] == under[1] && under[1] is Name);
            assert(under_each =~= Seq::new(
                items.len(),
                |i: int| reached(next, items[i], Seq::empty(), rest),
            ));
            assert forall|lists: Seq<Seq<Value>>|
                lists.len() == items.len() && (forall|i: int|
                    0 <= i < items.len() ==> #[trigger] lists[i] == reached(
                        next,
                        items[i],
                        Seq::empty(),
                        rest,
                    )) implies #[trigger] lists.flatten() == under_each.flatten() by {
                assert(lists =~= under_each);
            }
            assert(reached(of, value, before, under) == under_each.flatten());
        }
        assert(typed_after(of, list) == next);
        assert(dotted_all(before, list) == full);
        assert(from_each(typed_after(of, list), items, under.skip(1)) == under_each);
    } else {
        assert(!repeated_at(of, under, 0));
        assert forall|j: int| 0 <= j < rest.len() implies (#[trigger] rest[j]) is Name by {
            assert(under[j + 1] is Name);
        }
        assert forall|j: int| 0 <= j < k - 1 implies !#[trigger] repeated_at(next, rest, j) by {
            lemma_repeated_behind(of, under, j);
        }
        lemma_repeated_behind(of, under, k - 1);
        lemma_reached_through(next, value, full, rest, k - 1);
        assert(rest.skip(k) =~= under.skip(k + 1));
        assert(rest.take(k - 1 + 1) == rest.take(k));
        assert(reached(of, value, before, under) == reached(next, value, full, rest));
    }
}

/// So one of what names lead to is so where one is from one element.
pub(super) proof fn lemma_hit_through(
    q: Asked,
    of: Typing,
    value: Value,
    under: Seq<Step>,
    k: int,
    text: Text,
    nocase: bool,
)
    requires
        names_only(under),
        0 <= k < under.len(),
        first_from(of, under, 0) == k,
    ensures
        hit(q, of, value, under, text, nocase) == some_hit(
            elements(looked(value, dotted_all(Seq::empty(), under.take(k + 1)))),
            hit_at(q, typed_after(of, under.take(k + 1)), under.skip(k + 1), text, nocase),
        ),
{
    lemma_first_from(of, under, 0);
    lemma_reached_through(of, value, Seq::empty(), under, k);
    lemma_type_on(of, under, k + 1);
    let next = typed_after(of, under.take(k + 1));
    let rest = under.skip(k + 1);
    let items = elements(looked(value, dotted_all(Seq::empty(), under.take(k + 1))));
    let lists = from_each(next, items, rest);
    let hold = is_the_text(q, typed_after(of, under), text, nocase);
    let at = hit_at(q, next, rest, text, nocase);
    lemma_flat_hit(lists, hold);
    if some_hit(lists.flatten(), hold) {
        let i = choose|i: int| 0 <= i < lists.len() && some_hit(#[trigger] lists[i], hold);
        assert(at(items[i]));
    }
    if some_hit(items, at) {
        let i = choose|i: int| 0 <= i < items.len() && at(#[trigger] items[i]);
        assert(some_hit(lists[i], hold));
    }
}

/// Names with no repeated field lead to one value.
pub(super) proof fn lemma_hit_one(
    q: Asked,
    of: Typing,
    value: Value,
    under: Seq<Step>,
    text: Text,
    nocase: bool,
)
    requires
        names_only(under),
        first_from(of, under, 0) >= under.len(),
    ensures
        hit(q, of, value, under, text, nocase) == equal(
            or_zero(q, typed_after(of, under), looked(value, dotted_all(Seq::empty(), under))),
            Value::Str(text),
            letter_case(q, nocase),
        ),
        reached(of, value, Seq::empty(), under) == seq![
            looked(value, dotted_all(Seq::empty(), under)),
        ],
{
    lemma_first_from(of, under, 0);
    assert(nothing_unnested(of, under, false));
    lemma_reached_one(of, value, Seq::empty(), under);
    let xs = reached(of, value, Seq::empty(), under);
    let hold = is_the_text(q, typed_after(of, under), text, nocase);
    assert(hold(xs[0]) == some_hit(xs, hold));
}

/// Each value that is reached in an element that is [`fair`] is one value.
pub(super) proof fn lemma_fair_single(of: Typing, x: Value, under: Seq<Step>)
    requires
        names_only(under),
        fair(of, x, under),
    ensures
        forall|j: int|
            0 <= j < reached(of, x, Seq::empty(), under).len() ==> single(
                #[trigger] reached(of, x, Seq::empty(), under)[j],
            ),
    decreases under.len(),
{
    let k = first_from(of, under, 0);
    lemma_first_from(of, under, 0);
    if k >= under.len() {
        assert(nothing_unnested(of, under, false));
        lemma_reached_one(of, x, Seq::empty(), under);
    } else {
        lemma_singles_through(of, x, under, k);
    }
}

/// The same behind the first repeated field.
pub(super) proof fn lemma_singles_through(of: Typing, value: Value, under: Seq<Step>, k: int)
    requires
        names_only(under),
        0 <= k < under.len(),
        first_from(of, under, 0) == k,
        forall|i: int|
            0 <= i < elements(looked(value, dotted_all(Seq::empty(), under.take(k + 1)))).len()
                ==> fair(
                typed_after(of, under.take(k + 1)),
                #[trigger] elements(looked(value, dotted_all(Seq::empty(), under.take(k + 1))))[i],
                under.skip(k + 1),
            ),
    ensures
        forall|j: int|
            0 <= j < reached(of, value, Seq::empty(), under).len() ==> single(
                #[trigger] reached(of, value, Seq::empty(), under)[j],
            ),
    decreases under.len(), 0nat,
{
    lemma_first_from(of, under, 0);
    lemma_reached_through(of, value, Seq::empty(), under, k);
    let next = typed_after(of, under.take(k + 1));
    let rest = under.skip(k + 1);
    let items = elements(looked(value, dotted_all(Seq::empty(), under.take(k + 1))));
    let lists = from_each(next, items, rest);
    let all = lists.flatten();
    let many = |v: Value| !single(v);
    assert forall|j: int| 0 <= j < rest.len() implies (#[trigger] rest[j]) is Name by {
        assert(under[k + 1 + j] is Name);
    }
    lemma_flat_hit(lists, many);
    assert forall|j: int| 0 <= j < all.len() implies single(#[trigger] all[j]) by {
        if !single(all[j]) {
            assert(many(all[j]));
            let i = choose|i: int| 0 <= i < lists.len() && some_hit(#[trigger] lists[i], many);
            assert(fair(next, items[i], rest));
            lemma_fair_single(next, items[i], rest);
            let n = choose|n: int| 0 <= n < lists[i].len() && many(#[trigger] lists[i][n]);
            assert(single(lists[i][n]));
        }
    }
}

/// `some` holds where its test does at one of the values that its list is worth.
pub(super) proof fn lemma_some_worth(
    w: World,
    r: Predicate,
    list: Term,
    name: Text,
    test: Predicate,
    s: Scope,
    v: Value,
    items: Seq<Value>,
    hold: spec_fn(Value) -> bool,
)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Some(x, element, q) && says_term(
                list.formal(),
                x,
            ) && element == name && says(test.formal(), *q)),
        worth(w, list, s, v),
        !(v is Missing),
        listed(v) == items,
        forall|i: int, here: Scope|
            0 <= i < items.len() && alike(here, s) ==> true_when(
                w,
                test,
                #[trigger] here.element(i as nat, name, items[i]),
                hold(items[i]),
            ),
    ensures
        true_when(w, r, s, some_hit(items, hold)),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        s,
        some_hit(items, hold),
    ) by {
        let (x, t) = (p->Some_0, *p->Some_2);
        assert(gives(w, x, s, v));
        assert forall|i: int, here: Scope| 0 <= i < listed(v).len() && alike(here, s) implies tells(
            w,
            t,
            #[trigger] here.element(i as nat, name, listed(v)[i]),
            hold(listed(v)[i]),
        ) by {
            assert(true_when(w, test, here.element(i as nat, name, items[i]), hold(items[i])));
        }
        lemma_some_tells(w, x, name, t, s, v, hold);
    }
}

} // verus!

/// The name of an element so many lists down.
// unproved(library): it claims nothing, and any name serves
#[verus_verify(external_body)]
fn element_named(n: usize) -> String {
    format!("$m{n}")
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// Whether a value is a text that the query writes. Nothing equals what is missing.
    #[verus_spec(r =>
        ensures
            self.profile.says().language == "yaral"@ ==> forall|q: Asked, w: World, s: Scope, v: Value|
                #![trigger worth(w, of, s, v), equal(v, Value::Str(text@), letter_case(q, nocase))]
                q.env == w.env && q.search == self.search && !q.grouped && worth(w, of, s, v) && single(v)
                    ==> true_when(w, r, s, equal(v, Value::Str(text@), letter_case(q, nocase))),
    )]
    pub(super) fn is_text(&self, of: Term, text: &str, nocase: bool, at: ByteSpan) -> Predicate {
        let case = self.case_of(nocase, Some(text));
        let bare = Term::text(text);
        proof_decl! { let ghost (left, letters, words) = (of, case, bare); }
        let literal = bare.at(at, &[]);
        proof_decl! { let ghost right = literal; }
        let made = test_of(of, Compare::Eq, literal, case, false, false);
        proof_decl! { let ghost test = made; }
        let r = made.at(at, &[]);
        proof! {
            if self.profile.says().language == "yaral"@ {
                assert forall|q: Asked, w: World, s: Scope, v: Value|
                    #![trigger worth(w, left, s, v), equal(v, Value::Str(text@), letter_case(q, nocase))]
                    q.env == w.env && q.search == self.search && !q.grouped && worth(w, left, s, v) && single(v)
                        implies true_when(w, r, s, equal(v, Value::Str(text@), letter_case(q, nocase))) by {
                    let u = Value::Str(text@);
                    let so = equal(v, u, letter_case(q, nocase));
                    lemma_text_worth(w, words, s, text@);
                    lemma_placed_worth(w, right, words, s, u);
                    let made = choose|made: Seq<formal::Json>| #[trigger]
                        made_as(made, left, right, Sign::Eq, letters, false) && made.len() == 3 && made[2] == test.formal();
                    assert forall|p: means::Predicate| #[trigger] says(test.formal(), p) implies tells(w, p, s, so) by {
                        lemma_compared_tells(w, made, left, right, Sign::Eq, letters, false, p, s, v, u);
                        let (c, d) = (case_taken(letters, w.env), case_in(w.env, self.search, nocase));
                        assert(goes_by(letters, Some(text@), self.search, nocase));
                        assert(d == letter_case(q, nocase));
                        assert(c == d || folded_alike(text@, c, d));
                        lemma_one_is_settled(v);
                        if one(v) is Str {
                            assert((fold(c, one(v)->Str_0) == fold(c, text@)) == (fold(d, one(v)->Str_0) == fold(d, text@)));
                        }
                        assert(equal(v, u, c) == so);
                    }
                    assert(true_when(w, test, s, so));
                    lemma_placed_true(w, r, test, s, so);
                }
            }
        }
        r
    }

    /// Whether what is sought is under an element, `n` lists down.
    #[verus_spec(r =>
        ensures
            !sought.timed && self.profile.says().language == "yaral"@ ==> tells_under(self.search, r, name@, steps@, *sought),
        decreases steps@.len(),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "one test, with its proof")
    )]
    pub(super) fn found_under(
        &self,
        name: &str,
        n: usize,
        steps: &[Typed],
        sought: &Sought,
    ) -> Predicate {
        let at = sought.at;
        let k = fields::first_list(steps);
        let made = Term::element(name);
        proof_decl! { let ghost element = made; }
        proof! {
            assert forall|w: World, s: Scope, x: Value| s.elements.contains_pair(name@, x)
                implies #[trigger] worth(w, element, s, x) by {
                lemma_plain_gives(w, means::Term::Element(name@), s, x);
            }
        }
        if k >= steps.len() {
            let here = made.at(at, &[]);
            let read = fields::steps_into(here, steps, sought.timed, at);
            proof_decl! { let ghost bare = read; }
            let leaf = if steps.is_empty() {
                read
            } else {
                match sought.zero.term(self.profile) {
                    Some(zero) => {
                        let whole = or_else(read, zero);
                        proof_decl! { let ghost whole_bare = whole; }
                        let r = whole.at(at, &[]);
                        proof! {
                            if !sought.timed && self.profile.says().language == "yaral"@ && sought.zero is Text {
                                assert forall|w: World, s: Scope, v: Value| #[trigger] worth(w, bare, s, v) implies
                                    worth(w, r, s, if v is Missing { Value::Str(Seq::empty()) } else { v }) by {
                                    assert(worth(w, zero, s, zero_value(w, *sought.zero)));
                                    lemma_placed_worth(w, r, whole_bare, s, if v is Missing { Value::Str(Seq::empty()) } else { v });
                                }
                            }
                        }
                        r
                    }
                    None => read,
                }
            };
            proof_decl! { let ghost value = leaf; }
            let r = self.is_text(leaf, sought.text, sought.nocase, at);
            proof! {
                if !sought.timed && self.profile.says().language == "yaral"@ {
                    assert forall|q: Asked, w: World, s: Scope, of: Typing, under: Seq<Step>, x: Value|
                        #![trigger true_when(w, r, s, hit(q, of, x, under, sought.text@, sought.nocase))]
                        q.env == w.env && q.search == self.search && !q.grouped && tracks(steps@, of, under) && zero_is(
                            *sought.zero,
                            typed_after(of, under),
                        ) && typed_after(of, under) is Text && s.elements.contains_pair(name@, x) && fair(of, x, under)
                            implies true_when(w, r, s, hit(q, of, x, under, sought.text@, sought.nocase)) by {
                        assert forall|j: int| 0 <= j < under.len() implies !#[trigger] repeated_at(of, under, j) by {
                            assert(!fields::is_a_list(steps@[j]));
                        }
                        lemma_is_first(of, under, under.len() as int);
                        lemma_hit_one(q, of, x, under, sought.text@, sought.nocase);
                        lemma_tracks_on(steps@, of, under, under.len() as int);
                        assert(under.take(under.len() as int) =~= under);
                        assert(steps@.subrange(0, under.len() as int) =~= steps@);
                        let v = looked(x, dotted_all(Seq::empty(), under));
                        assert(worth(w, element, s, x));
                        lemma_placed_worth(w, here, element, s, x);
                        assert(worth(w, bare, s, v));
                        assert(worth(w, value, s, or_zero(q, Typing::Text, v)));
                    }
                }
            }
            return r;
        }
        let part = slice_subrange(steps, 0, k + 1);
        let read = fields::steps_into(made, part, false, at);
        proof_decl! { let ghost dug = read; }
        let list = or_empty(read, at);
        proof_decl! { let ghost outer = list; }
        let deeper = n.saturating_add(1);
        let inner = element_named(deeper);
        let behind = slice_subrange(steps, k + 1, steps.len());
        let body = self.found_under(inner.as_str(), deeper, behind, sought);
        proof_decl! { let ghost test = body; }
        let made = Predicate::some(list, inner.as_str(), body);
        proof_decl! { let ghost bare = made; }
        let r = made.at(at, &[]);
        proof! {
            if !sought.timed && self.profile.says().language == "yaral"@ {
                assert forall|q: Asked, w: World, s: Scope, of: Typing, under: Seq<Step>, x: Value|
                    #![trigger true_when(w, r, s, hit(q, of, x, under, sought.text@, sought.nocase))]
                    q.env == w.env && q.search == self.search && !q.grouped && tracks(steps@, of, under) && zero_is(
                        *sought.zero,
                        typed_after(of, under),
                    ) && typed_after(of, under) is Text && s.elements.contains_pair(name@, x) && fair(of, x, under)
                        implies true_when(w, r, s, hit(q, of, x, under, sought.text@, sought.nocase)) by {
                    let k = k as int;
                    assert forall|j: int| 0 <= j < k implies !#[trigger] repeated_at(of, under, j) by {
                        assert(!fields::is_a_list(steps@[j]));
                    }
                    assert(fields::is_a_list(steps@[k]));
                    lemma_is_first(of, under, k);
                    lemma_tracks_on(steps@, of, under, k + 1);
                    lemma_type_on(of, under, k + 1);
                    lemma_hit_through(q, of, x, under, k, sought.text@, sought.nocase);
                    let next = typed_after(of, under.take(k + 1));
                    let rest = under.skip(k + 1);
                    let v = or_none(under_keys(x, names_of_steps(under.take(k + 1))));
                    let items = elements(looked(x, dotted_all(Seq::empty(), under.take(k + 1))));
                    let hold = hit_at(q, next, rest, sought.text@, sought.nocase);
                    assert(worth(w, element, s, x));
                    assert(worth(w, dug, s, under_keys(x, names_of_steps(under.take(k + 1)))));
                    assert(worth(w, outer, s, v));
                    assert(listed(v) == items);
                    assert forall|i: int, here: Scope| 0 <= i < items.len() && alike(here, s) implies true_when(
                        w, test, #[trigger] here.element(i as nat, inner@, items[i]), hold(items[i])) by {
                        let there = here.element(i as nat, inner@, items[i]);
                        assert(there.elements.contains_pair(inner@, items[i]));
                        assert(fair(next, items[i], rest));
                        assert(true_when(w, test, there, hit(q, next, items[i], rest, sought.text@, sought.nocase)));
                    }
                    lemma_some_worth(w, bare, outer, inner@, test, s, v, items, hold);
                    lemma_placed_true(w, r, bare, s, some_hit(items, hold));
                }
            }
        }
        r
    }
}
