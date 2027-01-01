//! The copies of an event, as the written meaning makes them path by path, are those
//! that opening one repeated field after the other gives, whatever the order.
//!
//! What is proved, for paths of names alone: what a path has in a copy is what is below
//! the element that the copy has of the path's last repeated field (`lemma_found`); the
//! copies that a path makes of one are those that its repeated fields give, opened from
//! the outermost in (`lemma_along`); those of several paths are the ways to choose one
//! element of each repeated field that is read, where there is one (`complete`), each
//! once (`lemma_opened`), so they are the same copies in any order that opens a field
//! before those below it (`lemma_same_copies`).
//!
//! Ghost only.

use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

use super::meaning::asked::{Step, Typing};
use super::meaning::fields::{
    dotted, elements, in_copy, item, looked, stepped, takes_list, typed_after,
};
use super::meaning::stages::copies::{Copy, along};
use super::own::{names_only, repeated_at};
use super::spelled::unique::{spelled, then};

verus! {

/// What each of some gives, one behind the other.
pub(super) open spec fn each_of<A, B>(xs: Seq<A>, f: spec_fn(A) -> Seq<B>) -> Seq<B> {
    xs.map_values(f).flatten()
}

/// One more gives what it does behind the others.
pub(super) proof fn lemma_each_push<A, B>(xs: Seq<A>, x: A, f: spec_fn(A) -> Seq<B>)
    ensures
        each_of(xs.push(x), f) == each_of(xs, f) + f(x),
{
    assert(xs.push(x).map_values(f) =~= xs.map_values(f).push(f(x)));
    xs.map_values(f).lemma_flatten_push(f(x));
}

/// None gives none, and one what it gives.
pub(super) proof fn lemma_each_few<A, B>(x: A, f: spec_fn(A) -> Seq<B>)
    ensures
        each_of(Seq::empty(), f) == Seq::<B>::empty(),
        each_of(seq![x], f) == f(x),
{
    assert(Seq::<A>::empty().map_values(f) =~= Seq::<Seq<B>>::empty());
    assert(Seq::<Seq<B>>::empty().flatten() =~= Seq::<B>::empty());
    lemma_each_push(Seq::<A>::empty(), x, f);
    assert(Seq::<A>::empty().push(x) =~= seq![x]);
    assert(Seq::<B>::empty() + f(x) =~= f(x));
}

/// Two that give the same of each give the same.
pub(super) proof fn lemma_each_same<A, B>(
    xs: Seq<A>,
    f: spec_fn(A) -> Seq<B>,
    g: spec_fn(A) -> Seq<B>,
)
    requires
        forall|i: int| 0 <= i < xs.len() ==> #[trigger] f(xs[i]) == g(xs[i]),
    ensures
        each_of(xs, f) == each_of(xs, g),
{
    assert(xs.map_values(f) =~= xs.map_values(g));
}

/// What two rows of them give is what each does.
pub(super) proof fn lemma_each_add<A, B>(xs: Seq<A>, ys: Seq<A>, f: spec_fn(A) -> Seq<B>)
    ensures
        each_of(xs + ys, f) == each_of(xs, f) + each_of(ys, f),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(xs + ys =~= xs);
        assert(ys =~= Seq::<A>::empty());
        assert(ys.map_values(f) =~= Seq::<Seq<B>>::empty());
        assert(Seq::<Seq<B>>::empty().flatten() =~= Seq::<B>::empty());
        assert(each_of(xs, f) + Seq::<B>::empty() =~= each_of(xs, f));
    } else {
        let less = ys.drop_last();
        assert((xs + less).push(ys.last()) =~= xs + ys);
        assert(less.push(ys.last()) =~= ys);
        lemma_each_add(xs, less, f);
        lemma_each_push(xs + less, ys.last(), f);
        lemma_each_push(less, ys.last(), f);
        assert((each_of(xs, f) + each_of(less, f)) + f(ys.last()) =~= each_of(xs, f) + (each_of(
            less,
            f,
        ) + f(ys.last())));
    }
}

/// What gives something of what each gives does so of each.
pub(super) proof fn lemma_each_each<A, B, C>(
    xs: Seq<A>,
    f: spec_fn(A) -> Seq<B>,
    g: spec_fn(B) -> Seq<C>,
    both: spec_fn(A) -> Seq<C>,
)
    requires
        forall|i: int| 0 <= i < xs.len() ==> #[trigger] both(xs[i]) == each_of(f(xs[i]), g),
    ensures
        each_of(each_of(xs, f), g) == each_of(xs, both),
    decreases xs.len(),
{
    if xs.len() == 0 {
        assert(xs.map_values(f) =~= Seq::<Seq<B>>::empty());
        assert(Seq::<Seq<B>>::empty().flatten() =~= Seq::<B>::empty());
        assert(Seq::<B>::empty().map_values(g) =~= Seq::<Seq<C>>::empty());
        assert(xs.map_values(both) =~= Seq::<Seq<C>>::empty());
    } else {
        let less = xs.drop_last();
        assert(less.push(xs.last()) =~= xs);
        assert forall|i: int| 0 <= i < less.len() implies #[trigger] both(less[i]) == each_of(
            f(less[i]),
            g,
        ) by {
            assert(less[i] == xs[i]);
        }
        lemma_each_each(less, f, g, both);
        lemma_each_push(less, xs.last(), f);
        lemma_each_push(less, xs.last(), both);
        lemma_each_add(each_of(less, f), f(xs.last()), g);
        assert(both(xs[xs.len() - 1]) == each_of(f(xs[xs.len() - 1]), g));
    }
}

/// Where each gives itself they are what they were.
pub(super) proof fn lemma_each_itself<A>(xs: Seq<A>, f: spec_fn(A) -> Seq<A>)
    requires
        forall|i: int| 0 <= i < xs.len() ==> #[trigger] f(xs[i]) == seq![xs[i]],
    ensures
        each_of(xs, f) == xs,
    decreases xs.len(),
{
    if xs.len() == 0 {
        assert(xs =~= Seq::<A>::empty());
        assert(xs.map_values(f) =~= Seq::<Seq<A>>::empty());
        assert(Seq::<Seq<A>>::empty().flatten() =~= Seq::<A>::empty());
    } else {
        let less = xs.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies #[trigger] f(less[i]) == seq![
            less[i],
        ] by {
            assert(less[i] == xs[i]);
        }
        lemma_each_itself(less, f);
        lemma_each_push(less, xs.last(), f);
        assert(less.push(xs.last()) =~= xs);
        assert(f(xs[xs.len() - 1]) == seq![xs.last()]);
        assert(less + seq![xs.last()] =~= xs);
    }
}

/// Whether one of some gives a value.
spec fn given<A, B>(xs: Seq<A>, f: spec_fn(A) -> Seq<B>, y: B, i: int) -> bool {
    0 <= i < xs.len() && f(xs[i]).contains(y)
}

/// What they give is what one of them gives.
proof fn lemma_each_has<A, B>(xs: Seq<A>, f: spec_fn(A) -> Seq<B>, y: B)
    ensures
        each_of(xs, f).contains(y) <==> exists|i: int| given(xs, f, y, i),
    decreases xs.len(),
{
    if xs.len() == 0 {
        assert(xs.map_values(f) =~= Seq::<Seq<B>>::empty());
        assert(Seq::<Seq<B>>::empty().flatten() =~= Seq::<B>::empty());
    } else {
        let less = xs.drop_last();
        let (a, b) = (each_of(less, f), f(xs.last()));
        assert(less.push(xs.last()) =~= xs);
        lemma_each_has(less, f, y);
        lemma_each_push(less, xs.last(), f);
        if a.contains(y) {
            let i = choose|i: int| given(less, f, y, i);
            assert(given(xs, f, y, i));
            let k = choose|k: int| 0 <= k < a.len() && a[k] == y;
            assert((a + b)[k] == y);
        }
        if b.contains(y) {
            assert(given(xs, f, y, xs.len() - 1));
            let k = choose|k: int| 0 <= k < b.len() && b[k] == y;
            assert((a + b)[a.len() + k] == y);
        }
        if (a + b).contains(y) {
            let k = choose|k: int| 0 <= k < (a + b).len() && (a + b)[k] == y;
            if k < a.len() {
                assert(a[k] == y);
            } else {
                assert(b[k - a.len()] == y);
            }
        }
        if exists|i: int| given(xs, f, y, i) {
            let i = choose|i: int| given(xs, f, y, i);
            if i < less.len() {
                assert(given(less, f, y, i));
            } else {
                assert(b.contains(y));
            }
        }
    }
}

/// They give each value once where each of them does and no two give one.
proof fn lemma_each_once<A, B>(xs: Seq<A>, f: spec_fn(A) -> Seq<B>)
    requires
        forall|i: int| 0 <= i < xs.len() ==> (#[trigger] f(xs[i])).no_duplicates(),
        forall|i: int, j: int, y: B|
            #![trigger given(xs, f, y, i), given(xs, f, y, j)]
            given(xs, f, y, i) && given(xs, f, y, j) ==> i == j,
    ensures
        each_of(xs, f).no_duplicates(),
    decreases xs.len(),
{
    if xs.len() == 0 {
        assert(xs.map_values(f) =~= Seq::<Seq<B>>::empty());
        assert(Seq::<Seq<B>>::empty().flatten() =~= Seq::<B>::empty());
    } else {
        let less = xs.drop_last();
        let (a, b) = (each_of(less, f), f(xs.last()));
        assert(less.push(xs.last()) =~= xs);
        lemma_each_push(less, xs.last(), f);
        assert forall|i: int| 0 <= i < less.len() implies (#[trigger] f(
            less[i],
        )).no_duplicates() by {
            assert(less[i] == xs[i]);
        }
        assert forall|i: int, j: int, y: B|
            #![trigger given(less, f, y, i), given(less, f, y, j)]
            given(less, f, y, i) && given(less, f, y, j) implies i == j by {
            assert(given(xs, f, y, i) && given(xs, f, y, j));
        }
        lemma_each_once(less, f);
        assert(f(xs[xs.len() - 1]).no_duplicates());
        assert forall|m: int, n: int| 0 <= m < a.len() && 0 <= n < b.len() implies a[m] != b[n] by {
            if a[m] == b[n] {
                let y = a[m];
                assert(a.contains(y) && b.contains(y));
                lemma_each_has(less, f, y);
                let i = choose|i: int| given(less, f, y, i);
                assert(given(xs, f, y, i) && given(xs, f, y, xs.len() - 1));
            }
        }
        let all = a + b;
        assert forall|m: int, n: int|
            0 <= m < all.len() && 0 <= n < all.len() && m != n implies all[m] != all[n] by {
            if m < a.len() && n < a.len() {
                assert(a[m] != a[n]);
            } else if m >= a.len() && n >= a.len() {
                assert(b[m - a.len()] != b[n - a.len()]);
            }
        }
    }
}

/// The names of steps that are names, by which a copy knows a repeated field.
pub(super) open spec fn key(steps: Seq<Step>) -> Seq<Text> {
    steps.map_values(|step: Step| step->Name_0)
}

/// Behind which of the first `n` steps the last repeated field among them is: 0 where
/// there is none.
pub(super) open spec fn last_open(of: Typing, steps: Seq<Step>, n: int) -> int
    decreases n,
{
    if n <= 0 {
        0
    } else if repeated_at(of, steps, n - 1) {
        n
    } else {
        last_open(of, steps, n - 1)
    }
}

/// What a path has in a copy, before a zero value.
pub(super) open spec fn found(c: Copy, of: Typing, v: Value, steps: Seq<Step>) -> Value {
    in_copy(c, of, v, Seq::empty(), Seq::empty(), steps)
}

/// The value that the steps from `p` on are read from: the record, or the element that a
/// copy has.
pub(super) open spec fn behind(c: Copy, of: Typing, v: Value, steps: Seq<Step>, p: int) -> Value {
    if p <= 0 {
        v
    } else {
        found(c, of, v, steps.take(p))
    }
}

/// What the first `n` steps, down from the last repeated field among those, read.
pub(super) open spec fn read_to(c: Copy, of: Typing, v: Value, steps: Seq<Step>, n: int) -> Value {
    let p = last_open(of, steps, n);
    looked(behind(c, of, v, steps, p), spelled(steps.subrange(p, n)))
}

/// What a copy has of a path's last field, before one of its elements is taken.
pub(super) open spec fn raw(c: Copy, of: Typing, v: Value, steps: Seq<Step>) -> Value {
    let p = last_open(of, steps, steps.len() - 1);
    looked(behind(c, of, v, steps, p), spelled(steps.subrange(p, steps.len() as int)))
}

/// The elements that a repeated field has in a copy.
pub(super) open spec fn items(c: Copy, of: Typing, v: Value, list: Seq<Step>) -> Seq<Value> {
    elements(raw(c, of, v, list))
}

/// The last repeated field is where one is, and none behind it.
pub(super) proof fn lemma_last_open(of: Typing, steps: Seq<Step>, n: int)
    requires
        0 <= n <= steps.len(),
    ensures
        0 <= last_open(of, steps, n) <= n,
        last_open(of, steps, n) > 0 ==> repeated_at(of, steps, last_open(of, steps, n) - 1),
        forall|k: int| last_open(of, steps, n) <= k < n ==> !(#[trigger] repeated_at(of, steps, k)),
    decreases n,
{
    if n > 0 && !repeated_at(of, steps, n - 1) {
        lemma_last_open(of, steps, n - 1);
    }
}

/// Which of a path's first steps are repeated is said by those.
pub(super) proof fn lemma_prefix(of: Typing, steps: Seq<Step>, m: int)
    requires
        0 <= m <= steps.len(),
    ensures
        forall|k: int|
            0 <= k < m ==> #[trigger] repeated_at(of, steps.take(m), k) == repeated_at(
                of,
                steps,
                k,
            ),
        forall|n: int|
            0 <= n <= m ==> #[trigger] last_open(of, steps.take(m), n) == last_open(of, steps, n),
        names_only(steps) ==> names_only(steps.take(m)),
{
    assert forall|k: int| 0 <= k < m implies #[trigger] repeated_at(of, steps.take(m), k)
        == repeated_at(of, steps, k) by {
        assert(steps.take(m).take(k) =~= steps.take(k));
    }
    assert forall|n: int| 0 <= n <= m implies #[trigger] last_open(of, steps.take(m), n)
        == last_open(of, steps, n) by {
        lemma_prefix_open(of, steps, m, n);
    }
}

proof fn lemma_prefix_open(of: Typing, steps: Seq<Step>, m: int, n: int)
    requires
        0 <= n <= m <= steps.len(),
    ensures
        last_open(of, steps.take(m), n) == last_open(of, steps, n),
    decreases n,
{
    if n > 0 {
        assert(steps.take(m).take(n - 1) =~= steps.take(n - 1));
        lemma_prefix_open(of, steps, m, n - 1);
    }
}

/// The type behind the first steps and one more.
proof fn lemma_typed_next(of: Typing, steps: Seq<Step>, n: int)
    requires
        0 <= n < steps.len(),
    ensures
        typed_after(of, steps.take(n + 1)) == stepped(typed_after(of, steps.take(n)), steps[n]).0,
    decreases n,
{
    let next = stepped(of, steps[0]).0;
    if n == 0 {
        assert(steps.take(0) =~= Seq::<Step>::empty());
        assert(steps.take(1).skip(1) =~= Seq::<Step>::empty());
        reveal_with_fuel(typed_after, 2);
    } else {
        lemma_typed_next(next, steps.skip(1), n - 1);
        assert(steps.take(n + 1).skip(1) =~= steps.skip(1).take(n));
        assert(steps.take(n).skip(1) =~= steps.skip(1).take(n - 1));
        assert(steps.take(n)[0] == steps[0]);
        assert(steps.take(n + 1)[0] == steps[0]);
    }
}

/// The text down from a place, with one more name.
proof fn lemma_text_next(steps: Seq<Step>, p: int, n: int)
    requires
        0 <= p <= n < steps.len(),
        steps[n] is Name,
    ensures
        dotted(spelled(steps.subrange(p, n)), steps[n]->Name_0) == spelled(
            steps.subrange(p, n + 1),
        ),
{
    let more = steps.subrange(p, n + 1);
    assert(more.drop_last() =~= steps.subrange(p, n));
    assert(more.last() == steps[n]);
    assert(dotted(spelled(more.drop_last()), steps[n]->Name_0) =~= then(
        spelled(more.drop_last()),
        more.last(),
    ));
}

/// What a path has in a copy is what is read from any of its steps on.
#[verifier::spinoff_prover]
proof fn lemma_from(c: Copy, of: Typing, v: Value, steps: Seq<Step>, n: int)
    requires
        names_only(steps),
        0 <= n <= steps.len(),
    ensures
        found(c, of, v, steps) == ({
            let p = last_open(of, steps, n);
            in_copy(
                c,
                typed_after(of, steps.take(n)),
                behind(c, of, v, steps, p),
                spelled(steps.subrange(p, n)),
                key(steps.take(n)),
                steps.skip(n),
            )
        }),
    decreases n,
{
    if n == 0 {
        assert(steps.take(0) =~= Seq::<Step>::empty());
        assert(steps.subrange(0, 0) =~= Seq::<Step>::empty());
        assert(key(steps.take(0)) =~= Seq::<Text>::empty());
        assert(steps.skip(0) =~= steps);
    } else {
        let m = n - 1;
        let p = last_open(of, steps, m);
        lemma_from(c, of, v, steps, m);
        lemma_last_open(of, steps, m);
        lemma_typed_next(of, steps, m);
        lemma_text_next(steps, p, m);
        let rest = steps.skip(m);
        assert(steps[m] is Name);
        assert(rest[0] == steps[m]);
        assert(rest.skip(1) =~= steps.skip(n));
        assert(key(steps.take(m)).push(steps[m]->Name_0) =~= key(steps.take(n)));
        if steps.skip(n).len() > 0 {
            assert(steps.skip(n)[0] == steps[n]);
            assert(steps[n] is Name);
        }
        if repeated_at(of, steps, m) {
            let to = steps.take(n);
            lemma_prefix(of, steps, n);
            lemma_from(c, of, v, to, m);
            assert(to.take(m) =~= steps.take(m));
            assert(to.subrange(p, m) =~= steps.subrange(p, m));
            if p > 0 {
                assert(to.take(p) =~= steps.take(p));
            }
            assert(to.skip(m) =~= seq![steps[m]]);
            assert(to.skip(m).skip(1) =~= Seq::<Step>::empty());
            assert(steps.subrange(n, n) =~= Seq::<Step>::empty());
            reveal_with_fuel(in_copy, 2);
        }
    }
}

/// What a path has in a copy: that below the element of its last repeated field, and of a
/// repeated field the element that the copy has of it.
pub(super) proof fn lemma_found(c: Copy, of: Typing, v: Value, steps: Seq<Step>)
    requires
        names_only(steps),
        steps.len() > 0,
    ensures
        found(c, of, v, steps) == if repeated_at(of, steps, steps.len() - 1) {
            if c.dom().contains(key(steps)) {
                item(items(c, of, v, steps), c[key(steps)] as int)
            } else {
                Value::Missing
            }
        } else {
            raw(c, of, v, steps)
        },
{
    let n = steps.len() as int;
    let m = n - 1;
    let p = last_open(of, steps, m);
    lemma_last_open(of, steps, m);
    lemma_from(c, of, v, steps, m);
    lemma_text_next(steps, p, m);
    assert(steps[m] is Name);
    assert(steps.skip(m) =~= seq![steps[m]]);
    assert(steps.skip(m).skip(1) =~= Seq::<Step>::empty());
    assert(key(steps.take(m)).push(steps[m]->Name_0) =~= key(steps));
    reveal_with_fuel(in_copy, 2);
}

/// Whether two copies have the same elements of the repeated fields among a path's first
/// `n` steps.
pub(super) open spec fn agree(a: Copy, b: Copy, of: Typing, steps: Seq<Step>, n: int) -> bool {
    forall|k: int|
        0 <= k < n && #[trigger] repeated_at(of, steps, k) ==> (a.dom().contains(
            key(steps.take(k + 1)),
        ) == b.dom().contains(key(steps.take(k + 1)))) && (a.dom().contains(key(steps.take(k + 1)))
            ==> a[key(steps.take(k + 1))] == b[key(steps.take(k + 1))])
}

/// What two copies have of a path is the same where they agree on its repeated fields.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_agree(a: Copy, b: Copy, of: Typing, v: Value, steps: Seq<Step>)
    requires
        names_only(steps),
        steps.len() > 0,
        agree(a, b, of, steps, steps.len() - 1),
    ensures
        raw(a, of, v, steps) == raw(b, of, v, steps),
        items(a, of, v, steps) == items(b, of, v, steps),
        agree(a, b, of, steps, steps.len() as int) ==> found(a, of, v, steps) == found(
            b,
            of,
            v,
            steps,
        ),
    decreases steps.len(),
{
    let n = steps.len() as int;
    let p = last_open(of, steps, n - 1);
    lemma_last_open(of, steps, n - 1);
    lemma_found(a, of, v, steps);
    lemma_found(b, of, v, steps);
    if p > 0 {
        let to = steps.take(p);
        lemma_prefix(of, steps, p);
        assert forall|k: int| 0 <= k < p && #[trigger] repeated_at(of, to, k) implies (
        a.dom().contains(key(to.take(k + 1))) == b.dom().contains(key(to.take(k + 1)))) && (
        a.dom().contains(key(to.take(k + 1))) ==> a[key(to.take(k + 1))] == b[key(
            to.take(k + 1),
        )]) by {
            assert(to.take(k + 1) =~= steps.take(k + 1));
            assert(repeated_at(of, steps, k));
        }
        lemma_agree(a, b, of, v, to);
    }
    if agree(a, b, of, steps, n) && repeated_at(of, steps, n - 1) {
        assert(steps.take(n - 1 + 1) =~= steps);
    }
}

/// The copies that opening a repeated field makes of one: one for each of its elements,
/// and the copy itself where there is none or it has one already.
pub(super) open spec fn open_one(c: Copy, of: Typing, v: Value, list: Seq<Step>) -> Seq<Copy> {
    let all = items(c, of, v, list);
    if c.dom().contains(key(list)) || all.len() == 0 {
        seq![c]
    } else {
        Seq::new(all.len(), |i: int| c.insert(key(list), i as nat))
    }
}

/// The same as what is done of each copy.
pub(super) open spec fn opener(of: Typing, v: Value, list: Seq<Step>) -> spec_fn(Copy) -> Seq<
    Copy,
> {
    |c: Copy| open_one(c, of, v, list)
}

/// The copies that opening some repeated fields, one after the other, makes.
pub(super) open spec fn opened(cs: Seq<Copy>, of: Typing, v: Value, lists: Seq<Seq<Step>>) -> Seq<
    Copy,
>
    decreases lists.len(),
{
    if lists.len() == 0 {
        cs
    } else {
        each_of(opened(cs, of, v, lists.drop_last()), opener(of, v, lists.last()))
    }
}

/// The same as what is done of each copy.
pub(super) open spec fn opens(of: Typing, v: Value, lists: Seq<Seq<Step>>) -> spec_fn(Copy) -> Seq<
    Copy,
> {
    |c: Copy| opened(seq![c], of, v, lists)
}

/// Opening some fields and then others is opening them all.
pub(super) proof fn lemma_opened_add(
    cs: Seq<Copy>,
    of: Typing,
    v: Value,
    a: Seq<Seq<Step>>,
    b: Seq<Seq<Step>>,
)
    ensures
        opened(cs, of, v, a + b) == opened(opened(cs, of, v, a), of, v, b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        lemma_opened_add(cs, of, v, a, b.drop_last());
    }
}

/// What opening makes of several copies is what it makes of each.
pub(super) proof fn lemma_opened_each(cs: Seq<Copy>, of: Typing, v: Value, lists: Seq<Seq<Step>>)
    ensures
        opened(cs, of, v, lists) == each_of(cs, opens(of, v, lists)),
    decreases lists.len(),
{
    let f = opens(of, v, lists);
    if lists.len() == 0 {
        lemma_each_itself(cs, f);
    } else {
        let less = lists.drop_last();
        lemma_opened_each(cs, of, v, less);
        let g = opener(of, v, lists.last());
        assert forall|i: int| 0 <= i < cs.len() implies #[trigger] f(cs[i]) == each_of(
            opens(of, v, less)(cs[i]),
            g,
        ) by {}
        lemma_each_each(cs, opens(of, v, less), g, f);
    }
}

/// The repeated fields of a path from its step `n` on, the outermost first.
pub(super) open spec fn lists_from(of: Typing, steps: Seq<Step>, n: int) -> Seq<Seq<Step>>
    decreases steps.len() - n,
{
    if n >= steps.len() {
        Seq::empty()
    } else if repeated_at(of, steps, n) {
        seq![steps.take(n + 1)] + lists_from(of, steps, n + 1)
    } else {
        lists_from(of, steps, n + 1)
    }
}

/// The copies that a path makes, from any of its steps on.
#[verifier::spinoff_prover]
proof fn lemma_along_from(c: Copy, of: Typing, v: Value, steps: Seq<Step>, n: int)
    requires
        names_only(steps),
        0 <= n <= steps.len(),
    ensures
        ({
            let p = last_open(of, steps, n);
            along(
                c,
                typed_after(of, steps.take(n)),
                behind(c, of, v, steps, p),
                spelled(steps.subrange(p, n)),
                key(steps.take(n)),
                steps.skip(n),
            )
        }) == opened(seq![c], of, v, lists_from(of, steps, n)),
    decreases steps.len() - n,
{
    if n < steps.len() {
        let p = last_open(of, steps, n);
        let m = n + 1;
        lemma_last_open(of, steps, n);
        lemma_typed_next(of, steps, n);
        lemma_text_next(steps, p, n);
        let rest = steps.skip(n);
        assert(steps[n] is Name);
        assert(rest[0] == steps[n]);
        assert(rest.skip(1) =~= steps.skip(m));
        let down = key(steps.take(m));
        assert(key(steps.take(n)).push(steps[n]->Name_0) =~= down);
        if steps.skip(m).len() > 0 {
            assert(steps.skip(m)[0] == steps[m]);
            assert(steps[m] is Name);
        }
        assert(!takes_list(steps.skip(m)));
        if repeated_at(of, steps, n) {
            let list = steps.take(m);
            let more = lists_from(of, steps, m);
            let all = items(c, of, v, list);
            lemma_prefix(of, steps, m);
            assert(list.len() == m);
            assert(last_open(of, list, n) == p);
            assert(list.subrange(p, m) =~= steps.subrange(p, m));
            if p > 0 {
                assert(list.take(p) =~= steps.take(p));
            }
            assert(steps.subrange(m, m) =~= Seq::<Step>::empty());
            assert(last_open(of, steps, m) == m);
            lemma_opened_add(seq![c], of, v, seq![list], more);
            assert(seq![list].drop_last() =~= Seq::<Seq<Step>>::empty());
            reveal_with_fuel(opened, 2);
            lemma_each_few(c, opener(of, v, list));
            assert(opened(seq![c], of, v, seq![list]) == open_one(c, of, v, list));
            lemma_found(c, of, v, list);
            assert(all == elements(
                looked(behind(c, of, v, steps, p), spelled(steps.subrange(p, m))),
            ));
            if c.dom().contains(down) || all.len() == 0 {
                lemma_along_from(c, of, v, steps, m);
                assert(lists_from(of, steps, n) == seq![list] + more);
                assert(opened(seq![c], of, v, lists_from(of, steps, n)) == opened(
                    seq![c],
                    of,
                    v,
                    more,
                ));
            } else {
                let next = typed_after(of, steps.take(m));
                let each = Seq::new(
                    all.len(),
                    |i: int|
                        along(
                            c.insert(down, i as nat),
                            next,
                            all[i],
                            Seq::empty(),
                            down,
                            steps.skip(m),
                        ),
                );
                let cs = open_one(c, of, v, list);
                lemma_opened_each(cs, of, v, more);
                assert forall|i: int| 0 <= i < all.len() implies #[trigger] each[i]
                    == cs.map_values(opens(of, v, more))[i] by {
                    let d = c.insert(down, i as nat);
                    lemma_along_from(d, of, v, steps, m);
                    lemma_insert_agrees(c, i as nat, of, list);
                    lemma_agree(d, c, of, v, list);
                    lemma_found(d, of, v, list);
                    assert(cs[i] == d);
                }
                assert(each =~= cs.map_values(opens(of, v, more)));
                assert(each.flatten() == opened(seq![c], of, v, lists_from(of, steps, n)));
                // The meaning's own lists of these are the same, one by one.
                assert forall|said: Seq<Seq<Copy>>|
                    said.len() == each.len() && (forall|i: int|
                        0 <= i < said.len() ==> #[trigger] said[i] == each[i]) implies (
                #[trigger] said.flatten()) == each.flatten() by {
                    assert(said =~= each);
                }
                assert(along(
                    c,
                    typed_after(of, steps.take(n)),
                    behind(c, of, v, steps, p),
                    spelled(steps.subrange(p, n)),
                    key(steps.take(n)),
                    rest,
                ) == each.flatten());
            }
        } else {
            lemma_along_from(c, of, v, steps, m);
        }
    } else {
        assert(steps.skip(n) =~= Seq::<Step>::empty());
        assert(lists_from(of, steps, n) == Seq::<Seq<Step>>::empty());
    }
}

/// An element more of a field changes nothing above it.
pub(super) proof fn lemma_insert_agrees(c: Copy, i: nat, of: Typing, list: Seq<Step>)
    requires
        list.len() > 0,
    ensures
        agree(c.insert(key(list), i), c, of, list, list.len() - 1),
{
    assert forall|k: int| 0 <= k < list.len() - 1 implies key(#[trigger] list.take(k + 1)) != key(
        list,
    ) by {
        assert(key(list.take(k + 1)).len() == k + 1);
        assert(key(list).len() == list.len());
    }
}

/// The copies that a path makes of one are those that its repeated fields give.
pub(super) proof fn lemma_along(c: Copy, of: Typing, v: Value, steps: Seq<Step>)
    requires
        names_only(steps),
    ensures
        along(c, of, v, Seq::empty(), Seq::empty(), steps) == opened(
            seq![c],
            of,
            v,
            lists_from(of, steps, 0),
        ),
{
    lemma_along_from(c, of, v, steps, 0);
    assert(steps.take(0) =~= Seq::<Step>::empty());
    assert(steps.subrange(0, 0) =~= Seq::<Step>::empty());
    assert(key(steps.take(0)) =~= Seq::<Text>::empty());
    assert(steps.skip(0) =~= steps);
}

/// Whether some steps are a repeated field, of names alone.
pub(super) open spec fn is_list(of: Typing, list: Seq<Step>) -> bool {
    &&& list.len() > 0
    &&& names_only(list)
    &&& repeated_at(of, list, list.len() - 1)
}

/// Whether some are repeated fields, each behind those that it is below.
pub(super) open spec fn closed(of: Typing, lists: Seq<Seq<Step>>) -> bool {
    forall|i: int|
        0 <= i < lists.len() ==> is_list(of, #[trigger] lists[i]) && forall|k: int|
            0 <= k < lists[i].len() - 1 && #[trigger] repeated_at(of, lists[i], k) ==> lists.take(
                i,
            ).contains(lists[i].take(k + 1))
}

/// Whether a copy has an element of a repeated field exactly where there is one.
pub(super) open spec fn sits(c: Copy, of: Typing, v: Value, list: Seq<Step>) -> bool {
    let all = items(c, of, v, list);
    if all.len() == 0 {
        !c.dom().contains(key(list))
    } else {
        c.dom().contains(key(list)) && c[key(list)] < all.len()
    }
}

/// Whether a copy has one element of each of some repeated fields that has any, and of no
/// other.
pub(super) open spec fn complete(c: Copy, of: Typing, v: Value, lists: Seq<Seq<Step>>) -> bool {
    &&& forall|l: Seq<Step>| #[trigger] lists.contains(l) ==> sits(c, of, v, l)
    &&& forall|k: Seq<Text>| #[trigger]
        c.dom().contains(k) ==> exists|l: Seq<Step>| #[trigger] lists.contains(l) && key(l) == k
}

/// Names alone are known by their names.
pub(super) proof fn lemma_key_unique(a: Seq<Step>, b: Seq<Step>)
    requires
        names_only(a),
        names_only(b),
        key(a) == key(b),
    ensures
        a == b,
{
    assert(key(a).len() == a.len() && key(b).len() == b.len());
    assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
        assert(a[i] is Name && b[i] is Name);
        assert(key(a)[i] == key(b)[i]);
    }
    assert(a =~= b);
}

/// What a copy has of a field is not changed by an element of one that is not above it.
proof fn lemma_sits_alike(
    a: Copy,
    b: Copy,
    of: Typing,
    v: Value,
    before: Seq<Seq<Step>>,
    list: Seq<Step>,
    l: Seq<Step>,
)
    requires
        closed(of, before),
        before.contains(l),
        is_list(of, list),
        !before.contains(list),
        forall|k: Seq<Text>|
            k != key(list) ==> #[trigger] a.dom().contains(k) == b.dom().contains(k) && (
            a.dom().contains(k) ==> a[k] == b[k]),
    ensures
        sits(a, of, v, l) == sits(b, of, v, l),
{
    let i = choose|i: int| 0 <= i < before.len() && before[i] == l;
    assert(is_list(of, before[i]));
    lemma_prefix(of, l, l.len() as int);
    assert forall|k: int| 0 <= k < l.len() - 1 && #[trigger] repeated_at(of, l, k) implies (
    a.dom().contains(key(l.take(k + 1))) == b.dom().contains(key(l.take(k + 1)))) && (
    a.dom().contains(key(l.take(k + 1))) ==> a[key(l.take(k + 1))] == b[key(l.take(k + 1))]) by {
        let up = l.take(k + 1);
        assert(before.take(i).contains(up));
        let j = choose|j: int| 0 <= j < i && before.take(i)[j] == up;
        assert(before[j] == up);
        lemma_prefix(of, l, k + 1);
        if key(up) == key(list) {
            lemma_key_unique(up, list);
        }
        assert(a.dom().contains(key(up)) == b.dom().contains(key(up)));
    }
    lemma_agree(a, b, of, v, l);
    if key(l) == key(list) {
        lemma_key_unique(l, list);
    }
    assert(a.dom().contains(key(l)) == b.dom().contains(key(l)));
}

/// Opening some repeated fields gives the copies that have one element of each that has
/// any, each once.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_opened(of: Typing, v: Value, lists: Seq<Seq<Step>>)
    requires
        closed(of, lists),
    ensures
        opened(seq![Map::empty()], of, v, lists).no_duplicates(),
        forall|c: Copy| #[trigger]
            opened(seq![Map::empty()], of, v, lists).contains(c) <==> complete(c, of, v, lists),
    decreases lists.len(),
{
    let none: Copy = Map::empty();
    let start = seq![none];
    let out = opened(start, of, v, lists);
    if lists.len() == 0 {
        assert forall|c: Copy| #[trigger] out.contains(c) <==> complete(c, of, v, lists) by {
            if complete(c, of, v, lists) {
                assert(c.dom() =~= Set::<Seq<Text>>::empty());
                assert(c =~= none);
                assert(out[0] == c);
            }
        }
    } else {
        let before = lists.drop_last();
        let list = lists.last();
        lemma_closed_less(of, lists);
        lemma_opened(of, v, before);
        let cs = opened(start, of, v, before);
        let f = opener(of, v, list);
        assert(is_list(of, lists[lists.len() - 1]));
        assert forall|l: Seq<Step>| #[trigger]
            lists.contains(l) <==> before.contains(l) || l == list by {
            lemma_push_has(before, list, l);
            assert(before.push(list) =~= lists);
        }
        if before.contains(list) {
            assert forall|i: int| 0 <= i < cs.len() implies #[trigger] f(cs[i]) == seq![cs[i]] by {
                assert(cs.contains(cs[i]));
                assert(sits(cs[i], of, v, list));
            }
            lemma_each_itself(cs, f);
            assert(out == cs);
            assert forall|c: Copy| #[trigger] out.contains(c) <==> complete(c, of, v, lists) by {
                lemma_complete_same(c, of, v, before, lists);
            }
        } else {
            assert forall|i: int| 0 <= i < cs.len() implies !(#[trigger] cs[i]).dom().contains(
                key(list),
            ) by {
                assert(cs.contains(cs[i]));
                lemma_not_yet(cs[i], of, v, before, list);
            }
            assert forall|c: Copy| #[trigger] out.contains(c) <==> complete(c, of, v, lists) by {
                lemma_each_has(cs, f, c);
                lemma_one_more(c, of, v, before, list, cs);
                lemma_complete_split(c, of, v, before, lists);
            }
            assert forall|i: int| 0 <= i < cs.len() implies (#[trigger] f(
                cs[i],
            )).no_duplicates() by {
                let one = f(cs[i]);
                assert forall|m: int, n: int|
                    0 <= m < one.len() && 0 <= n < one.len() && m != n implies one[m] != one[n] by {
                    assert(one[m][key(list)] == m);
                    assert(one[n][key(list)] == n);
                }
            }
            assert forall|i: int, j: int, y: Copy|
                #![trigger given(cs, f, y, i), given(cs, f, y, j)]
                given(cs, f, y, i) && given(cs, f, y, j) implies i == j by {
                lemma_from_which(cs[i], of, v, list, y);
                lemma_from_which(cs[j], of, v, list, y);
                assert(cs[i] == cs[j]);
            }
            lemma_each_once(cs, f);
        }
    }
}

proof fn lemma_push_has<A>(xs: Seq<A>, x: A, y: A)
    ensures
        xs.push(x).contains(y) <==> xs.contains(y) || x == y,
{
    if xs.contains(y) {
        let i = choose|i: int| 0 <= i < xs.len() && xs[i] == y;
        assert(xs.push(x)[i] == y);
    }
    if x == y {
        assert(xs.push(x)[xs.len() as int] == y);
    }
    if xs.push(x).contains(y) && x != y {
        let i = choose|i: int| 0 <= i < xs.push(x).len() && xs.push(x)[i] == y;
        assert(xs[i] == y);
    }
}

/// Without the last they are closed too.
pub(super) proof fn lemma_closed_less(of: Typing, lists: Seq<Seq<Step>>)
    requires
        lists.len() > 0,
        closed(of, lists),
    ensures
        closed(of, lists.drop_last()),
{
    let less = lists.drop_last();
    assert forall|i: int| 0 <= i < less.len() implies is_list(of, #[trigger] less[i]) && forall|
        k: int,
    |
        0 <= k < less[i].len() - 1 && #[trigger] repeated_at(of, less[i], k) ==> less.take(
            i,
        ).contains(less[i].take(k + 1)) by {
        assert(less[i] == lists[i]);
        assert(less.take(i) =~= lists.take(i));
    }
}

/// The same fields are complete in the same copies.
pub(super) proof fn lemma_complete_same(
    c: Copy,
    of: Typing,
    v: Value,
    a: Seq<Seq<Step>>,
    b: Seq<Seq<Step>>,
)
    requires
        forall|l: Seq<Step>| #[trigger] a.contains(l) <==> #[trigger] b.contains(l),
    ensures
        complete(c, of, v, a) == complete(c, of, v, b),
{
    if complete(c, of, v, a) {
        assert forall|l: Seq<Step>| #[trigger] b.contains(l) implies sits(c, of, v, l) by {
            assert(a.contains(l));
        }
        assert forall|k: Seq<Text>| #[trigger] c.dom().contains(k) implies exists|l: Seq<Step>|
         #[trigger]
            b.contains(l) && key(l) == k by {
            let l = choose|l: Seq<Step>| #[trigger] a.contains(l) && key(l) == k;
            assert(b.contains(l));
        }
    }
    if complete(c, of, v, b) {
        assert forall|l: Seq<Step>| #[trigger] a.contains(l) implies sits(c, of, v, l) by {
            assert(b.contains(l));
        }
        assert forall|k: Seq<Text>| #[trigger] c.dom().contains(k) implies exists|l: Seq<Step>|
         #[trigger]
            a.contains(l) && key(l) == k by {
            let l = choose|l: Seq<Step>| #[trigger] b.contains(l) && key(l) == k;
            assert(a.contains(l));
        }
    }
}

/// A copy has no element of a field that was not opened.
proof fn lemma_not_yet(c: Copy, of: Typing, v: Value, before: Seq<Seq<Step>>, list: Seq<Step>)
    requires
        closed(of, before),
        is_list(of, list),
        !before.contains(list),
        complete(c, of, v, before),
    ensures
        !c.dom().contains(key(list)),
{
    if c.dom().contains(key(list)) {
        let l = choose|l: Seq<Step>| #[trigger] before.contains(l) && key(l) == key(list);
        let i = choose|i: int| 0 <= i < before.len() && before[i] == l;
        assert(is_list(of, before[i]));
        lemma_key_unique(l, list);
    }
}

/// The copy that one with a field opened was made of is that without the field.
proof fn lemma_from_which(from: Copy, of: Typing, v: Value, list: Seq<Step>, c: Copy)
    requires
        !from.dom().contains(key(list)),
        open_one(from, of, v, list).contains(c),
    ensures
        from == c.remove(key(list)),
{
    let all = open_one(from, of, v, list);
    let i = choose|i: int| 0 <= i < all.len() && all[i] == c;
    assert(from =~= c.remove(key(list)));
}

/// A copy with one more field complete is one that opening it makes.
#[verifier::spinoff_prover]
proof fn lemma_one_more(
    c: Copy,
    of: Typing,
    v: Value,
    before: Seq<Seq<Step>>,
    list: Seq<Step>,
    cs: Seq<Copy>,
)
    requires
        closed(of, before),
        is_list(of, list),
        !before.contains(list),
        forall|c: Copy| #[trigger] cs.contains(c) <==> complete(c, of, v, before),
    ensures
        (exists|i: int| given(cs, opener(of, v, list), c, i)) <==> complete(
            c.remove(key(list)),
            of,
            v,
            before,
        ) && sits(c, of, v, list),
{
    let k = key(list);
    let from = c.remove(k);
    let f = opener(of, v, list);
    if exists|i: int| given(cs, f, c, i) {
        let i = choose|i: int| given(cs, f, c, i);
        assert(cs.contains(cs[i]));
        lemma_not_yet(cs[i], of, v, before, list);
        lemma_from_which(cs[i], of, v, list, c);
        let all = open_one(from, of, v, list);
        let j = choose|j: int| 0 <= j < all.len() && all[j] == c;
        if items(from, of, v, list).len() > 0 {
            lemma_insert_agrees(from, j as nat, of, list);
            lemma_agree(c, from, of, v, list);
        }
    }
    if complete(from, of, v, before) && sits(c, of, v, list) {
        assert(cs.contains(from));
        let i = choose|i: int| 0 <= i < cs.len() && cs[i] == from;
        let all = open_one(from, of, v, list);
        if c.dom().contains(k) {
            assert(from.insert(k, c[k]) =~= c);
            lemma_insert_agrees(from, c[k], of, list);
            lemma_agree(c, from, of, v, list);
            assert(all[c[k] as int] == c);
        } else {
            assert(from =~= c);
            assert(all[0] == c);
        }
        assert(given(cs, f, c, i));
    }
}

/// A copy is complete with one more field exactly where it is without that field, and has
/// an element of it where there is one.
proof fn lemma_complete_split(
    c: Copy,
    of: Typing,
    v: Value,
    before: Seq<Seq<Step>>,
    lists: Seq<Seq<Step>>,
)
    requires
        lists.len() > 0,
        before == lists.drop_last(),
        closed(of, before),
        is_list(of, lists.last()),
        !before.contains(lists.last()),
        forall|l: Seq<Step>| #[trigger]
            lists.contains(l) <==> before.contains(l) || l == lists.last(),
    ensures
        complete(c, of, v, lists) <==> complete(c.remove(key(lists.last())), of, v, before) && sits(
            c,
            of,
            v,
            lists.last(),
        ),
{
    let list = lists.last();
    let from = c.remove(key(list));
    assert(lists.contains(list));
    assert forall|l: Seq<Step>| #[trigger] before.contains(l) implies sits(c, of, v, l) == sits(
        from,
        of,
        v,
        l,
    ) by {
        lemma_sits_alike(c, from, of, v, before, list, l);
    }
    if complete(c, of, v, lists) {
        assert forall|l: Seq<Step>| #[trigger] before.contains(l) implies sits(from, of, v, l) by {
            assert(lists.contains(l));
        }
        assert forall|k: Seq<Text>| #[trigger] from.dom().contains(k) implies exists|l: Seq<Step>|
         #[trigger]
            before.contains(l) && key(l) == k by {
            assert(c.dom().contains(k));
            let l = choose|l: Seq<Step>| #[trigger] lists.contains(l) && key(l) == k;
            assert(before.contains(l));
        }
    }
    if complete(from, of, v, before) && sits(c, of, v, list) {
        assert forall|k: Seq<Text>| #[trigger] c.dom().contains(k) implies exists|l: Seq<Step>|
         #[trigger]
            lists.contains(l) && key(l) == k by {
            if k != key(list) {
                assert(from.dom().contains(k));
                let l = choose|l: Seq<Step>| #[trigger] before.contains(l) && key(l) == k;
                assert(lists.contains(l));
            }
        }
    }
}

/// The same repeated fields opened in two orders, each before those below it, give the
/// same copies, as often.
pub(super) proof fn lemma_same_copies(of: Typing, v: Value, a: Seq<Seq<Step>>, b: Seq<Seq<Step>>)
    requires
        closed(of, a),
        closed(of, b),
        forall|l: Seq<Step>| #[trigger] a.contains(l) <==> #[trigger] b.contains(l),
    ensures
        opened(seq![Map::empty()], of, v, a).to_multiset() == opened(
            seq![Map::empty()],
            of,
            v,
            b,
        ).to_multiset(),
{
    let (x, y) = (opened(seq![Map::empty()], of, v, a), opened(seq![Map::empty()], of, v, b));
    lemma_opened(of, v, a);
    lemma_opened(of, v, b);
    x.lemma_multiset_has_no_duplicates();
    y.lemma_multiset_has_no_duplicates();
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    assert forall|c: Copy| x.to_multiset().count(c) == y.to_multiset().count(c) by {
        lemma_complete_same(c, of, v, a, b);
        assert(x.contains(c) == y.contains(c));
        assert(x.contains(c) == x.to_multiset().contains(c));
        assert(y.contains(c) == y.to_multiset().contains(c));
    }
    assert(x.to_multiset() =~= y.to_multiset());
}

} // verus!
