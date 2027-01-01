//! One of the parts of a text, `split(s, by, n)`, and texts with another between them,
//! `strcat_delim(by, a, b)` (#5243).
//!
//! Verus: pending #5243
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope, Stop, both, each as each_fate};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{fits, joined, split as split_at_each};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
use vstd::prelude::*;

use super::convert::whole_of;
#[cfg(verus_keep_ghost)]
use super::element::{
    boxed, item, lemma_boxed_worth, lemma_get_worth, lemma_number_worth, lemma_present_one,
};
#[cfg(verus_keep_ghost)]
use super::meaning::calls::{delimiting, joined_all, joining, split_text};
#[cfg(verus_keep_ghost)]
use super::meaning::texts::text_of as said;
#[cfg(verus_keep_ghost)]
use super::meaning::values::{mapped, of_all};
#[cfg(verus_keep_ghost)]
use super::own::constant_int;
#[cfg(verus_keep_ghost)]
use super::rows::{lemma_call_is_no_constant, no_constant};
#[cfg(verus_keep_ghost)]
use super::texts::reads::{lemma_made_concat, lemma_made_get, lemma_made_list, texts};
#[cfg(verus_keep_ghost)]
use super::worded::lemma_concat;
#[cfg(verus_keep_ghost)]
use crate::called::made_call;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{each, plainly};
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::drafts::{
    lemma_choose_worth_any, lemma_present_may_be, lemma_wider_worth_any,
};
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::{Comes, chooses, chosen, drawn, found, in_order, just, worth_any};

verus! {

// ------------------------------------------------------------------ one part
/// Whether a value comes to one outcome alone, as a column does, and what is made of columns and
/// constants without a box. What a module reads twice of such a value is the same twice.
pub(in crate::kql) open spec fn is_single(may: Comes) -> bool {
    forall|f: Fate<Value>, g: Fate<Value>| #[trigger] may(f) && #[trigger] may(g) ==> f == g
}

/// The parts of a text, as values.
spec fn parts_of(v: Value, by: Text) -> Seq<Value> {
    split_at_each(said(v), by).map_values(|p: Text| Value::Str(p))
}

/// What `split` comes to, one outcome of the text at a time.
proof fn lemma_split_of(
    s: Comes,
    by: Text,
    args: Seq<Comes>,
    n: int,
    g: Fate<Value>,
    f: Fate<Value>,
)
    requires
        s(g),
        args.len() == 3,
        args[2] == just(Value::Int(n)),
        n >= -1,
        fits(n),
        match g {
            Ok(v) => f == Ok::<Value, Stop>(
                if n == -1 {
                    Value::List(parts_of(v, by))
                } else if n < parts_of(v, by).len() {
                    Value::List(seq![parts_of(v, by)[n]])
                } else {
                    Value::Missing
                },
            ),
            Err(stop) => f == Err::<Value, Stop>(stop),
        },
    ensures
        split_text(s, just(Value::Str(by)), args)(f),
{
    let b = Ok::<Value, Stop>(Value::Str(by));
    let place = Ok::<Value, Stop>(Value::Int(n));
    assert(just(Value::Str(by))(b));
    assert(args[2](place));
    assert(said(Value::Str(by)) == by);
    assert(opentide_semantics::number::whole(Value::Int(n)) == Some(n));
}

/// What `split` of two comes to.
proof fn lemma_split_whole(s: Comes, by: Text, pair: Seq<Comes>, f: Fate<Value>) -> (g: Fate<Value>)
    requires
        pair.len() == 2,
        split_text(s, just(Value::Str(by)), pair)(f),
    ensures
        s(g),
        match g {
            Ok(v) => f == Ok::<Value, Stop>(Value::List(parts_of(v, by))),
            Err(stop) => f == Err::<Value, Stop>(stop),
        },
{
    assert(said(Value::Str(by)) == by);
    let b = just(Value::Str(by));
    let next = |v: Value|
        super::meaning::values::bind(
            b,
            |by: Value|
                {
                    let parts = split_at_each(said(v), said(by)).map_values(
                        |p: Text| Value::Str(p),
                    );
                    if pair.len() < 3 {
                        just(Value::List(parts))
                    } else {
                        super::meaning::values::bind(
                            pair[2],
                            |at: Value| super::meaning::calls::part_at(parts, at),
                        )
                    }
                },
        );
    choose|g: Fate<Value>| #[trigger]
        s(g) && match g {
            Ok(v) => next(v)(f),
            Err(stop) => f == Err::<Value, Stop>(stop),
        }
}

/// What picks a part of such a list.
#[cfg(verus_keep_ghost)]
ghost struct Picks {
    parts: Term,
    which: Term,
    one: Term,
    again: Term,
    there: Predicate,
    alone: Term,
    x: Term,
}

/// How its terms are made of each other.
spec fn are_made(p: Picks) -> bool {
    &&& made_call(p.one, means::Function::Get, seq![p.parts, p.which])
    &&& p.again.formal() == p.one.formal()
    &&& forall|t: means::Predicate| #[trigger]
        crate::made::says(p.there.formal(), t) ==> (t matches means::Predicate::Present(y, empty)
            && crate::made::says_term(p.again.formal(), y) && empty == means::Choice::Set(false))
    &&& made_call(p.alone, means::Function::List, seq![p.one])
    &&& forall|t: means::Term| #[trigger]
        crate::made::says_term(p.x.formal(), t) ==> (t matches means::Term::Choose(ps, other)
            && crate::made::cases_say(seq![(p.there, p.alone)], ps) && other is None)
}

/// It is the part, as a list.
proof fn lemma_picks(
    w: World,
    p: Picks,
    at: Scope,
    s: Comes,
    by: Text,
    n: int,
    pair: Seq<Comes>,
    args: Seq<Comes>,
)
    requires
        are_made(p),
        constant_int(p.which) == Some(n),
        n >= 0,
        fits(n),
        is_single(s),
        pair.len() == 2,
        args.len() == 3,
        args[2] == just(Value::Int(n)),
        worth_any(w, p.parts, at, split_text(s, just(Value::Str(by)), pair)),
    ensures
        worth_any(w, p.x, at, split_text(s, just(Value::Str(by)), args)),
{
    let all = split_text(s, just(Value::Str(by)), pair);
    let more = split_text(s, just(Value::Str(by)), args);
    let picked = mapped(all, |v: Value| item(v, n));
    let lone = mapped(picked, |v: Value| boxed(v));
    lemma_number_worth(w, p.which, at, n);
    lemma_get_worth(w, p.parts, p.which, p.one, at, all, n);
    assert(worth_any(w, p.again, at, picked));
    lemma_present_may_be(w, p.there, p.again, at, picked);
    lemma_boxed_worth(w, p.alone, p.one, at, picked);
    let may = seq![(found(picked), lone)];
    lemma_choose_worth_any(w, p.x, seq![(p.there, p.alone)], None, at, may, None);
    assert forall|f: Fate<Value>| #[trigger] chosen(may, None)(f) implies more(f) by {
        reveal_with_fuel(chooses, 2);
        assert(may.drop_first().len() == 0);
        lemma_lone_part(s, by, n, pair, args, f);
    }
    lemma_wider_worth_any(w, p.x, at, chosen(may, None), more);
}

/// What the part of one outcome is.
spec fn part_from(g: Fate<Value>, by: Text, n: int) -> Fate<Value> {
    match g {
        Ok(v) => Ok(item(Value::List(parts_of(v, by)), n)),
        Err(stop) => Err(stop),
    }
}

/// What the element of the parts comes to.
proof fn lemma_part_from(s: Comes, by: Text, n: int, pair: Seq<Comes>, f: Fate<Value>) -> (g: Fate<
    Value,
>)
    requires
        pair.len() == 2,
        mapped(split_text(s, just(Value::Str(by)), pair), |v: Value| item(v, n))(f),
    ensures
        s(g),
        f == part_from(g, by, n),
{
    let all = split_text(s, just(Value::Str(by)), pair);
    let h = choose|h: Fate<Value>| #[trigger]
        all(h) && match h {
            Ok(v) => just(item(v, n))(f),
            Err(stop) => f == Err::<Value, Stop>(stop),
        };
    lemma_split_whole(s, by, pair, h)
}

/// What is made of the test and the list, both of the one outcome.
proof fn lemma_lone_part(
    s: Comes,
    by: Text,
    n: int,
    pair: Seq<Comes>,
    args: Seq<Comes>,
    f: Fate<Value>,
)
    requires
        n >= 0,
        fits(n),
        is_single(s),
        pair.len() == 2,
        args.len() == 3,
        args[2] == just(Value::Int(n)),
        ({
            let picked = mapped(split_text(s, just(Value::Str(by)), pair), |v: Value| item(v, n));
            let when = found(picked);
            ||| f matches Err(stop) && when(Err(stop))
            ||| when(Ok(opentide_semantics::truth::Truth::True)) && mapped(
                picked,
                |v: Value| boxed(v),
            )(f)
            ||| (when(Ok(opentide_semantics::truth::Truth::False)) || when(
                Ok(opentide_semantics::truth::Truth::Unknown),
            )) && f == Ok::<Value, Stop>(Value::Missing)
        }),
    ensures
        split_text(s, just(Value::Str(by)), args)(f),
{
    let picked = mapped(split_text(s, just(Value::Str(by)), pair), |v: Value| item(v, n));
    assert forall|h: Fate<Value>| #[trigger] picked(h) implies exists|g: Fate<Value>| #[trigger]
        s(g) && h == part_from(g, by, n) by {
        let g = lemma_part_from(s, by, n, pair, h);
    }
    let h = choose|h: Fate<Value>| #[trigger] picked(h);
    let g = choose|g: Fate<Value>| #[trigger] s(g) && h == part_from(g, by, n);
    assert(forall|k: Fate<Value>| #[trigger] picked(k) ==> k == h);
    if let Ok(v) = g {
        let parts = parts_of(v, by);
        assert(listed(Value::List(parts)) == parts);
        lemma_present_one(item(Value::List(parts), n));
    }
    lemma_split_of(s, by, args, n, g, f);
}

// ------------------------------------------------------------------ texts with one between
/// Terms with another between each two.
spec fn woven<T>(between: T, parts: Seq<T>) -> Seq<T> {
    Seq::new(
        (2 * parts.len() - 1) as nat,
        |i: int|
            if i % 2 == 0 {
                parts[i / 2]
            } else {
                between
            },
    )
}

/// The texts of some values.
spec fn texts_in(of: Seq<Value>) -> Seq<Text> {
    of.map_values(|v: Value| said(v))
}

/// Whether two runs over the same parts, with the delimiter between each two and with it once
/// before them all, come to the same text or stop alike.
spec fn same_text(a: Fate<Seq<Value>>, b: Fate<Seq<Value>>, by: Text) -> bool {
    match (a, b) {
        (Ok(x), Ok(y)) => y.len() > 0 && said(y[0]) == by && joined(texts_in(x), Seq::empty())
            == joined(texts_in(y.drop_first()), by),
        (Err(x), Err(y)) => x == y,
        _ => false,
    }
}

/// They do.
proof fn lemma_woven(
    f: spec_fn(int) -> Fate<Value>,
    g: spec_fn(int) -> Fate<Value>,
    by: Text,
    k: nat,
)
    requires
        k >= 1,
        g(0) == Ok::<Value, Stop>(Value::Str(by)),
        forall|j: int| 0 <= j < k ==> #[trigger] g(j + 1) == f(2 * j),
        forall|j: int|
            0 <= j < k - 1 ==> #[trigger] f(2 * j + 1) == Ok::<Value, Stop>(Value::Str(by)),
    ensures
        same_text(each_fate((2 * k - 1) as nat, f), each_fate(k + 1, g), by),
        each_fate((2 * k - 1) as nat, f) matches Ok(x) ==> x.len() == 2 * k - 1,
        each_fate(k + 1, g) matches Ok(y) ==> y.len() == k + 1,
    decreases k,
{
    let none = Seq::<char>::empty();
    assert(said(Value::Str(by)) == by);
    if k == 1 {
        reveal_with_fuel(each_fate, 3);
        assert(g(0int + 1) == f(2 * 0int));
        if let Ok(v) = f(0) {
            let (x, y) = (each_fate(1, f)->Ok_0, each_fate(2, g)->Ok_0);
            assert(x =~= seq![v]);
            assert(y =~= seq![Value::Str(by), v]);
            assert(y.drop_first() =~= x);
        }
    } else {
        let less = (k - 1) as nat;
        let j = less as int;
        lemma_woven(f, g, by, less);
        assert(g(j + 1) == f(2 * j));
        assert(f(2 * (j - 1) + 1) == Ok::<Value, Stop>(Value::Str(by)));
        let (a, b) = (each_fate((2 * less - 1) as nat, f), each_fate(less + 1, g));
        let middle = each_fate((2 * less) as nat, f);
        assert(middle == match both(a, f(2 * j - 1)) {
            Err(stop) => Err(stop),
            Ok((done, v)) => Ok(done.push(v)),
        });
        assert(each_fate((2 * k - 1) as nat, f) == match both(middle, f(2 * j)) {
            Err(stop) => Err(stop),
            Ok((done, v)) => Ok(done.push(v)),
        });
        assert(each_fate(k + 1, g) == match both(b, g(j + 1)) {
            Err(stop) => Err(stop),
            Ok((done, v)) => Ok(done.push(v)),
        });
        if a is Ok && f(2 * j) is Ok {
            let (x, y, v) = (a->Ok_0, b->Ok_0, f(2 * j)->Ok_0);
            let (x1, x2, y2) = (x.push(Value::Str(by)), x.push(Value::Str(by)).push(v), y.push(v));
            assert(texts_in(x2).drop_last() =~= texts_in(x1));
            assert(texts_in(x1).drop_last() =~= texts_in(x));
            assert(texts_in(x2).last() == said(v) && texts_in(x1).last() == by);
            assert(x.len() == 2 * less - 1);
            assert(joined(texts_in(x1), none) == joined(texts_in(x), none) + none + by);
            assert(joined(texts_in(x2), none) == joined(texts_in(x1), none) + none + said(v));
            assert(joined(texts_in(x2), none) =~= joined(texts_in(x), none) + by + said(v));
            assert(y2.drop_first() =~= y.drop_first().push(v));
            assert(texts_in(y2.drop_first()).drop_last() =~= texts_in(y.drop_first()));
            assert(texts_in(y2.drop_first()).last() == said(v));
            assert(y2[0] == y[0]);
        }
    }
}

/// `concat` of texts with the delimiter between each two is `strcat_delim`.
proof fn lemma_delimited(
    w: World,
    r: Term,
    between: Term,
    parts: Seq<Term>,
    at: Scope,
    by: Text,
    may: Seq<Comes>,
)
    requires
        made_call(r, super::worded::concat(), woven(between, parts)),
        parts.len() >= 1,
        may.len() == parts.len() + 1,
        may[0] == just(Value::Str(by)),
        worth_any(w, between, at, may[0]),
        forall|i: int|
            0 <= i < parts.len() ==> worth_any(w, #[trigger] parts[i], at, may[i + 1]) && texts(
                may[i + 1],
            ),
    ensures
        worth_any(w, r, at, of_all(may, delimiting())),
{
    let rest = may.drop_first();
    let (args, mays) = (woven(between, parts), woven(may[0], rest));
    let k = parts.len();
    assert forall|i: int| 0 <= i < args.len() implies worth_any(w, #[trigger] args[i], at, mays[i])
        && texts(mays[i]) by {
        if i % 2 == 0 {
            assert(worth_any(w, parts[i / 2], at, may[i / 2 + 1]));
        }
    }
    lemma_concat(w, r, args, at, mays);
    let (less, more) = (joined_all(mays), of_all(may, delimiting()));
    assert forall|f: Fate<Value>| #[trigger] less(f) implies more(f) by {
        let fates = choose|fates: Seq<Fate<Value>>| #[trigger]
            drawn(mays, fates) && f == match in_order(fates) {
                Ok(values) => Ok::<Value, Stop>(joining()(values)),
                Err(stop) => Err(stop),
            };
        let own = Seq::new(
            k + 1,
            |i: int|
                if i == 0 {
                    Ok::<Value, Stop>(Value::Str(by))
                } else {
                    fates[2 * (i - 1)]
                },
        );
        assert forall|i: int| 0 <= i < may.len() implies may[i](#[trigger] own[i]) by {
            if i > 0 {
                assert(mays[2 * (i - 1)](fates[2 * (i - 1)]));
                assert(mays[2 * (i - 1)] == rest[i - 1]);
            }
        }
        assert(drawn(may, own));
        let (a, b) = (|i: int| fates[i], |i: int| own[i]);
        assert forall|j: int| 0 <= j < k implies #[trigger] b(j + 1) == a(2 * j) by {}
        assert forall|j: int| 0 <= j < k - 1 implies #[trigger] a(2 * j + 1) == Ok::<Value, Stop>(
            Value::Str(by),
        ) by {
            assert(mays[2 * j + 1](fates[2 * j + 1]));
            assert((2 * j + 1) % 2 == 1);
        }
        lemma_woven(a, b, by, k);
        assert(in_order(fates) == each_fate((2 * k - 1) as nat, a));
        assert(in_order(own) == each_fate(k + 1, b));
        assert(f == match in_order(own) {
            Ok(values) => Ok::<Value, Stop>(delimiting()(values)),
            Err(stop) => Err(stop),
        });
    }
    lemma_wider_worth_any(w, r, at, less, more);
}

} // verus!

/// `split(of, by, which)`: one of the parts, as a list. The parts are read by the test of the
/// place and by the list of it, so what is proved is of a text that comes to one outcome.
#[verus_spec(r =>
    ensures
        r is None ==> constant_int(which) is None,
        r matches Some(x) ==> (plainly(parts.formal()) ==> plainly(x.formal()))
            && (no_constant(parts.formal()) ==> no_constant(x.formal()))
            && (constant_int(which) matches Some(n) && (fits(n) && n >= -1
                ==> forall|w: World, at: Scope, s: Comes, by: Text, pair: Seq<Comes>, args: Seq<Comes>|
                    #![trigger worth_any(w, parts, at, split_text(s, just(Value::Str(by)), pair)), split_text(s, just(Value::Str(by)), args)]
                    pair.len() == 2 && args.len() == 3 && args[2] == just(Value::Int(n)) && (n == -1 || is_single(s))
                        && worth_any(w, parts, at, split_text(s, just(Value::Str(by)), pair))
                        ==> worth_any(w, x, at, split_text(s, just(Value::Str(by)), args)))),
)]
pub(super) fn split_part(parts: Term, which: Term) -> Option<Term> {
    if whole_of(&which)? < 0 {
        // All parts, as in rows. (Of a `print` below -1, Kusto gives null.)
        proof! {
            assert forall|w: World, at: Scope, s: Comes, by: Text, pair: Seq<Comes>, args: Seq<Comes>|
                #![trigger worth_any(w, parts, at, split_text(s, just(Value::Str(by)), pair)), split_text(s, just(Value::Str(by)), args)]
                pair.len() == 2 && args.len() == 3 && args[2] == just(Value::Int(-1))
                    && worth_any(w, parts, at, split_text(s, just(Value::Str(by)), pair))
                    implies worth_any(w, parts, at, split_text(s, just(Value::Str(by)), args)) by {
                let (less, more) = (split_text(s, just(Value::Str(by)), pair), split_text(s, just(Value::Str(by)), args));
                assert forall|f: Fate<Value>| #[trigger] less(f) implies more(f) by {
                    let g = lemma_split_whole(s, by, pair, f);
                    lemma_split_of(s, by, args, -1, g, f);
                }
                lemma_wider_worth_any(w, parts, at, less, more);
            }
        }
        return Some(parts);
    }
    let picks = vec![parts, which];
    proof_decl! { let ghost given = picks@; }
    let one = Term::call("get", picks);
    let again = one.again();
    proof_decl! { let ghost (first, second) = (one, again); }
    let there = Predicate::present(again);
    let listing = vec![one];
    proof_decl! { let ghost given_one = listing@; }
    let alone = Term::call("list", listing);
    let cases = vec![(there, alone)];
    proof_decl! { let ghost given_cases = cases@; }
    let x = Term::choose(cases, None);
    proof! {
        assert(given =~= seq![parts, which]);
        assert(given_one =~= seq![first]);
        assert(given_cases =~= seq![(there, alone)]);
        lemma_made_get(first, given);
        lemma_made_list(alone, given_one);
        let p = Picks { parts, which, one: first, again: second, there, alone, x };
        assert(are_made(p));
        if let Some(n) = constant_int(which) {
            assert forall|w: World, at: Scope, s: Comes, by: Text, pair: Seq<Comes>, args: Seq<Comes>|
                #![trigger worth_any(w, parts, at, split_text(s, just(Value::Str(by)), pair)), split_text(s, just(Value::Str(by)), args)]
                fits(n) && pair.len() == 2 && args.len() == 3 && args[2] == just(Value::Int(n)) && is_single(s)
                    && worth_any(w, parts, at, split_text(s, just(Value::Str(by)), pair))
                    implies worth_any(w, x, at, split_text(s, just(Value::Str(by)), args)) by {
                lemma_picks(w, p, at, s, by, n, pair, args);
            }
        }
    }
    Some(x)
}

/// `strcat_delim(by, a, b)`: the parts with the delimiter between each two.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        no_constant(r.formal()),
        parts@.len() >= 1 ==> forall|w: World, at: Scope, by: Text, may: Seq<Comes>|
            #![trigger worth_any(w, *between, at, just(Value::Str(by))), of_all(may, delimiting())]
            may.len() == parts@.len() + 1 && may[0] == just(Value::Str(by)) && worth_any(w, *between, at, just(Value::Str(by)))
                && (forall|i: int| 0 <= i < parts@.len() ==> worth_any(w, #[trigger] parts@[i], at, may[i + 1]) && texts(may[i + 1]))
                ==> worth_any(w, r, at, of_all(may, delimiting())),
)]
pub(super) fn delimited(between: &Term, parts: Vec<Term>) -> Term {
    let mut all: Vec<Term> = Vec::new();
    proof_decl! { let ghost whole = parts@; }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == whole,
            all@.len() == (if iter.index() == 0 { 0 } else { 2 * iter.index() - 1 }),
            forall|i: int| 0 <= i < all@.len() ==> (#[trigger] all@[i]).formal() == (if i % 2 == 0 { whole[i / 2].formal() } else { between.formal() }),
    ))]
    for part in parts {
        proof! { assert(part == whole[iter.index() as int]); }
        if !all.is_empty() {
            all.push(between.again());
        }
        all.push(part);
    }
    proof_decl! { let ghost args = all@; }
    let r = Term::call("concat", all);
    proof! {
        lemma_call_is_no_constant(r, "concat"@, each(args));
        if whole.len() >= 1 {
            assert(each(args)->List_0 =~= each(woven(*between, whole))->List_0);
            lemma_made_concat(r, woven(*between, whole));
            assert forall|w: World, at: Scope, by: Text, may: Seq<Comes>|
                #![trigger worth_any(w, *between, at, just(Value::Str(by))), of_all(may, delimiting())]
                may.len() == whole.len() + 1 && may[0] == just(Value::Str(by)) && worth_any(w, *between, at, just(Value::Str(by)))
                    && (forall|i: int| 0 <= i < whole.len() ==> worth_any(w, #[trigger] whole[i], at, may[i + 1]) && texts(may[i + 1]))
                    implies worth_any(w, r, at, of_all(may, delimiting())) by {
                lemma_delimited(w, r, *between, whole, at, by, may);
            }
        }
    }
    r
}

#[cfg(test)]
mod tests {
    use super::{delimited, split_part};
    use crate::form::{Constant, Term};

    fn parts() -> Term {
        Term::call("split", vec![Term::field("s", None), Term::text(",")])
    }

    fn part(which: Term) -> Option<String> {
        split_part(parts(), which).map(|of| format!("{:?}", of.draft()))
    }

    #[test]
    fn a_place_gives_the_part_there_and_none_below_zero_gives_them_all() {
        let number = |n: i64| Term::constant(Constant::Int(n));
        let all = format!("{:?}", parts().draft());
        assert_eq!(part(number(-1)).as_deref(), Some(all.as_str()));
        for n in [0, 3] {
            let one = part(number(n)).unwrap();
            assert!(one.contains("present") && one.contains("list"), "{one}");
            assert_ne!(one, all);
        }
        assert_ne!(part(number(0)), part(number(3)));
    }

    #[test]
    fn a_place_that_the_query_does_not_write_is_left_to_a_box() {
        assert!(part(Term::field("i", None)).is_none());
        assert!(part(Term::text("0")).is_none());
    }

    #[test]
    fn the_delimiter_stands_between_each_two_and_nowhere_else() {
        let names = ["a", "b", "c"];
        for count in 1..=names.len() {
            let some = names[..count].iter().map(|n| Term::field(n, None));
            let made = format!("{:?}", delimited(&Term::text("-"), some.collect()).draft());
            assert_eq!(made.matches("\"-\"").count(), count - 1, "{made}");
            let places: Vec<_> = names[..count]
                .iter()
                .map(|n| made.find(&format!("\"{n}\"")))
                .collect();
            assert!(
                places.iter().all(Option::is_some) && places.is_sorted(),
                "{made}"
            );
        }
    }
}
