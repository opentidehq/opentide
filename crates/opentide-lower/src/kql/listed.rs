//! `in` and `!in` of texts that the query writes (#5243), one by one or as one `dynamic` list:
//! the one test that the lowering makes of all of them says what KQL's `==` with each says,
//! joined.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::canonical::get;
use opentide_semantics::env::{Env, Fate, Scope, Stop, each as each_of, taken};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::test::{compare, compared_with, lemma_compared_alone, stands_for, test};
use opentide_semantics::truth::{Truth as Said, any, not};
use opentide_semantics::value::{Text, Value, one};
use opentide_semantics::words::{Case as MeansCase, Elements, Word as _};
use vstd::prelude::*;

use super::compared::{lemma_one_text, lemma_yes, no_list, shape};
use super::meaning::Asked;
use super::meaning::texts::{
    Member, among, equals_member, flat, flat_of, listed_members, of_members, set_box, spread_all,
};
use super::meaning::values::{asks, compared_to, met, read_constant};
use super::own::constant_in;
use super::types::Type;
use crate::form::{Op, Predicate, Term, Value as _};
use crate::made::{
    Reads as _, compares, dressed, each, lemma_plain_options, lemma_test, put_in, says, says_term,
};
use crate::told::exact::{May, any_of, drawn, in_order, joined_any, may_be, not_of, turned};
use crate::told::outcomes::drafts::{lemma_test_may_be, lemma_wider_may_be, reads_test};
use crate::told::outcomes::{self, Comes, compared, just, tried, worth_any};
use crate::words::Truth;

verus! {

/// The `dynamic` list of some texts.
pub(super) open spec fn list_of(ss: Seq<Text>) -> Value {
    Value::List(ss.map_values(|s: Text| Value::Str(s)))
}

/// Whether this is one `dynamic` value that the query writes as the list of these texts.
pub(super) open spec fn is_list(values: Seq<(Term, Type)>, ss: Seq<Text>) -> bool {
    &&& values.len() == 1
    &&& ss.len() > 0
    &&& values[0].1 == Type::Dyn
    &&& constant_in(values[0].0) == Some(list_of(ss))
}

/// Whether these are texts that the query writes, each by itself or all in one list.
pub(super) open spec fn are_texts(values: Seq<(Term, Type)>, ss: Seq<Text>) -> bool {
    each_text(values, ss) || is_list(values, ss)
}

/// Whether each of these is a text that the query writes.
pub(super) open spec fn each_text(values: Seq<(Term, Type)>, ss: Seq<Text>) -> bool {
    values.len() == ss.len() && forall|i: int|
        0 <= i < values.len() ==> (#[trigger] values[i]).1 == Type::Str && constant_in(values[i].0)
            == Some(Value::Str(ss[i]))
}

/// Whether each comes to its text, or the one list to the list of them.
pub(super) open spec fn are_worth(
    w: World,
    at: Scope,
    values: Seq<(Term, Type)>,
    ss: Seq<Text>,
) -> bool {
    if is_list(values, ss) {
        worth_any(w, values[0].0, at, just(list_of(ss)))
    } else {
        forall|i: int|
            0 <= i < values.len() ==> worth_any(
                w,
                (#[trigger] values[i]).0,
                at,
                just(Value::Str(ss[i])),
            )
    }
}

/// What each text comes to.
pub(super) open spec fn texts_come(ss: Seq<Text>) -> Seq<Comes> {
    Seq::new(ss.len(), |i: int| just(Value::Str(ss[i])))
}

/// The type of each: a text that the query writes.
pub(super) open spec fn texts_written(ss: Seq<Text>) -> Seq<(Type, bool)> {
    Seq::new(ss.len(), |i: int| (Type::Str, true))
}

/// What the values of a set come to that have this type: texts, or one list of them.
pub(super) open spec fn come_as(ty: Type, ss: Seq<Text>) -> Seq<Comes> {
    if ty == Type::Str {
        texts_come(ss)
    } else {
        seq![just(list_of(ss))]
    }
}

/// The type of each: what the query writes.
pub(super) open spec fn written_as(ty: Type, ss: Seq<Text>) -> Seq<(Type, bool)> {
    if ty == Type::Str {
        texts_written(ss)
    } else {
        seq![(ty, true)]
    }
}

/// What `s in ("…", "…")` and `!in` may give, of a tested text with the outcomes `a`, whose
/// constant is `lc`: the meaning's `among`. `ty` is `string` where the query writes each text by
/// itself, and `dynamic` where it writes one list.
pub(super) open spec fn among_texts(
    q: Asked,
    written: Text,
    a: Comes,
    lc: Option<Value>,
    ty: Type,
    ss: Seq<Text>,
) -> May {
    among(q, written, a, Type::Str, lc, listed_members(come_as(ty, ss), written_as(ty, ss)))
}

// ------------------------------------------------------------------ one test of several values
/// Texts are compared with as they are.
pub(super) proof fn lemma_texts_stand(vs: Seq<Value>)
    requires
        forall|i: int| 0 <= i < vs.len() ==> (#[trigger] vs[i]) is Str,
    ensures
        compared_with(vs, Elements::Any) =~= vs,
    decreases vs.len(),
{
    let all = vs.map_values(|v: Value| stands_for(v));
    if vs.len() == 0 {
        assert(all.flatten() =~= Seq::<Value>::empty());
    } else {
        let rest = vs.drop_first();
        assert forall|i: int| 0 <= i < rest.len() implies (#[trigger] rest[i]) is Str by {
            assert(rest[i] == vs[i + 1]);
        }
        lemma_texts_stand(rest);
        assert(all.drop_first() =~= rest.map_values(|v: Value| stands_for(v)));
        assert(vs[0] is Str);
        assert(all.first() =~= seq![vs[0]]);
        assert(all.flatten() == all.first() + all.drop_first().flatten());
        assert(vs =~= seq![vs[0]] + rest);
    }
}

/// A list of texts is compared with as those texts.
proof fn lemma_list_stands(ss: Seq<Text>)
    requires
        ss.len() > 0,
    ensures
        compared_with(seq![list_of(ss)], Elements::Any) =~= compared_with(
            ss.map_values(|s: Text| Value::Str(s)),
            Elements::Any,
        ),
{
    let vs = ss.map_values(|s: Text| Value::Str(s));
    let v = list_of(ss);
    lemma_texts_stand(vs);
    lemma_compared_alone(v);
    assert(vs[0] is Str);
    // A list of one text is read as that text.
    assert(one(v) == if vs.len() == 1 {
        vs[0]
    } else {
        v
    }) by {
        reveal_with_fuel(one, 3);
    }
    assert(vs.len() == 1 ==> seq![vs[0]] =~= vs);
    assert(vs.map_values(|v: Value| one(v)) =~= vs) by {
        assert forall|i: int| 0 <= i < vs.len() implies one(#[trigger] vs[i]) == vs[i] by {
            assert(vs[i] is Str);
        }
    }
}

/// What a test comes to with one list of texts, it comes to with those texts.
pub(super) proof fn lemma_tried_list(
    e: Env,
    own: Map<Text, Text>,
    shaped: means::Test,
    a: Comes,
    ss: Seq<Text>,
    t: Fate<Said>,
)
    requires
        ss.len() > 0,
        taken(e, shaped.elements) == Elements::Any,
        tried(e, own, shaped, a, seq![just(list_of(ss))])(t),
    ensures
        tried(e, own, shaped, a, texts_come(ss))(t),
{
    let bs = seq![just(list_of(ss))];
    let (f, fates) = choose|f: Fate<Value>, fates: Seq<Fate<Value>>|
        #![trigger a(f), outcomes::drawn(bs, fates)]
        a(f) && outcomes::drawn(bs, fates) && t == compared(
            e,
            own,
            shaped,
            f,
            outcomes::in_order(fates),
        );
    assert(bs[0](fates[0]));
    let list = seq![list_of(ss)];
    lemma_all_values(1, |i: int| fates[i], list);
    let vs = ss.map_values(|s: Text| Value::Str(s));
    let each = Seq::new(ss.len(), |i: int| Ok::<Value, Stop>(vs[i]));
    lemma_all_values(ss.len(), |i: int| each[i], vs);
    assert forall|i: int| 0 <= i < ss.len() implies (#[trigger] texts_come(ss)[i])(each[i]) by {}
    assert(outcomes::drawn(texts_come(ss), each));
    lemma_list_stands(ss);
    if let Ok(v) = f {
        assert(test(e, own, shaped, v, list) == test(e, own, shaped, v, vs)) by {
            reveal(test);
        }
    }
    assert(a(f));
    assert(t == compared(e, own, shaped, f, outcomes::in_order(each)));
}

/// The test that `==` is of one text.
pub(super) open spec fn equal_shape() -> means::Test {
    shape(means::Op::Eq, Truth::False, Truth::False, false, false)
}

/// The test that `!=` is.
pub(super) open spec fn unequal_shape() -> means::Test {
    shape(means::Op::Eq, Truth::True, Truth::True, false, true)
}

/// What the test of a value with each text alone gives.
pub(super) open spec fn alone(e: Env, own: Map<Text, Text>, v: Value, vs: Seq<Value>) -> Seq<Said> {
    Seq::new(vs.len(), |i: int| test(e, own, equal_shape(), v, seq![vs[i]]))
}

/// A test of a value with one text.
pub(super) proof fn lemma_alone(e: Env, own: Map<Text, Text>, v: Value, s: Value)
    requires
        s is Str,
        !(one(v) is List),
    ensures
        test(e, own, equal_shape(), v, seq![s]) == (if compare(
            e,
            own,
            equal_shape(),
            one(v),
            s,
        ) is True {
            Said::True
        } else {
            Said::False
        }),
{
    reveal(test);
    lemma_texts_stand(seq![s]);
    let c = compare(e, own, equal_shape(), one(v), s);
    let against = seq![s];
    let said = against.map_values(|x: Value| compare(e, own, equal_shape(), one(v), x));
    assert(said =~= seq![c]);
    assert(seq![c][0] == c);
    assert(any(seq![c]) == c);
}

/// The test of a value with several texts is `any` of those with each, and the negated one is
/// that negated.
pub(super) proof fn lemma_test_of_several(e: Env, own: Map<Text, Text>, v: Value, vs: Seq<Value>)
    requires
        vs.len() > 0,
        forall|i: int| 0 <= i < vs.len() ==> (#[trigger] vs[i]) is Str,
        !(one(v) is List),
    ensures
        test(e, own, equal_shape(), v, vs) == any(alone(e, own, v, vs)),
        test(e, own, unequal_shape(), v, vs) == not(any(alone(e, own, v, vs))),
{
    reveal(test);
    lemma_texts_stand(vs);
    let each = vs.map_values(|x: Value| compare(e, own, equal_shape(), one(v), x));
    let other = vs.map_values(|x: Value| compare(e, own, unequal_shape(), one(v), x));
    assert(each =~= other);
    let singles = alone(e, own, v, vs);
    assert forall|i: int| 0 <= i < vs.len() implies #[trigger] singles[i] == (if each[i] is True {
        Said::True
    } else {
        Said::False
    }) by {
        assert(vs[i] is Str);
        lemma_alone(e, own, v, vs[i]);
    }
    if each.contains(Said::True) {
        let i = choose|i: int| 0 <= i < each.len() && each[i] == Said::True;
        assert(singles[i] == Said::True);
        assert(singles.contains(Said::True));
    } else {
        assert forall|i: int| 0 <= i < singles.len() implies singles[i] == Said::False by {
            assert(each[i] != Said::True) by {
                if each[i] == Said::True {
                    assert(each.contains(Said::True));
                }
            }
        }
        assert(!singles.contains(Said::True));
        assert(!singles.contains(Said::Unknown));
    }
}

// ------------------------------------------------------------------ outcomes in their order
/// Outcomes that are all values are those, in their order.
pub(super) proof fn lemma_all_values<T>(n: nat, f: spec_fn(int) -> Fate<T>, vs: Seq<T>)
    requires
        vs.len() == n,
        forall|i: int| 0 <= i < n ==> #[trigger] f(i) == Ok::<T, Stop>(vs[i]),
    ensures
        each_of(n, f) == Ok::<Seq<T>, Stop>(vs),
    decreases n,
{
    if n > 0 {
        let before = vs.drop_last();
        assert forall|i: int| 0 <= i < n - 1 implies #[trigger] f(i) == Ok::<T, Stop>(
            before[i],
        ) by {}
        lemma_all_values((n - 1) as nat, f, before);
        assert(f(n - 1) == Ok::<T, Stop>(vs[n - 1]));
        assert(before.push(vs[n - 1]) =~= vs);
    } else {
        assert(vs =~= Seq::empty());
    }
}

/// Where each stops the same way, they all do.
pub(super) proof fn lemma_all_stop<T>(n: nat, f: spec_fn(int) -> Fate<T>, stop: Stop)
    requires
        n > 0,
        forall|i: int| 0 <= i < n ==> #[trigger] f(i) == Err::<T, Stop>(stop),
    ensures
        each_of(n, f) == Err::<Seq<T>, Stop>(stop),
    decreases n,
{
    assert(f(n - 1) == Err::<T, Stop>(stop));
    if n > 1 {
        lemma_all_stop((n - 1) as nat, f, stop);
    } else {
        assert(each_of(0, f) == Ok::<Seq<T>, Stop>(Seq::empty()));
    }
}

// ------------------------------------------------------------------ the members
/// The member that a text is, written by itself (`string`) or in a list (`dynamic`).
pub(super) open spec fn member_as(s: Text, ty: Type) -> Member {
    Member { value: Value::Str(s), ty, written: true, tabled: false }
}

/// The members that some texts are.
pub(super) open spec fn members_as(ss: Seq<Text>, ty: Type) -> Seq<Member> {
    ss.map_values(|s: Text| member_as(s, ty))
}

/// Texts hold no list.
proof fn lemma_flat(vs: Seq<Value>, n: nat)
    requires
        n <= vs.len(),
        forall|i: int| 0 <= i < vs.len() ==> (#[trigger] vs[i]) is Str,
    ensures
        flat_of(vs, n) =~= vs.take(n as int),
    decreases n,
{
    if n > 0 {
        lemma_flat(vs, (n - 1) as nat);
        assert(vs[n - 1] is Str);
        assert(flat(vs[n - 1]) == seq![vs[n - 1]]);
        assert(vs.take(n - 1) + seq![vs[n - 1]] =~= vs.take(n as int));
    }
}

/// The members of a set of texts, each by itself or all in one list, are they.
pub(super) proof fn lemma_members_as(ty: Type, ss: Seq<Text>)
    requires
        ty == Type::Str || ty == Type::Dyn,
    ensures
        listed_members(come_as(ty, ss), written_as(ty, ss))(Ok(members_as(ss, ty))),
{
    if ty == Type::Str {
        lemma_members(ss);
        let values = Seq::new(ss.len(), |i: int| Ok::<Value, Stop>(Value::Str(ss[i])));
        assert(spread_all(values, texts_written(ss), false) == Ok::<Seq<Member>, Stop>(
            members_as(ss, ty),
        ));
        assert forall|i: int| 0 <= i < ss.len() implies (#[trigger] texts_come(ss)[i])(
            values[i],
        ) by {}
    } else {
        let vs = ss.map_values(|s: Text| Value::Str(s));
        let fates = seq![Ok::<Value, Stop>(list_of(ss))];
        let kinds = seq![(ty, true)];
        lemma_flat(vs, vs.len());
        assert(vs.take(vs.len() as int) =~= vs);
        assert(flat(list_of(ss)) == vs);
        let make = |x: Value| Member { value: x, ty: Type::Dyn, written: true, tabled: false };
        assert(fates.drop_last() =~= Seq::empty());
        assert(kinds.drop_last() =~= Seq::empty());
        reveal_with_fuel(spread_all, 2);
        assert(spread_all(fates.drop_last(), kinds.drop_last(), false) == Ok::<Seq<Member>, Stop>(
            Seq::empty(),
        ));
        assert(Seq::<Member>::empty() + vs.map_values(make) =~= members_as(ss, ty));
        let made = spread_all(fates, kinds, false);
        assert(made is Ok);
        assert(made->Ok_0 =~= members_as(ss, ty));
        assert forall|i: int| 0 <= i < 1 implies (#[trigger] come_as(ty, ss)[i])(fates[i]) by {}
    }
}

/// The members of a list of texts are they.
proof fn lemma_members(ss: Seq<Text>)
    ensures
        spread_all(
            Seq::new(ss.len(), |i: int| Ok::<Value, Stop>(Value::Str(ss[i]))),
            texts_written(ss),
            false,
        ) == Ok::<Seq<Member>, Stop>(members_as(ss, Type::Str)),
    decreases ss.len(),
{
    let fates = Seq::new(ss.len(), |i: int| Ok::<Value, Stop>(Value::Str(ss[i])));
    let made = members_as(ss, Type::Str);
    if ss.len() > 0 {
        let before = ss.drop_last();
        lemma_members(before);
        assert(fates.drop_last() =~= Seq::new(
            before.len(),
            |i: int| Ok::<Value, Stop>(Value::Str(before[i])),
        ));
        assert(texts_written(ss).drop_last() =~= texts_written(before));
        assert(members_as(before, Type::Str).push(member_as(ss.last(), Type::Str)) =~= made);
    } else {
        assert(made =~= Seq::empty());
    }
}

/// What `==` of a text may give, `in` may of the member it is.
proof fn lemma_equals_text(q: Asked, a: Comes, lc: Option<Value>, s: Text, ty: Type, t: Fate<Said>)
    requires
        ty == Type::Str || ty == Type::Dyn,
        compared_to(q, "=="@, a, Type::Str, just(Value::Str(s)), Type::Str, Some(Value::Str(s)))(t),
    ensures
        equals_member(q, a, Type::Str, lc, member_as(s, ty))(t),
{
    reveal_strlit("==");
    if ty == Type::Dyn {
        assert(read_constant(Type::Dyn, met(Type::Str), Value::Str(s)) == Some(Value::Str(s)));
    }
}

/// What `==` of each text may give, `any` of it `in` may.
proof fn lemma_in_texts(
    q: Asked,
    a: Comes,
    lc: Option<Value>,
    ty: Type,
    ss: Seq<Text>,
    fates: Seq<Fate<Said>>,
)
    requires
        ty == Type::Str || ty == Type::Dyn,
        fates.len() == ss.len(),
        forall|i: int|
            0 <= i < ss.len() ==> compared_to(
                q,
                "=="@,
                a,
                Type::Str,
                just(Value::Str(ss[i])),
                Type::Str,
                Some(Value::Str(ss[i])),
            )(#[trigger] fates[i]),
    ensures
        among_texts(q, "in"@, a, lc, ty, ss)(joined_any(fates)),
        among_texts(q, "!in"@, a, lc, ty, ss)(turned(joined_any(fates))),
{
    reveal_strlit("in");
    reveal_strlit("!in");
    reveal_strlit("in~");
    reveal_strlit("!in~");
    let t = joined_any(fates);
    let list = members_as(ss, ty);
    let members = listed_members(come_as(ty, ss), written_as(ty, ss));
    lemma_members_as(ty, ss);
    let equal = |list: Seq<Member>|
        any_of(list.map_values(|m: Member| equals_member(q, a, Type::Str, lc, m)));
    let may = list.map_values(|m: Member| equals_member(q, a, Type::Str, lc, m));
    assert(drawn(may, fates)) by {
        assert forall|i: int| 0 <= i < may.len() implies may[i](#[trigger] fates[i]) by {
            assert(may[i] == equals_member(q, a, Type::Str, lc, member_as(ss[i], ty)));
            lemma_equals_text(q, a, lc, ss[i], ty, fates[i]);
        }
    }
    assert(any_of(may)(t));
    assert(equal(list)(t));
    assert(of_members(members, equal)(t));
    assert(not_of(of_members(members, equal))(turned(t)));
}

// ------------------------------------------------------------------ the test
/// The test with all of the texts comes to `any` of the tests with each, or to that negated.
proof fn lemma_tried_several(
    q: Asked,
    lc: Option<Value>,
    a: Comes,
    written: Text,
    ty: Type,
    ss: Seq<Text>,
    t: Fate<Said>,
)
    requires
        ss.len() > 0,
        ty == Type::Str || ty == Type::Dyn,
        no_list(a, false),
        written == "in"@ || written == "!in"@,
        tried(
            q.env,
            q.own,
            if written == "in"@ {
                equal_shape()
            } else {
                unequal_shape()
            },
            a,
            come_as(ty, ss),
        )(t),
    ensures
        among_texts(q, written, a, lc, ty, ss)(t),
{
    let shaped = if written == "in"@ {
        equal_shape()
    } else {
        unequal_shape()
    };
    let bs = texts_come(ss);
    if ty != Type::Str {
        lemma_tried_list(q.env, q.own, shaped, a, ss, t);
    }
    let (f, drawn_as) = choose|f: Fate<Value>, fates: Seq<Fate<Value>>|
        #![trigger a(f), outcomes::drawn(bs, fates)]
        a(f) && outcomes::drawn(bs, fates) && t == compared(
            q.env,
            q.own,
            shaped,
            f,
            outcomes::in_order(fates),
        );
    let vs = Seq::new(ss.len(), |i: int| Value::Str(ss[i]));
    assert forall|i: int| 0 <= i < ss.len() implies #[trigger] drawn_as[i] == Ok::<Value, Stop>(
        vs[i],
    ) by {
        assert(bs[i](drawn_as[i]));
    }
    lemma_all_values(ss.len(), |i: int| drawn_as[i], vs);
    let fates = Seq::new(
        ss.len(),
        |i: int| compared(q.env, q.own, equal_shape(), f, Ok::<Seq<Value>, Stop>(seq![vs[i]])),
    );
    assert forall|i: int| 0 <= i < ss.len() implies compared_to(
        q,
        "=="@,
        a,
        Type::Str,
        just(Value::Str(ss[i])),
        Type::Str,
        Some(Value::Str(ss[i])),
    )(#[trigger] fates[i]) by {
        let b = seq![just(Value::Str(ss[i]))];
        let alone_as = seq![Ok::<Value, Stop>(vs[i])];
        lemma_all_values(1, |k: int| alone_as[k], seq![vs[i]]);
        assert(b[0](alone_as[0]));
        assert(outcomes::drawn(b, alone_as));
        assert(tried(q.env, q.own, equal_shape(), a, b)(fates[i]));
        lemma_one_text(q, a, ss[i]);
    }
    lemma_in_texts(q, a, lc, ty, ss, fates);
    match f {
        Err(stop) => {
            lemma_all_stop(ss.len(), |i: int| fates[i], stop);
            assert(joined_any(fates) == t);
            assert(turned(t) == t);
        },
        Ok(v) => {
            assert(a(Ok::<Value, Stop>(v)));
            assert(!(one(v) is List));
            assert forall|i: int| 0 <= i < vs.len() implies (#[trigger] vs[i]) is Str by {}
            lemma_test_of_several(q.env, q.own, v, vs);
            let singles = alone(q.env, q.own, v, vs);
            lemma_all_values(ss.len(), |i: int| fates[i], singles);
            assert(joined_any(fates) == Ok::<Said, Stop>(any(singles)));
        },
    }
}

/// The terms of a set of texts come to what [`come_as`] says.
pub(super) proof fn lemma_worth_as(
    w: World,
    at: Scope,
    values: Seq<(Term, Type)>,
    ys: Seq<Term>,
    ss: Seq<Text>,
)
    requires
        ys == values.map_values(|one: (Term, Type)| one.0),
        values.len() > 0,
        are_texts(values, ss),
        are_worth(w, at, values, ss),
    ensures
        values[0].1 == Type::Str || values[0].1 == Type::Dyn,
        come_as(values[0].1, ss).len() == values.len(),
        forall|i: int|
            0 <= i < values.len() ==> worth_any(
                w,
                #[trigger] ys[i],
                at,
                come_as(values[0].1, ss)[i],
            ),
{
    if is_list(values, ss) {
        assert(ys[0] == values[0].0);
    } else {
        assert(values[0].1 == Type::Str);
        assert forall|i: int| 0 <= i < values.len() implies worth_any(
            w,
            #[trigger] ys[i],
            at,
            come_as(values[0].1, ss)[i],
        ) by {
            assert(ys[i] == values[i].0);
        }
    }
}

/// The test that the lowering makes of `s in ("…", "…")`, or of `!in`, comes to what KQL says.
pub(super) proof fn lemma_among_texts(
    q: Asked,
    w: World,
    at: Scope,
    x: Term,
    values: Seq<(Term, Type)>,
    first: formal::Json,
    dressed_as: formal::Json,
    r: Predicate,
    a: Comes,
    written: Text,
    ss: Seq<Text>,
)
    requires
        asks(q, w, at),
        worth_any(w, x, at, a),
        values.len() > 0,
        are_texts(values, ss),
        are_worth(w, at, values, ss),
        no_list(a, false),
        written == "in"@ || written == "!in"@,
        compares(
            first,
            x.formal(),
            Op::Eq(None),
            each(values.map_values(|one: (Term, Type)| one.0)),
            if written == "in"@ {
                Truth::False.formal()
            } else {
                Truth::True.formal()
            },
        ),
        dressed(dressed_as, first),
        if written == "in"@ {
            r.formal() == dressed_as
        } else {
            put_in(dressed_as, "negated"@, formal::Json::Bool(true), r.formal())
        },
    ensures
        may_be(w, r, at, among_texts(q, written, a, constant_in(x), values[0].1, ss)),
{
    let negated = written != "in"@;
    let missing = if negated {
        Truth::True
    } else {
        Truth::False
    };
    let shaped = if negated {
        unequal_shape()
    } else {
        equal_shape()
    };
    let ys = values.map_values(|one: (Term, Type)| one.0);
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies reads_test(
        p,
        x,
        ys,
        shaped,
    ) by {
        reveal_strlit("match");
        reveal_strlit("as");
        reveal_strlit("elements");
        reveal_strlit("negated");
        reveal_strlit("both_missing");
        reveal_strlit("at");
        reveal_strlit("via");
        reveal_strlit("written");
        reveal_strlit("from");
        let j = r.formal();
        lemma_plain_options(first, x.formal(), Op::Eq(None), each(ys), missing.formal());
        assert forall|k: Seq<char>| !crate::made::put_later(k) implies #[trigger] get(j, k) == get(
            first,
            k,
        ) by {
            assert(get(j, k) == get(dressed_as, k));
            assert(get(dressed_as, k) == get(first, k));
        }
        assert(get(j, "match"@) == get(first, "match"@));
        assert(get(j, "as"@) == get(first, "as"@));
        assert(get(j, "elements"@) == get(first, "elements"@));
        assert(get(j, "both_missing"@) == get(first, "both_missing"@));
        lemma_test(first, j, x.formal(), Op::Eq(None), each(ys), missing.formal(), p);
        missing.lemma_reads();
        lemma_yes();
        let t = p->Test_0;
        let list = each(ys)->List_0;
        assert forall|i: int| 0 <= i < ys.len() implies says_term(
            (#[trigger] ys[i]).formal(),
            t.values[i],
        ) by {
            assert(list[i] == ys[i].formal());
        }
        assert(t.case == means::Choice::Set(MeansCase::Exact));
    }
    let ty = values[0].1;
    let bs = come_as(ty, ss);
    lemma_worth_as(w, at, values, ys, ss);
    lemma_test_may_be(w, r, x, ys, shaped, at, a, bs);
    let out = tried(w.env, w.module.tokenizers, shaped, a, bs);
    assert forall|t: Fate<Said>| #[trigger] out(t) implies among_texts(
        q,
        written,
        a,
        constant_in(x),
        ty,
        ss,
    )(t) by {
        lemma_tried_several(q, constant_in(x), a, written, ty, ss, t);
    }
    lemma_wider_may_be(w, r, at, out, among_texts(q, written, a, constant_in(x), ty, ss));
}

} // verus!
