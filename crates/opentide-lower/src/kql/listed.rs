//! `in` and `!in` of texts that the query writes (#5243): the one test that the lowering makes
//! of all of them says what KQL's `==` with each says, joined.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::canonical::get;
use opentide_semantics::env::{Env, Fate, Scope, Stop, each as each_of};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::test::{compare, compared_with, stands_for, test};
use opentide_semantics::truth::{Truth as Said, any, not};
use opentide_semantics::value::{Text, Value, one};
use opentide_semantics::words::{Case as MeansCase, Elements, Word as _};
use vstd::prelude::*;

use super::compared::{lemma_one_text, lemma_yes, no_list, shape};
use super::meaning::Asked;
use super::meaning::texts::{
    Member, among, equals_member, listed_members, of_members, set_box, spread_all,
};
use super::meaning::values::{asks, compared_to};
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

/// Whether these are texts that the query writes.
pub(super) open spec fn are_texts(values: Seq<(Term, Type)>, ss: Seq<Text>) -> bool {
    values.len() == ss.len() && forall|i: int|
        0 <= i < values.len() ==> (#[trigger] values[i]).1 == Type::Str && constant_in(values[i].0)
            == Some(Value::Str(ss[i]))
}

/// Whether each comes to its text.
pub(super) open spec fn are_worth(
    w: World,
    at: Scope,
    values: Seq<(Term, Type)>,
    ss: Seq<Text>,
) -> bool {
    forall|i: int|
        0 <= i < values.len() ==> worth_any(
            w,
            (#[trigger] values[i]).0,
            at,
            just(Value::Str(ss[i])),
        )
}

/// What each text comes to.
pub(super) open spec fn texts_come(ss: Seq<Text>) -> Seq<Comes> {
    Seq::new(ss.len(), |i: int| just(Value::Str(ss[i])))
}

/// The type of each: a text that the query writes.
pub(super) open spec fn texts_written(ss: Seq<Text>) -> Seq<(Type, bool)> {
    Seq::new(ss.len(), |i: int| (Type::Str, true))
}

/// What `s in ("…", "…")` and `!in` may give, of a tested text with the outcomes `a`, whose
/// constant is `lc`: the meaning's `among`.
pub(super) open spec fn among_texts(
    q: Asked,
    written: Text,
    a: Comes,
    lc: Option<Value>,
    ss: Seq<Text>,
) -> May {
    among(q, written, a, Type::Str, lc, listed_members(texts_come(ss), texts_written(ss)))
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

/// The test that `==` is of one text.
pub(super) open spec fn equal_shape() -> means::Test {
    shape(means::Op::Eq, Truth::False, Truth::False, false, false)
}

/// The test that `!=` is.
pub(super) open spec fn unequal_shape() -> means::Test {
    shape(means::Op::Eq, Truth::True, Truth::True, false, true)
}

/// What the test of a value with each text alone gives.
spec fn alone(e: Env, own: Map<Text, Text>, v: Value, vs: Seq<Value>) -> Seq<Said> {
    Seq::new(vs.len(), |i: int| test(e, own, equal_shape(), v, seq![vs[i]]))
}

/// A test of a value with one text.
proof fn lemma_alone(e: Env, own: Map<Text, Text>, v: Value, s: Value)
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
proof fn lemma_test_of_several(e: Env, own: Map<Text, Text>, v: Value, vs: Seq<Value>)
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
/// The member that a text of the list is.
pub(super) open spec fn member_of(s: Text) -> Member {
    Member { value: Value::Str(s), ty: Type::Str, written: true, tabled: false }
}

/// The members of a list of texts are they.
pub(super) proof fn lemma_members(ss: Seq<Text>)
    ensures
        spread_all(
            Seq::new(ss.len(), |i: int| Ok::<Value, Stop>(Value::Str(ss[i]))),
            texts_written(ss),
            false,
        ) == Ok::<Seq<Member>, Stop>(ss.map_values(|s: Text| member_of(s))),
    decreases ss.len(),
{
    let fates = Seq::new(ss.len(), |i: int| Ok::<Value, Stop>(Value::Str(ss[i])));
    let made = ss.map_values(|s: Text| member_of(s));
    if ss.len() > 0 {
        let before = ss.drop_last();
        lemma_members(before);
        assert(fates.drop_last() =~= Seq::new(
            before.len(),
            |i: int| Ok::<Value, Stop>(Value::Str(before[i])),
        ));
        assert(texts_written(ss).drop_last() =~= texts_written(before));
        assert(before.map_values(|s: Text| member_of(s)).push(member_of(ss.last())) =~= made);
    } else {
        assert(made =~= Seq::empty());
    }
}

/// What `==` of each text may give, `any` of it `in` may.
proof fn lemma_in_texts(
    q: Asked,
    a: Comes,
    lc: Option<Value>,
    ss: Seq<Text>,
    fates: Seq<Fate<Said>>,
)
    requires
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
        among_texts(q, "in"@, a, lc, ss)(joined_any(fates)),
        among_texts(q, "!in"@, a, lc, ss)(turned(joined_any(fates))),
{
    reveal_strlit("in");
    reveal_strlit("!in");
    reveal_strlit("in~");
    reveal_strlit("!in~");
    let t = joined_any(fates);
    let values = Seq::new(ss.len(), |i: int| Ok::<Value, Stop>(Value::Str(ss[i])));
    let list = ss.map_values(|s: Text| member_of(s));
    let members = listed_members(texts_come(ss), texts_written(ss));
    lemma_members(ss);
    assert(spread_all(values, texts_written(ss), false) == Ok::<Seq<Member>, Stop>(list));
    assert forall|i: int| 0 <= i < ss.len() implies (#[trigger] texts_come(ss)[i])(values[i]) by {}
    assert(members(Ok(list)));
    let equal = |list: Seq<Member>|
        any_of(list.map_values(|m: Member| equals_member(q, a, Type::Str, lc, m)));
    let may = list.map_values(|m: Member| equals_member(q, a, Type::Str, lc, m));
    assert(drawn(may, fates)) by {
        assert forall|i: int| 0 <= i < may.len() implies may[i](#[trigger] fates[i]) by {
            assert(may[i] == equals_member(q, a, Type::Str, lc, member_of(ss[i])));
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
    x: Term,
    values: Seq<(Term, Type)>,
    a: Comes,
    written: Text,
    ss: Seq<Text>,
    t: Fate<Said>,
)
    requires
        ss.len() > 0,
        are_texts(values, ss),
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
            texts_come(ss),
        )(t),
    ensures
        among_texts(q, written, a, constant_in(x), ss)(t),
{
    let shaped = if written == "in"@ {
        equal_shape()
    } else {
        unequal_shape()
    };
    let bs = texts_come(ss);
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
        assert(values[i].1 == Type::Str);
        lemma_all_values(1, |k: int| alone_as[k], seq![vs[i]]);
        assert(b[0](alone_as[0]));
        assert(outcomes::drawn(b, alone_as));
        assert(tried(q.env, q.own, equal_shape(), a, b)(fates[i]));
        lemma_one_text(q, x, values[i].0, a, ss[i]);
    }
    lemma_in_texts(q, a, constant_in(x), ss, fates);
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
        may_be(w, r, at, among_texts(q, written, a, constant_in(x), ss)),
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
    assert forall|i: int| 0 <= i < ys.len() implies worth_any(
        w,
        #[trigger] ys[i],
        at,
        texts_come(ss)[i],
    ) by {
        assert(ys[i] == values[i].0);
    }
    lemma_test_may_be(w, r, x, ys, shaped, at, a, texts_come(ss));
    let out = tried(w.env, w.module.tokenizers, shaped, a, texts_come(ss));
    assert forall|t: Fate<Said>| #[trigger] out(t) implies among_texts(
        q,
        written,
        a,
        constant_in(x),
        ss,
    )(t) by {
        lemma_tried_several(q, x, values, a, written, ss, t);
    }
    lemma_wider_may_be(w, r, at, out, among_texts(q, written, a, constant_in(x), ss));
}

} // verus!
