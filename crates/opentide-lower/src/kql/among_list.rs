//! `in` and `!in` of a list made at run time of a table's texts (#5243): the one test that the
//! lowering makes says what KQL's `==` with the text of each row says, joined.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::canonical::get;
use opentide_semantics::env::{Env, Fate, Scope, Stop, each as each_of};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::test::{compare, compared_with, lemma_compared_alone, test};
use opentide_semantics::truth::{Truth as Said, any, not};
use opentide_semantics::value::{Record, Text, Value, column, one};
use opentide_semantics::words::{As, Case as MeansCase, Elements};
use vstd::prelude::*;

use super::compared::{lemma_holds, lemma_yes, no_list};
use super::frame::gives_texts;
use super::frame::no_stop;
use super::listed::{
    alone, equal_shape, lemma_all_stop, lemma_all_values, lemma_alone, lemma_test_of_several,
    lemma_texts_stand, unequal_shape,
};
use super::meaning::Asked;
use super::meaning::texts::{Member, among, column_members, equals_member, of_members, spread_all};
use super::meaning::values::{asks, compared_to};
use super::meaning::{Tabled, kept_as};
use super::own::constant_in;
use super::scalars::{stands_for_texts, text_at, texts_listed};
use super::types::Type;
use crate::esql::value::doubled;
use crate::form::{Op, Predicate, Term, Value as _};
use crate::made::{
    Reads as _, compares, dressed, each, lemma_plain_options, lemma_test, put_in, says, says_term,
};
use crate::told::exact::{May, any_of, drawn, in_order, joined_any, may_be, not_of, turned};
use crate::told::outcomes::drafts::{lemma_test_may_be, lemma_wider_may_be, reads_test};
use crate::told::outcomes::{self, Comes, compared, just, tried, worth_any};
use crate::words::Truth;

verus! {

/// The test of a text that is no list with another, as `==` or `!=` without a conversion.
spec fn plain_shape(negated: bool) -> means::Test {
    if negated {
        unequal_shape()
    } else {
        equal_shape()
    }
}

/// The test the lowering makes: both sides are read as texts.
spec fn rows_shape(negated: bool) -> means::Test {
    means::Test { convert: Some(means::Choice::Set(As::Str)), ..plain_shape(negated) }
}

/// The texts of the first column of some rows.
spec fn row_texts(rows: Seq<Record>, name: Text) -> Seq<Value> {
    Seq::new(rows.len(), |i: int| Value::Str(text_at(rows[i], name)->Str_0))
}

/// What the test gives, of the outcomes with each row's text.
spec fn joined_rows(negated: bool, said: Seq<Said>) -> Said {
    if negated {
        not(any(said))
    } else {
        any(said)
    }
}

/// Of the value that stands for the texts of some rows, the test comes to `any` of the tests
/// with the text of each row, or to that negated.
proof fn lemma_held(
    e: Env,
    own: Map<Text, Text>,
    negated: bool,
    u: Value,
    v: Value,
    rows: Seq<Record>,
    name: Text,
)
    requires
        one(u) is Str || one(u) is Missing,
        stands_for_texts(v, rows, name),
    ensures
        forall|i: int| 0 <= i < rows.len() ==> text_at(#[trigger] rows[i], name) is Str,
        test(e, own, rows_shape(negated), u, seq![v]) == joined_rows(
            negated,
            alone(e, own, u, row_texts(rows, name)),
        ),
{
    let held = compared_with(seq![v], Elements::Any);
    let vs = row_texts(rows, name);
    let singles = alone(e, own, u, vs);
    reveal_with_fuel(one, 3);
    lemma_compared_alone(v);
    if rows.len() == 0 {
        assert(v == Value::List(Seq::empty()));
        assert(held =~= seq![v]);
        assert(singles =~= Seq::empty());
        assert(any(singles) == Said::False);
        reveal(test);
        let t = one(u);
        let said = held.map_values(|x: Value| compare(e, own, rows_shape(negated), t, x));
        assert(said =~= seq![Said::Unknown]);
        assert(seq![Said::Unknown][0] == Said::Unknown);
        assert(any(seq![Said::Unknown]) == Said::Unknown);
    } else {
        assert forall|i: int| 0 <= i < rows.len() implies text_at(
            #[trigger] rows[i],
            name,
        ) is Str by {
            assert(held.contains(text_at(rows[i], name)));
        }
        assert(held.contains(text_at(rows[0], name)));
        // The value is the list of what it stands for, or that one text.
        assert(test(e, own, rows_shape(negated), u, seq![v]) == test(
            e,
            own,
            plain_shape(negated),
            u,
            seq![v],
        )) by {
            lemma_read_held(e, own, negated, u, v);
        }
        assert(test(e, own, plain_shape(negated), u, seq![v]) == test(
            e,
            own,
            plain_shape(negated),
            u,
            held,
        )) by {
            lemma_texts_stand(held);
            reveal(test);
        }
        lemma_test_of_several(e, own, u, held);
        let of_held = alone(e, own, u, held);
        assert forall|s: Said| of_held.contains(s) implies singles.contains(s) by {
            let i = choose|i: int| 0 <= i < of_held.len() && of_held[i] == s;
            let k = choose|k: int|
                0 <= k < rows.len() && text_at(#[trigger] rows[k], name) == held[i];
            assert(vs[k] == held[i]);
            assert(singles[k] == s);
        }
        assert forall|s: Said| singles.contains(s) implies of_held.contains(s) by {
            let k = choose|k: int| 0 <= k < singles.len() && singles[k] == s;
            assert(held.contains(text_at(rows[k], name)));
            let i = choose|i: int| 0 <= i < held.len() && held[i] == text_at(rows[k], name);
            assert(vs[k] == held[i]);
            assert(of_held[i] == s);
        }
        assert(any(of_held) == any(singles));
    }
}

/// Of a text, or none, one comparison with a text is the same when both are read as texts.
proof fn lemma_read_one(e: Env, own: Map<Text, Text>, negated: bool, u: Value, x: Value)
    requires
        one(u) is Str || one(u) is Missing,
        x is Str,
    ensures
        compare(e, own, rows_shape(negated), one(u), x) == compare(
            e,
            own,
            plain_shape(negated),
            one(u),
            x,
        ),
{
    let t = one(u);
    assert(one(t) == t) by {
        reveal_with_fuel(one, 2);
    }
    assert(one(x) == x) by {
        reveal_with_fuel(one, 2);
    }
}

/// Of a text, or none, reading it and a value that stands for texts as texts changes nothing.
proof fn lemma_read_held(e: Env, own: Map<Text, Text>, negated: bool, u: Value, v: Value)
    requires
        one(u) is Str || one(u) is Missing,
        forall|i: int|
            0 <= i < compared_with(seq![v], Elements::Any).len() ==> (#[trigger] compared_with(
                seq![v],
                Elements::Any,
            )[i]) is Str,
    ensures
        test(e, own, rows_shape(negated), u, seq![v]) == test(
            e,
            own,
            plain_shape(negated),
            u,
            seq![v],
        ),
{
    let against = compared_with(seq![v], Elements::Any);
    let (p, s) = (rows_shape(negated), plain_shape(negated));
    let t = one(u);
    let left = against.map_values(|x: Value| compare(e, own, p, t, x));
    let right = against.map_values(|x: Value| compare(e, own, s, t, x));
    assert forall|i: int| 0 <= i < against.len() implies #[trigger] left[i] == right[i] by {
        lemma_read_one(e, own, negated, u, against[i]);
    }
    assert(left =~= right);
    assert(!(t is List));
    reveal(test);
}

/// The members that the first column of some rows are.
spec fn row_members(rows: Seq<Record>, name: Text) -> Seq<Member> {
    Seq::new(
        rows.len(),
        |i: int|
            Member {
                value: column(Value::Map(rows[i]), name),
                ty: Type::Str,
                written: false,
                tabled: true,
            },
    )
}

/// The rows of a table of texts spread to them.
proof fn lemma_spread(rows: Seq<Record>, name: Text, ty: Type)
    requires
        ty == Type::Str,
    ensures
        spread_all(
            Seq::new(rows.len(), |i: int| Ok::<Value, Stop>(column(Value::Map(rows[i]), name))),
            Seq::new(rows.len(), |i: int| (ty, false)),
            true,
        ) == Ok::<Seq<Member>, Stop>(row_members(rows, name)),
    decreases rows.len(),
{
    let fates = Seq::new(rows.len(), |i: int| Ok::<Value, Stop>(column(Value::Map(rows[i]), name)));
    let kinds = Seq::new(rows.len(), |i: int| (ty, false));
    if rows.len() > 0 {
        let before = rows.drop_last();
        lemma_spread(before, name, ty);
        assert(fates.drop_last() =~= Seq::new(
            before.len(),
            |i: int| Ok::<Value, Stop>(column(Value::Map(before[i]), name)),
        ));
        assert(kinds.drop_last() =~= Seq::new(before.len(), |i: int| (ty, false)));
        assert(row_members(before, name).push(row_members(rows, name).last()) =~= row_members(
            rows,
            name,
        ));
    } else {
        assert(row_members(rows, name) =~= Seq::empty());
    }
}

/// The members of a table's first column are those, of any outcome of its rows.
proof fn lemma_column(t: Tabled, rows: Fate<Seq<Record>>)
    requires
        t.columns.len() > 0,
        t.columns[0].1 == Type::Str,
        t.stored == Map::<Text, Text>::empty(),
        doubled(t.columns[0].0) == t.columns[0].0,
        (t.may)(rows),
    ensures
        column_members(t)(
            match rows {
                Ok(rows) => Ok(row_members(rows, t.columns[0].0)),
                Err(stop) => Err(stop),
            },
        ),
{
    let name = t.columns[0].0;
    assert(kept_as(t.stored, name) == name);
    if let Ok(all) = rows {
        lemma_spread(all, name, t.columns[0].1);
        assert(all.map_values(
            |r: Record| Ok::<Value, Stop>(column(Value::Map(r), kept_as(t.stored, name))),
        ) =~= Seq::new(all.len(), |i: int| Ok::<Value, Stop>(column(Value::Map(all[i]), name))));
    }
}

/// What the test of a text with the text of a row gives, `==` may of that member.
proof fn lemma_one_value(q: Asked, a: Comes, u: Value, raw: Value)
    requires
        no_list(a, false),
        a(Ok(u)),
        one(raw) is Str,
    ensures
        compared_to(q, "=="@, a, Type::Str, just(raw), Type::Str, None)(
            Ok(test(q.env, q.own, equal_shape(), u, seq![Value::Str(one(raw)->Str_0)])),
        ),
{
    reveal_strlit("==");
    let b = just(raw);
    let s = Value::Str(one(raw)->Str_0);
    let out = Ok::<Said, Stop>(test(q.env, q.own, equal_shape(), u, seq![s]));
    assert(test(q.env, q.own, equal_shape(), u, seq![raw]) == test(
        q.env,
        q.own,
        equal_shape(),
        u,
        seq![s],
    )) by {
        reveal_with_fuel(one, 3);
        lemma_compared_alone(raw);
        lemma_compared_alone(s);
        assert(compared_with(seq![raw], Elements::Any) =~= compared_with(seq![s], Elements::Any));
        reveal(test);
    }
    assert(no_list(b, false));
    assert(!super::compared::may_miss(b));
    assert(super::compared::fits(a, b, Type::Str, Type::Str, true));
    lemma_holds(
        q,
        "=="@,
        a,
        b,
        Type::Str,
        Type::Str,
        equal_shape(),
        means::Op::Eq,
        Truth::False,
        Truth::False,
        false,
        false,
        Ok(u),
        Ok(raw),
        out,
    );
}

/// What the test gives of a text and the rows' texts, KQL's `in` and `!in` may.
proof fn lemma_in_rows(
    q: Asked,
    negated: bool,
    written: Text,
    a: Comes,
    lc: Option<Value>,
    t: Tabled,
    rows: Seq<Record>,
    u: Value,
)
    requires
        written == (if negated {
            "!in"@
        } else {
            "in"@
        }),
        no_list(a, false),
        a(Ok(u)),
        t.columns.len() > 0,
        t.columns[0].1 == Type::Str,
        t.stored == Map::<Text, Text>::empty(),
        doubled(t.columns[0].0) == t.columns[0].0,
        (t.may)(Ok(rows)),
        forall|i: int| 0 <= i < rows.len() ==> text_at(#[trigger] rows[i], t.columns[0].0) is Str,
    ensures
        among(q, written, a, Type::Str, lc, column_members(t))(
            Ok(joined_rows(negated, alone(q.env, q.own, u, row_texts(rows, t.columns[0].0)))),
        ),
{
    reveal_strlit("in");
    reveal_strlit("!in");
    reveal_strlit("in~");
    reveal_strlit("!in~");
    let name = t.columns[0].0;
    let list = row_members(rows, name);
    let singles = alone(q.env, q.own, u, row_texts(rows, name));
    let fates = Seq::new(rows.len(), |i: int| Ok::<Said, Stop>(singles[i]));
    let members = column_members(t);
    lemma_column(t, Ok(rows));
    let equal = |list: Seq<Member>|
        any_of(list.map_values(|m: Member| equals_member(q, a, Type::Str, lc, m)));
    let may = list.map_values(|m: Member| equals_member(q, a, Type::Str, lc, m));
    assert(drawn(may, fates)) by {
        assert forall|i: int| 0 <= i < may.len() implies may[i](#[trigger] fates[i]) by {
            let m = list[i];
            assert(may[i] == equals_member(q, a, Type::Str, lc, m));
            assert(one(m.value) == text_at(rows[i], name));
            lemma_one_value(q, a, u, m.value);
        }
    }
    lemma_all_values(rows.len(), |i: int| fates[i], singles);
    let o = joined_any(fates);
    assert(o == Ok::<Said, Stop>(any(singles)));
    assert(any_of(may)(o));
    assert(equal(list)(o));
    assert(of_members(members, equal)(o));
    assert(not_of(of_members(members, equal))(turned(o)));
}

/// The same of the test's outcomes over what its sides may be.
proof fn lemma_tried_rows(
    q: Asked,
    negated: bool,
    written: Text,
    a: Comes,
    lc: Option<Value>,
    t: Tabled,
    o: Fate<Said>,
)
    requires
        written == (if negated {
            "!in"@
        } else {
            "in"@
        }),
        no_list(a, false),
        no_stop(a),
        gives_texts(a),
        t.columns.len() > 0,
        t.columns[0].1 == Type::Str,
        t.stored == Map::<Text, Text>::empty(),
        doubled(t.columns[0].0) == t.columns[0].0,
        tried(q.env, q.own, rows_shape(negated), a, seq![texts_listed(q, t, t.columns[0].0)])(o),
    ensures
        among(q, written, a, Type::Str, lc, column_members(t))(o),
{
    reveal_strlit("in");
    reveal_strlit("!in");
    reveal_strlit("in~");
    reveal_strlit("!in~");
    let name = t.columns[0].0;
    let bs = seq![texts_listed(q, t, name)];
    let shaped = rows_shape(negated);
    let (f, drawn_as) = choose|f: Fate<Value>, fates: Seq<Fate<Value>>|
        #![trigger a(f), outcomes::drawn(bs, fates)]
        a(f) && outcomes::drawn(bs, fates) && o == compared(
            q.env,
            q.own,
            shaped,
            f,
            outcomes::in_order(fates),
        );
    assert(f is Ok);
    let u = f->Ok_0;
    assert(a(Ok(u)));
    assert(bs[0](drawn_as[0]));
    let g = drawn_as[0];
    let rows = choose|rows: Fate<Seq<Record>>| #[trigger]
        (t.may)(rows) && match rows {
            Err(stop) => g == Err::<Value, Stop>(stop),
            Ok(rows) => super::staged::all_fit(q, t, rows) && (g matches Ok(v) && stands_for_texts(
                v,
                rows,
                name,
            )),
        };
    match rows {
        Err(stop) => {
            lemma_all_stop(1, |i: int| drawn_as[i], stop);
            assert(o == Err::<Said, Stop>(stop));
            lemma_column(t, rows);
            let equal = |list: Seq<Member>|
                any_of(list.map_values(|m: Member| equals_member(q, a, Type::Str, lc, m)));
            assert(of_members(column_members(t), equal)(o));
            assert(not_of(of_members(column_members(t), equal))(turned(o)));
        },
        Ok(all) => {
            let v = g->Ok_0;
            lemma_all_values(1, |i: int| drawn_as[i], seq![v]);
            lemma_held(q.env, q.own, negated, u, v, all, name);
            lemma_in_rows(q, negated, written, a, lc, t, all, u);
        },
    }
}

/// The test that the lowering makes of `s in (T)`, or of `!in`, comes to what KQL says of the
/// members of the table's first column.
pub(super) proof fn lemma_among_rows_test(
    q: Asked,
    w: World,
    at: Scope,
    x: Term,
    list: Term,
    first: formal::Json,
    second: formal::Json,
    dressed_as: formal::Json,
    r: Predicate,
    a: Comes,
    written: Text,
    t: Tabled,
)
    requires
        asks(q, w, at),
        worth_any(w, x, at, a),
        no_list(a, false),
        no_stop(a),
        gives_texts(a),
        written == "in"@ || written == "!in"@,
        t.columns.len() > 0,
        t.columns[0].1 == Type::Str,
        t.stored == Map::<Text, Text>::empty(),
        doubled(t.columns[0].0) == t.columns[0].0,
        worth_any(w, list, at, texts_listed(q, t, t.columns[0].0)),
        compares(
            first,
            x.formal(),
            Op::Eq(None),
            each(seq![list]),
            if written == "in"@ {
                Truth::False.formal()
            } else {
                Truth::True.formal()
            },
        ),
        put_in(first, "as"@, As::Str.formal(), second),
        dressed(dressed_as, second),
        if written == "in"@ {
            r.formal() == dressed_as
        } else {
            put_in(dressed_as, "negated"@, formal::Json::Bool(true), r.formal())
        },
    ensures
        may_be(w, r, at, among(q, written, a, Type::Str, constant_in(x), column_members(t))),
{
    reveal_strlit("in");
    reveal_strlit("!in");
    let negated = written != "in"@;
    let missing = if negated {
        Truth::True
    } else {
        Truth::False
    };
    let shaped = rows_shape(negated);
    let ys = seq![list];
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
            assert(get(dressed_as, k) == get(second, k));
        }
        assert(get(j, "match"@) == get(second, "match"@));
        assert(get(j, "as"@) == get(second, "as"@));
        assert(get(j, "elements"@) == get(second, "elements"@));
        assert(get(j, "both_missing"@) == get(second, "both_missing"@));
        lemma_test(first, j, x.formal(), Op::Eq(None), each(ys), missing.formal(), p);
        missing.lemma_reads();
        As::Str.lemma_reads();
        lemma_yes();
        let tt = p->Test_0;
        let held = each(ys)->List_0;
        assert(held[0] == list.formal());
        assert(says_term(ys[0].formal(), tt.values[0]));
        assert(tt.case == means::Choice::Set(MeansCase::Exact));
    }
    let bs = seq![texts_listed(q, t, t.columns[0].0)];
    lemma_test_may_be(w, r, x, ys, shaped, at, a, bs);
    let out = tried(w.env, w.module.tokenizers, shaped, a, bs);
    let said = among(q, written, a, Type::Str, constant_in(x), column_members(t));
    assert forall|o: Fate<Said>| #[trigger] out(o) implies said(o) by {
        lemma_tried_rows(q, negated, written, a, constant_in(x), t, o);
    }
    lemma_wider_may_be(w, r, at, out, said);
}

} // verus!
